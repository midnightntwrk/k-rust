use std::collections::{BTreeMap, BTreeSet};

use krs_diagnostic::codes;
use krs_ir::{
    BuiltinSort, CellAttribute, CellMultiplicity, CellStream, ConfigurationRoot, Descriptor,
    DescriptorCellDeclaration, DescriptorCellField, DescriptorFixedConfiguration, DescriptorIndex,
    DescriptorInitializerCell, DescriptorInitializerStateTerm, DescriptorTerm, FixedCell,
    FixedConfiguration, FixedConfigurationVariable, FixedInitializerCell, FixedInitializerContent,
    NodeOrigin, ProtocolCellContent, ProtocolInitializerCellContent, ProtocolInitializerStateTerm,
    ProtocolMapBody, SemanticId, SourceRange, StableItemId,
};
use krs_ir_levels::{
    IrTermKind, ListOperands, MapEntry, MapOperands, SemanticConfiguration, SemanticSortRef,
    SemanticTerm,
};

use super::built_maps::{BuiltMap, MapBase};
use super::catalog::{ProductionSignature, common_sequence_item_sort, semantic_sort_ref};
use super::collection_types::{CollectionTyping, Root, SortType, Walker};
use super::error::{DescriptorLoweringError, ImplicitPresentCell};
use super::infer::{CollectionUse, StructuredTermBuilder, initial_binding_constraints};
use super::origin::{generated_semantic_id, key_range, semantic_cell_id, semantic_origin};
use super::references::{declared_kind, declared_multiplicity, require_cell_field};
use krs_ir::cell_kind::{CellKind, Multiplicity};

pub(super) fn lower_fixed_configuration_descriptor(
    descriptor: &Descriptor,
    configuration: &DescriptorFixedConfiguration,
    declarations: &DescriptorIndex<'_>,
    sort_parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
    catalog: &BTreeMap<StableItemId, ProductionSignature>,
) -> Result<SemanticConfiguration, DescriptorLoweringError> {
    let configuration_id = generated_semantic_id("configuration", descriptor.id(), None)?;
    let root = match &configuration.root {
        krs_ir::DescriptorConfigurationRoot::GeneratedTop => ConfigurationRoot::GeneratedTop,
        krs_ir::DescriptorConfigurationRoot::Named { key, name } => ConfigurationRoot::named(
            semantic_origin(descriptor, key.clone(), "configuration-root")?,
            name.clone(),
        )?,
    };
    let mut visiting = BTreeSet::new();
    let mut console = ConsoleCells::default();
    let present =
        present_optional_cells(descriptor, &configuration.initializer.cells, declarations)?;
    let cells = lower_cell_declaration(
        descriptor,
        &configuration.declaration,
        declarations,
        &mut visiting,
        &mut CellScope {
            console: &mut console,
            repeated: None,
            unobservable: None,
            present: &present,
        },
    )?;
    check_unambiguous_cell_sorts(&cells)?;
    check_unique_cell_names(descriptor.id(), &cells)?;

    let (variables, binding_sorts) = configuration_variables(descriptor, configuration)?;
    let typing = initializer_typing(
        descriptor,
        configuration,
        declarations,
        catalog,
        sort_parents,
    )?;
    let tables = InitializerTables {
        declarations,
        sort_parents,
        catalog,
        binding_sorts: &binding_sorts,
        collections: &typing,
        generated: std::cell::Cell::new(0),
    };
    // The defaults first, as the parameters stand before the body.
    let variables = with_defaults(descriptor, configuration, variables, &tables)?;
    let initializer = configuration
        .initializer
        .cells
        .iter()
        .map(|cell| lower_initializer_cell(descriptor, cell, declarations, &tables))
        .collect::<Result<Vec<_>, _>>()?;
    console.check_initializers(&initializer)?;
    let initializer = in_declaration_order(
        initializer,
        &configuration.declaration.fields,
        &configuration.initializer.owner,
    )?;
    check_configuration_variables_read(descriptor, configuration, &initializer)?;
    check_explicit_presence(&cells, &initializer, &binding_sorts)?;
    let initializer_id = SemanticId::new(format!("{}.init", configuration_id.as_str()))?;
    let transport = configuration;
    let configuration = FixedConfiguration::new(
        semantic_origin(
            descriptor,
            configuration.declaration.key.clone(),
            "fixed-configuration",
        )?,
        configuration_id,
        root,
        cells,
        semantic_origin(
            descriptor,
            configuration.initializer.key.clone(),
            "fixed-initializer",
        )?,
        initializer_id,
        variables,
        initializer,
    )?;
    check_main_cell(descriptor.id().item_name(), transport, &configuration)?;
    Ok(configuration)
}

/// The configuration's variables, without their defaults, which are lowered with the
/// initializer's terms ([`with_defaults`]), and each one's sort by its binding.
fn configuration_variables(
    descriptor: &Descriptor,
    configuration: &DescriptorFixedConfiguration,
) -> Result<(Vec<SemanticVariable>, BTreeMap<String, SemanticSortRef>), DescriptorLoweringError> {
    let mut binding_sorts = BTreeMap::new();
    let mut variables = Vec::with_capacity(configuration.initializer.variables.len());
    for variable in &configuration.initializer.variables {
        let id = SemanticId::new(variable.binding.clone())?;
        let sort = semantic_sort_ref(&variable.sort.sort);
        let arguments = SortType::of_variable(variable, descriptor)?.ir_arguments();
        binding_sorts.insert(variable.binding.clone(), sort.clone());
        variables.push(
            FixedConfigurationVariable::new(
                semantic_origin(
                    descriptor,
                    variable.binding_key.clone(),
                    "configuration-variable",
                )?,
                id,
                variable.external_name.clone(),
                sort,
                variable.main_key.is_some(),
            )?
            .with_arguments(arguments),
        );
    }
    Ok((variables, binding_sorts))
}

/// A Semantic IR configuration variable.
type SemanticVariable = FixedConfigurationVariable<SemanticSortRef, SemanticTerm>;

/// `variables`, each with the default its descriptor declares, lowered ([`lower_input_default`]).
fn with_defaults(
    descriptor: &Descriptor,
    configuration: &DescriptorFixedConfiguration,
    variables: Vec<SemanticVariable>,
    tables: &InitializerTables<'_>,
) -> Result<Vec<SemanticVariable>, DescriptorLoweringError> {
    variables
        .into_iter()
        .zip(&configuration.initializer.variables)
        .map(|(lowered, variable)| match &variable.default {
            Some(default) => {
                Ok(lowered
                    .with_default(lower_input_default(descriptor, variable, default, tables)?))
            }
            None => Ok(lowered),
        })
        .collect()
}

/// Refuses a configuration that does not say which of its computation cells is the main cell,
/// and a cell named `k` that is not the configuration's main cell
/// ([`krs_ir_levels::k_surface::main_cell`]).
///
/// The main cell is the computation: the program starts there, and every sentence that names no
/// cell of its own (a term rule, a context, a strict production's heating, a `for Stmt` clause, a
/// `#[k::rule]` fn stated over the computation cell) rewrites it. A configuration with several
/// `KSequence` cells, none or more than one of which reads the program, has no such cell, and a
/// definition over it would run its sentences in a cell the configuration does not name. That
/// is the configuration's mistake, refused here once: a sentence that needs the main cell (a
/// `for Stmt` clause in the collector, a `#[k::rule]` fn stated over the computation cell in
/// [`super::rules`]) reports this same refusal, at the initializer, and adds none of its own.
///
/// The collector and the lowering of a rule stated over the computation cell read the main cell
/// from the descriptor's configuration ([`krs_ir::TransportFixedConfiguration::main_cell`]), the
/// backends from the lowered one; both apply [`krs_ir::select_main_cell`], so they name the same
/// cell, which is checked here.
///
/// K takes the cell named `k` as the computation cell by its name: the program starts there and
/// every cell-free sentence (a term rule, a context, a strict production's heating) runs there.
/// The main cell KRS reads from the initializer is the `KSequence` cell that holds the program,
/// so a `k` that is another cell would give the definition a second computation cell, or one
/// other than its initializer states.
fn check_main_cell(
    name: &str,
    transport: &DescriptorFixedConfiguration,
    configuration: &SemanticConfiguration,
) -> Result<(), DescriptorLoweringError> {
    type Named<'a> = (
        &'a FixedCell<SemanticSortRef, SemanticId>,
        Option<&'a FixedInitializerCell<SemanticId, SemanticTerm>>,
    );
    fn named_k<'a>(
        cells: &'a [FixedCell<SemanticSortRef, SemanticId>],
        values: &'a [FixedInitializerCell<SemanticId, SemanticTerm>],
    ) -> Option<Named<'a>> {
        cells.iter().find_map(|cell| {
            let value = values.iter().find(|value| value.cell() == cell.id());
            if cell.name() == "k" {
                return Some((cell, value));
            }
            match (cell.content(), value.map(FixedInitializerCell::content)) {
                (
                    krs_ir::FixedCellContent::Children { children },
                    Some(FixedInitializerContent::Children { children: values }),
                ) => named_k(children, values),
                (krs_ir::FixedCellContent::Children { children }, _) => named_k(children, &[]),
                _ => None,
            }
        })
    }
    let main = match krs_ir_levels::k_surface::main_cell(configuration) {
        krs_ir::MainCell::Ambiguous { cells, reading } => {
            let names = cells.iter().map(|cell| cell.name()).collect::<Vec<_>>();
            return Err(DescriptorLoweringError::MainCell {
                reason: krs_ir::ambiguous_main_cell_refusal(name, &names, reading),
                range: configuration
                    .initializer_origin()
                    .origin()
                    .exact_authored_range()
                    .map(Box::new),
                item: None,
            });
        }
        main => main.cell(),
    };
    let described = transport
        .main_cell()
        .cell()
        .map(|reference| semantic_cell_id(&reference.cell))
        .transpose()?;
    if described.as_ref() != main.map(FixedCell::id) {
        return Err(DescriptorLoweringError::unsupported_shape(
            "fixed configuration",
            "the descriptor's configuration and its lowering name different main cells",
        ));
    }
    let Some((k, initialized)) = named_k(configuration.cells(), configuration.initializer()) else {
        return Ok(());
    };
    if main.is_some_and(|main| main.id() == k.id()) {
        return Ok(());
    }
    let computation = main.map_or_else(
        || {
            "; the computation cell is the `KSequence` cell whose initial value reads the program, \
             or the configuration's only `KSequence` cell, and this configuration has neither"
                .to_owned()
        },
        |main| {
            format!(
                "; the computation cell is `{}`, the `KSequence` cell whose initial value reads the \
                 program",
                main.name()
            )
        },
    );
    Err(DescriptorLoweringError::MainCell {
        reason: format!(
            "the cell `k` is not this configuration's computation cell{computation}. K takes the \
             cell named `k` as the computation cell, where the program starts and where a \
             cell-free sentence (a term rule, a context, a strict production) runs, so the \
             definition would run in another cell than its initializer states. Rename the cell \
             `k`, or place the program in it"
        ),
        range: initialized
            .map_or_else(|| k.origin(), FixedInitializerCell::origin)
            .origin()
            .exact_authored_range()
            .map(Box::new),
        item: None,
    })
}

/// Rejects a nominal `#[k::cell]` declaration that is the content of more
/// than one nested cell: its generated K cell sort would name two cells
/// (KF-016).
fn check_unambiguous_cell_sorts(
    cells: &[FixedCell<SemanticSortRef, SemanticId>],
) -> Result<(), DescriptorLoweringError> {
    fn walk<'a>(
        cells: &'a [FixedCell<SemanticSortRef, SemanticId>],
        seen: &mut BTreeMap<&'a StableItemId, Vec<&'a FixedCell<SemanticSortRef, SemanticId>>>,
    ) {
        for cell in cells {
            if let Some(declaration) = cell.declaration() {
                seen.entry(declaration).or_default().push(cell);
            }
            if let krs_ir::FixedCellContent::Children { children } = cell.content() {
                walk(children, seen);
            }
        }
    }
    let mut seen = BTreeMap::new();
    walk(cells, &mut seen);
    for (declaration, fields) in seen {
        if let [_, second, ..] = fields.as_slice() {
            return Err(DescriptorLoweringError::AmbiguousCellSort {
                declaration: Box::new(declaration.clone()),
                fields: fields.iter().map(|cell| cell.name().to_owned()).collect(),
                range: second
                    .origin()
                    .origin()
                    .exact_authored_range()
                    .map(Box::new),
            });
        }
    }
    Ok(())
}

/// Rejects two cells of the configuration with one K cell name. K names each cell of a
/// configuration once, and a cell keeps its name at any depth, so a group's cells take their
/// names in every configuration that holds the group: a cell beside the group, or in another
/// group, may not reuse one. Sibling fields with one name are refused where the struct is
/// declared; this finds the clashes across owners, naming both.
///
/// The clash is the configuration's choice of cells, so the error points at a cell its own
/// package declares, which its author can rename, and not at a dependency's field when one of
/// the two is local.
fn check_unique_cell_names(
    configuration: &StableItemId,
    cells: &[FixedCell<SemanticSortRef, SemanticId>],
) -> Result<(), DescriptorLoweringError> {
    type Cell = FixedCell<SemanticSortRef, SemanticId>;
    /// Each cell in preorder, beside its owner: the configuration, or the group it is a field of.
    fn preorder<'a>(
        owner: &'a StableItemId,
        cells: &'a [Cell],
        out: &mut Vec<(&'a StableItemId, &'a Cell)>,
    ) {
        for cell in cells {
            out.push((owner, cell));
            if let (Some(declaration), krs_ir::FixedCellContent::Children { children }) =
                (cell.declaration(), cell.content())
            {
                preorder(declaration, children, out);
            }
        }
    }
    let range = |cell: &Cell| cell.origin().origin().exact_authored_range().map(Box::new);
    let field = |owner: &StableItemId, cell: &Cell| {
        (
            Box::new(owner.clone()),
            cell.field().unwrap_or_else(|| cell.name()).to_owned(),
        )
    };
    let mut all = Vec::new();
    preorder(configuration, cells, &mut all);
    let mut seen = BTreeMap::new();
    for (owner, cell) in all {
        if let Some((first_owner, first)) = seen.insert(cell.name(), (owner, cell)) {
            let local = |owner: &StableItemId| owner.package() == configuration.package();
            let (primary, other) = if local(first_owner) && !local(owner) {
                (first, cell)
            } else {
                (cell, first)
            };
            return Err(DescriptorLoweringError::DuplicateCellName {
                configuration: Box::new(configuration.clone()),
                name: cell.name().to_owned(),
                first: field(first_owner, first),
                second: field(owner, cell),
                range: range(primary),
                other_range: range(other),
            });
        }
    }
    Ok(())
}

/// Stream and exit cells seen so far, for the KF-035 shape checks.
#[derive(Default)]
struct ConsoleCells {
    /// Stream cells by stream: emitted name, identity, and attribute range.
    streams: BTreeMap<CellStream, (String, SemanticId, Option<Box<SourceRange>>)>,
    /// The exit cell's emitted name.
    exit: Option<String>,
}

/// Where a cell declaration sits: the console accumulator and the nearest repeated ancestor.
struct CellScope<'a> {
    console: &'a mut ConsoleCells,
    repeated: Option<String>,
    /// The nearest `unobservable` cell, the cell itself included: its emitted name and the
    /// provenance of its flag.
    unobservable: Option<(String, NodeOrigin)>,
    /// The optional cells the initializer starts present ([`present_optional_cells`]).
    present: &'a BTreeMap<SemanticId, NodeOrigin>,
}

/// Each optional (`?`) cell of `cells` and the cells inside them that starts present, with the
/// origin of its initializer, which states that: an optional cell's initializer `Some(value)`
/// starts it present with the value, and `k::absent!(template)` starts it absent, `template`
/// being what a created cell looks like. Only an optional cell starts absent, so `k::absent!`
/// on another cell is refused.
fn present_optional_cells(
    descriptor: &Descriptor,
    cells: &[DescriptorInitializerCell],
    declarations: &DescriptorIndex<'_>,
) -> Result<BTreeMap<SemanticId, NodeOrigin>, DescriptorLoweringError> {
    let mut present = BTreeMap::new();
    add_present_optional_cells(descriptor, cells, declarations, &mut present)?;
    Ok(present)
}

fn add_present_optional_cells(
    descriptor: &Descriptor,
    cells: &[DescriptorInitializerCell],
    declarations: &DescriptorIndex<'_>,
    present: &mut BTreeMap<SemanticId, NodeOrigin>,
) -> Result<(), DescriptorLoweringError> {
    for cell in cells {
        let declared = require_cell_field(&cell.field.cell, declarations)?;
        let optional = declared_multiplicity(declared, declarations) == Multiplicity::Optional;
        match (&cell.absent, optional) {
            (Some(absent), false) => {
                return Err(super::cell_states::collection_error(
                    descriptor,
                    codes::analysis::OPTIONAL_PRESENCE,
                    &absent.key,
                    format!(
                        "`{}` is not an optional cell: `k::absent!(..)` starts a cell declared `#[k::cell(multiplicity = \"?\")]` with an `Option<T>` field absent",
                        cell.field.cell.field
                    ),
                ));
            }
            (None, true) => {
                // The cell's own node is the initializer cell's key; the presence its value
                // states is located at the field it initializes.
                present.insert(
                    semantic_cell_id(&cell.field.cell)?,
                    semantic_origin(descriptor, cell.field.key.clone(), "initializer-present")?,
                );
            }
            _ => {}
        }
        if let ProtocolInitializerCellContent::Nested { children, .. } = &cell.content {
            add_present_optional_cells(descriptor, children, declarations, present)?;
        }
    }
    Ok(())
}

/// How a `stream` or `exit` cell sits in its repeated ancestor, which may be the cell itself.
fn within_repeated(name: &str, repeated: &str) -> String {
    if name == repeated {
        "is a repeated cell".to_owned()
    } else {
        format!("is inside the repeated cell `{repeated}`")
    }
}

/// Refuses `unobservable` on the console cell `name` and on every cell holding it.
///
/// `unobservable` is the nearest unobservable cell, the cell itself included, with the
/// provenance of its flag. The exit cell's final value is the process exit status and a stream
/// cell's content is console input or output, so every run observes both, and a cell no use may
/// observe cannot be or hold either.
fn check_observed_console_cell(
    attributes: &[CellAttribute],
    name: &str,
    unobservable: Option<&(String, NodeOrigin)>,
) -> Result<(), DescriptorLoweringError> {
    let Some((holder, origin)) = unobservable else {
        return Ok(());
    };
    for attribute in attributes {
        let (kind, observed) = match attribute {
            CellAttribute::Stream { .. } => ("stream", "content is console input or output"),
            CellAttribute::Exit { .. } => ("exit", "final value is the process exit status"),
            _ => continue,
        };
        let reason = if holder == name {
            format!("cell `{name}` cannot be unobservable: its {observed}")
        } else {
            format!(
                "cell `{holder}` cannot be unobservable: it holds the {kind} cell `{name}`, whose {observed}"
            )
        };
        return Err(console_error(reason, origin));
    }
    Ok(())
}

fn console_error(reason: String, origin: &NodeOrigin) -> DescriptorLoweringError {
    DescriptorLoweringError::InvalidConsoleCell {
        reason,
        range: origin.origin().exact_authored_range().map(Box::new),
        item: None,
    }
}

impl ConsoleCells {
    /// Check a `stream` or `exit` cell where it is declared (KF-035).
    fn check_declaration(
        &mut self,
        attribute: &CellAttribute,
        name: &str,
        id: &SemanticId,
        content: &ProtocolCellContent<
            krs_ir::DescriptorSortReference,
            krs_ir::DescriptorCellDeclarationReference,
        >,
        repeated: Option<&str>,
        kind: &CellKind,
    ) -> Result<(), DescriptorLoweringError> {
        let sort = match content {
            ProtocolCellContent::Leaf { sort, .. } => Some(semantic_sort_ref(&sort.sort)),
            ProtocolCellContent::Nested { .. } => None,
        };
        match attribute {
            CellAttribute::Stream { origin, value } => {
                if kind.is_computation() {
                    return Err(console_error(
                        format!(
                            "the computation cell `{name}` cannot be a stream cell; declare the stream in a separate List cell"
                        ),
                        origin,
                    ));
                }
                if sort != Some(SemanticSortRef::Builtin(BuiltinSort::List)) {
                    return Err(console_error(
                        format!(
                            "stream cell `{name}` must have sort List: K keeps the stream's buffered content in a List"
                        ),
                        origin,
                    ));
                }
                // A stream is one channel, and a cell below a `?` or `*` cell is not one cell: it
                // has as many instances as its repeated ancestor, none when that is absent.
                if let Some(repeated) = repeated {
                    return Err(console_error(
                        format!(
                            "stream cell `{name}` {}; K connects a stream to one cell, so it must be outside every multiplicity cell",
                            within_repeated(name, repeated)
                        ),
                        origin,
                    ));
                }
                if let Some((first, ..)) = self.streams.get(value) {
                    return Err(console_error(
                        format!(
                            "cells `{first}` and `{name}` both declare stream = \"{}\"; K connects at most one cell to each stream",
                            value.as_str()
                        ),
                        origin,
                    ));
                }
                self.streams.insert(
                    *value,
                    (
                        name.to_owned(),
                        id.clone(),
                        origin.origin().exact_authored_range().map(Box::new),
                    ),
                );
            }
            CellAttribute::Exit { origin } => {
                if kind.is_computation() {
                    return Err(console_error(
                        format!(
                            "the computation cell `{name}` cannot be the exit cell; declare the exit status in a separate Int cell"
                        ),
                        origin,
                    ));
                }
                if sort != Some(SemanticSortRef::Builtin(BuiltinSort::Int)) {
                    return Err(console_error(
                        format!(
                            "exit cell `{name}` must have sort Int: its final value is the process exit status"
                        ),
                        origin,
                    ));
                }
                if let Some(repeated) = repeated {
                    return Err(console_error(
                        format!(
                            "exit cell `{name}` {}; K reads the exit status from one cell, so it must be outside every multiplicity cell",
                            within_repeated(name, repeated)
                        ),
                        origin,
                    ));
                }
                if let Some(first) = &self.exit {
                    return Err(console_error(
                        format!(
                            "cells `{first}` and `{name}` are both exit cells; a definition has at most one"
                        ),
                        origin,
                    ));
                }
                self.exit = Some(name.to_owned());
            }
            CellAttribute::Color { .. }
            | CellAttribute::Multiplicity { .. }
            | CellAttribute::CollectionType { .. }
            | CellAttribute::Initial { .. }
            | CellAttribute::Unobservable { .. } => {}
        }
        Ok(())
    }

    /// Require every stream cell to start as `list::empty()`: K replaces its content.
    fn check_initializers(
        &self,
        cells: &[FixedInitializerCell<SemanticId, SemanticTerm>],
    ) -> Result<(), DescriptorLoweringError> {
        for cell in cells {
            match cell.content() {
                FixedInitializerContent::Term { term } => {
                    let Some((name, _, range)) =
                        self.streams.values().find(|(_, id, _)| id == cell.cell())
                    else {
                        continue;
                    };
                    if !matches!(term.kind(), IrTermKind::List(operands) if matches!(**operands, ListOperands::Empty))
                    {
                        return Err(DescriptorLoweringError::InvalidConsoleCell {
                            reason: format!(
                                "stream cell `{name}` must be initialized with `list::empty()`: K replaces its content with the stream"
                            ),
                            range: cell
                                .origin()
                                .origin()
                                .exact_authored_range()
                                .map(Box::new)
                                .or_else(|| range.clone()),
                            item: None,
                        });
                    }
                }
                FixedInitializerContent::Children { children } => {
                    self.check_initializers(children)?;
                }
            }
        }
        Ok(())
    }
}

/// The K attributes of one cell field, with the collection placement check
/// K needs (KF-023): a `*` cell is its parent's only child.
fn cell_attributes(
    descriptor: &Descriptor,
    declaration: &DescriptorCellDeclaration,
    field: &DescriptorCellField,
    multiplicity: Multiplicity,
    name: &str,
    present: Option<&NodeOrigin>,
) -> Result<Vec<CellAttribute>, DescriptorLoweringError> {
    let mut attributes = Vec::with_capacity(5);
    if let Some(color) = &field.color {
        attributes.push(CellAttribute::color(
            semantic_origin(descriptor, color.key.clone(), "cell-color")?,
            color.value.clone(),
        )?);
    }
    if let Some(multiplicity) = &field.multiplicity {
        let value = CellMultiplicity::from_k(&multiplicity.value).ok_or_else(|| {
            DescriptorLoweringError::unsupported_shape(
                "cell multiplicity",
                format!("unsupported multiplicity {:?}", multiplicity.value),
            )
        })?;
        if value == CellMultiplicity::Star && declaration.fields.len() != 1 {
            return Err(super::cell_states::collection_error(
                descriptor,
                codes::analysis::COLLECTION_SIBLINGS,
                &multiplicity.key,
                format!(
                    "the collection cell `{name}` shares its parent with other cells; K requires a `multiplicity = \"*\"` cell to be its parent's only child, so give it a `#[k::cell]` struct of its own"
                ),
            ));
        }
        attributes.push(CellAttribute::multiplicity(
            semantic_origin(descriptor, multiplicity.key.clone(), "cell-multiplicity")?,
            value,
        ));
    }
    if let Some(cell_type) = &field.cell_type {
        attributes.push(CellAttribute::collection_type(
            semantic_origin(descriptor, cell_type.key.clone(), "cell-type")?,
            cell_type.value.into(),
        ));
    }
    if let Some(stream) = &field.stream {
        attributes.push(CellAttribute::stream(
            semantic_origin(descriptor, stream.key.clone(), "cell-stream")?,
            stream.value,
        ));
    }
    if let Some(exit) = &field.exit {
        attributes.push(CellAttribute::exit(semantic_origin(
            descriptor,
            exit.key.clone(),
            "cell-exit",
        )?));
    }
    let optional = multiplicity == Multiplicity::Optional;
    if let Some(initial) = &field.initial {
        // An optional cell's initializer says whether it starts present, so the flag would
        // repeat it or contradict it.
        if optional {
            return Err(super::cell_states::collection_error(
                descriptor,
                codes::analysis::OPTIONAL_PRESENCE,
                &initial.key,
                format!(
                    "`initial` on the optional cell `{name}` repeats what its initializer says, so drop `initial`: `Some(value)` starts it present and `k::absent!(template)` absent"
                ),
            ));
        }
        attributes.push(CellAttribute::initial(semantic_origin(
            descriptor,
            initial.key.clone(),
            "cell-initial",
        )?));
    }
    // An optional cell its initializer starts present is K's `initial` cell.
    if let Some(origin) = present.filter(|_| optional) {
        attributes.push(CellAttribute::initial(origin.clone()));
    }
    if let Some(unobservable) = &field.unobservable {
        attributes.push(CellAttribute::unobservable(semantic_origin(
            descriptor,
            unobservable.key.clone(),
            "cell-unobservable",
        )?));
    }
    Ok(attributes)
}

fn lower_cell_declaration(
    descriptor: &Descriptor,
    declaration: &DescriptorCellDeclaration,
    declarations: &DescriptorIndex<'_>,
    visiting: &mut BTreeSet<StableItemId>,
    scope: &mut CellScope<'_>,
) -> Result<Vec<FixedCell<SemanticSortRef, SemanticId>>, DescriptorLoweringError> {
    let mut cells = Vec::with_capacity(declaration.fields.len());
    for field in &declaration.fields {
        let id = semantic_cell_id(&field.reference.cell)?;
        let name = field
            .emitted_name
            .as_ref()
            .map_or_else(|| field.rust_field.clone(), |name| name.value.clone());
        let multiplicity = declared_multiplicity(field, declarations);
        let attributes = cell_attributes(
            descriptor,
            declaration,
            field,
            multiplicity,
            &name,
            scope.present.get(&id),
        )?;
        let repeated = if multiplicity == Multiplicity::One {
            scope.repeated.clone()
        } else {
            Some(name.clone())
        };
        let unobservable = attributes
            .iter()
            .find_map(|attribute| match attribute {
                CellAttribute::Unobservable { origin } => Some((name.clone(), origin.clone())),
                _ => None,
            })
            .or_else(|| scope.unobservable.clone());
        // The kind's content (a computation or not) is asked only of a cell with attributes.
        if !attributes.is_empty() {
            let kind = declared_kind(field, declarations);
            for attribute in &attributes {
                scope.console.check_declaration(
                    attribute,
                    &name,
                    &id,
                    &field.content,
                    repeated.as_deref(),
                    &kind,
                )?;
            }
            check_observed_console_cell(&attributes, &name, unobservable.as_ref())?;
        }
        let origin = semantic_origin(
            descriptor,
            field.reference.key.clone(),
            "fixed-cell-declaration",
        )?;
        let cell = match &field.content {
            ProtocolCellContent::Leaf { sort, .. } => {
                // A collection type has the right number of arguments.
                let arguments = SortType::of_cell(field, descriptor)?
                    .map_or_else(Vec::new, |ty| ty.ir_arguments());
                FixedCell::leaf(origin, id, name, attributes, semantic_sort_ref(&sort.sort))?
                    .with_arguments(arguments)
            }
            ProtocolCellContent::Nested { declaration } => {
                if !visiting.insert(declaration.declaration.clone()) {
                    return Err(DescriptorLoweringError::unsupported_shape(
                        "nested cell declaration",
                        format!(
                            "cyclic nominal cell declaration at {}",
                            declaration.declaration
                        ),
                    ));
                }
                let (nested, nested_declaration) =
                    declarations.cell_descriptor(&declaration.declaration)?;
                let children = lower_cell_declaration(
                    nested,
                    nested_declaration,
                    declarations,
                    visiting,
                    &mut CellScope {
                        console: scope.console,
                        repeated,
                        unobservable,
                        present: scope.present,
                    },
                )?;
                visiting.remove(&declaration.declaration);
                FixedCell::nested(origin, id, name, attributes, children)?
                    .with_declaration(declaration.declaration.clone())
            }
        };
        cells.push(cell.with_field(field.rust_field.clone()));
    }
    Ok(cells)
}

/// What the terms of a configuration's initializer are lowered against.
struct InitializerTables<'a> {
    declarations: &'a DescriptorIndex<'a>,
    sort_parents: &'a BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
    catalog: &'a BTreeMap<StableItemId, ProductionSignature>,
    /// The configuration variables' sorts.
    binding_sorts: &'a BTreeMap<String, SemanticSortRef>,
    /// The element types of the initializer's typed cells.
    collections: &'a CollectionTyping,
    /// How many variables the initializer's terms lowered so far generated (wildcards and the
    /// local binders of `let` blocks, `k::matches!` patterns and record updates), so that each
    /// term numbers its own after them and no two terms share one.
    generated: std::cell::Cell<usize>,
}

/// The element types of an initializer: each leaf cell's value at the
/// cell's type, and each input's default at the input's, with each configuration variable a
/// binder of its declared type ([`Walker::variables`]).
fn initializer_typing(
    descriptor: &Descriptor,
    configuration: &DescriptorFixedConfiguration,
    declarations: &DescriptorIndex<'_>,
    catalog: &BTreeMap<StableItemId, ProductionSignature>,
    sort_parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> Result<CollectionTyping, DescriptorLoweringError> {
    /// The roots of a leaf's state `value` at `ty`, on a computation cell when `computation`.
    fn state_roots<'t>(
        value: &'t DescriptorInitializerStateTerm,
        ty: Option<(SortType, super::collection_types::Position)>,
        computation: bool,
        output: &mut Vec<Root<'t>>,
    ) {
        match value {
            // A computation in brackets is typed as its items, as `k::k![..]`'s are
            // ([`lower_initializer_state`]).
            ProtocolInitializerStateTerm::Term(term) if computation => {
                match bracket_items(&term.term) {
                    Some(Ok(items)) => {
                        output.extend(items.into_iter().map(|item| Root::Term {
                            term: item,
                            ty: None,
                            subject: false,
                        }));
                    }
                    // Not brackets, or brackets with a rest: lowering refuses it.
                    Some(Err(_)) | None => output.push(Root::Term {
                        term: &term.term,
                        ty,
                        subject: false,
                    }),
                }
            }
            ProtocolInitializerStateTerm::Term(term) => output.push(Root::Term {
                term: &term.term,
                ty,
                subject: false,
            }),
            ProtocolInitializerStateTerm::Map(map) => {
                output.push(Root::InitializerMap { map, ty });
            }
            ProtocolInitializerStateTerm::KSequence(sequence) => {
                output.extend(sequence.items.iter().map(|item| Root::Term {
                    term: &item.value.term,
                    ty: None,
                    subject: false,
                }));
            }
        }
    }
    fn roots<'t>(
        walker: &Walker<'_>,
        cells: &'t [DescriptorInitializerCell],
        declarations: &DescriptorIndex<'_>,
        output: &mut Vec<Root<'t>>,
    ) -> Result<(), DescriptorLoweringError> {
        for cell in cells {
            match &cell.content {
                // A stable descriptor holds no neutral leaf (its validation refuses one).
                ProtocolInitializerCellContent::Leaf { value, .. }
                | ProtocolInitializerCellContent::NeutralLeaf { value, .. } => {
                    let declared = require_cell_field(&cell.field.cell, declarations)?;
                    let ty = walker.cell_type(declared)?;
                    state_roots(value, ty, is_computation_cell(declared), output);
                }
                ProtocolInitializerCellContent::Nested { children, .. } => {
                    roots(walker, children, declarations, output)?;
                }
            }
        }
        Ok(())
    }
    let mut walker = Walker::new(descriptor, Some(declarations), catalog, sort_parents);
    walker.variables(&configuration.initializer.variables)?;
    let mut output = Vec::new();
    // Each input's default, a value of the input, at its declared type, before the cells, as the
    // parameters stand before the body. An input is no computation cell, so no brackets of its
    // default are a computation's items.
    for variable in &configuration.initializer.variables {
        if let Some(default) = &variable.default {
            state_roots(default, walker.variable_type(variable)?, false, &mut output);
        }
    }
    roots(
        &walker,
        &configuration.initializer.cells,
        declarations,
        &mut output,
    )?;
    walker.run(&output)
}

/// Adds the variables the initial content of `cell` and the cells inside it reads to `read`.
fn read_cell<'t>(
    cell: &'t FixedInitializerCell<SemanticId, SemanticTerm>,
    read: &mut BTreeSet<&'t str>,
) {
    fn read_variables<'t>(term: &'t SemanticTerm, read: &mut BTreeSet<&'t str>) {
        if let IrTermKind::Variable { variable } = term.kind() {
            read.insert(variable.as_str());
        }
        for child in term.children() {
            read_variables(child, read);
        }
    }
    match cell.content() {
        FixedInitializerContent::Term { term } => read_variables(term, read),
        FixedInitializerContent::Children { children } => {
            for child in children {
                read_cell(child, read);
            }
        }
    }
}

/// Checks that some cell's initial content reads each configuration variable: one that none
/// reads gives its input nowhere to go, and the parameter is what the author removes or places.
fn check_configuration_variables_read(
    descriptor: &Descriptor,
    configuration: &krs_ir::DescriptorFixedConfiguration,
    initializer: &[FixedInitializerCell<SemanticId, SemanticTerm>],
) -> Result<(), DescriptorLoweringError> {
    let mut read = BTreeSet::new();
    for cell in initializer {
        read_cell(cell, &mut read);
    }
    let Some(unused) = configuration
        .initializer
        .variables
        .iter()
        .find(|variable| !read.contains(variable.binding.as_str()))
    else {
        return Ok(());
    };
    Err(DescriptorLoweringError::UnusedConfigurationVariable {
        reason: format!(
            "the configuration variable `{}` (`${}`) is read by no cell's initial content, so its input would have nowhere to go: place it in a cell, or remove the parameter",
            unused.binding, unused.external_name
        ),
        range: key_range(descriptor, &unused.binding_key).map(Box::new),
        item: None,
    })
}

/// Refuses every optional or collection cell that starts present without saying so (KF-023).
///
/// A collection starts with no instance unless it is `initial`, and an optional cell starts
/// absent when its initializer is `k::absent!(template)`, with one exception: a template that
/// reads a configuration variable has to be instantiated at the start, or the variable's input
/// would have nowhere to go, so that cell starts present whatever its text says. Its text then
/// says absent and means present: `initial` on a collection, and `Some(..)` for an optional
/// cell, are the words that make the two agree, without changing the meaning. Each cell says it
/// on its own, so every such cell is reported, including one inside another.
fn check_explicit_presence(
    cells: &[FixedCell<SemanticSortRef, SemanticId>],
    initializer: &[FixedInitializerCell<SemanticId, SemanticTerm>],
    variables: &BTreeMap<String, SemanticSortRef>,
) -> Result<(), DescriptorLoweringError> {
    fn declared<'a>(
        cells: &'a [FixedCell<SemanticSortRef, SemanticId>],
        by_id: &mut BTreeMap<&'a SemanticId, &'a FixedCell<SemanticSortRef, SemanticId>>,
    ) {
        for cell in cells {
            by_id.insert(cell.id(), cell);
            if let krs_ir::FixedCellContent::Children { children } = cell.content() {
                declared(children, by_id);
            }
        }
    }
    fn walk(
        initializer: &FixedInitializerCell<SemanticId, SemanticTerm>,
        cells: &BTreeMap<&SemanticId, &FixedCell<SemanticSortRef, SemanticId>>,
        variables: &BTreeMap<String, SemanticSortRef>,
        present: &mut Vec<ImplicitPresentCell>,
    ) {
        if let Some(cell) = cells.get(initializer.cell())
            && let Some(multiplicity) = cell.multiplicity()
            && !cell.is_initial()
        {
            let mut read = BTreeSet::new();
            read_cell(initializer, &mut read);
            if read
                .into_iter()
                .any(|variable| variables.contains_key(variable))
            {
                let reason = if multiplicity == CellMultiplicity::Optional {
                    format!(
                        "the `multiplicity = \"?\"` cell `{}` reads a configuration variable, so it starts present although its initializer writes `k::absent!(..)`; write `Some(..)` to say so",
                        cell.name(),
                    )
                } else {
                    format!(
                        "the `multiplicity = \"{}\"` cell `{}` reads a configuration variable, so it starts present although it is not `initial`; add `initial` to its `#[k::cell]` to say so",
                        multiplicity.as_str(),
                        cell.name(),
                    )
                };
                present.push(ImplicitPresentCell {
                    reason,
                    range: cell.origin().origin().exact_authored_range().map(Box::new),
                });
            }
        }
        if let FixedInitializerContent::Children { children } = initializer.content() {
            for child in children {
                walk(child, cells, variables, present);
            }
        }
    }
    let mut by_id = BTreeMap::new();
    declared(cells, &mut by_id);
    let mut present = Vec::new();
    for cell in initializer {
        walk(cell, &by_id, variables, &mut present);
    }
    if present.is_empty() {
        return Ok(());
    }
    Err(DescriptorLoweringError::ImplicitPresence {
        cells: present,
        item: None,
    })
}

/// Lowers an input's default (`#[k::config_var(.., default = D)]`), its value when a run binds
/// none: a term of the input's declared sort, lowered as a leaf's term is at its cell's sort
/// ([`lower_initializer_term`]). An input is no computation cell, so brackets are list notation
/// there as in any term. A default that holds a construct krs cannot bind as a value yet is
/// refused after its sort is judged, so that a mistake of the default's own is heard first
/// ([`check_input_default_bindable`]).
fn lower_input_default(
    descriptor: &Descriptor,
    variable: &krs_ir::DescriptorConfigurationVariable,
    default: &DescriptorInitializerStateTerm,
    tables: &InitializerTables<'_>,
) -> Result<SemanticTerm, DescriptorLoweringError> {
    let key = match default {
        ProtocolInitializerStateTerm::Term(term) => &term.key,
        ProtocolInitializerStateTerm::KSequence(sequence) => &sequence.payload_key,
        ProtocolInitializerStateTerm::Map(map) => &map.payload_key,
    };
    let sort = semantic_sort_ref(&variable.sort.sort);
    let lowered = match default {
        ProtocolInitializerStateTerm::Term(term) => {
            lower_initializer_term(descriptor, &term.term, Some(&sort), tables)
        }
        // The syntax reads a default as one term; a sequence or a map state is lowered as a
        // leaf's is.
        ProtocolInitializerStateTerm::KSequence(_) | ProtocolInitializerStateTerm::Map(_) => {
            lower_initializer_state(descriptor, default, &sort, tables, "input")
        }
    }
    .map_err(|error| error.within(descriptor.id(), key_range(descriptor, key).as_ref()))?;
    check_input_default_bindable(variable, &lowered)?;
    Ok(lowered)
}

/// Refuses a default that holds a `let` block (a record update included, which lowers to one),
/// a `k::matches!` test, or a sort test or projection: K's compiler evaluates each by a function
/// it generates for the sentence that holds it (`#let`'s `#fun`, `:=K`'s match, the sort
/// helpers), and a default is in no sentence. krs binds the default as the value it builds from
/// the definition's own constructors, functions and collection operations, so these are not
/// supported in a default yet.
fn check_input_default_bindable(
    variable: &krs_ir::DescriptorConfigurationVariable,
    default: &SemanticTerm,
) -> Result<(), DescriptorLoweringError> {
    fn unbindable(term: &SemanticTerm) -> Option<(&SemanticTerm, &'static str)> {
        let what = match term.kind() {
            IrTermKind::Let { .. } => Some("a `let` block or a record update"),
            IrTermKind::Matches { .. } => Some("a `k::matches!` test"),
            IrTermKind::Application {
                application: krs_ir::ApplicationRef::Generated(operation),
                ..
            } => match operation {
                krs_ir::GeneratedOperation::SortPredicate(_) => Some("a `k::is!` sort test"),
                krs_ir::GeneratedOperation::SortProjection(_) => {
                    Some("a `k::project!` projection")
                }
                krs_ir::GeneratedOperation::TokenToString(_)
                | krs_ir::GeneratedOperation::TokenFromString(_) => None,
            },
            _ => None,
        };
        what.map(|what| (term, what))
            .or_else(|| term.children().into_iter().find_map(unbindable))
    }
    let Some((term, what)) = unbindable(default) else {
        return Ok(());
    };
    Err(DescriptorLoweringError::UnsupportedInputDefault {
        reason: format!(
            "the default of `{}` (`${}`) holds {what}, which an input's default does not support yet: K's compiler evaluates it by a function it generates for the sentence that holds it, and a default is in no sentence, since krs binds it as a value built from the definition's constructors, functions and collection operations",
            variable.binding, variable.external_name
        ),
        range: term.origin().origin().exact_authored_range().map(Box::new),
        item: None,
    })
}

/// Lowers one initializer cell; an error that names no narrower node is located at the cell.
fn lower_initializer_cell(
    descriptor: &Descriptor,
    cell: &DescriptorInitializerCell,
    declarations: &DescriptorIndex<'_>,
    tables: &InitializerTables<'_>,
) -> Result<FixedInitializerCell<SemanticId, SemanticTerm>, DescriptorLoweringError> {
    lower_initializer_cell_content(descriptor, cell, declarations, tables)
        .map_err(|error| error.within(descriptor.id(), key_range(descriptor, &cell.key).as_ref()))
}

fn lower_initializer_cell_content(
    descriptor: &Descriptor,
    cell: &DescriptorInitializerCell,
    declarations: &DescriptorIndex<'_>,
    tables: &InitializerTables<'_>,
) -> Result<FixedInitializerCell<SemanticId, SemanticTerm>, DescriptorLoweringError> {
    let declared = require_cell_field(&cell.field.cell, declarations)?;
    let id = semantic_cell_id(&cell.field.cell)?;
    let origin = semantic_origin(descriptor, cell.key.clone(), "initializer-cell")?;
    match (&cell.content, &declared.content) {
        (
            ProtocolInitializerCellContent::Leaf { value, .. },
            ProtocolCellContent::Leaf { sort, .. },
        ) => Ok(FixedInitializerCell::term(
            origin,
            id,
            lower_initializer_state(
                descriptor,
                value,
                &semantic_sort_ref(&sort.sort),
                tables,
                "cell",
            )?,
        )),
        (
            ProtocolInitializerCellContent::Nested { children, .. },
            ProtocolCellContent::Nested { declaration },
        ) => {
            let children = children
                .iter()
                .map(|child| lower_initializer_cell(descriptor, child, declarations, tables))
                .collect::<Result<Vec<_>, _>>()?;
            let children = in_declaration_order(
                children,
                &declarations.cell(&declaration.declaration)?.fields,
                &declaration.declaration,
            )?;
            Ok(FixedInitializerCell::children(origin, id, children)?)
        }
        _ => Err(DescriptorLoweringError::ParserReferenceDisagreement {
            id: Box::new(cell.field.cell.owner.clone()),
            detail: "initializer content disagrees with the declared cell family".into(),
            range: None,
        }),
    }
}

/// Puts the lowered cells of one struct literal in the field order of `owner`'s declaration.
/// A struct literal's field order has no meaning, while the configuration's is the
/// declaration's, and the IR's initializer mirrors its cell tree. The cells are lowered in the
/// order they are written, so that an error is reported at the first cell in the source.
fn in_declaration_order(
    mut cells: Vec<FixedInitializerCell<SemanticId, SemanticTerm>>,
    fields: &[DescriptorCellField],
    owner: &StableItemId,
) -> Result<Vec<FixedInitializerCell<SemanticId, SemanticTerm>>, DescriptorLoweringError> {
    let disagreement = |detail: String| DescriptorLoweringError::ParserReferenceDisagreement {
        id: Box::new(owner.clone()),
        detail,
        range: None,
    };
    let ordered = fields
        .iter()
        .map(|field| {
            let id = semantic_cell_id(&field.reference.cell)?;
            let index = cells
                .iter()
                .position(|cell| *cell.cell() == id)
                .ok_or_else(|| {
                    disagreement(format!(
                        "initializer writes no cell for the declared field {:?}",
                        field.rust_field
                    ))
                })?;
            Ok(cells.swap_remove(index))
        })
        .collect::<Result<Vec<_>, DescriptorLoweringError>>()?;
    if cells.is_empty() {
        Ok(ordered)
    } else {
        Err(disagreement(
            "initializer writes a cell its declaration does not have".into(),
        ))
    }
}

/// Whether `field` is a computation cell, a `KSequence` cell, whose brackets are the
/// computation's mark: the cells [`lower_initializer_state`] reads brackets on as a sequence.
fn is_computation_cell(field: &DescriptorCellField) -> bool {
    matches!(
        &field.content,
        ProtocolCellContent::Leaf { sort, .. }
            if semantic_sort_ref(&sort.sort) == SemanticSortRef::k_sequence()
    )
}

/// The items of `term` when it is written in brackets, `[a, b]`: the operands its levels list,
/// in the order written, each level a head and the brackets after it, the last level the empty
/// brackets. `None` when `term` is not brackets; an error when the brackets end in a rest
/// (`[a, ..rest]`) or list from the back, which name a list, not the items of a sequence.
fn bracket_items(term: &DescriptorTerm) -> Option<Result<Vec<&DescriptorTerm>, &'static str>> {
    /// The notation of a bracket level and its operands.
    fn level(
        term: &DescriptorTerm,
    ) -> Option<(
        krs_ir::ListNotation,
        &krs_ir::Arguments<krs_ir::DescriptorStage>,
    )> {
        match term {
            DescriptorTerm::Application {
                reference,
                arguments,
                instance,
                update: None,
                ..
            } if instance.is_empty() => match reference.application {
                krs_ir::DescriptorApplicationRef::ListNotation(notation) => {
                    Some((notation, arguments))
                }
                _ => None,
            },
            _ => None,
        }
    }
    const REST: &str = "a computation in brackets lists its items: it has no rest";
    let mut current = level(term)?;
    let mut items = Vec::new();
    loop {
        match current {
            (krs_ir::ListNotation::Empty, krs_ir::Arguments::Positional(operands))
                if operands.is_empty() =>
            {
                return Some(Ok(items));
            }
            (krs_ir::ListNotation::Cons, krs_ir::Arguments::Positional(operands)) => {
                let [head, tail] = operands.as_slice() else {
                    return Some(Err("a bracket level has a head and the brackets after it"));
                };
                items.push(head.as_ref());
                let Some(next) = level(tail) else {
                    return Some(Err(REST));
                };
                current = next;
            }
            _ => return Some(Err(REST)),
        }
    }
}

/// Lowers a leaf's state at `declared_sort`, the sort of the `place` it is the value of: a cell,
/// or an input whose default it is.
fn lower_initializer_state(
    descriptor: &Descriptor,
    state: &DescriptorInitializerStateTerm,
    declared_sort: &SemanticSortRef,
    tables: &InitializerTables<'_>,
    place: &str,
) -> Result<SemanticTerm, DescriptorLoweringError> {
    let sort_parents = tables.sort_parents;
    let lower_term = |term: &DescriptorTerm, expected_sort: Option<&SemanticSortRef>| {
        lower_initializer_term(descriptor, term, expected_sort, tables)
    };
    // A key or value of a typed map is lowered at its element sort.
    let element = |term: &DescriptorTerm| {
        tables
            .collections
            .element(term)
            .map(|site| site.sort.clone())
    };
    // A computation's items, each lowered at no expected sort, as the sequence `key` spans.
    let lower_sequence = |key: &krs_ir::ProvenanceKey, items: Vec<&DescriptorTerm>| {
        let items = items
            .into_iter()
            .map(|item| lower_term(item, None))
            .collect::<Result<Vec<_>, _>>()?;
        // An initializer builds its sequence, so a part of sort `K` splices into it.
        let item_sort = common_sequence_item_sort(&items, sort_parents);
        Ok(SemanticTerm::k_sequence(
            semantic_origin(descriptor, key.clone(), "initializer-k-sequence")?,
            item_sort,
            items,
        ))
    };
    match state {
        // On a `KSequence` cell, brackets are the computation's mark: `[a, b]` is the sequence of
        // its items in the order written, the computation `k::k![a, b]` denotes, so it is lowered
        // as that sequence is.
        ProtocolInitializerStateTerm::Term(term)
            if *declared_sort == SemanticSortRef::k_sequence() =>
        {
            match bracket_items(&term.term) {
                None => lower_term(&term.term, Some(declared_sort)),
                Some(Err(detail)) => Err(DescriptorLoweringError::invalid_term(
                    descriptor.id(),
                    detail,
                )
                .within(descriptor.id(), key_range(descriptor, &term.key).as_ref())),
                Some(Ok(items)) => lower_sequence(&term.key, items),
            }
        }
        ProtocolInitializerStateTerm::Term(term) => lower_term(&term.term, Some(declared_sort)),
        ProtocolInitializerStateTerm::KSequence(sequence) => {
            let key = &sequence.payload_key;
            if *declared_sort != SemanticSortRef::k_sequence() {
                return Err(DescriptorLoweringError::invalid_term(
                    descriptor.id(),
                    format!("K sequence initializes a non-KSequence {place}"),
                )
                .within(descriptor.id(), key_range(descriptor, key).as_ref()));
            }
            lower_sequence(
                key,
                sequence.items.iter().map(|item| &item.value.term).collect(),
            )
        }
        ProtocolInitializerStateTerm::Map(map) => {
            let key = &map.payload_key;
            if *declared_sort != SemanticSortRef::map() {
                return Err(DescriptorLoweringError::invalid_term(
                    descriptor.id(),
                    format!("map initializes a non-Map {place}"),
                )
                .within(descriptor.id(), key_range(descriptor, key).as_ref()));
            }
            let operands = match &map.body {
                ProtocolMapBody::Empty { .. } => MapOperands::Empty,
                // An initializer cell's whole map is built over the empty map
                // ([`super::built_maps`]).
                ProtocolMapBody::Items { items } => {
                    let mut entries = Vec::with_capacity(items.len());
                    for item in items {
                        entries.push(MapEntry {
                            key: lower_term(&item.key.term, element(&item.key.term).as_ref())?,
                            value: lower_term(
                                &item.value.term,
                                element(&item.value.term).as_ref(),
                            )?,
                        });
                    }
                    return super::built_maps::build(
                        descriptor,
                        BuiltMap {
                            payload_key: key.clone(),
                            role: "initializer-map",
                            entries,
                            over: None,
                        },
                        &MapBase::Unmatched,
                    );
                }
                ProtocolMapBody::Update {
                    base, key, value, ..
                } => MapOperands::Update {
                    map: lower_term(&base.term, Some(&SemanticSortRef::map()))?,
                    key: lower_term(&key.term, element(&key.term).as_ref())?,
                    value: lower_term(&value.term, element(&value.term).as_ref())?,
                },
            };
            Ok(SemanticTerm::map(
                semantic_origin(descriptor, key.clone(), "initializer-map")?,
                operands,
            ))
        }
    }
}

fn lower_initializer_term(
    descriptor: &Descriptor,
    term: &DescriptorTerm,
    expected_sort: Option<&SemanticSortRef>,
    tables: &InitializerTables<'_>,
) -> Result<SemanticTerm, DescriptorLoweringError> {
    let InitializerTables {
        declarations,
        sort_parents,
        catalog,
        binding_sorts,
        collections,
        ref generated,
    } = *tables;
    let binding_names = binding_sorts.keys().cloned().collect::<BTreeSet<_>>();
    // Each configuration variable is a term of its declared sort wherever
    // the initializer places it.
    let mut builder = StructuredTermBuilder {
        descriptor,
        readable: false,
        catalog,
        declarations,
        k_item_sort: super::rules::framework_k_item_sort(declarations)?,
        sort_parents,
        binding_names: &binding_names,
        // A local pattern's open record matches its other fields with generated wildcards, each
        // keyed after the term it stands in, as a rule's are after its pattern.
        pattern_key: Some(StructuredTermBuilder::term_key(term)),
        binding_sorts: BTreeMap::new(),
        binding_constraints: initial_binding_constraints(binding_sorts),
        constraint_sites: BTreeMap::new(),
        wildcard_offset: generated.get(),
        wildcards: Vec::new(),
        result_wildcards: false,
        locals: super::infer::LocalBinders::default(),
        in_key: false,
        instance_guards: None,
        head_pending: false,
        head_place: super::infer::HeadPlace::Sentence,
        operators: super::operators::OperatorInference::default(),
        declared_binders: BTreeMap::new(),
        configuration_variables: binding_sorts.clone(),
        subject_keys: BTreeMap::new(),
        // A record update's base is a configuration variable or a name a `let` binds, a value
        // no pattern matched.
        record_updates: super::record_updates::RecordUpdateState {
            by_value: true,
            ..super::record_updates::RecordUpdateState::default()
        },
        collections: CollectionUse::new(collections),
    };
    builder.infer_sentence(|builder| builder.infer(term, expected_sort, false))?;
    builder.resolve_binding_sorts()?;
    let lowered = builder.lower(term, expected_sort, false);
    generated.set(builder.wildcard_offset + builder.wildcards.len());
    lowered
}

/// The `stream = "stdin"` cells of a configuration declaration, by identity, with their emitted names.
pub(super) fn stdin_cells(
    declaration: &DescriptorCellDeclaration,
    declarations: &DescriptorIndex<'_>,
) -> Result<BTreeMap<SemanticId, String>, DescriptorLoweringError> {
    let mut cells = BTreeMap::new();
    collect_stdin_cells(declaration, declarations, &mut BTreeSet::new(), &mut cells)?;
    Ok(cells)
}

fn collect_stdin_cells(
    declaration: &DescriptorCellDeclaration,
    declarations: &DescriptorIndex<'_>,
    visiting: &mut BTreeSet<StableItemId>,
    cells: &mut BTreeMap<SemanticId, String>,
) -> Result<(), DescriptorLoweringError> {
    for field in &declaration.fields {
        if field
            .stream
            .as_ref()
            .is_some_and(|stream| stream.value == CellStream::Stdin)
        {
            let name = field
                .emitted_name
                .as_ref()
                .map_or_else(|| field.rust_field.clone(), |name| name.value.clone());
            cells.insert(semantic_cell_id(&field.reference.cell)?, name);
        }
        if let ProtocolCellContent::Nested { declaration } = &field.content
            && visiting.insert(declaration.declaration.clone())
        {
            let (_, nested) = declarations.cell_descriptor(&declaration.declaration)?;
            collect_stdin_cells(nested, declarations, visiting, cells)?;
            visiting.remove(&declaration.declaration);
        }
    }
    Ok(())
}

/// Reject a clause over a stdin stream cell in any shape but the read K's stream rules unblock
/// (`crate::console`).
pub(super) fn check_stdin_reads(
    clauses: &[krs_ir::ConfigurationClause<SemanticId, SemanticTerm>],
    stdin: &BTreeMap<SemanticId, String>,
) -> Result<(), DescriptorLoweringError> {
    for (index, clause) in clauses.iter().enumerate() {
        let Some(name) = stdin.get(clause.cell()) else {
            continue;
        };
        if crate::console::stdin_read(clauses, index).is_none() {
            return Err(DescriptorLoweringError::InvalidConsoleCell {
                reason: format!(
                    "a rule over the stdin stream cell `{name}` must consume its front item, as \
                     `{name}: list::concat(list::item(x), rest) => rest` with `x` bound by \
                     `where x: Sort` and `rest` used nowhere else; K's stream rules supply input \
                     only to that read"
                ),
                range: clause
                    .origin()
                    .origin()
                    .exact_authored_range()
                    .map(Box::new),
                item: None,
            });
        }
    }
    Ok(())
}
