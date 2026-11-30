//! ```toml algorithm
//! id = "definition.configuration.expand"
//! name = "expansion of configuration declarations into generated sentences"
//! sites = ["expand_configurations", "expand_configurations_with_diagnostics", "expand_configurations_inner"]
//! variable = "N = visited configuration-term nodes; G = generated sentences; M = modules; C = modules with a configuration; D = modules and sentence references in the flat definition; k = generated sentences sharing one SentenceKey; eq = sentence-equivalence cost"
//! counters = []
//! no_counter = "configuration expansion is measured by enclosing resolution and sentence counters"
//! consumes = [{ type = "k_rust::definition::Definition", role = "parsed configuration bubbles" }]
//! produces = [{ type = "k_rust::definition::Definition", role = "expanded configurations" }]
//!
//! [[cost]]
//! mode = "one definition"
//! bound = "O(N + G x (log G + k x eq) + M^2 + C x D) plus G^2 word moves of the generated sentences' key index, plus one ResolvedDefinition::resolve and C ResolvedDefinition::update calls"
//! ```
//!
//! Configuration expansion recursively generates cells, initializers, and top-cell syntax while resolving newly generated views.
//! Complexity: O(N + G log G) over visited terms and generated-sentence deduplication, which compares a generated sentence only with the kept ones of its key.
//! Work is proportional to visited configuration terms plus generated-sentence dedup; enclosing resolve and sentence counters measure it.
//!
//! Expansion of parsed configuration declarations into generated sentences.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use serde_json::{Value, json};

use super::checks::{LabelParameterError, reject_label_parameters};
use super::configuration_value;
use super::{
    Attributes, Definition, EquivalentSentences, LabelHead, LabelResultSort, ModuleId,
    ProductionCatalog, ProductionItem, ResolveError, ResolvedDefinition, Sentence,
    attribute_keys::{KeyParameter, builtin_key},
    dedup_by_equivalence,
};
use crate::definition::AttributeKey;
use crate::definition::totality::TotalityWitness;
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use crate::kast::string::unquote;
use crate::kast::{FrontendSort, GeneratedCell, GeneratedLabel, InternalLabel, Label, Sort, Term};
use crate::kompile::{encode_kore_label, encode_kore_sort};
use crate::kore::ast::Sort as KoreSort;
use crate::names::BuiltinSort;
use crate::provenance::{GeneratingPass, record_generated_origins};

/// The one writer of the cell-map key projection's label, shared by its production,
/// collection wrapping, and totality judgement.
pub(crate) fn cell_map_key_label(map_sort: &Sort) -> String {
    format!("{}Key", map_sort.name)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConfigurationError {
    Definition(ResolveError),
    Invalid {
        module: String,
        source: Option<String>,
        location: Option<super::Location>,
        message: String,
    },
    /// A configuration whose label carries a written sort parameter. Expansion recognizes cell
    /// wrappers by label name and moves configuration content into generated sentences, so it
    /// would drop the parameter or attach it to a sentence the caller did not write.
    LabelParameters(Box<ConfigurationLabelParameters>),
    /// A visible `cell` production that is not the one a configuration declaration generates
    /// for its cell sort, or that writes a declared cell's tags under another sort, reported at
    /// that production.
    CellProduction(Box<ConfigurationCellProduction>),
}

/// A visible `cell` production that a configuration meets where it declares a cell, for
/// [`ConfigurationError::CellProduction`].
///
/// A cell sort's terms are the cells of its name, and declaring the cell in a configuration
/// generates the sort's one `cell` production (label `<name>`), which initializing, completing
/// and wrapping the configuration build. Another `cell` production of that sort would be a
/// second constructor of the cell that no declaration describes, and a configuration that reads
/// its cell text as such a production declares no cell where it writes one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConfigurationCellProduction {
    /// The module whose configuration meets the production.
    pub module: String,
    /// The configuration's source and location.
    pub configuration_source: Option<String>,
    pub configuration_location: Option<super::Location>,
    pub reading: CellProductionReading,
    /// The production's sort, a cell sort.
    pub sort: Sort,
    /// The production, as `syntax Sort ::= items`.
    pub production: String,
    /// The production's source and location.
    pub source: Option<String>,
    pub location: Option<super::Location>,
}

/// How a configuration meets a [`ConfigurationCellProduction`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CellProductionReading {
    /// The configuration declares a cell of the production's sort, and the production was
    /// written, whatever its label: no configuration the module imports generated it (`cell` is
    /// the cell's name, without angle brackets).
    BesideDeclaredCell { cell: String },
    /// The configuration holds a term of the production as a value where it would declare a
    /// cell. A configuration parsed from source never does, since the configuration grammar holds
    /// no `cell` production; a configuration sentence built by other means can.
    ReadAsTerm,
    /// The configuration declares `cell`, and the production is the one an imported
    /// configuration generated for its cell `other` of the same sort (their names differ only in
    /// the case of their first letter): two cells of one sort.
    BesideImportedCell { cell: String, other: String },
    /// The configuration declares `cell`, of cell sort `cell_sort`, and the production, written
    /// under another sort, has the cell's tags `<cell>` and `</cell>`: tags are the syntax of a
    /// cell, so the production is a second syntax of the declared cell, which no rule or
    /// configuration writing the cell could tell from the cell's own production.
    TagsOfDeclaredCell { cell: String, cell_sort: Sort },
}

/// The configuration sentence and the label of a [`ConfigurationError::LabelParameters`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConfigurationLabelParameters {
    pub module: String,
    /// The configuration's index among the module's local sentences.
    pub sentence: usize,
    pub source: Option<String>,
    pub location: Option<super::Location>,
    pub label: String,
    pub parameters: Vec<Sort>,
}

impl fmt::Display for ConfigurationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Definition(error) => error.fmt(formatter),
            Self::Invalid {
                module, message, ..
            } => write!(
                formatter,
                "invalid configuration in module {module:?}: {message}"
            ),
            Self::LabelParameters(rejected) => write!(
                formatter,
                "configuration sentence {} of module {:?}: {}; configuration expansion identifies cells by label name and would drop them: remove them",
                rejected.sentence,
                rejected.module,
                LabelParameterError {
                    label: rejected.label.clone(),
                    parameters: rejected.parameters.clone(),
                }
            ),
            Self::CellProduction(cell) => {
                write_location(formatter, &cell.source, cell.location.as_ref())?;
                let configuration = match (&cell.configuration_source, &cell.configuration_location)
                {
                    (Some(source), Some(location)) => format!(
                        "the configuration of module {:?} at {source}:{}:{}",
                        cell.module, location.start_line, location.start_column
                    ),
                    _ => format!("the configuration of module {:?}", cell.module),
                };
                match &cell.reading {
                    CellProductionReading::BesideDeclaredCell { cell: name } => write!(
                        formatter,
                        "cell production `{}` is a second cell production of cell sort {}: {configuration} declares <{name}>, which generates the one cell production of {}, `<{name}>`; remove this production",
                        cell.production, cell.sort, cell.sort
                    ),
                    CellProductionReading::BesideImportedCell { cell: name, other } => write!(
                        formatter,
                        "{configuration} declares <{name}>, whose cell sort {} is already the sort of <{other}>, declared here by an imported configuration: a cell sort is the sort of one cell; rename one of the two cells",
                        cell.sort
                    ),
                    CellProductionReading::TagsOfDeclaredCell {
                        cell: name,
                        cell_sort,
                    } => write!(
                        formatter,
                        "cell production `{}` writes the tags of cell <{name}> under sort {}: {configuration} declares <{name}>, whose tags are the syntax of the one cell production of its cell sort {cell_sort}, `<{name}>`; remove this production",
                        cell.production, cell.sort
                    ),
                    CellProductionReading::ReadAsTerm => write!(
                        formatter,
                        "{configuration} reads a cell it writes as cell production `{}` of cell sort {} instead of declaring the cell: the one cell production of a cell sort is the one its declaration generates; remove this production",
                        cell.production, cell.sort
                    ),
                }
            }
        }
    }
}

fn write_location(
    formatter: &mut fmt::Formatter<'_>,
    source: &Option<String>,
    location: Option<&super::Location>,
) -> fmt::Result {
    match (source, location) {
        (Some(source), Some(location)) => write!(
            formatter,
            "{source}:{}:{}: ",
            location.start_line, location.start_column
        ),
        (Some(source), None) => write!(formatter, "{source}: "),
        (None, _) => Ok(()),
    }
}

impl std::error::Error for ConfigurationError {}

/// Expand every structured configuration in dependency-first module order.
///
/// The generated cells from imported modules are therefore visible while
/// resolving external-cell declarations in importing modules.
///
/// stack-accepted(configuration-expansion-api): expansion recurses once per level of a configuration's cells and initializers on the caller's stack; the loader runs it on a stack measured from the configurations, and a library caller that calls it directly provides its own. See docs/backend-port.md#stack-bounds.
pub fn expand_configurations(definition: &Definition) -> Result<Definition, ConfigurationError> {
    expand_configurations_with_diagnostics(definition).map(|(expanded, _)| expanded)
}

/// [`expand_configurations`] with the warnings expansion reports.
///
/// stack-accepted(configuration-expansion-api): expansion recurses once per level of a configuration's cells and initializers on the caller's stack; the loader runs it on a stack measured from the configurations, and a library caller that calls it directly provides its own. See docs/backend-port.md#stack-bounds.
///
/// Rejects a configuration whose label carries a written sort parameter
/// ([`ConfigurationError::LabelParameters`]) before expanding anything: expansion identifies
/// cell wrappers by label name, so it would drop the parameter.
pub fn expand_configurations_with_diagnostics(
    definition: &Definition,
) -> Result<(Definition, Vec<Diagnostic>), ConfigurationError> {
    configuration_value::reject_source_collisions(definition)?;
    if !has_structured_configuration(definition) {
        return Ok((definition.clone(), Vec::new()));
    }
    reject_configuration_label_parameters(definition)?;
    expand_configurations_inner(definition, false).map(|(expanded, diagnostics)| {
        (
            record_generated_origins(definition, expanded, GeneratingPass::ConfigurationExpansion),
            diagnostics,
        )
    })
}

/// Reject the first `Sentence::Configuration` of `definition` with a label that carries a
/// written sort parameter, on the sentences as the caller wrote them.
fn reject_configuration_label_parameters(
    definition: &Definition,
) -> Result<(), ConfigurationError> {
    for module in &definition.modules {
        for (index, sentence) in module.local_sentences.iter().enumerate() {
            if !matches!(&**sentence, Sentence::Configuration { .. }) {
                continue;
            }
            reject_label_parameters(sentence).map_err(|error| {
                ConfigurationError::LabelParameters(Box::new(ConfigurationLabelParameters {
                    module: module.name.clone(),
                    sentence: index,
                    source: sentence.attributes().source().map(str::to_owned),
                    location: sentence.attributes().location(),
                    label: error.label,
                    parameters: error.parameters,
                }))
            })?;
        }
    }
    Ok(())
}

/// Expand configurations synthesized by a kompile pass, which may use K's reserved cell names.
///
/// Their label parameters are compiler-written, so this entry does not reject them.
pub(crate) fn expand_configurations_allowing_reserved_cells(
    definition: &Definition,
) -> Result<Definition, ConfigurationError> {
    configuration_value::reject_source_collisions(definition)?;
    if !has_structured_configuration(definition) {
        return Ok(definition.clone());
    }
    expand_configurations_inner(definition, true).map(|(expanded, _)| {
        record_generated_origins(definition, expanded, GeneratingPass::ConfigurationExpansion)
    })
}

fn expand_configurations_inner(
    definition: &Definition,
    allow_reserved_cell_names: bool,
) -> Result<(Definition, Vec<Diagnostic>), ConfigurationError> {
    let mut transformed = definition.clone();
    // Only configuration leaves are decoded; cell names, properties and external-cell
    // references are not initializer payloads. Install every needed import before resolving
    // so dependency-first sentence updates never change the module/import structure.
    let mut needs_transport = false;
    for module in &mut transformed.modules {
        let reads = module.local_sentences.iter().any(|sentence| {
            matches!(&**sentence, Sentence::Configuration { body, .. }
                if configuration_reads_value(body))
        });
        if reads {
            needs_transport = true;
            if !module
                .imports
                .iter()
                .any(|import| import.name == configuration_value::MODULE_NAME)
            {
                module.imports.push(super::FlatImport {
                    name: configuration_value::MODULE_NAME.into(),
                    public: true,
                });
            }
        }
    }
    if needs_transport
        && !transformed
            .modules
            .iter()
            .any(|module| module.name == configuration_value::MODULE_NAME)
    {
        transformed.modules.push(configuration_value::module());
    }
    let mut resolved =
        ResolvedDefinition::resolve(&transformed).map_err(ConfigurationError::Definition)?;
    let module_names = resolved
        .dependency_order()
        .iter()
        .map(|id| resolved.module(*id).name.clone())
        .collect::<Vec<_>>();
    let mut diagnostics = Vec::new();
    // The labels of the cell productions each expanded module's configurations generated, by
    // module: an importer that declares one of those cells again meets it as its own.
    let mut generated_cell_labels_by_module = BTreeMap::<String, BTreeSet<String>>::new();

    // Invariant: `transformed` and `resolved` carry the generated cell sentences of every entry of `module_names` (dependency order) before `module_name`; each iteration consumes one module name and its `position` lookup scans `transformed.modules`, O(|module_names| * |transformed.modules|).
    for module_name in module_names {
        let module_index = transformed
            .modules
            .iter()
            // Invariant: every entry of `transformed.modules` before `module` is named differently from `module_name`; the scan consumes one module per step.
            .position(|module| module.name == module_name)
            .expect("resolved modules came from the flat definition");
        if !transformed.modules[module_index]
            .local_sentences
            .iter()
            .any(|sentence| matches!(&**sentence, Sentence::Configuration { .. }))
        {
            continue;
        }

        let module_id = resolved
            .module_id(&module_name)
            .expect("the module remains present while configurations are expanded");
        let catalog = resolved.production_catalog(module_id);
        let existing_labels: BTreeSet<String> = catalog
            .defined_labels()
            .map(|label| label.as_str().to_owned())
            .collect();
        // Only a configuration this module imports generated a cell production it may meet as
        // its own; one in a module it does not import cannot have.
        let generated_cell_labels = resolved
            .transitive_imports(module_id)
            .into_iter()
            .filter_map(|import| generated_cell_labels_by_module.get(&resolved.module(import).name))
            .flatten()
            .cloned()
            .collect::<BTreeSet<_>>();
        let local = transformed.modules[module_index].local_sentences.clone();
        let mut output = local
            .iter()
            .filter(|sentence| !matches!(&***sentence, Sentence::Configuration { .. }))
            .cloned()
            .collect::<Vec<_>>();
        let mut generated = GeneratedSentences::default();
        let module_attributes = transformed.modules[module_index].attributes.clone();

        // Invariant: `generated` holds the cell sentences generated from the configurations of `local` before `sentence`, and `diagnostics` their warnings; each iteration consumes one entry of `local`.
        for sentence in &local {
            let Sentence::Configuration {
                body,
                ensures,
                attributes,
            } = &**sentence
            else {
                continue;
            };
            let mut generator = Generator {
                module: &module_name,
                catalog: &catalog,
                existing_labels: existing_labels.clone(),
                generated_cell_labels: &generated_cell_labels,
                generated: &mut generated,
                attributes,
                module_attributes: &module_attributes,
                allow_reserved_cell_names,
                diagnostics: &mut diagnostics,
            };
            generator.generate_top(body, ensures)?;
        }

        let generated = generated.kept.into_sentences();
        generated_cell_labels_by_module
            .entry(module_name.clone())
            .or_default()
            .extend(generated.iter().filter_map(|sentence| {
                if let Sentence::Production {
                    label: Some(label), ..
                } = sentence
                    && is_cell_production(sentence)
                {
                    Some(label.name.clone())
                } else {
                    None
                }
            }));
        output.extend(generated.into_iter().map(Arc::new));
        let previous = transformed.clone();
        transformed.modules[module_index].local_sentences = output;
        resolved = resolved
            .update(&previous, &transformed)
            .map_err(ConfigurationError::Definition)?;
    }

    Ok((transformed, diagnostics))
}

/// Whether the initial configuration declared by `term` decodes a value of the initial map:
/// a configuration-variable leaf, which expansion replaces with a decoded map read, or a stream
/// cell.
///
/// A stream cell's initial contents are not the ones written in it: they are the contents its
/// stream's builtin configuration declares (`$STDIN` and `$IO` for `stdin`, `$IO` for `stdout`),
/// which I/O resolution substitutes into the cell's initializer, and whose initializer therefore
/// takes the initial map (`compute_cell`). Those leaves decode configuration values exactly as
/// the user's own variables do, whether or not the user's configuration declares any.
fn configuration_reads_value(term: &Term) -> bool {
    match term.unannotated() {
        Term::Apply { label, arguments } if label.is(InternalLabel::ConfigCell) => {
            arguments.get(1).is_some_and(declares_stream)
                || arguments.get(2).is_some_and(configuration_reads_value)
        }
        Term::Apply { label, arguments } if label.is(InternalLabel::Cells) => {
            arguments.iter().any(configuration_reads_value)
        }
        Term::Apply { label, .. } if label.is(InternalLabel::ExternalCell) => false,
        Term::InjectedLabel(_)
        | Term::Rewrite { .. }
        | Term::As { .. }
        | Term::Variable { .. }
        | Term::Sequence(_)
        | Term::Apply { .. }
        | Term::Token { .. }
        | Term::Annotated { .. } => {
            let mut reads = false;
            term.visit_preorder(&mut |term| {
                reads |= matches!(term, Term::Token { sort, .. }
                    if sort.name == BuiltinSort::KConfigVar.k_name());
            });
            reads
        }
    }
}

/// Whether the cell property list `properties` declares a `stream`. A malformed list declares
/// none here; cell generation reports it.
fn declares_stream(properties: &Term) -> bool {
    let mut parsed = Attributes::default();
    parse_property_list(properties, &mut parsed).is_ok() && parsed.has(AttributeKey::Stream)
}

fn has_structured_configuration(definition: &Definition) -> bool {
    definition.modules.iter().any(|module| {
        module
            .local_sentences
            .iter()
            .any(|sentence| matches!(&**sentence, Sentence::Configuration { .. }))
    })
}

/// A cell's multiplicity, as its declaration states it (`multiplicity`, `1` when absent).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellMultiplicity {
    /// Exactly one instance in every configuration (`1`, the default).
    One,
    /// At most one instance (`?`).
    Optional,
    /// Any number of instances, held in a collection (`*`).
    Star,
}

impl CellMultiplicity {
    /// The multiplicity a `multiplicity` value states; `None` for a value that states none.
    fn from_attribute(value: Option<&str>) -> Option<Self> {
        match value {
            None | Some("1") => Some(Self::One),
            Some("?") => Some(Self::Optional),
            Some("*") => Some(Self::Star),
            Some(_) => None,
        }
    }
}

struct GeneratedNode {
    child_sorts: Vec<Sort>,
    initializer: Term,
    leaf: bool,
    initializer_takes_map: bool,
    /// Whether a leaf at or below the node holds a configuration or regular variable; a stream
    /// or external cell below it makes its initializer take `Init` without one.
    reads_variable: bool,
    /// An exit or stream cell at or below the node, the first in declaration order: a cell whose
    /// content every run observes, so no cell holding it can be unobservable.
    observed: Option<ObservedCell>,
}

/// A cell whose content every run of the definition observes.
#[derive(Clone, Debug)]
struct ObservedCell {
    name: String,
    /// `true` for the exit cell (its final value is the process exit status), `false` for a
    /// stream cell (its content is console input or output).
    exit: bool,
}

impl ObservedCell {
    /// The cell `properties` declares observed, if any; the exit cell when it is both.
    fn of(name: &str, properties: &Attributes) -> Option<Self> {
        let exit = properties.has(AttributeKey::Exit);
        (exit || properties.has(AttributeKey::Stream)).then(|| Self {
            name: name.to_owned(),
            exit,
        })
    }

    /// Why a cell that is or holds this one cannot be unobservable.
    fn reason(&self) -> &'static str {
        if self.exit {
            "final value is the process exit status"
        } else {
            "content is console input or output"
        }
    }

    /// The refusal of `unobservable` on the cell `<cell_name>`, which is or holds this one.
    fn refusal(&self, cell_name: &str) -> String {
        let reason = self.reason();
        if self.name == cell_name {
            format!("cell <{cell_name}> cannot be unobservable: its {reason}")
        } else {
            let kind = if self.exit { "exit" } else { "stream" };
            format!(
                "cell <{cell_name}> cannot be unobservable: it holds the {kind} cell <{}>, whose {reason}",
                self.name
            )
        }
    }
}

/// The sentences generated from one module's configurations, with what generating more asks
/// of them indexed: the labels of their productions, and their equivalence classes.
#[derive(Default)]
struct GeneratedSentences {
    kept: EquivalentSentences,
    production_labels: BTreeSet<String>,
}

impl GeneratedSentences {
    /// Keep `sentence` unless an equivalent sentence was kept, which then derives from the
    /// inputs of both.
    fn keep(&mut self, sentence: Sentence) {
        let label = match &sentence {
            Sentence::Production {
                label: Some(label), ..
            } => Some(label.name.clone()),
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        };
        match self.kept.keep_or_find(sentence) {
            None => self.production_labels.extend(label),
            Some((kept, sentence)) => kept
                .attributes_mut()
                .union_input_addresses(sentence.attributes()),
        }
    }
}

struct Generator<'a, 'catalog> {
    module: &'a str,
    catalog: &'catalog ProductionCatalog<'catalog>,
    existing_labels: BTreeSet<String>,
    /// The labels of the cell productions the configurations of the modules this module imports
    /// generated in this expansion.
    generated_cell_labels: &'a BTreeSet<String>,
    generated: &'a mut GeneratedSentences,
    attributes: &'a Attributes,
    module_attributes: &'a Attributes,
    allow_reserved_cell_names: bool,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl Generator<'_, '_> {
    fn generate_top(&mut self, body: &Term, ensures: &Term) -> Result<(), ConfigurationError> {
        // The declaration's attributes are merged into every cell production it generates, so
        // `unobservable` there would mark every cell, the top cell included, and bypass the
        // refusals on exit and stream cells; it states something about one cell only.
        if self.attributes.has(AttributeKey::Unobservable) {
            return Err(self.error(
                "`unobservable` is a cell property: write it on the cell it marks (`<w unobservable=\"\">`), not as an attribute of the configuration declaration",
            ));
        }
        self.generate(body, Some(ensures))?;
        Ok(())
    }

    // Invariant: each recursive call, directly, through `generate_cell`, or through the `cells` loop, receives a strict subterm of `term`, except the call that wraps a top-level `Cells` term in the generated top cell and recurses on `term` with `ensures` set to `None`; so the size of `body` bounds the calls.
    fn generate(
        &mut self,
        term: &Term,
        ensures: Option<&Term>,
    ) -> Result<GeneratedNode, ConfigurationError> {
        match term.unannotated() {
            Term::Apply { label, arguments } if label.is(InternalLabel::ConfigCell) => {
                self.generate_cell(arguments, ensures, self.allow_reserved_cell_names)
            }
            Term::Apply { label, arguments } if label.is(InternalLabel::ExternalCell) => {
                self.generate_external(arguments)
            }
            Term::Apply { label, arguments } if label.is(InternalLabel::Cells) => {
                if ensures.is_some() {
                    let name = cell_name_token(GeneratedCell::Top.name());
                    return self.generate_cell(
                        &[
                            name.clone(),
                            Term::apply(InternalLabel::CellPropertyListTerminator.as_str(), vec![]),
                            term.clone(),
                            name,
                        ],
                        ensures,
                        true,
                    );
                }
                let mut cells = Vec::new();
                flatten_cells(arguments, &mut cells);
                let mut child_sorts = Vec::new();
                let mut initializers = Vec::new();
                let mut initializer_takes_map = false;
                let mut reads_variable = false;
                let mut observed = None;
                for cell in cells {
                    let generated = self.generate(cell, None)?;
                    child_sorts.extend(generated.child_sorts);
                    initializers.push(generated.initializer);
                    initializer_takes_map |= generated.initializer_takes_map;
                    reads_variable |= generated.reads_variable;
                    observed = observed.or(generated.observed);
                }
                Ok(GeneratedNode {
                    child_sorts,
                    initializer: Term::apply(InternalLabel::Cells.as_str(), initializers),
                    leaf: false,
                    initializer_takes_map,
                    reads_variable,
                    observed,
                })
            }
            Term::Token { sort, .. } => Ok(GeneratedNode {
                child_sorts: vec![sort.clone()],
                initializer: self.leaf_initializer(term)?,
                leaf: true,
                initializer_takes_map: has_configuration_or_regular_variable(term),
                reads_variable: has_configuration_or_regular_variable(term),
                observed: None,
            }),
            Term::Sequence(_) | Term::Variable { .. } | Term::InjectedLabel(_) => {
                Ok(GeneratedNode {
                    child_sorts: vec![Sort::builtin(BuiltinSort::K)],
                    initializer: self.leaf_initializer(term)?,
                    leaf: true,
                    initializer_takes_map: has_configuration_or_regular_variable(term),
                    reads_variable: has_configuration_or_regular_variable(term),
                    observed: None,
                })
            }
            Term::Apply { label, arguments } => {
                self.reject_cell_term(label)?;
                let sort = if let Some(sort) = label.semantic_cast_sort() {
                    Some(sort)
                } else {
                    match self.catalog.result_sort_of(&LabelHead::from(label)) {
                        Some(LabelResultSort::Closed(sort)) => Some(sort.clone()),
                        Some(LabelResultSort::Schematic { parameters, .. }) => {
                            return Err(self.error(format!(
                                "the sort of configuration term {:?} depends on the sort parameters {{{}}} of its production; cast it to the intended instance",
                                label.name,
                                parameters.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
                            )));
                        }
                        None => {
                            // The configuration grammar lowers an outer cast to project:S using
                            // its selected production's result sort. Its projection production is
                            // generated later, so there is no source-catalog entry (or stable
                            // numeric production ID) to consult during configuration expansion.
                            if arguments.len() != 1 || !label.parameters.is_empty() {
                                None
                            } else {
                                match label.generated() {
                                    Some(GeneratedLabel::Projection { sort_text }) => {
                                        Some(sort_text)
                                    }
                                    _ => None,
                                }
                                .and_then(|sort| crate::kast::parser::parse_sort_text(sort).ok())
                            }
                        }
                    }
                };
                let Some(sort) = sort else {
                    return Err(self.error(format!(
                        "cannot determine the sort of configuration term {:?}",
                        label.name
                    )));
                };
                Ok(GeneratedNode {
                    child_sorts: vec![sort],
                    initializer: self.leaf_initializer(term)?,
                    leaf: true,
                    initializer_takes_map: has_configuration_or_regular_variable(term),
                    reads_variable: has_configuration_or_regular_variable(term),
                    observed: None,
                })
            }
            Term::Rewrite { .. } | Term::As { .. } => {
                Err(self.error("unexpected rewrite or as-pattern in configuration declaration"))
            }
            Term::Annotated { .. } => unreachable!(),
        }
    }

    fn generate_external(&self, arguments: &[Term]) -> Result<GeneratedNode, ConfigurationError> {
        let [name] = arguments else {
            return Err(self.error("malformed external cell in configuration declaration"));
        };
        let name = expect_cell_name(name)
            .ok_or_else(|| self.error("malformed external cell in configuration declaration"))?;
        let sort = Sort::new(cell_sort_name(name));
        let init_label = init_label(&sort);
        let mut productions = self
            .catalog
            .productions_for(&LabelHead::new(&init_label))
            .iter()
            .filter_map(|id| match self.catalog.production(*id) {
                production @ Sentence::Production { .. }
                    if !self
                        .catalog
                        .production(*id)
                        .attributes()
                        .has(AttributeKey::RecordPrd) =>
                {
                    Some(production)
                }
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::SyntaxLexical { .. }
                | Sentence::Production { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Context { .. }
                | Sentence::Rule { .. }
                | Sentence::Claim { .. }
                | Sentence::Configuration { .. }
                | Sentence::Bubble { .. } => None,
            })
            .collect::<Vec<_>>();
        productions.extend(self.generated.kept.sentences().iter().filter(
            |sentence| match sentence {
                Sentence::Production {
                    label: Some(label), ..
                } => label.name == init_label,
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::SyntaxLexical { .. }
                | Sentence::Production { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Context { .. }
                | Sentence::Rule { .. }
                | Sentence::Claim { .. }
                | Sentence::Configuration { .. }
                | Sentence::Bubble { .. } => false,
            },
        ));
        let unique = dedup_by_equivalence(productions);
        let (initializer, initializer_takes_map) = match unique.as_slice() {
            [Sentence::Production { items, .. }] if items.len() == 1 => {
                (Some(Term::apply(init_label, vec![])), false)
            }
            [Sentence::Production { items, .. }] if items.len() == 4 => {
                (Some(Term::apply(init_label, vec![init_variable()])), true)
            }
            _ => (None, false),
        };
        let Some(initializer) = initializer else {
            return Err(self.error(format!(
                "external cell <{name}/> does not resolve to one initializer production"
            )));
        };
        Ok(GeneratedNode {
            child_sorts: vec![sort],
            initializer,
            leaf: true,
            initializer_takes_map,
            reads_variable: false,
            observed: self.observed_within(name),
        })
    }

    /// The first exit or stream cell at or below the declared cell `<name>`, read from the cell
    /// productions this module sees and the ones generated so far: the content of an external
    /// cell is declared by another configuration declaration.
    fn observed_within(&self, name: &str) -> Option<ObservedCell> {
        let cells = self
            .catalog
            .productions()
            .map(|(_, sentence)| sentence)
            .chain(self.generated.kept.sentences())
            .filter_map(CellProduction::of)
            .collect::<Vec<_>>();
        // A parent holds a cell at its position sort; the external cell itself is named by its
        // cell sort, which differs from the position sort for a `*` cell.
        let mut by_sort = BTreeMap::new();
        for cell in &cells {
            by_sort.insert(cell.sort.clone(), cell);
            by_sort.insert(cell.position_sort.clone(), cell);
        }
        let mut visited = BTreeSet::new();
        let mut pending = vec![Sort::new(cell_sort_name(name))];
        // Invariant: each sort is expanded once (`visited`), and the sorts are finitely many.
        while let Some(sort) = pending.pop() {
            if !visited.insert(sort.clone()) {
                continue;
            }
            let Some(cell) = by_sort.get(&sort) else {
                continue;
            };
            if let Some(observed) = ObservedCell::of(&cell.name, cell.attributes) {
                return Some(observed);
            }
            pending.extend(cell.child_sorts.iter().rev().cloned());
        }
        None
    }

    fn generate_cell(
        &mut self,
        arguments: &[Term],
        ensures: Option<&Term>,
        allow_reserved_name: bool,
    ) -> Result<GeneratedNode, ConfigurationError> {
        let [start, properties, contents, end] = arguments else {
            return Err(self.error("malformed cell in configuration declaration"));
        };
        let start = expect_cell_name(start)
            .ok_or_else(|| self.error("malformed cell in configuration declaration"))?;
        let end = expect_cell_name(end)
            .ok_or_else(|| self.error("malformed cell in configuration declaration"))?;
        if start != end {
            return Err(self.error(format!("cell <{start}> is closed by mismatched </{end}>")));
        }
        if !allow_reserved_name
            && (start == GeneratedCell::Top.name() || start == GeneratedCell::Counter.name())
        {
            return Err(self.error(format!("Cell name <{start}> is reserved by K.")));
        }
        let properties = self.parse_properties(properties, start)?;
        let value = properties.string(AttributeKey::Multiplicity);
        let Some(multiplicity) = CellMultiplicity::from_attribute(value) else {
            let value = value.unwrap_or_default();
            return Err(self.error(format!(
                "invalid multiplicity found in cell <{start}>: {value}"
            )));
        };
        let stream = properties.has(AttributeKey::Stream);
        let children = self.generate(contents, None)?;
        // The initializer rule reads `Init` exactly when its right-hand side does: a leaf that
        // holds a configuration or regular variable, or a child cell whose initializer takes
        // `Init`. `generate` reports both through `initializer_takes_map`.
        let has_variables = children.initializer_takes_map;
        self.compute_cell(
            start,
            properties,
            multiplicity,
            stream,
            children,
            ensures,
            has_variables,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_cell(
        &mut self,
        cell_name: &str,
        properties: Attributes,
        multiplicity: CellMultiplicity,
        stream: bool,
        mut children: GeneratedNode,
        ensures: Option<&Term>,
        has_variables: bool,
    ) -> Result<GeneratedNode, ConfigurationError> {
        // Every run observes the exit cell's final value, the process status, and a stream
        // cell's content, its console input or output; no use can leave either out, and so no
        // use can leave out a cell that holds one, whose content includes it.
        let observed = ObservedCell::of(cell_name, &properties).or(children.observed.take());
        if properties.has(AttributeKey::Unobservable)
            && let Some(observed) = &observed
        {
            return Err(self.error(observed.refusal(cell_name)));
        }
        let sort = Sort::new(cell_sort_name(cell_name));
        if properties.has(AttributeKey::Maincell) {
            if !children.leaf || children.child_sorts.len() != 1 {
                return Err(self.error(format!(
                    "main cell <{cell_name}> must contain exactly one leaf term"
                )));
            }
            children.child_sorts = vec![Sort::builtin(BuiltinSort::K)];
        }
        let label = format!("<{cell_name}>");
        let init_label = init_label(&sort);
        let collection_sort = properties
            .string(AttributeKey::Type)
            .unwrap_or(DEFAULT_COLLECTION_TYPE)
            .to_owned();

        self.reject_other_cell_production(cell_name, &sort, &label)?;
        let items = cell_items(cell_name, &children.child_sorts);
        let mut cell_attributes = merge_attributes(&properties, self.attributes);
        if !properties.has(AttributeKey::Format) {
            cell_attributes.set(
                AttributeKey::Format,
                json!(cell_format(children.child_sorts.len())),
            );
        }

        if multiplicity != CellMultiplicity::Optional && !self.label_exists(&label) {
            self.push(production(
                Some(label.clone()),
                sort.clone(),
                items.clone(),
                cell_attributes.clone(),
            ));
        }

        let initializer_takes_map = has_variables || stream;
        if multiplicity != CellMultiplicity::One
            && has_variables
            && !properties.has(AttributeKey::Initial)
        {
            let cause = if children.reads_variable {
                format!(
                    "Configuration variable found in declaration of collection cell <{cell_name}>."
                )
            } else {
                format!(
                    "Collection cell <{cell_name}> contains a stream cell, or an external cell whose initializer reads the configuration variables."
                )
            };
            self.diagnostics.push(Diagnostic::warning_at(
                DiagnosticCode::CellCollectionVarWithoutInitial,
                format!(
                    "{cause} Implicitly, this causes the initial configuration to start with one <{cell_name}> element instead of zero. Add the `initial=\"\"` attribute to make that behavior explicit."
                ),
                self.attributes,
            ));
        }
        let init_sort = if multiplicity == CellMultiplicity::Star {
            collection_sort_of(&sort, &collection_sort)
        } else {
            sort.clone()
        };
        if !self.label_exists(&init_label) {
            self.push(initializer_production(
                &init_label,
                init_sort,
                initializer_takes_map,
            ));
        }
        let lhs = Term::apply(
            &init_label,
            if initializer_takes_map {
                vec![init_variable()]
            } else {
                vec![]
            },
        );
        // The initializer states the cell's content as the declaration's parse read it, so it
        // rests on the readings of registry rows that parse took (`AttributeKey::ParseReadings`).
        let mut initializer_attributes =
            Attributes::from_pairs([(AttributeKey::Initializer, json!(""))]);
        if let Some(readings) = self.attributes.value(AttributeKey::ParseReadings) {
            initializer_attributes.set(AttributeKey::ParseReadings, readings.clone());
        }
        self.push(Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(lhs),
                right: Box::new(incomplete_cell(&label, children.initializer.clone())),
            },
            requires: truth(),
            ensures: ensures.cloned().unwrap_or_else(truth),
            attributes: initializer_attributes,
        });

        if !children.leaf {
            self.generate_fragment(cell_name, &sort, &children.child_sorts);
        }

        let (parent_sort, initializer) = match multiplicity {
            CellMultiplicity::Star => {
                let collection = self.generate_collection(
                    cell_name,
                    &sort,
                    &collection_sort,
                    &children.child_sorts,
                )?;
                (
                    collection,
                    optional_initializer(&init_label, has_variables, &properties),
                )
            }
            CellMultiplicity::Optional => {
                let unit_label = format!(".{}", sort.name);
                self.push(production(
                    Some(unit_label.clone()),
                    sort.clone(),
                    vec![ProductionItem::Terminal(unit_label.clone())],
                    Attributes::default(),
                ));
                if !self.label_exists(&label) {
                    let mut attributes = cell_attributes;
                    attributes.set(AttributeKey::Unit, json!(unit_label));
                    self.push(production(
                        Some(label.clone()),
                        sort.clone(),
                        items,
                        attributes,
                    ));
                }
                (
                    sort.clone(),
                    optional_initializer(&init_label, has_variables, &properties),
                )
            }
            CellMultiplicity::One => (
                sort.clone(),
                Term::apply(
                    init_label,
                    if initializer_takes_map {
                        vec![init_variable()]
                    } else {
                        vec![]
                    },
                ),
            ),
        };

        if properties.has(AttributeKey::Exit) {
            self.generate_exit(cell_name, &label);
        }
        Ok(GeneratedNode {
            child_sorts: vec![parent_sort],
            initializer,
            leaf: false,
            initializer_takes_map,
            reads_variable: children.reads_variable,
            observed,
        })
    }

    fn generate_fragment(&mut self, name: &str, sort: &Sort, children: &[Sort]) {
        let fragment_label = format!("<{name}>-fragment");
        let fragment_sort = Sort::new(format!("{}Fragment", sort.name));
        let mut items = vec![ProductionItem::Terminal(fragment_label.clone())];
        for child in children {
            if child.name.ends_with("Cell") {
                let optional =
                    Sort::with_parameters(format!("{}Opt", child.name), child.parameters.clone());
                items.push(nonterminal_sort(optional.clone()));
                self.push(production(
                    None,
                    optional.clone(),
                    vec![nonterminal_sort(child.clone())],
                    Attributes::default(),
                ));
                let absent = format!("no{child}");
                if !self.label_exists(&absent) {
                    self.push(production(
                        Some(absent.clone()),
                        optional,
                        vec![ProductionItem::Terminal(absent)],
                        Attributes::from_pairs([(AttributeKey::CellOptAbsent, sort_value(child))]),
                    ));
                }
            } else {
                items.push(nonterminal_sort(child.clone()));
            }
        }
        items.push(ProductionItem::Terminal(format!("</{name}>-fragment")));
        if !self.label_exists(&fragment_label) {
            self.push(production(
                Some(fragment_label),
                fragment_sort,
                items,
                Attributes::from_pairs([(AttributeKey::CellFragment, sort_value(sort))]),
            ));
        }
    }

    fn generate_collection(
        &mut self,
        cell_name: &str,
        cell_sort: &Sort,
        collection_type: &str,
        child_sorts: &[Sort],
    ) -> Result<Sort, ConfigurationError> {
        if !matches!(collection_type, "Bag" | "Set" | "Map" | "List") {
            return Err(self.error(format!(
                "unexpected type for multiplicity * cell <{cell_name}>: {collection_type}; expected Set, Bag, List, or Map"
            )));
        }
        if collection_type == "Map" && child_sorts.is_empty() {
            return Err(self.error(format!(
                "map cell <{cell_name}> expects at least one child cell as its key"
            )));
        }
        let sort = collection_sort_of(cell_sort, collection_type);
        let upper = collection_type.to_uppercase();
        self.push(Sentence::SyntaxSort {
            parameters: vec![],
            sort: sort.clone(),
            attributes: Attributes::from_pairs([
                (
                    AttributeKey::Hook,
                    json!(format!("{upper}.{collection_type}")),
                ),
                (AttributeKey::CellCollection, json!("")),
            ]),
        });
        self.push(production(
            None,
            sort.clone(),
            vec![nonterminal_sort(cell_sort.clone())],
            Attributes::default(),
        ));

        let item_label = format!("{}Item", sort.name);
        let (item_items, format) = if collection_type == "Map" {
            (
                vec![
                    ProductionItem::Terminal(item_label.clone()),
                    ProductionItem::Terminal("(".into()),
                    nonterminal_sort(child_sorts[0].clone()),
                    ProductionItem::Terminal(",".into()),
                    nonterminal_sort(cell_sort.clone()),
                    ProductionItem::Terminal(")".into()),
                ],
                "%5",
            )
        } else {
            (
                vec![
                    ProductionItem::Terminal(item_label.clone()),
                    ProductionItem::Terminal("(".into()),
                    nonterminal_sort(cell_sort.clone()),
                    ProductionItem::Terminal(")".into()),
                ],
                "%3",
            )
        };
        self.push(production(
            Some(item_label),
            sort.clone(),
            item_items,
            Attributes::from_pairs([
                (AttributeKey::Hook, json!(format!("{upper}.element"))),
                (AttributeKey::Function, json!("")),
                (AttributeKey::Format, json!(format)),
            ]),
        ));
        let unit = format!(".{}", sort.name);
        self.push(production(
            Some(unit.clone()),
            sort.clone(),
            vec![ProductionItem::Terminal(unit.clone())],
            Attributes::from_pairs([
                (AttributeKey::Hook, json!(format!("{upper}.unit"))),
                (AttributeKey::Function, json!("")),
            ]),
        ));
        let concat = format!("_{}_", sort.name);
        let mut concat_attributes = Attributes::from_pairs([
            (AttributeKey::Assoc, json!("")),
            (AttributeKey::CellCollection, json!("")),
            (AttributeKey::Element, json!(format!("{}Item", sort.name))),
            (AttributeKey::WrapElement, json!(format!("<{cell_name}>"))),
            (AttributeKey::Unit, json!(unit)),
            (AttributeKey::Hook, json!(format!("{upper}.concat"))),
            (AttributeKey::Avoid, json!("")),
            (AttributeKey::Function, json!("")),
        ]);
        match collection_type {
            "Set" => {
                concat_attributes.mark(AttributeKey::Idem);
                concat_attributes.mark(AttributeKey::Comm);
            }
            "Map" => {
                concat_attributes.mark(AttributeKey::Comm);
            }
            "Bag" => {
                concat_attributes.mark(AttributeKey::Comm);
                concat_attributes.mark(AttributeKey::Bag);
            }
            "List" => {}
            _ => unreachable!(),
        }
        self.push(production(
            Some(concat),
            sort.clone(),
            vec![
                nonterminal_sort(sort.clone()),
                nonterminal_sort(sort.clone()),
            ],
            concat_attributes,
        ));

        if collection_type == "Map" {
            self.generate_map_collection_helpers(cell_name, cell_sort, &sort, &child_sorts[0]);
        }
        Ok(sort)
    }

    fn generate_map_collection_helpers(
        &mut self,
        cell_name: &str,
        cell_sort: &Sort,
        map_sort: &Sort,
        key_sort: &Sort,
    ) {
        self.push(production(
            Some(format!("{}:in_keys", map_sort.name)),
            Sort::builtin(BuiltinSort::Bool),
            vec![
                nonterminal_sort(key_sort.clone()),
                ProductionItem::Terminal("in_keys".into()),
                ProductionItem::Terminal("(".into()),
                nonterminal_sort(map_sort.clone()),
                ProductionItem::Terminal(")".into()),
            ],
            {
                let mut attributes = Attributes::from_pairs([
                    (AttributeKey::Hook, json!("MAP.in_keys")),
                    (AttributeKey::Function, json!("")),
                ]);
                attributes.declare_total(TotalityWitness::hooked());
                attributes
            },
        ));
        let key_label = cell_map_key_label(map_sort);
        self.push(production(
            Some(key_label.clone()),
            key_sort.clone(),
            vec![
                ProductionItem::Terminal(key_label.clone()),
                ProductionItem::Terminal("(".into()),
                nonterminal_sort(cell_sort.clone()),
                ProductionItem::Terminal(")".into()),
            ],
            Attributes::from_pairs([(AttributeKey::Function, json!(""))]),
        ));
        let key = Term::Variable {
            name: "Key".into(),
            sort: Some(key_sort.clone()),
        };
        self.push(Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(Term::apply(
                    key_label,
                    vec![incomplete_cell_with_dots(
                        &format!("<{cell_name}>"),
                        key.clone(),
                        false,
                        true,
                    )],
                )),
                right: Box::new(key),
            },
            requires: truth(),
            ensures: truth(),
            attributes: Attributes::default(),
        });
    }

    fn generate_exit(&mut self, _cell_name: &str, label: &str) {
        if !self.label_exists("getExitCode") {
            self.push(production(
                Some("getExitCode".into()),
                Sort::builtin(BuiltinSort::Int),
                vec![
                    ProductionItem::Terminal("getExitCode".into()),
                    ProductionItem::Terminal("(".into()),
                    nonterminal("GeneratedTopCell"),
                    ProductionItem::Terminal(")".into()),
                ],
                Attributes::from_pairs([(AttributeKey::Function, json!(""))]),
            ));
        }
        self.push(Sentence::SyntaxSort {
            parameters: vec![],
            sort: Sort::builtin(BuiltinSort::GeneratedTopCell),
            attributes: Attributes::default(),
        });
        let exit = Term::Variable {
            name: "Exit".into(),
            sort: Some(Sort::builtin(BuiltinSort::Int)),
        };
        self.push(Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(Term::apply(
                    "getExitCode",
                    vec![incomplete_cell_with_dots(
                        GeneratedCell::Top.label(),
                        incomplete_cell(label, exit.clone()),
                        true,
                        true,
                    )],
                )),
                right: Box::new(exit),
            },
            requires: truth(),
            ensures: truth(),
            attributes: Attributes::default(),
        });
    }

    fn parse_properties(
        &self,
        term: &Term,
        cell_name: &str,
    ) -> Result<Attributes, ConfigurationError> {
        let mut properties = Attributes::default();
        properties.mark(AttributeKey::Cell);
        properties.set(AttributeKey::CellName, json!(cell_name));
        if cell_name == "k" {
            properties.mark(AttributeKey::Maincell);
        }
        parse_property_list(term, &mut properties).map_err(|message| self.error(message))?;
        Ok(properties)
    }

    /// Reject a visible `cell` production of `sort` other than this cell's own, at that
    /// production. The cell's own production is the one an imported configuration declaring this
    /// same cell generated, under `label`; K's reserved cells, which only compiler-written
    /// configurations declare, also own the production K provides under their label. Any other
    /// `cell` production was written, whatever its label and attributes: the declaration is the
    /// one source of its cell's production, and a written one under `label` would otherwise
    /// stand in for the production the declaration generates, without the declaration's
    /// attributes.
    fn reject_other_cell_production(
        &self,
        cell_name: &str,
        sort: &Sort,
        label: &str,
    ) -> Result<(), ConfigurationError> {
        let reserved =
            cell_name == GeneratedCell::Top.name() || cell_name == GeneratedCell::Counter.name();
        let other = self
            .catalog
            .productions_for_sort(&super::SortHead::from(sort))
            .iter()
            .map(|id| self.catalog.production(*id))
            .find(|production| {
                matches!(production, Sentence::Production { label: written, attributes, .. }
                    if attributes.has(AttributeKey::Cell)
                        && !(written.as_ref().is_some_and(|written| written.name == label)
                            && (reserved || self.generated_cell_labels.contains(label))))
            });
        let Some(other) = other else {
            return self.reject_cell_production_with_tags(cell_name, sort, label);
        };
        // When an imported configuration generated `other` (its declaration gives the cell's
        // name), no production was written: the two declarations name one cell sort.
        let generated = matches!(other, Sentence::Production { label: Some(other), .. }
            if self.generated_cell_labels.contains(&other.name));
        let reading = match other
            .attributes()
            .string(AttributeKey::CellName)
            .filter(|_| generated)
        {
            Some(other) => CellProductionReading::BesideImportedCell {
                cell: cell_name.to_owned(),
                other: other.to_owned(),
            },
            None => CellProductionReading::BesideDeclaredCell {
                cell: cell_name.to_owned(),
            },
        };
        Err(self.cell_production_error(other, reading))
    }

    /// Reject a visible `cell` production of another sort than `sort` whose tags are this cell's,
    /// `label` and its closing tag, at that production. Tags are the syntax of a cell: such a
    /// production would be a second syntax of the declared cell, and no declaration generates a
    /// production of another sort with them, so it was written.
    fn reject_cell_production_with_tags(
        &self,
        cell_name: &str,
        sort: &Sort,
        label: &str,
    ) -> Result<(), ConfigurationError> {
        let closing = format!("</{cell_name}>");
        let written = self.catalog.productions().find(|(_, production)| {
            matches!(production, Sentence::Production { sort: written, items, .. }
                if is_cell_production(production)
                    && written != sort
                    && matches!(items.first(), Some(ProductionItem::Terminal(open)) if open == label)
                    && matches!(items.last(), Some(ProductionItem::Terminal(close)) if *close == closing))
        });
        match written {
            Some((_, written)) => Err(self.cell_production_error(
                written,
                CellProductionReading::TagsOfDeclaredCell {
                    cell: cell_name.to_owned(),
                    cell_sort: sort.clone(),
                },
            )),
            None => Ok(()),
        }
    }

    /// Reject a configuration term that is an application of a visible `cell` production, at that
    /// production: a cell written in a configuration is a declaration of that cell.
    fn reject_cell_term(&self, label: &Label) -> Result<(), ConfigurationError> {
        let cell = self
            .catalog
            .productions_for(&LabelHead::from(label))
            .iter()
            .map(|id| self.catalog.production(*id))
            .find(|production| is_cell_production(production));
        match cell {
            Some(cell) => Err(self.cell_production_error(cell, CellProductionReading::ReadAsTerm)),
            None => Ok(()),
        }
    }

    fn cell_production_error(
        &self,
        production: &Sentence,
        reading: CellProductionReading,
    ) -> ConfigurationError {
        let Sentence::Production {
            sort,
            items,
            attributes,
            ..
        } = production
        else {
            unreachable!("a cell production is a production");
        };
        let (configuration_source, configuration_location) = self.position();
        ConfigurationError::CellProduction(Box::new(ConfigurationCellProduction {
            module: self.module.to_owned(),
            configuration_source,
            configuration_location,
            reading,
            sort: sort.clone(),
            production: production_text(sort, items),
            source: attributes.source().map(str::to_owned),
            location: attributes.location(),
        }))
    }

    fn label_exists(&self, label: &str) -> bool {
        self.existing_labels.contains(label) || self.generated.production_labels.contains(label)
    }

    /// Every sentence generated from a configuration derives from that configuration sentence.
    fn push(&mut self, mut sentence: Sentence) {
        sentence
            .attributes_mut()
            .union_input_addresses(self.attributes);
        self.generated.keep(sentence);
    }

    /// [`leaf_initializer`], reporting a configuration variable that cannot be initialized
    /// as an error at this configuration.
    fn leaf_initializer(&self, term: &Term) -> Result<Term, ConfigurationError> {
        leaf_initializer(term).map_err(|UnprojectableConfigurationVariable { variable, sort }| {
            self.error(format!(
                "configuration variable `{variable}` is cast to sort `{sort}`, which has no sort projection: no K term has sort `{sort}`, so no initial value can be supplied"
            ))
        })
    }

    /// The configuration's source and location, or its module's.
    fn position(&self) -> (Option<String>, Option<super::Location>) {
        let source = self
            .attributes
            .source()
            .or_else(|| self.module_attributes.source())
            .map(str::to_owned);
        let location = self
            .attributes
            .location()
            .or_else(|| self.module_attributes.location());
        (source, location)
    }

    fn error(&self, message: impl Into<String>) -> ConfigurationError {
        let (source, location) = self.position();
        ConfigurationError::Invalid {
            module: self.module.to_owned(),
            source,
            location,
            message: message.into(),
        }
    }
}

// Invariant: `output` holds the properties of every cell-property-list node already consumed, and each recursive call receives `arguments[1]`, a strict subterm of `term`, so the length of the property list bounds the calls.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is not a sentence kind; only the listed variants are special here"
)]
fn parse_property_list(term: &Term, output: &mut Attributes) -> Result<(), String> {
    match term.unannotated() {
        Term::Apply { label, arguments }
            if label.is(InternalLabel::CellPropertyListTerminator) && arguments.is_empty() =>
        {
            Ok(())
        }
        Term::Apply { label, arguments }
            if label.is(InternalLabel::CellPropertyList) && arguments.len() == 2 =>
        {
            let (key, value) = parse_property(&arguments[0])?;
            output.insert(key, json!(value));
            parse_property_list(&arguments[1], output)
        }
        _ => Err("malformed cell properties".into()),
    }
}

fn parse_property(term: &Term) -> Result<(String, String), String> {
    let Term::Apply { label, arguments } = term.unannotated() else {
        return Err("malformed cell property".into());
    };
    let [key, value] = arguments.as_slice() else {
        return Err("malformed cell property".into());
    };
    if !label.is(InternalLabel::CellProperty) {
        return Err("malformed cell property".into());
    }
    let key = expect_cell_name(key).ok_or("malformed cell property key")?;
    let Some(builtin) = builtin_key(key) else {
        return Err(format!("unrecognized cell property {key:?}"));
    };
    let Term::Token { token, sort } = value.unannotated() else {
        return Err("malformed cell property value".into());
    };
    if !sort.is_frontend(FrontendSort::KString) {
        return Err("malformed cell property value".into());
    }
    let value = unquote(token)?;
    if value.is_empty() && builtin.parameter == KeyParameter::Required {
        return Err(format!("cell property {key:?} requires a value"));
    }
    if !value.is_empty() && builtin.parameter == KeyParameter::Forbidden {
        return Err(format!("cell property {key:?} does not accept a value"));
    }
    Ok((key.to_owned(), value))
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is not a sentence kind; only the listed variants are special here"
)]
fn expect_cell_name(term: &Term) -> Option<&str> {
    match term.unannotated() {
        Term::Token { token, sort } if sort.is_frontend(FrontendSort::CellName) => Some(token),
        _ => None,
    }
}

// Invariant: `output` holds, in order, the non-`Cells` terms of every entry of `terms` already consumed, and each recursive call receives the `arguments` of a nested `Cells` application, so the size of `terms` bounds the calls.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is not a sentence kind; only the listed variants are special here"
)]
fn flatten_cells<'a>(terms: &'a [Term], output: &mut Vec<&'a Term>) {
    for term in terms {
        match term.unannotated() {
            Term::Apply { label, arguments } if label.is(InternalLabel::Cells) => {
                flatten_cells(arguments, output);
            }
            _ => output.push(term),
        }
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is not a sentence kind; only the listed variants are special here"
)]
fn has_configuration_or_regular_variable(term: &Term) -> bool {
    let mut found = false;
    term.visit_preorder(&mut |term| match term {
        Term::Token { sort, .. } if sort.name == BuiltinSort::KConfigVar.k_name() => found = true,
        Term::Variable { .. } => found = true,
        _ => {}
    });
    found
}

/// A configuration variable whose initial value is read through the projection into the sort of
/// its nearest enclosing semantic cast, where that sort has no sort projection.
struct UnprojectableConfigurationVariable {
    variable: String,
    sort: Sort,
}

/// The initializer of a configuration leaf: every configuration variable is replaced by the
/// projection of its entry in the initial map into the sort of its nearest enclosing semantic
/// cast (`KItem` when there is none), after decoding its boxed K payload.
///
/// Fails for a variable cast to a sort without a sort projection: no K term has that sort, so
/// no value of the initial map can supply it.
fn leaf_initializer(term: &Term) -> Result<Term, UnprojectableConfigurationVariable> {
    // Invariant: `sort` is the sort of the nearest enclosing semantic cast of `term`, or `None` at the root, and each recursive call rebuilds a strict subterm of `term`, so the size of `term` bounds the calls.
    fn transform(
        term: &Term,
        sort: Option<&Sort>,
    ) -> Result<Term, UnprojectableConfigurationVariable> {
        let replaces_source_node = matches!(
            term.unannotated(),
            Term::Token { sort, .. } if sort.name == BuiltinSort::KConfigVar.k_name()
        );
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "Term is not a sentence kind; only the listed variants are special here"
        )]
        let transformed = match term.unannotated() {
            Term::Token {
                token,
                sort: token_sort,
            } if token_sort.name == BuiltinSort::KConfigVar.k_name() => {
                let project = sort
                    .cloned()
                    .unwrap_or_else(|| Sort::builtin(BuiltinSort::KItem));
                let Some(label) = Label::projection(&project) else {
                    return Err(UnprojectableConfigurationVariable {
                        variable: token.clone(),
                        sort: project,
                    });
                };
                Term::Apply {
                    label,
                    arguments: vec![Term::apply(
                        configuration_value::UNBOX_LABEL,
                        vec![Term::apply(
                            "Map:lookup",
                            vec![
                                init_variable(),
                                Term::Token {
                                    token: token.clone(),
                                    sort: token_sort.clone(),
                                },
                            ],
                        )],
                    )],
                }
            }
            Term::Apply { label, arguments } => {
                let next_sort = label.semantic_cast_sort();
                Term::Apply {
                    label: label.clone(),
                    arguments: arguments
                        .iter()
                        .map(|argument| transform(argument, next_sort.as_ref().or(sort)))
                        .collect::<Result<_, _>>()?,
                }
            }
            Term::Rewrite { left, right } => Term::Rewrite {
                left: Box::new(transform(left, sort)?),
                right: Box::new(transform(right, sort)?),
            },
            Term::As { pattern, alias } => Term::As {
                pattern: Box::new(transform(pattern, sort)?),
                alias: Box::new(transform(alias, sort)?),
            },
            Term::Sequence(items) => Term::Sequence(
                items
                    .iter()
                    .map(|item| transform(item, sort))
                    .collect::<Result<_, _>>()?,
            ),
            _ => term.unannotated().clone(),
        };
        if let Some(metadata) = term.metadata() {
            let mut metadata = metadata.clone();
            if replaces_source_node {
                metadata.production = None;
                // The replacement is a generated projection, not the source token/cast whose
                // inferred sort this metadata described. Let the projection production determine
                // its result sort during final sort-injection materialization.
                metadata.sort = None;
            }
            Ok(transformed.with_metadata(metadata))
        } else {
            Ok(transformed)
        }
    }
    transform(term, None)
}

fn optional_initializer(label: &str, has_variables: bool, properties: &Attributes) -> Term {
    if has_variables {
        Term::apply(label, vec![init_variable()])
    } else if properties.has(AttributeKey::Initial) {
        Term::apply(label, vec![])
    } else {
        Term::apply(InternalLabel::Cells.as_str(), vec![])
    }
}

fn initializer_production(label: &str, sort: Sort, takes_map: bool) -> Sentence {
    let items = if takes_map {
        vec![
            ProductionItem::Terminal(label.into()),
            ProductionItem::Terminal("(".into()),
            nonterminal("Map"),
            ProductionItem::Terminal(")".into()),
        ]
    } else {
        vec![ProductionItem::Terminal(label.into())]
    };
    let attributes = Attributes::from_pairs([
        (AttributeKey::Initializer, json!("")),
        (AttributeKey::Function, json!("")),
    ]);
    production(Some(label.into()), sort, items, attributes)
}

fn production(
    label: Option<String>,
    sort: Sort,
    items: Vec<ProductionItem>,
    attributes: Attributes,
) -> Sentence {
    Sentence::Production {
        label: label.map(Label::new),
        parameters: vec![],
        sort,
        items,
        attributes,
    }
}

fn is_cell_production(sentence: &Sentence) -> bool {
    matches!(sentence, Sentence::Production { attributes, .. } if attributes.has(AttributeKey::Cell))
}

/// `syntax Sort ::= items`, as a production is written.
fn production_text(sort: &Sort, items: &[ProductionItem]) -> String {
    let items = items
        .iter()
        .map(|item| match item {
            ProductionItem::NonTerminal { sort, name: None } => sort.to_string(),
            ProductionItem::NonTerminal {
                sort,
                name: Some(name),
            } => format!("{name}:{sort}"),
            ProductionItem::Terminal(value) => crate::kast::string::quote(value),
            ProductionItem::RegexTerminal { regex, .. } => {
                format!("r{}", crate::kast::string::quote(regex))
            }
        })
        .collect::<Vec<_>>()
        .join(" ");
    format!("syntax {sort} ::= {items}")
}

fn cell_items(name: &str, children: &[Sort]) -> Vec<ProductionItem> {
    std::iter::once(ProductionItem::Terminal(format!("<{name}>")))
        .chain(children.iter().cloned().map(nonterminal_sort))
        .chain(std::iter::once(ProductionItem::Terminal(format!(
            "</{name}>"
        ))))
        .collect()
}

fn cell_format(children: usize) -> String {
    let mut format = String::from("%1%i");
    for index in 2..2 + children {
        format.push_str(&format!("%n%{index}"));
    }
    format.push_str(&format!("%d%n%{}", children + 2));
    format
}

fn incomplete_cell(label: &str, child: Term) -> Term {
    incomplete_cell_with_dots(label, child, false, false)
}

fn incomplete_cell_with_dots(label: &str, child: Term, open_left: bool, open_right: bool) -> Term {
    Term::apply(
        label,
        vec![
            Term::apply(
                if open_left {
                    InternalLabel::Dots
                } else {
                    InternalLabel::NoDots
                }
                .as_str(),
                vec![],
            ),
            child,
            Term::apply(
                if open_right {
                    InternalLabel::Dots
                } else {
                    InternalLabel::NoDots
                }
                .as_str(),
                vec![],
            ),
        ],
    )
}

fn init_variable() -> Term {
    Term::Variable {
        name: "Init".into(),
        sort: Some(Sort::builtin(BuiltinSort::Map)),
    }
}

fn truth() -> Term {
    Term::Token {
        token: "true".into(),
        sort: Sort::builtin(BuiltinSort::Bool),
    }
}

/// The sort of the collection that holds the instances of a `multiplicity="*"` cell of sort
/// `cell_sort` with collection type `collection_type` (`Bag`, `Set`, `List` or `Map`): the sort
/// the cell's parent holds it at.
fn collection_sort_of(cell_sort: &Sort, collection_type: &str) -> Sort {
    Sort::new(format!("{}{collection_type}", cell_sort.name))
}

/// The collection type of a `multiplicity="*"` cell whose declaration writes none.
const DEFAULT_COLLECTION_TYPE: &str = "Bag";

fn init_label(sort: &Sort) -> String {
    format!("init{sort}")
}

pub fn cell_sort_name(cell_name: &str) -> String {
    let mut output = String::new();
    let mut uppercase = true;
    for character in cell_name.chars() {
        if character == '-' {
            uppercase = true;
        } else if uppercase {
            output.extend(character.to_uppercase());
            uppercase = false;
        } else {
            output.push(character);
        }
    }
    output.push_str("Cell");
    output
}

/// A `cell` production read as one cell of a configuration.
struct CellProduction<'a> {
    name: String,
    label: &'a Label,
    /// The sort of the production, the cell sort.
    sort: Sort,
    multiplicity: CellMultiplicity,
    /// The sort of the argument of the parent's production that holds the cell: the cell sort,
    /// or for a `*` cell the collection sort.
    position_sort: Sort,
    /// The sorts of the production's non-terminals, in order.
    child_sorts: Vec<Sort>,
    attributes: &'a Attributes,
}

impl<'a> CellProduction<'a> {
    /// `sentence` as a cell, unless it is no `cell` production, is marked `internal` (and so
    /// left out of the cell model compilation builds), or states a multiplicity other than `1`,
    /// `?` and `*`, which no configuration declaration generates.
    fn of(sentence: &'a Sentence) -> Option<Self> {
        let Sentence::Production {
            label: Some(label),
            sort,
            items,
            attributes,
            ..
        } = sentence
        else {
            return None;
        };
        if !attributes.has(AttributeKey::Cell) || attributes.has(AttributeKey::Internal) {
            return None;
        }
        let multiplicity =
            CellMultiplicity::from_attribute(attributes.string(AttributeKey::Multiplicity))?;
        let name = attributes.string(AttributeKey::CellName).map_or_else(
            || {
                let name = label.name.as_str();
                name.strip_prefix('<')
                    .and_then(|name| name.strip_suffix('>'))
                    .unwrap_or(name)
                    .to_owned()
            },
            str::to_owned,
        );
        let position_sort = if multiplicity == CellMultiplicity::Star {
            collection_sort_of(
                sort,
                attributes
                    .string(AttributeKey::Type)
                    .unwrap_or(DEFAULT_COLLECTION_TYPE),
            )
        } else {
            sort.clone()
        };
        let child_sorts = items
            .iter()
            .filter_map(|item| match item {
                ProductionItem::NonTerminal { sort, .. } => Some(sort.clone()),
                ProductionItem::Terminal(_) | ProductionItem::RegexTerminal { .. } => None,
            })
            .collect();
        Some(Self {
            name,
            label,
            sort: sort.clone(),
            multiplicity,
            position_sort,
            child_sorts,
            attributes,
        })
    }
}

/// One cell of a configuration, read from its `cell` production ([`declared_cells`]).
///
/// The KORE names are the ones compilation gives the production's symbol and sorts, so a
/// configuration in a compiled definition's terms is read with them: the arguments of a cell's
/// application are the production's non-terminals, in order, and a child cell sits at the
/// argument of its [`position_kore_sort`](Self::position_kore_sort).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredCell {
    /// The cell's name, `w` for `<w>`.
    pub name: String,
    /// The KORE symbol of the cell's production (`Lbl'-LT-'w'-GT-'`).
    pub kore_symbol: String,
    /// The KORE sort of the argument of the parent's application that holds this cell: the cell
    /// sort (`SortWCell{}`) for multiplicity `1` and `?`, and the collection sort
    /// (`SortThreadCellMap{}`) for `*`.
    pub position_kore_sort: KoreSort,
    pub multiplicity: CellMultiplicity,
    /// Whether the declaration writes `unobservable`: the cell holds state no use of the
    /// definition may observe.
    pub unobservable: bool,
    /// The KORE sorts of the production's non-terminals, in order: the argument sorts of
    /// [`kore_symbol`](Self::kore_symbol), so a child's argument index is its index here.
    pub child_kore_sorts: Vec<KoreSort>,
}

/// Every cell of `module`'s view, one per `cell` production in sentence order: what a
/// configuration declaration states about each cell, for the tools that read configurations.
///
/// A production marked `internal` is left out, as it is of the cell model compilation builds,
/// and so is one whose `multiplicity` states none of `1`, `?` and `*`, which no configuration
/// declaration generates; a label seen before is read once. One pass over the view's sentences.
///
/// Expanding a configuration declares its top cell `<generatedTop>`, whose children are the
/// configuration's top-level cells. Compilation then adds the counter cell `<generatedCounter>`
/// as the top cell's last child, so in a loaded definition's view the top cell's
/// [`child_kore_sorts`](DeclaredCell::child_kore_sorts) lack that last argument of its compiled
/// symbol, and in the compiled execution definition's view they have it.
pub fn declared_cells(definition: &ResolvedDefinition, module: ModuleId) -> Vec<DeclaredCell> {
    let mut seen = BTreeSet::new();
    let mut cells = Vec::new();
    for cell in definition
        .sentences(module)
        .into_iter()
        .filter_map(CellProduction::of)
    {
        if !seen.insert(cell.label.name.clone()) {
            continue;
        }
        cells.push(DeclaredCell {
            kore_symbol: encode_kore_label(cell.label).name,
            position_kore_sort: encode_kore_sort(&cell.position_sort),
            multiplicity: cell.multiplicity,
            unobservable: cell.attributes.has(AttributeKey::Unobservable),
            child_kore_sorts: cell.child_sorts.iter().map(encode_kore_sort).collect(),
            name: cell.name,
        });
    }
    cells
}

fn cell_name_token(name: &str) -> Term {
    Term::Token {
        token: name.into(),
        sort: Sort::frontend(FrontendSort::CellName),
    }
}

fn nonterminal(name: &str) -> ProductionItem {
    nonterminal_sort(Sort::new(name))
}

fn nonterminal_sort(sort: Sort) -> ProductionItem {
    ProductionItem::NonTerminal { sort, name: None }
}

fn merge_attributes(base: &Attributes, overlay: &Attributes) -> Attributes {
    let mut entries = base.semantic_entries().clone();
    entries.extend(
        overlay
            .semantic_entries()
            .iter()
            .map(|(key, value)| (key.clone(), value.clone())),
    );
    let mut attributes = Attributes::new(entries);
    attributes.inherit_origin(base);
    attributes.inherit_origin(overlay);
    attributes.union_input_addresses(base);
    attributes.union_input_addresses(overlay);
    attributes
}

fn sort_value(sort: &Sort) -> Value {
    json!({
        "node": "KSort",
        "name": sort.name,
        "params": sort.parameters.iter().map(sort_value).collect::<Vec<_>>(),
    })
}

#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests {
    use indoc::indoc;

    use super::*;
    use crate::definition::ProductionItem;

    fn parsed(source: &str) -> Definition {
        let parsed = crate::outer::parse("configuration.k", source).unwrap();
        let lowered = crate::outer::lower(&parsed, "MAIN").unwrap();
        crate::inner::resolve_configuration_bubbles(&lowered).unwrap()
    }

    fn cell_content_sort(definition: &Definition, cell: &str) -> Sort {
        definition
            .main_module()
            .unwrap()
            .local_sentences
            .iter()
            .find_map(|sentence| match &**sentence {
                Sentence::Production {
                    label: Some(label),
                    items,
                    ..
                } if label.name == cell => items.iter().find_map(|item| match item {
                    ProductionItem::NonTerminal { sort, .. } => Some(sort.clone()),
                    _ => None,
                }),
                _ => None,
            })
            .expect("generated cell production")
    }

    /// Rebuilds `term` with every `#SemanticCastTo{from}` label replaced by a cast to `to`.
    fn recast(term: &Term, from: &Sort, to: &Sort) -> Term {
        match term.unannotated() {
            Term::Apply { label, arguments } => Term::Apply {
                label: if label.semantic_cast_sort().as_ref() == Some(from) {
                    Label::semantic_cast(to)
                } else {
                    label.clone()
                },
                arguments: arguments
                    .iter()
                    .map(|argument| recast(argument, from, to))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    /// Rebuilds `term` with the sort parameters of every `name` label replaced by `parameters`.
    fn with_label_parameters(term: &Term, name: &str, parameters: &[Sort]) -> Term {
        match term.unannotated() {
            Term::Apply { label, arguments } => Term::Apply {
                label: if label.name == name {
                    Label {
                        parameters: parameters.to_vec(),
                        ..label.clone()
                    }
                } else {
                    label.clone()
                },
                arguments: arguments
                    .iter()
                    .map(|argument| with_label_parameters(argument, name, parameters))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    /// Expansion identifies a cell wrapper by its label name and replaces the configuration with
    /// generated sentences, so a caller's `#configCell{Nat}` would vanish from the expanded
    /// definition; the public entry rejects it on the caller's configuration sentence instead.
    #[test]
    fn a_written_label_parameter_on_a_configuration_is_rejected_before_expansion() {
        let definition = parsed(indoc! {r#"
            module MAIN
              syntax Nat ::= r"[0-9]+" [token]
              configuration <top> <k> $PGM:Nat </k> <count> 0 </count> </top>
            endmodule
        "#});
        expand_configurations_with_diagnostics(&definition)
            .expect("the configuration as written expands");

        let nat = Sort::new("Nat");
        let mut written = definition.clone();
        let module = written
            .modules
            .iter_mut()
            .find(|module| module.name == "MAIN")
            .unwrap();
        let index = module
            .local_sentences
            .iter()
            .position(|sentence| matches!(&**sentence, Sentence::Configuration { .. }))
            .unwrap();
        let Sentence::Configuration { body, .. } =
            crate::definition::sentence_mut(&mut module.local_sentences[index])
        else {
            unreachable!()
        };
        let rewritten = with_label_parameters(body, "#configCell", std::slice::from_ref(&nat));
        assert_ne!(
            *body, rewritten,
            "the configuration has a #configCell label"
        );
        *body = rewritten;

        let error = expand_configurations_with_diagnostics(&written)
            .expect_err("a written label parameter on a configuration is rejected");
        let ConfigurationError::LabelParameters(rejected) = &error else {
            panic!("{error}")
        };
        assert_eq!(
            (
                rejected.module.as_str(),
                rejected.sentence,
                rejected.label.as_str(),
                rejected.parameters.as_slice()
            ),
            ("MAIN", index, "#configCell", std::slice::from_ref(&nat)),
            "{error}"
        );
    }

    fn configuration_location(definition: &Definition) -> Option<crate::definition::Location> {
        definition
            .main_module()
            .unwrap()
            .local_sentences
            .iter()
            .find_map(|sentence| match &**sentence {
                Sentence::Configuration { attributes, .. } => Some(attributes.location()),
                _ => None,
            })
            .expect("the module has a configuration")
    }

    fn mentions_label(definition: &Definition, name: &str) -> bool {
        let mut found = false;
        for module in &definition.modules {
            for sentence in &module.local_sentences {
                if let Sentence::Rule { body, .. } = &**sentence {
                    body.visit_preorder(&mut |term| {
                        found |= matches!(term, Term::Apply { label, .. } if label.name == name);
                    });
                }
            }
        }
        found
    }

    /// A configuration variable is initialized through the projection into the sort it is cast
    /// to; Bag has no K terms and so no projection.
    /// The explicit subsort lets a configuration variable occupy Bag in the grammar; expansion
    /// reports the missing projection at the configuration instead of naming a projection that
    /// compilation never declares.
    #[test]
    fn a_configuration_variable_cast_to_a_sort_without_a_projection_is_rejected() {
        let definition = parsed(indoc! {r#"
            module MAIN
              syntax KConfigVar
              syntax Bag ::= KConfigVar
              configuration <k> $PGM:Bag </k>
            endmodule
        "#});
        let resolved = crate::definition::ResolvedDefinition::resolve(&definition).unwrap();
        let diagnostics = crate::definition::checks::check_outer_modules(&resolved);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
        let error = expand_configurations(&definition)
            .expect_err("a configuration variable cast to `Bag` has no initial value");
        let ConfigurationError::Invalid {
            module,
            location,
            message,
            ..
        } = &error
        else {
            panic!("{error}")
        };
        assert_eq!(module, "MAIN");
        assert!(location.is_some(), "{error}");
        assert_eq!(*location, configuration_location(&definition), "{error}");
        assert!(
            message.contains("`$PGM`") && message.contains("sort `Bag`"),
            "{message}"
        );

        let control = parsed(indoc! {r#"
            module MAIN
              syntax Foo ::= "foo"
              configuration <k> $PGM:Foo </k>
            endmodule
        "#});
        let expanded = expand_configurations(&control).expect("`$PGM:Foo` expands");
        assert!(mentions_label(&expanded, "project:Foo"));
    }

    #[test]
    fn configuration_cast_to_a_parametric_sort_resolves_to_the_parametric_sort() {
        // The configuration grammar offers casts to nullary sorts only, so the cast is
        // retargeted after parsing: the reader, not the grammar, is under test.
        let mut definition = parsed(indoc! {r#"
            module MAIN
              syntax Val
              configuration <k> .K </k> <cell> $PGM:Val </cell>
            endmodule
        "#});
        let parametric = Sort::with_parameters("MInt", vec![Sort::new("8")]);
        let module = definition
            .modules
            .iter_mut()
            .find(|module| module.name == "MAIN")
            .unwrap();
        for sentence in &mut module.local_sentences {
            if let Sentence::Configuration { body, .. } = crate::definition::sentence_mut(sentence)
            {
                *body = recast(body, &Sort::new("Val"), &parametric);
            }
        }
        let expanded = expand_configurations(&definition).unwrap();
        assert_eq!(cell_content_sort(&expanded, "<cell>"), parametric);
    }

    /// Every generated initializer rule `init<C>(..) => RHS` takes `Init` exactly when `RHS`
    /// reads it: an unused parameter or an unbound variable would both be wrong.
    fn assert_initializers_take_init_exactly_when_read(definition: &Definition) {
        let expanded = expand_configurations(definition).unwrap();
        let init = init_variable();
        let mut rules = 0;
        for module in &expanded.modules {
            for sentence in &module.local_sentences {
                let Sentence::Rule {
                    body, attributes, ..
                } = &**sentence
                else {
                    continue;
                };
                if !attributes.has(AttributeKey::Initializer) {
                    continue;
                }
                let Term::Rewrite { left, right } = body.unannotated() else {
                    panic!("initializer body is not a rewrite: {body:?}");
                };
                let Term::Apply { label, arguments } = left.unannotated() else {
                    panic!("initializer left side is not an application: {left:?}");
                };
                let mut reads = false;
                right.visit_preorder(&mut |term| reads |= *term == init);
                assert_eq!(
                    !arguments.is_empty(),
                    reads,
                    "{} in {}: takes Init = {}, reads Init = {reads}",
                    label.name,
                    module.name,
                    !arguments.is_empty()
                );
                rules += 1;
            }
        }
        assert!(rules > 0, "no initializer rules were generated");
    }

    #[test]
    fn initializers_take_init_exactly_when_their_right_side_reads_it() {
        for source in [
            indoc! {r#"
                module MAIN
                  syntax Int ::= r"[0-9]+" [token]
                  configuration <top> <k> $PGM:Int </k> <env> 0 </env> </top>
                endmodule
            "#},
            indoc! {r#"
                module MAIN
                  syntax Int ::= r"[0-9]+" [token]
                  configuration <top> <outer> <inner> $X:Int </inner> </outer> <plain> 0 </plain> </top>
                endmodule
            "#},
            indoc! {r#"
                module MAIN
                  syntax Int ::= r"[0-9]+" [token]
                  configuration <top> <items> <item multiplicity="*" type="Map"> <key> 0 </key> </item> </items> </top>
                endmodule
            "#},
            indoc! {r#"
                module BASE
                  syntax Int ::= r"[0-9]+" [token]
                  configuration <a> $A:Int </a> <b> 0 </b>
                endmodule
                module MAIN
                  imports BASE
                  configuration <top> <a/> <b/> </top> <other> <b/> <a/> </other> <none> <b/> </none>
                endmodule
            "#},
        ] {
            assert_initializers_take_init_exactly_when_read(&parsed(source));
        }
    }
}
