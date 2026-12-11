mod annotation;
mod patterns;
mod sentence;
mod term;
mod token;

use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fmt,
};

use krs_diagnostic::{Diagnostic, Location, ToDiagnostic, codes};
use krs_ir::{
    ByteRange, FixedCell, FixedCellContent, GroupAssociativity, ProductionGroupId, SentenceKind,
    SourceMapKey, StableText,
};
use krs_ir_levels::{
    DefinitionIr, DefinitionModule, DefinitionSentence, DefinitionSortRef, ModuleRole,
    ProductionSentence, SymbolId,
    k_surface::{self, DefinitionIndex, ImportPolicy, VariableNaming, builtin_imports},
};

use crate::{
    LoweredDefinition, SourceMap, SymbolMap,
    sidecar::{GeneratedRanges, SidecarError},
};
use annotation::{HeaderArtifact, header};
pub(crate) use annotation::reachable_symbols;
pub use annotation::{SentenceSource, SentenceSources};
pub use patterns::{
    EmittedPattern, EmittedPatternStep, PatternSource, PatternVariable, emit_patterns,
};
use sentence::emit_sentence;
pub(crate) use sentence::k_label_name;
use term::Rendered;
use token::TokenLexicon;

/// Generated artifact holding the claim-free semantics.
pub use crate::artifacts::DEFINITION_ARTIFACT;

/// Generated artifact holding the claims, present only when a claim exists.
pub use crate::artifacts::SPEC_ARTIFACT;

/// Canonical K source and its deterministic shared sidecars.
///
/// Claims are proof obligations, which K accepts only outside an executable
/// definition, so they are rendered into a separate specification module that
/// `requires` the semantics and imports its main module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedK {
    source: String,
    spec: Option<EmittedSpec>,
    symbol_map: SymbolMap,
    source_map: SourceMap,
}

/// Canonical K specification: the author spec modules (KF-041), then the
/// generated `<MAIN>-SPEC` holding the loose claims.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedSpec {
    source: String,
    modules: Vec<String>,
    generated: Option<String>,
}

impl EmittedSpec {
    /// Returns canonical parseable `.k` source with one trailing newline.
    #[must_use]
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Returns every specification module name in emitted order: author spec
    /// modules in import order, then the generated module.
    #[must_use]
    pub fn modules(&self) -> &[String] {
        &self.modules
    }

    /// Returns the generated module holding the loose claims, the main module
    /// suffixed `-SPEC`, when a claim outside every spec module exists.
    #[must_use]
    pub fn generated_module(&self) -> Option<&str> {
        self.generated.as_deref()
    }
}

impl EmittedK {
    /// Returns canonical parseable claim-free `.k` source with one trailing newline.
    #[must_use]
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Returns the claims-only specification, or `None` when no claim exists.
    #[must_use]
    pub const fn spec(&self) -> Option<&EmittedSpec> {
        self.spec.as_ref()
    }

    /// Returns the symbol sidecar shared with non-source adapters.
    #[must_use]
    pub const fn symbol_map(&self) -> &SymbolMap {
        &self.symbol_map
    }

    /// Returns the source sidecar augmented with exact generated ranges.
    #[must_use]
    pub const fn source_map(&self) -> &SourceMap {
        &self.source_map
    }
}

/// Typed canonical-source emission failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EmitError {
    /// The checked Definition IR contains a source-level node that canonical-source emission does not support.
    UnsupportedShape {
        /// Structural node family.
        node: &'static str,
        /// Deterministic explanatory detail.
        detail: String,
    },
    /// A Definition symbol reference was absent or had the wrong role.
    InvalidReference(String),
    /// Two rendered nodes attempted to own one generated source range.
    DuplicateGeneratedRange(SourceMapKey),
    /// A shared sidecar invariant failed.
    InvalidSidecar(String),
    /// A binder of a `k::patterns!` clause is not one variable of every part that names it
    /// (FB-49): an author's mistake, at the binder's occurrence.
    PatternBinder {
        /// The occurrence the refusal names.
        key: SourceMapKey,
        /// The complete reason.
        reason: String,
    },
}

impl ToDiagnostic for EmitError {
    fn to_diagnostic(&self) -> Diagnostic {
        let code = match self {
            Self::UnsupportedShape { .. } => codes::emit::UNSUPPORTED_SHAPE,
            Self::InvalidReference(_) => codes::emit::INVALID_REFERENCE,
            Self::DuplicateGeneratedRange(_) => codes::emit::DUPLICATE_GENERATED_RANGE,
            Self::InvalidSidecar(_) => codes::emit::INVALID_SIDECAR,
            Self::PatternBinder { .. } => codes::analysis::PATTERN_BINDER,
        };
        Diagnostic::error(
            code,
            self.to_string(),
            match self {
                Self::DuplicateGeneratedRange(key) | Self::PatternBinder { key, .. } => {
                    Location::Definition(key.clone())
                }
                _ => Location::None,
            },
        )
    }
}

impl fmt::Display for EmitError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedShape { node, detail } => {
                write!(formatter, "unsupported source {node} shape: {detail}")
            }
            Self::InvalidReference(detail) => formatter.write_str(detail),
            Self::DuplicateGeneratedRange(key) => write!(
                formatter,
                "duplicate generated range for source-map key {}",
                key.as_str()
            ),
            Self::InvalidSidecar(detail) => write!(formatter, "invalid emitted sidecar: {detail}"),
            Self::PatternBinder { reason, .. } => formatter.write_str(reason),
        }
    }
}

impl Error for EmitError {}

impl From<SidecarError> for EmitError {
    fn from(value: SidecarError) -> Self {
        Self::InvalidSidecar(value.to_string())
    }
}

/// Rendered `.k` artifacts produced solely from Definition IR and its source map
/// ([`emit_k_from_parts`]), without needing [`LoweredDefinition`]'s symbol map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedKParts {
    /// Rendered `definition.k` source text.
    pub source: String,
    /// Rendered `spec.k` source text and module list, when the definition has claims.
    pub spec: Option<EmittedSpec>,
    /// Source map enriched with generated byte ranges for `definition.k` and `spec.k`.
    pub source_map: SourceMap,
}

/// Structurally renders one Definition IR and its source map as canonical `.k` source, without
/// requiring [`LoweredDefinition`]'s symbol map.
///
/// # Errors
///
/// Returns [`EmitError`] for an unsupported source shape, invalid reference,
/// duplicate range, or sidecar invariant failure.
pub fn emit_k_from_parts(
    definition: &DefinitionIr,
    source_map: &SourceMap,
) -> Result<EmittedKParts, EmitError> {
    let context = EmitContext::new(definition);
    let sources = SentenceSources::new(definition);
    let mut writer = Writer::default();
    let mut claims = Vec::new();
    emit_definition_modules(definition, &context, &sources, &mut writer, &mut claims)?;
    let mut spec_writer = Writer::default();
    let author_modules = spec_modules_in_import_order(definition);
    let mut spec_modules = Vec::new();
    // The generated spec module imports what its claims' predicates need
    // (KF-039): K's ML-SYNTAX and, beside maps, MAP-SYMBOLIC.
    let generated_imports = generated_spec_imports(definition, &claims);
    if !claims.is_empty() || !author_modules.is_empty() {
        spec_writer.push("requires \"");
        spec_writer.push(DEFINITION_ARTIFACT);
        spec_writer.push("\"\n");
        // MAP-SYMBOLIC is in `domains.md`, which a definition that imports
        // only MAP does not load for `kprove`
        // (upstream k/map-symbolic-not-loaded-for-kprove).
        let map_symbolic = generated_imports.contains(&k_surface::MAP_SYMBOLIC_MODULE)
            || author_modules.iter().any(|module| {
                builtin_imports(module, ImportPolicy::SourceText.for_module(module))
                    .contains(&k_surface::MAP_SYMBOLIC_MODULE)
            });
        if map_symbolic {
            spec_writer.push("requires \"domains.md\"\n");
        }
    }
    for module in author_modules {
        let spec_context = EmitContext::new(definition).for_spec_module(definition, module);
        spec_writer.push("\n");
        emit_module(module, &spec_context, &sources, &mut spec_writer, None)?;
        spec_modules.push(module.id().as_str().to_owned());
    }
    let generated = if claims.is_empty() {
        None
    } else {
        let main = definition.main_module().as_str();
        let module = format!("{main}-SPEC");
        if definition
            .modules()
            .iter()
            .any(|candidate| candidate.id().as_str() == module)
        {
            return Err(EmitError::UnsupportedShape {
                node: "module",
                detail: format!("module {module:?} collides with the generated claims module"),
            });
        }
        spec_writer.push("\nmodule ");
        spec_writer.push(&module);
        spec_writer.push("\n  imports ");
        spec_writer.push(main);
        for import in &generated_imports {
            spec_writer.push("\n  imports ");
            spec_writer.push(import);
        }
        spec_writer.push("\n\n");
        for claim in claims {
            spec_writer.push_source(claim, &sources);
            emit_sentence(claim, &context, &mut spec_writer)?;
        }
        spec_writer.push("endmodule\n");
        spec_modules.push(module.clone());
        Some(module)
    };
    spec_writer.prepend_header(HeaderArtifact::Spec)?;
    let source_map = source_map.clone().with_generated_ranges(&[
        (DEFINITION_ARTIFACT, &writer.source, &writer.ranges),
        (SPEC_ARTIFACT, &spec_writer.source, &spec_writer.ranges),
    ])?;
    Ok(EmittedKParts {
        source: writer.source,
        spec: (!spec_modules.is_empty()).then_some(EmittedSpec {
            source: spec_writer.source,
            modules: spec_modules,
            generated,
        }),
        source_map,
    })
}

/// Structurally renders one lowered Definition IR as canonical `.k` source.
///
/// This function performs no semantic repair or frontend checking. Every term
/// is rendered from Definition IR structure, and unsupported shapes fail.
///
/// # Errors
///
/// Returns [`EmitError`] for an unsupported source shape, invalid reference,
/// duplicate range, or sidecar invariant failure.
pub fn emit_k(lowered: &LoweredDefinition) -> Result<EmittedK, EmitError> {
    let parts = emit_k_from_parts(lowered.definition(), lowered.source_map())?;
    Ok(EmittedK {
        source: parts.source,
        spec: parts.spec,
        symbol_map: lowered.symbol_map().clone(),
        source_map: parts.source_map,
    })
}

/// Writes `definition.k`: every module but the spec modules, each package's program-syntax
/// module before the semantics module that imports it, as in the K tutorials' `IMP-SYNTAX`/`IMP`
/// pairs, under the header; the modules' claims are moved to `claims`.
fn emit_definition_modules<'a>(
    definition: &'a DefinitionIr,
    context: &EmitContext<'_>,
    sources: &SentenceSources<'_>,
    writer: &mut Writer,
    claims: &mut Vec<&'a DefinitionSentence>,
) -> Result<(), EmitError> {
    let mut modules = definition
        .modules()
        .iter()
        .filter(|module| !module.is_spec())
        .collect::<Vec<_>>();
    modules.sort_by_key(|module| {
        let name = module.id().as_str();
        match module.role() {
            ModuleRole::ProgramSyntax => (
                name.strip_suffix(crate::partition::PROGRAM_SYNTAX_SUFFIX)
                    .unwrap_or(name),
                0,
            ),
            ModuleRole::Semantics | ModuleRole::Spec => (name, 1),
        }
    });
    for (index, module) in modules.into_iter().enumerate() {
        if index != 0 {
            writer.push("\n");
        }
        emit_module(module, context, sources, writer, Some(claims))?;
    }
    if !writer.source.ends_with('\n') {
        writer.push("\n");
    }
    writer.prepend_header(HeaderArtifact::Definition)
}

/// The author spec modules (KF-041), each after every spec module it imports,
/// otherwise by name.
#[must_use]
pub fn spec_modules_in_import_order(definition: &DefinitionIr) -> Vec<&DefinitionModule> {
    let mut pending = definition
        .modules()
        .iter()
        .filter(|module| module.is_spec())
        .collect::<Vec<_>>();
    pending.sort_by(|left, right| left.id().cmp(right.id()));
    let mut ordered: Vec<&DefinitionModule> = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        let position = pending
            .iter()
            .position(|module| {
                module
                    .imports()
                    .iter()
                    .all(|import| !pending.iter().any(|other| other.id() == import))
            })
            // An import cycle is rejected before lowering; never loop.
            .unwrap_or(0);
        ordered.push(pending.remove(position));
    }
    ordered
}

struct EmitContext<'a> {
    index: DefinitionIndex<'a>,
    group_relations: GroupRelations,
    naming: VariableNaming,
    lexicon: TokenLexicon,
    /// In an author spec module (KF-041), the `Id` tokens its grammar lexes,
    /// which print bare.
    spec_identifiers: Option<crate::spec_tokens::IdLexicon>,
    /// Whether a literal that is a constant's whole value names the constant in a K comment
    /// (FB52); a `k::patterns!` part's text carries none, since kink reads it as rule content.
    constant_markers: bool,
    /// The cell that is the whole configuration, where it is one of the definition's own cells
    /// ([`krs_ir_levels::k_surface::configuration_root`]); `None` for the generated top cell.
    configuration_root: Option<&'a str>,
}

impl<'a> EmitContext<'a> {
    fn new(definition: &'a DefinitionIr) -> Self {
        let index = DefinitionIndex::new(definition);
        let mut group_relations = GroupRelations::default();
        for sentence in definition
            .modules()
            .iter()
            .flat_map(DefinitionModule::sentences)
        {
            group_relations.add(sentence);
        }
        Self {
            index,
            group_relations: group_relations.closed(),
            naming: VariableNaming::new(definition),
            lexicon: TokenLexicon::new(definition),
            spec_identifiers: None,
            constant_markers: true,
            configuration_root: krs_ir_levels::k_surface::definition_configuration(definition)
                .and_then(krs_ir_levels::k_surface::configuration_root),
        }
    }

    /// The K sort of the whole configuration, the argument of a declared end's function.
    fn configuration_sort(&self) -> String {
        self.configuration_root.map_or_else(
            || krs_ir_levels::k_surface::GENERATED_TOP_CELL_SORT.to_owned(),
            krs_ir_levels::k_surface::cell_sort_name,
        )
    }

    /// The context of one author spec module: identifiers that a token
    /// production the module sees lexes print bare, as upstream specs write
    /// `$n`.
    fn for_spec_module(mut self, definition: &DefinitionIr, module: &DefinitionModule) -> Self {
        let mut seen = BTreeSet::new();
        let mut pending = vec![module.id()];
        let mut visible = Vec::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(module) = definition.modules().iter().find(|module| module.id() == id) {
                visible.push(module);
                pending.extend(module.imports());
            }
        }
        // K's private syntax is visible only in its own module, so an
        // imported private token production lexes nothing here.
        self.spec_identifiers = Some(crate::spec_tokens::IdLexicon::new(
            visible
                .into_iter()
                .flat_map(|seen| {
                    let own = seen.id() == module.id();
                    seen.sentences().iter().map(move |sentence| (own, sentence))
                })
                .filter_map(|(own, sentence)| match sentence {
                    DefinitionSentence::Production(production)
                        if production.result_sort()
                            == &DefinitionSortRef::Builtin(krs_ir::BuiltinSort::Id)
                            && production.attributes().iter().any(|attribute| {
                                matches!(attribute, krs_ir::ProductionAttribute::Token { .. })
                            })
                            && (own
                                || !production.attributes().iter().any(|attribute| {
                                    matches!(attribute, krs_ir::ProductionAttribute::Private { .. })
                                })) =>
                    {
                        Some(
                            production
                                .items()
                                .iter()
                                .map(krs_ir::GrammarProductionItem::kind),
                        )
                    }
                    _ => None,
                }),
        ));
        self
    }

    /// Spells a token bare when K's rule parser lexes that spelling back to the same token of the
    /// same sort, and as `#token("<value>","<Sort>")::<Sort>` otherwise: the `#token` term is
    /// of the rule parser's bottom sort, whose sort string the parse does not read, so the strict
    /// cast states the token's sort (see the `token` module).
    fn token(&self, value: &str, sort: &DefinitionSortRef) -> Result<String, EmitError> {
        if let DefinitionSortRef::Builtin(builtin) = sort
            && self.lexicon.is_bare(*builtin, value)
        {
            return Ok(value.to_owned());
        }
        if let DefinitionSortRef::Builtin(krs_ir::BuiltinSort::Id) = sort
            && self
                .spec_identifiers
                .as_ref()
                .is_some_and(|identifiers| identifiers.lexes(value))
        {
            return Ok(value.to_owned());
        }
        let sort = self.sort_name_ref(sort)?;
        match (token::token_literal(value), token::token_literal(&sort)) {
            (Some(value), Some(sort_literal)) => {
                Ok(format!("#token({value},{sort_literal})::{sort}"))
            }
            _ => Err(EmitError::UnsupportedShape {
                node: "token",
                detail: format!("{value:?} of sort {sort} has no exact `#token` spelling"),
            }),
        }
    }

    fn sort_name(&self, id: &SymbolId) -> Result<&str, EmitError> {
        self.index
            .sort_name(id)
            .ok_or_else(|| EmitError::InvalidReference(format!("missing source sort {id}")))
    }

    fn sort_name_ref(
        &self,
        sort: &DefinitionSortRef,
    ) -> Result<std::borrow::Cow<'_, str>, EmitError> {
        match sort {
            DefinitionSortRef::Declared(id) => self.sort_name(id).map(std::borrow::Cow::Borrowed),
            DefinitionSortRef::Builtin(sort) => Ok(std::borrow::Cow::Borrowed(sort.k_name())),
            DefinitionSortRef::CellCollection(id) => self
                .index
                .cell_collection_sort_name(id)
                .map(std::borrow::Cow::Owned)
                .ok_or_else(|| {
                    EmitError::InvalidReference(format!("missing source collection cell {id}"))
                }),
            DefinitionSortRef::Cell(id) | DefinitionSortRef::LeafCell(id) => self
                .index
                .cell_sort_name(id)
                .map(std::borrow::Cow::Owned)
                .ok_or_else(|| EmitError::InvalidReference(format!("missing source cell {id}"))),
            // A sort parameter is printed by name inside its production's
            // `syntax {S}` signature (KF-027).
            DefinitionSortRef::Parameter(name) => Ok(std::borrow::Cow::Owned(name.to_string())),
        }
    }

    fn production(&self, id: &SymbolId) -> Result<&ProductionSentence, EmitError> {
        self.index
            .production(id)
            .ok_or_else(|| EmitError::InvalidReference(format!("missing source production {id}")))
    }

    fn group_name(&self, id: &ProductionGroupId) -> Result<&str, EmitError> {
        self.index
            .group_name(id)
            .ok_or_else(|| EmitError::InvalidReference(format!("missing production group {id}")))
    }

    fn cell_name(&self, id: &SymbolId) -> Result<&str, EmitError> {
        self.index
            .cell_name(id)
            .ok_or_else(|| EmitError::InvalidReference(format!("missing fixed cell {id}")))
    }

    /// Where a sentence's clauses, whose cells are `cells`, are written: inside the cells of the
    /// instances they lie in, or at the top ([`DefinitionIndex::clause_layout`]).
    fn clause_layout<'c>(
        &self,
        cells: impl IntoIterator<Item = &'c SymbolId>,
    ) -> Result<krs_ir_levels::k_surface::ClauseLayout<'_>, EmitError> {
        self.index
            .clause_layout(cells)
            .map_err(|error| EmitError::UnsupportedShape {
                node: "sentence about one instance",
                detail: error.to_string(),
            })
    }

    /// The parent of a nested cell (KF-023: an exact or List collection
    /// entry is written inside its parent cell).
    fn parent_cell(&self, id: &SymbolId) -> Option<&SymbolId> {
        self.index.cell_parent(id)
    }

    fn context_alias_name(&self, id: &krs_ir::StableItemId) -> Result<&str, EmitError> {
        self.index
            .context_alias_name(id)
            .ok_or_else(|| EmitError::InvalidReference(format!("missing context alias {id}")))
    }

    fn group_relations(&self) -> &GroupRelations {
        &self.group_relations
    }
}

/// The production-group relations K's rule parser filters parses with
/// (`PriorityVisitor`): a child whose group binds looser than its parent's,
/// or that sits on the side its parent's associativity forbids, is rejected
/// there, so the emitter must parenthesize it.
#[derive(Debug, Default)]
struct GroupRelations {
    /// Every group that binds strictly looser than the key, transitively.
    looser: BTreeMap<ProductionGroupId, BTreeSet<ProductionGroupId>>,
    /// `(parent, child)` pairs from one `syntax left` or `syntax non-assoc`
    /// sentence: the child may not be the parent's rightmost argument.
    left: BTreeSet<(ProductionGroupId, ProductionGroupId)>,
    /// `(parent, child)` pairs from one `syntax right` or `syntax non-assoc`
    /// sentence: the child may not be the parent's leftmost argument.
    right: BTreeSet<(ProductionGroupId, ProductionGroupId)>,
    non_associative: BTreeSet<ProductionGroupId>,
}

impl GroupRelations {
    fn add(&mut self, sentence: &DefinitionSentence) {
        match sentence {
            DefinitionSentence::Precedence(precedence) => {
                for higher in precedence.higher() {
                    self.looser
                        .entry(higher.clone())
                        .or_default()
                        .extend(precedence.lower().iter().cloned());
                }
            }
            DefinitionSentence::Associativity(associativity) => {
                let groups = associativity.groups();
                let pairs = groups.iter().flat_map(|parent| {
                    groups
                        .iter()
                        .map(move |child| (parent.clone(), child.clone()))
                });
                match associativity.associativity() {
                    GroupAssociativity::Left => self.left.extend(pairs),
                    GroupAssociativity::Right => self.right.extend(pairs),
                    GroupAssociativity::NonAssociative => {
                        let pairs = pairs.collect::<Vec<_>>();
                        self.left.extend(pairs.iter().cloned());
                        self.right.extend(pairs);
                        self.non_associative.extend(groups.iter().cloned());
                    }
                }
            }
            _ => {}
        }
    }

    /// Closes the priority relation transitively, as K's `POSet` does.
    fn closed(mut self) -> Self {
        loop {
            let mut changed = false;
            let snapshot = self.looser.clone();
            for looser in self.looser.values_mut() {
                let reachable = looser
                    .iter()
                    .filter_map(|group| snapshot.get(group))
                    .flatten()
                    .cloned()
                    .collect::<Vec<_>>();
                for group in reachable {
                    changed |= looser.insert(group);
                }
            }
            if !changed {
                return self;
            }
        }
    }

    fn is_non_associative(&self, group: &ProductionGroupId) -> bool {
        self.non_associative.contains(group)
    }

    /// Whether `child` binds strictly looser than `parent`.
    fn binds_looser(&self, child: &ProductionGroupId, parent: &ProductionGroupId) -> bool {
        self.looser
            .get(parent)
            .is_some_and(|looser| looser.contains(child))
    }

    /// Whether K rejects `child` as `parent`'s rightmost argument.
    fn rejects_right_child(&self, parent: &ProductionGroupId, child: &ProductionGroupId) -> bool {
        self.left.contains(&(parent.clone(), child.clone()))
    }

    /// Whether K rejects `child` as `parent`'s leftmost argument.
    fn rejects_left_child(&self, parent: &ProductionGroupId, child: &ProductionGroupId) -> bool {
        self.right.contains(&(parent.clone(), child.clone()))
    }
}

/// One leaf configuration cell whose collection content declares its element
/// sorts (`env: Map<Id, Value>`), which K erases: the cell's name and the K
/// names of its collection sort and element sorts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredCellType {
    /// The cell's name (`env`, whose K label is `<env>`).
    pub cell: String,
    /// The K name of the collection sort: `Map`, `List` or `Set`.
    pub collection: &'static str,
    /// The K names of the element sorts: the key and the value of a map, the
    /// element of a list or a set.
    pub elements: Vec<String>,
}

impl DeclaredCellType {
    /// The declaration as KRS writes it (`env: Map<Id, Value>`).
    #[must_use]
    pub fn declaration(&self) -> String {
        format!(
            "{}: {}<{}>",
            self.cell,
            self.collection,
            self.elements.join(", ")
        )
    }
}

/// The declared element sorts of the definition's configuration cells, in
/// configuration order: every leaf cell whose content is a `Map`, `List` or
/// `Set` with element sorts that are not collections with element sorts of
/// their own, outside every repeated (`*`) or optional (`?`) cell.
///
/// # Errors
///
/// Returns [`EmitError::InvalidReference`] for a sort the definition does not
/// name.
pub fn declared_cell_types(
    lowered: &LoweredDefinition,
) -> Result<Vec<DeclaredCellType>, EmitError> {
    fn walk(
        cells: &[FixedCell<DefinitionSortRef, SymbolId>],
        context: &EmitContext<'_>,
        out: &mut Vec<DeclaredCellType>,
    ) -> Result<(), EmitError> {
        for cell in cells {
            if cell.multiplicity().is_some() {
                continue;
            }
            match cell.content() {
                FixedCellContent::Children { children } => walk(children, context, out)?,
                FixedCellContent::Term { sort, arguments } => {
                    let DefinitionSortRef::Builtin(builtin) = sort else {
                        continue;
                    };
                    let collection = builtin.k_name();
                    let arity = match collection {
                        "Map" => 2,
                        "List" | "Set" => 1,
                        _ => continue,
                    };
                    if arguments.len() != arity
                        || arguments
                            .iter()
                            .any(|argument| !argument.arguments.is_empty())
                    {
                        continue;
                    }
                    let elements = arguments
                        .iter()
                        .map(|argument| {
                            context
                                .sort_name_ref(&argument.sort)
                                .map(std::borrow::Cow::into_owned)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    out.push(DeclaredCellType {
                        cell: cell.name().to_owned(),
                        collection,
                        elements,
                    });
                }
            }
        }
        Ok(())
    }
    let definition = lowered.definition();
    let context = EmitContext::new(definition);
    let mut out = Vec::new();
    for sentence in definition
        .modules()
        .iter()
        .flat_map(DefinitionModule::sentences)
    {
        if let DefinitionSentence::Configuration(configuration) = sentence {
            walk(configuration.cells(), &context, &mut out)?;
        }
    }
    Ok(out)
}

/// Renders single Definition IR sentences of one definition as [`emit_k`] renders them in its
/// `definition.k`: with the definition's naming, index and lexicon.
pub(crate) struct SentenceRenderer<'a> {
    context: EmitContext<'a>,
}

/// One sentence rendered alone: its text from its indentation to its newline, as `emit_k` writes
/// it at the sentence's generated range, and the range of each node it renders within that text.
pub(crate) struct RenderedSentence {
    pub(crate) text: String,
    pub(crate) ranges: Vec<(SourceMapKey, std::ops::Range<usize>)>,
}

impl<'a> SentenceRenderer<'a> {
    /// The renderer of `definition`'s `definition.k` sentences.
    pub(crate) fn new(definition: &'a DefinitionIr) -> Self {
        Self {
            context: EmitContext::new(definition),
        }
    }

    /// Renders `sentence` alone.
    pub(crate) fn render(
        &self,
        sentence: &DefinitionSentence,
    ) -> Result<RenderedSentence, EmitError> {
        let mut writer = Writer::default();
        emit_sentence(sentence, &self.context, &mut writer)?;
        let whole = writer
            .ranges
            .get(sentence.origin().key())
            .copied()
            .ok_or_else(|| {
                EmitError::InvalidSidecar("a rendered sentence records its range".into())
            })?;
        let (start, end) = (whole.start(), whole.end());
        Ok(RenderedSentence {
            text: writer.source[start..end].to_owned(),
            ranges: writer
                .ranges
                .iter()
                .filter(|(_, range)| start <= range.start() && range.end() <= end)
                .map(|(key, range)| (key.clone(), range.start() - start..range.end() - start))
                .collect(),
        })
    }

    /// The K name `emit_k` writes for `sort`.
    pub(crate) fn sort_name(&self, sort: &DefinitionSortRef) -> Result<String, EmitError> {
        self.context
            .sort_name_ref(sort)
            .map(std::borrow::Cow::into_owned)
    }

    /// The K name `emit_k` writes for the fixed cell `cell`.
    pub(crate) fn cell_name(&self, cell: &SymbolId) -> Result<String, EmitError> {
        self.context.cell_name(cell).map(str::to_owned)
    }

    /// The variable naming of the definition's sentences.
    pub(crate) const fn naming(&self) -> &VariableNaming {
        &self.context.naming
    }
}

#[derive(Default)]
struct Writer {
    source: String,
    ranges: GeneratedRanges,
    /// The Cargo packages of the authored files of every module and sentence written.
    packages: BTreeSet<String>,
}

impl Writer {
    fn push(&mut self, text: &str) {
        self.source.push_str(text);
    }

    /// Records the package of `origin`'s authored file for the header.
    fn note_package(&mut self, origin: &krs_ir::NodeOrigin) {
        if let Some(krs_ir::OriginFrame::Ranged {
            kind: krs_ir::RangedOriginKind::Authored,
            range,
            ..
        }) = origin.origin().frames().first()
        {
            self.packages
                .insert(range.file.package().cargo_name().to_owned());
        }
    }

    /// Writes the `// KRS` line naming `sentence`'s Rust source, when it has one, and notes
    /// its package; the line precedes the capability lines and the sentence's recorded range.
    fn push_source(&mut self, sentence: &DefinitionSentence, sources: &SentenceSources<'_>) {
        self.note_package(sentence.origin());
        if let Some(source) = sources.source(sentence) {
            self.push("  ");
            self.push(&source.to_string());
            self.push("\n");
        }
    }

    /// Writes the [`header`] of `artifact` before everything written so far, shifting every
    /// recorded range.
    fn prepend_header(&mut self, artifact: HeaderArtifact) -> Result<(), EmitError> {
        let packages = self.packages.iter().map(String::as_str).collect::<Vec<_>>();
        let header = header(&packages, artifact);
        self.source.insert_str(0, &header);
        for range in self.ranges.values_mut() {
            *range = range
                .checked_shift(header.len())
                .ok_or(SidecarError::InvalidGeneratedRange)?;
        }
        Ok(())
    }

    fn record(&mut self, key: &SourceMapKey, start: usize, end: usize) -> Result<(), EmitError> {
        let range = ByteRange::new(start, end).map_err(|_| SidecarError::InvalidGeneratedRange)?;
        if self.ranges.insert(key.clone(), range).is_some() {
            return Err(EmitError::DuplicateGeneratedRange(key.clone()));
        }
        Ok(())
    }

    fn append_rendered(&mut self, rendered: Rendered) -> Result<(), EmitError> {
        let base = self.source.len();
        self.source.push_str(&rendered.text);
        for (key, start, end) in rendered.ranges {
            self.record(&key, base + start, base + end)?;
        }
        Ok(())
    }
}

/// Renders `module` without its claims, which are appended to `claims`.
/// Emits one module. With `claims`, the module's claims are moved there for
/// the generated `<MAIN>-SPEC`; a spec module keeps its own claims.
fn emit_module<'a>(
    module: &'a DefinitionModule,
    context: &EmitContext<'_>,
    sources: &SentenceSources<'_>,
    writer: &mut Writer,
    claims: Option<&mut Vec<&'a DefinitionSentence>>,
) -> Result<(), EmitError> {
    writer.note_package(module.origin());
    let module_start = writer.source.len();
    writer.push("module ");
    writer.push(module.id().as_str());
    writer.push("\n");
    let imports = definition_module_imports(module);
    for import in &imports {
        writer.push("  imports ");
        writer.push(import);
        writer.push("\n");
    }
    // A module's sentences never hold a `k::patterns!` part (`DefinitionModule::pattern_parts`).
    let mut sentences = module.sentences().iter().collect::<Vec<_>>();
    sentences.sort_by_key(|sentence| sentence_key(sentence));
    let sentences = match claims {
        Some(claims) => {
            let (module_claims, sentences): (Vec<_>, Vec<_>) = sentences
                .into_iter()
                .partition(|sentence| is_claim(sentence));
            claims.extend(module_claims);
            sentences
        }
        None => sentences,
    };
    if !imports.is_empty() && !sentences.is_empty() {
        writer.push("\n");
    }
    let mut previous_group = None;
    for sentence in sentences {
        let group = sentence_group(sentence);
        if previous_group.is_some_and(|previous| previous != group) {
            writer.push("\n");
        }
        writer.push_source(sentence, sources);
        emit_sentence(sentence, context, writer)?;
        previous_group = Some(group);
    }
    writer.push("endmodule\n");
    writer.record(module.origin().key(), module_start, writer.source.len())?;
    Ok(())
}

/// The builtin imports of the generated spec module beyond the main module
/// (KF-039): ML-SYNTAX when a claim has a predicate, and MAP-SYMBOLIC when
/// the main module also imports MAP.
fn generated_spec_imports(
    definition: &DefinitionIr,
    claims: &[&krs_ir_levels::DefinitionSentence],
) -> Vec<&'static str> {
    let predicates = claims.iter().any(|claim| {
        matches!(claim, krs_ir_levels::DefinitionSentence::Rule(rule) if k_surface::has_predicate(rule))
    });
    if !predicates {
        return Vec::new();
    }
    let maps = definition
        .modules()
        .iter()
        .find(|module| module.id() == definition.main_module())
        .is_some_and(|main| {
            builtin_imports(main, ImportPolicy::SourceText.for_module(main)).contains("MAP")
        });
    let mut imports = vec![k_surface::ML_SYNTAX_MODULE];
    if maps {
        imports.push(k_surface::MAP_SYMBOLIC_MODULE);
    }
    imports
}

/// Returns the exact authored and compiler-inferred imports emitted for a module.
#[must_use]
pub fn definition_module_imports(module: &DefinitionModule) -> BTreeSet<String> {
    module
        .imports()
        .iter()
        .map(|id| id.as_str().to_owned())
        .chain(
            builtin_imports(module, ImportPolicy::SourceText.for_module(module))
                .into_iter()
                .map(str::to_owned),
        )
        .collect()
}

/// Returns one `krs::emit::trusted-claim` warning per trusted claim, in definition order.
///
/// A trusted claim is an axiom: the prover assumes it and never proves it. Every Haskell
/// build and every prove run reports these warnings, so an assumption is never silent.
#[must_use]
pub fn trusted_claim_warnings(definition: &DefinitionIr) -> Vec<Diagnostic> {
    let mut warnings = Vec::new();
    for module in definition.modules() {
        for sentence in module.sentences() {
            let DefinitionSentence::Rule(rule) = sentence else {
                continue;
            };
            let Some(origin) = rule.claim().and_then(|claim| claim.trusted_origin()) else {
                continue;
            };
            let mut diagnostic = Diagnostic::error(
                codes::emit::TRUSTED_CLAIM,
                format!(
                    "claim `{}` is trusted: it is assumed without proof",
                    rule.label().emitted_name()
                ),
                origin
                    .origin()
                    .exact_authored_range()
                    .map_or(Location::None, Location::Source),
            );
            diagnostic.severity = krs_diagnostic::Severity::Warning;
            warnings.push(diagnostic);
        }
    }
    warnings
}

/// Returns one `krs::emit::smt-only-function` warning per function that has an
/// `smt_hook` and no equation, in definition order (KF-044).
///
/// Such a function means something only to Z3 on symbolic paths; concrete
/// execution leaves its applications unevaluated, so only LLVM builds report it.
#[must_use]
pub fn smt_only_function_warnings(definition: &DefinitionIr) -> Vec<Diagnostic> {
    let defined = definition
        .modules()
        .iter()
        .flat_map(DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Rule(rule) if rule.kind() == SentenceKind::Equation => {
                match rule.body()?.from().kind() {
                    krs_ir_levels::IrTermKind::Application {
                        application: krs_ir::ApplicationRef::Declared(symbol),
                        ..
                    } => Some(symbol),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    let mut warnings = Vec::new();
    for module in definition.modules() {
        for sentence in module.sentences() {
            let DefinitionSentence::Production(production) = sentence else {
                continue;
            };
            let Some(origin) = production.attributes().iter().find_map(|attribute| {
                matches!(attribute, krs_ir::ProductionAttribute::SmtHook { .. })
                    .then(|| attribute.origin())
            }) else {
                continue;
            };
            if defined.contains(production.symbol().id()) {
                continue;
            }
            let mut diagnostic = Diagnostic::error(
                codes::emit::SMT_ONLY_FUNCTION,
                format!(
                    "function `{}` has an `smt_hook` and no equation: it is evaluated only by Z3 on symbolic paths; concrete execution cannot evaluate it",
                    production.symbol().emitted_name()
                ),
                origin
                    .origin()
                    .exact_authored_range()
                    .map_or(Location::None, Location::Source),
            );
            diagnostic.severity = krs_diagnostic::Severity::Warning;
            warnings.push(diagnostic);
        }
    }
    warnings
}

/// Renders one typed sentence with the definition's canonical emission context.
///
/// This uses the same printer as [`emit_k`] and performs no normalization.
///
/// # Errors
///
/// Returns an emission error for unsupported structure or invalid references.
pub fn definition_sentence_source(
    definition: &DefinitionIr,
    sentence: &DefinitionSentence,
) -> Result<String, EmitError> {
    let mut writer = Writer::default();
    emit_sentence(sentence, &EmitContext::new(definition), &mut writer)?;
    Ok(writer.source)
}

fn is_claim(sentence: &DefinitionSentence) -> bool {
    match sentence {
        DefinitionSentence::Rule(rule) => rule.kind() == SentenceKind::Claim,
        DefinitionSentence::Raw(raw) => raw.kind == krs_ir::RawSentenceKind::Claim,
        _ => false,
    }
}

fn sentence_group(sentence: &DefinitionSentence) -> u8 {
    match sentence {
        DefinitionSentence::SyntaxSort(_) => 0,
        DefinitionSentence::Lexical(_) => 1,
        DefinitionSentence::Layout(_) => 2,
        DefinitionSentence::Production(_) => 3,
        DefinitionSentence::Subsort(_) => 4,
        DefinitionSentence::Precedence(_) => 5,
        DefinitionSentence::Associativity(_) => 6,
        DefinitionSentence::Configuration(_) => 7,
        DefinitionSentence::ContextAlias(_) => 8,
        DefinitionSentence::Rule(_) => 9,
        DefinitionSentence::Raw(_) => 10,
    }
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum SentenceOrderKey {
    SyntaxSort(String),
    Production(String),
    Subsort(String),
    Precedence(String),
    Associativity(String),
    Configuration(String),
    ContextAlias(String),
    Rule(NaturalLabel),
    Lexical(String),
    Layout(String),
    Raw(String),
}

/// A rule label in natural order: maximal runs of ASCII digits compare by their value and every
/// other byte as itself, so `plus_2` precedes `plus_10`, and the whole label breaks a tie
/// (`x_02` and `x_2`), which makes the order total.
#[derive(Debug, Eq, PartialEq)]
struct NaturalLabel(String);

impl Ord for NaturalLabel {
    fn cmp(&self, other: &Self) -> Ordering {
        natural_order(&self.0, &other.0).then_with(|| self.0.cmp(&other.0))
    }
}

impl PartialOrd for NaturalLabel {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn natural_order(left: &str, right: &str) -> Ordering {
    let digits = |bytes: &[u8]| {
        bytes
            .iter()
            .take_while(|byte| byte.is_ascii_digit())
            .count()
    };
    let zeros = |run: &[u8]| run.iter().take_while(|byte| **byte == b'0').count();
    let (mut left, mut right) = (left.as_bytes(), right.as_bytes());
    loop {
        match (left.first(), right.first()) {
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (Some(first), Some(second)) if first.is_ascii_digit() && second.is_ascii_digit() => {
                let (left_run, left_rest) = left.split_at(digits(left));
                let (right_run, right_rest) = right.split_at(digits(right));
                let left_value = &left_run[zeros(left_run)..];
                let right_value = &right_run[zeros(right_run)..];
                let order = left_value
                    .len()
                    .cmp(&right_value.len())
                    .then_with(|| left_value.cmp(right_value));
                if order != Ordering::Equal {
                    return order;
                }
                (left, right) = (left_rest, right_rest);
            }
            (Some(first), Some(second)) => {
                if first != second {
                    return first.cmp(second);
                }
                (left, right) = (&left[1..], &right[1..]);
            }
        }
    }
}

fn sentence_key(sentence: &DefinitionSentence) -> SentenceOrderKey {
    match sentence {
        DefinitionSentence::SyntaxSort(sentence) => {
            SentenceOrderKey::SyntaxSort(sentence.symbol().emitted_name().to_owned())
        }
        DefinitionSentence::Production(sentence) => {
            SentenceOrderKey::Production(sentence.symbol().emitted_name().to_owned())
        }
        DefinitionSentence::Subsort(sentence) => SentenceOrderKey::Subsort(format!(
            "{}:{}",
            sentence.supersort().stable_text(),
            sentence.subsort().stable_text()
        )),
        // Origin keys are unique per definition, so ordering by their stable text is total.
        DefinitionSentence::Precedence(sentence) => {
            SentenceOrderKey::Precedence(sentence.origin().key().stable_text().into_owned())
        }
        DefinitionSentence::Associativity(sentence) => {
            SentenceOrderKey::Associativity(sentence.origin().key().stable_text().into_owned())
        }
        DefinitionSentence::Configuration(sentence) => {
            SentenceOrderKey::Configuration(sentence.origin().key().stable_text().into_owned())
        }
        DefinitionSentence::ContextAlias(sentence) => {
            SentenceOrderKey::ContextAlias(sentence.name().to_owned())
        }
        DefinitionSentence::Rule(sentence) => {
            SentenceOrderKey::Rule(NaturalLabel(sentence.label().emitted_name().to_owned()))
        }
        DefinitionSentence::Lexical(sentence) => {
            SentenceOrderKey::Lexical(sentence.name().to_owned())
        }
        DefinitionSentence::Layout(sentence) => {
            SentenceOrderKey::Layout(sentence.origin().key().stable_text().into_owned())
        }
        DefinitionSentence::Raw(sentence) => {
            SentenceOrderKey::Raw(sentence.origin.key().stable_text().into_owned())
        }
    }
}

/// Quotes a string literal of K's outer syntax (terminals and regex terminals).
///
/// The outer lexer (`Outer.jj` `STRING` and `STRING_REGEX`) accepts only the escapes
/// `\"`, `\\`, `\n`, `\r`, and `\t`, and reads every other character other than a
/// raw newline literally, so every other character is written as itself.
fn quoted_outer(value: &str) -> String {
    let mut result = String::from("\"");
    for character in value.chars() {
        match character {
            '\\' => result.push_str("\\\\"),
            '"' => result.push_str("\\\""),
            '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"),
            '\t' => result.push_str("\\t"),
            character => result.push(character),
        }
    }
    result.push('"');
    result
}

/// Quotes a `KString`, the token sort of configuration cell properties.
///
/// `KString` (`kast.md`) accepts the escapes `\"`, `\\`, `\n`, `\r`, `\t`, `\f`, and
/// `\xHH`, and forbids a raw newline or carriage return; other control characters are
/// written as `\xHH` so the emitted file stays printable.
fn quoted_kstring(value: &str) -> String {
    let mut result = String::from("\"");
    for character in value.chars() {
        match character {
            '\\' => result.push_str("\\\\"),
            '"' => result.push_str("\\\""),
            '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"),
            '\t' => result.push_str("\\t"),
            '\u{c}' => result.push_str("\\f"),
            character if character.is_control() => {
                use std::fmt::Write as _;
                // Every Unicode control character is below U+0100.
                write!(result, "\\x{:02X}", u32::from(character))
                    .expect("writing to String cannot fail");
            }
            character => result.push(character),
        }
    }
    result.push('"');
    result
}

#[cfg(test)]
mod tests;
