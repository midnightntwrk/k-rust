mod sentence;
mod term;

pub(crate) use sentence::raw_source_name;

use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fmt,
};

use k_rust::{
    definition::{
        self as native_definition, Attributes as NativeAttributes, FlatImport, FlatModule,
    },
    kast::Sort as NativeSort,
};
use krs_diagnostic::{Diagnostic, Location, ToDiagnostic, codes};
use krs_ir::{NodeOrigin, ProductionGroupId, SemanticId, SourceMapKey, StableItemId};
use krs_ir_levels::{
    DefinitionIr, DefinitionProductionAttribute, DefinitionSentence, DefinitionSortRef, SymbolId,
    k_surface::{
        DefinitionIndex, ImportPolicy, SentenceVariables, VariableNaming, builtin_imports,
    },
};
use serde_json::json;

use crate::{Backend, NativeDefinition};

/// Place occupied by one adapted native node.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum NativeNodePlace {
    /// The flat native module itself.
    Module,
    /// A node within a module-local native sentence.
    Sentence {
        /// Module-local native sentence index.
        index: usize,
        /// Structural role within the sentence.
        role: SentenceNodeRole,
    },
}

/// Stable role occupied by a node within an adapted native sentence.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SentenceNodeRole {
    /// The native sentence itself.
    Sentence,
    /// Cell identity represented inside a configuration sentence.
    ConfigurationCell,
    /// Initializer identity represented inside a configuration sentence.
    ConfigurationInitializer,
    /// Authored name of a context-alias sentence.
    ContextAliasName,
    /// Authored binding selected as `HERE` in a context alias.
    ContextAliasHere,
    /// One cell pattern in a context alias.
    ContextAliasCell(u32),
    /// One explicit associative frame in a context alias.
    ContextAliasFrame(u32),
    /// Named context-alias selection on strictness metadata.
    StrictnessContextAlias,
    /// One selected strictness field.
    StrictnessField(u32),
    /// Result-predicate sort on strictness metadata.
    StrictnessResult,
    /// One grammar production item.
    ProductionItem(u32),
    /// One classified production attribute.
    ProductionAttribute(u32),
    /// One cell clause in a fixed-configuration rule.
    ConfigurationRuleCell(u32),
    /// One explicit frame in a fixed-configuration rule.
    ConfigurationRuleFrame(u32),
    /// One claim binder declaration.
    ClaimBinder(u32),
    /// One claim binder name.
    ClaimBinderName(u32),
    /// One claim binder sort.
    ClaimBinderSort(u32),
    /// A claim modality marker.
    ClaimModality,
    /// A claim circularity marker.
    ClaimCircularity,
    /// A claim trusted marker.
    ClaimTrusted,
    /// A rule applicability condition.
    Requires,
    /// A claim postcondition.
    Ensures,
    /// An equation's function context (KF-025), the `#cells` argument of
    /// `#withConfig`.
    FunctionContext,
    /// One cell pattern in an equation's function context.
    FunctionContextCell(u32),
    /// One explicit associative frame in an equation's function context.
    FunctionContextFrame(u32),
    /// Structured term. Child indices form a deterministic preorder path from
    /// the sentence body (`0`/`1` for rewrite endpoints and application or
    /// sequence argument indices otherwise).
    Term(Vec<u32>),
}

/// Sidecar seam from an IR origin to its structural native destination.
///
/// Roles within a sentence serve diagnostics and editor mapping.
/// Emitted rule and claim identities join through [`SentenceNodeRole::Sentence`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OriginMapping {
    /// Stable key shared with KRS source-map sidecars.
    pub key: SourceMapKey,
    /// Complete authored-to-Definition-IR provenance.
    pub origin: NodeOrigin,
    /// Emitted module name containing the native destination.
    pub module: String,
    /// Structural destination within the native module.
    pub place: NativeNodePlace,
    /// Who wrote the K of the sentence the destination lies in.
    pub producer: SentenceProducer,
}

/// Who wrote the K of an adapted sentence, which decides whose mistake a native refusal of it is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SentenceProducer {
    /// KRS lowered the sentence from the author's Rust: the native frontend judges KRS's output.
    Lowered,
    /// The sentence is the author's verbatim `raw_k!` text, which only the native frontend judges.
    Raw,
}

/// A native source definition structurally adapted from Definition IR.
///
/// This value is intentionally not a [`LoadedDefinition`](crate::LoadedDefinition). Its origin sidecar
/// retains exact byte ranges and transformation stacks. A sentence the author
/// wrote at an item ([`krs_ir_levels::place`]) has a native `Source`, the name
/// of its file: the Cargo package's name and the package-relative path
/// ([`krs_ir_levels::place::file_name`]), and a native `Location(L1,C1,L2,C2)`,
/// the span of that item in the file ([`krs_ir_levels::place::item_span`]):
/// one-based lines and Unicode-scalar columns, `L2,C2` just after the item's last
/// character. The collector computes the item and its line and column from the
/// file's text and records them in the origin
/// ([`krs_ir::OriginFrame::AuthoredItem`]), so the compile reads them from the
/// Definition IR alone. A derived sentence has neither attribute. A `raw_k!`
/// sentence's text is parsed in a wrapper module, whose coordinates are no place
/// in the author's file; its `Location` is the text's span mapped into the file
/// when the text's position there is exact, else the whole invocation's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdaptedDefinition {
    pub(super) definition: NativeDefinition,
    pub(super) origins: Vec<OriginMapping>,
    pub(super) omitted_claims: usize,
    /// Each defaulted input's default, by the input's K name without `$`, adapted as the
    /// initializer's terms are ([`InputDefault`]); no node of [`Self::definition`].
    pub(super) input_defaults: BTreeMap<String, InputDefault>,
    /// Each `raw_k!` sentence's attributes as k-rust's reader gave them, under the name of
    /// [`raw_source_name`]: what a parse error in its text needs to say which text and where
    /// ([`Self::with_raw_message_names`]); no node of [`Self::definition`].
    pub(super) raw_message_names: Vec<RawMessageName>,
}

/// The attributes under which a parse error in one `raw_k!` sentence's text names it: the
/// sentence at `index` of `module`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RawMessageName {
    pub(super) module: String,
    pub(super) index: usize,
    pub(super) attributes: NativeAttributes,
}

/// An input's declared default, adapted as an initializer's term is, with the input's declared
/// sort: the value a run binds the input to when it binds none. K's configuration declares no
/// defaults, so it is no node of the native definition; the compile result lowers it to KORE
/// over the prepared definition ([`crate::CompiledArtifacts::input_defaults`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct InputDefault {
    /// The default's native term.
    pub(crate) term: k_rust::kast::Term,
    /// The input's declared sort, at which the default is bound.
    pub(crate) sort: NativeSort,
}

impl AdaptedDefinition {
    /// Returns the pinned frontend's flat source Definition model.
    #[must_use]
    pub const fn definition(&self) -> &NativeDefinition {
        &self.definition
    }

    /// The definition with each `raw_k!` sentence under its message name ([`raw_source_name`])
    /// and the wrapper module's coordinates, in place of its place; `None` without one. The
    /// native loader names a sentence whose text it cannot parse only by its `Source` and
    /// `Location`, and two raw sentences of one file share their place, so only this copy says
    /// which text failed; it serves that message and nothing else.
    pub(crate) fn with_raw_message_names(&self) -> Option<NativeDefinition> {
        if self.raw_message_names.is_empty() {
            return None;
        }
        let mut definition = self.definition.clone();
        for name in &self.raw_message_names {
            if let Some(sentence) = definition
                .modules
                .iter_mut()
                .find(|module| module.name == name.module)
                .and_then(|module| module.local_sentences.get_mut(name.index))
            {
                *std::sync::Arc::make_mut(sentence).attributes_mut() = name.attributes.clone();
            }
        }
        Some(definition)
    }

    /// Returns the stable origin mapping in IR traversal order.
    #[must_use]
    pub fn origins(&self) -> &[OriginMapping] {
        &self.origins
    }

    /// Returns the number of claims left out for a backend that does not prove.
    #[must_use]
    pub const fn omitted_claims(&self) -> usize {
        self.omitted_claims
    }
}

/// Structural Definition-IR adaptation failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AdapterError {
    /// A validated symbol reference could not be found while indexing the IR.
    MissingSymbol {
        /// Origin of the referencing node.
        key: SourceMapKey,
        /// Missing stable symbol identity.
        symbol: SymbolId,
    },
    /// A validated nominal reference was absent from the adapter index.
    MissingReference {
        /// Origin of the referencing node.
        key: SourceMapKey,
        /// Reference family.
        kind: &'static str,
        /// Stable target identity.
        target: String,
    },
    /// A `syntax priority` or associativity sentence names a production group that no labelled
    /// production declares, which K rejects (`Could not find any productions for tag`).
    EmptyProductionGroup {
        /// Origin of the precedence or associativity sentence.
        key: SourceMapKey,
        /// Emitted name of the group.
        group: String,
    },
    /// A token regex carries a precede or follow guard. k-rust 0.6.0 reads a regex terminal as
    /// its regex alone (upstream eb394dc9), and no KRS source writes a guard.
    TokenRegexGuard {
        /// Origin of the regex terminal.
        key: SourceMapKey,
    },
    /// The pinned outer K parser rejected a `raw_k!` text, or the text is not
    /// exactly one sentence of its declared kind.
    RawK {
        /// Origin of the raw sentence.
        key: SourceMapKey,
        /// Parser explanation.
        message: String,
    },
    /// A rule, equation or simplification priority exceeds
    /// [`k_rust::names::MAX_RULE_PRIORITY`], the largest rank the native backend carries: a limit
    /// of the backend, not of K's text. The IR carries a priority as a `u32`, below that bound, so
    /// no Definition IR reaches it while that holds.
    PriorityBeyondBackend {
        /// Origin of the priority.
        key: SourceMapKey,
        /// The priority.
        priority: u64,
    },
}

/// The native attribute value of a priority `value` written at `origin`: its decimal numeral, or
/// [`AdapterError::PriorityBeyondBackend`] above the largest rank the native backend carries.
pub(crate) fn backend_priority(value: u32, origin: &NodeOrigin) -> Result<String, AdapterError> {
    let priority = u64::from(value);
    // Unreachable while the IR carries a `u32`: 2^32-1 is below the backend's 2^53-1. The check
    // states the backend's limit where the adapter hands it a rank, for an IR that carries more.
    if priority > k_rust::names::MAX_RULE_PRIORITY {
        return Err(AdapterError::PriorityBeyondBackend {
            key: origin.key().clone(),
            priority,
        });
    }
    Ok(priority.to_string())
}

impl ToDiagnostic for AdapterError {
    fn to_diagnostic(&self) -> Diagnostic {
        let (code, key) = match self {
            Self::MissingSymbol { key, .. } => (codes::native::ADAPTER_MISSING_SYMBOL, key),
            Self::MissingReference { key, .. } => (codes::native::ADAPTER_MISSING_REFERENCE, key),
            Self::EmptyProductionGroup { key, .. } => (codes::native::ADAPTER_EMPTY_GROUP, key),
            Self::TokenRegexGuard { key } => (codes::native::ADAPTER_TOKEN_GUARD, key),
            Self::RawK { key, .. } => (codes::native::RAW_K_PARSE, key),
            Self::PriorityBeyondBackend { key, .. } => (codes::native::PRIORITY_LIMIT, key),
        };
        Diagnostic::error(code, self.to_string(), Location::Definition(key.clone()))
    }
}

impl fmt::Display for AdapterError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingSymbol { key, symbol } => write!(
                formatter,
                "Definition IR symbol {symbol} referenced at {key} is absent from the adapter index"
            ),
            Self::MissingReference { key, kind, target } => write!(
                formatter,
                "Definition IR {kind} reference {target:?} at {key} is absent from the adapter index"
            ),
            Self::EmptyProductionGroup { key, group } => write!(
                formatter,
                "production group {group:?} named at {key} has no labelled member production"
            ),
            Self::TokenRegexGuard { key } => write!(
                formatter,
                "the token regex at {key} has a precede or follow guard, which the native frontend does not read"
            ),
            Self::RawK { message, .. } => write!(formatter, "raw K text rejected: {message}"),
            Self::PriorityBeyondBackend { key, priority } => write!(
                formatter,
                "priority {priority} at {key} exceeds {}, the largest rank the native backend carries",
                k_rust::names::MAX_RULE_PRIORITY
            ),
        }
    }
}

impl Error for AdapterError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::MissingSymbol { .. }
            | Self::MissingReference { .. }
            | Self::EmptyProductionGroup { .. }
            | Self::TokenRegexGuard { .. }
            | Self::RawK { .. }
            | Self::PriorityBeyondBackend { .. } => None,
        }
    }
}

/// Structurally maps schema-9 Definition IR to the pinned native source
/// Definition model.
///
/// Imports remain public, matching ordinary K `imports MODULE`. Sorts,
/// subsorts, production items, constructor labels, rule labels, and terms use
/// the emitted names stored in Definition IR. `KSequence` maps directly to
/// [`NativeTerm::Sequence`](k_rust::kast::Term::Sequence); no injection, `.K`, production ID, or KORE node
/// is manufactured here.
///
/// # Errors
///
/// Returns [`AdapterError`] for unsupported sentence/term positions or an
/// inconsistent symbol index.
pub fn adapt_definition(ir: &DefinitionIr) -> Result<AdaptedDefinition, AdapterError> {
    Adapter::new(ir, true).adapt(ir)
}

/// Adapt Definition IR as the proof definition of one author spec module
/// (KF-041), as `kprove --spec-module` reads it: the spec module is the main
/// module, the definition's modules keep no claims (K allows none in the
/// definition), and the spec modules it imports are included.
///
/// # Errors
///
/// Returns [`AdapterError`] under the same conditions as [`adapt_definition`],
/// and [`AdapterError::MissingReference`] when `spec_module` names no spec module.
pub fn adapt_spec_definition(
    ir: &DefinitionIr,
    spec_module: &str,
) -> Result<AdaptedDefinition, AdapterError> {
    let mut adapter = Adapter::new(ir, false);
    adapter.spec_module = Some(spec_module.to_owned());
    adapter.adapt(ir)
}

/// Adapt Definition IR as compiled for `backend`, omitting every claim, and every
/// function lifted out of one (NT-15), when [`Backend::proves_claims`] is false.
/// Sentence indices and origin mappings
/// describe the adapted modules, so they stay consistent with the omission.
///
/// # Errors
///
/// Returns [`AdapterError`] under the same conditions as [`adapt_definition`].
pub fn adapt_definition_for(
    ir: &DefinitionIr,
    backend: Backend,
) -> Result<AdaptedDefinition, AdapterError> {
    Adapter::new(ir, backend.proves_claims()).adapt(ir)
}

struct Adapter<'a> {
    index: DefinitionIndex<'a>,
    /// The labels of every production that declares each group, definition-wide (see
    /// [`group_member_labels`]).
    group_members: BTreeMap<ProductionGroupId, BTreeSet<String>>,
    initializer_variables: BTreeMap<SemanticId, String>,
    /// The defaults of the configuration's inputs, by K name ([`AdaptedDefinition::input_defaults`]).
    input_defaults: BTreeMap<String, InputDefault>,
    context_here: Option<SemanticId>,
    naming: VariableNaming,
    /// K spellings of the variables of the sentence being adapted.
    variable_names: SentenceVariables,
    origins: Vec<OriginMapping>,
    raw_message_names: Vec<RawMessageName>,
    keep_claims: bool,
    omitted_claims: usize,
    /// The spec module whose proof definition is adapted, if any (KF-041).
    spec_module: Option<String>,
    /// The cell that is the whole configuration, where it is one of the definition's own cells
    /// ([`krs_ir_levels::k_surface::configuration_root`]); `None` for the generated top cell.
    configuration_root: Option<&'a str>,
}

impl<'a> Adapter<'a> {
    fn new(ir: &'a DefinitionIr, keep_claims: bool) -> Self {
        Self {
            index: DefinitionIndex::new(ir),
            group_members: group_member_labels(ir),
            initializer_variables: BTreeMap::new(),
            input_defaults: BTreeMap::new(),
            context_here: None,
            naming: VariableNaming::new(ir),
            variable_names: SentenceVariables::default(),
            origins: Vec::new(),
            raw_message_names: Vec::new(),
            keep_claims,
            omitted_claims: 0,
            spec_module: None,
            configuration_root: krs_ir_levels::k_surface::definition_configuration(ir)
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

    fn adapt(mut self, ir: &DefinitionIr) -> Result<AdaptedDefinition, AdapterError> {
        let spec_closure = match &self.spec_module {
            None => BTreeSet::new(),
            Some(name) => spec_closure(ir, name)?,
        };
        // Standard builtin theories used by the selected specification are dependencies
        // of its proof context. Keeping them only below the spec import makes the native
        // proof-module check mistake their canonical syntax/equations for authored additions.
        // Only catalog-derived builtin imports are included; user imports and sentences stay
        // in their original modules and remain subject to the ordinary proof-module checks.
        let proof_builtins = ir
            .modules()
            .iter()
            .filter(|module| spec_closure.contains(module.id().as_str()))
            .flat_map(|module| builtin_imports(module, ImportPolicy::NativeFrontend))
            .collect::<BTreeSet<_>>();
        let mut modules = ir
            .modules()
            .iter()
            .filter(|module| !module.is_spec() || spec_closure.contains(module.id().as_str()))
            .map(|module| self.module(module))
            .collect::<Result<Vec<_>, _>>()?;
        if !proof_builtins.is_empty() {
            let main = modules
                .iter_mut()
                .find(|module| module.name == ir.main_module().as_str())
                .expect("validated Definition IR contains its main module");
            let mut imports = main
                .imports
                .iter()
                .map(|import| import.name.clone())
                .collect::<BTreeSet<_>>();
            imports.extend(proof_builtins.into_iter().map(str::to_owned));
            main.imports = imports
                .into_iter()
                .map(|name| FlatImport { name, public: true })
                .collect();
        }
        Ok(AdaptedDefinition {
            definition: NativeDefinition {
                main_module: self
                    .spec_module
                    .clone()
                    .unwrap_or_else(|| ir.main_module().as_str().to_owned()),
                modules,
                attributes: NativeAttributes::default(),
            },
            origins: self.origins,
            omitted_claims: self.omitted_claims,
            input_defaults: self.input_defaults,
            raw_message_names: self.raw_message_names,
        })
    }

    fn module(
        &mut self,
        module: &krs_ir_levels::DefinitionModule,
    ) -> Result<FlatModule, AdapterError> {
        let module_name = module.id().as_str().to_owned();
        self.map_origin(
            module.origin(),
            &module_name,
            NativeNodePlace::Module,
            SentenceProducer::Lowered,
        );
        let mut local_sentences = Vec::with_capacity(module.sentences().len());
        for sentence in module.sentences() {
            if !self.keep_claims && !module.is_spec() && is_claim(sentence) {
                self.omitted_claims += 1;
                continue;
            }
            // A function lifted out of a claim (NT-15) is the claim's alone: a definition
            // without claims declares none, so an executable build is the same with or without
            // the claim.
            if !self.keep_claims && !module.is_spec() && sentence.is_lifted_from_claim() {
                continue;
            }
            let sentence_index = local_sentences.len();
            let native = self.sentence(sentence, &module_name, sentence_index)?;
            local_sentences.push(std::sync::Arc::new(native));
        }
        // A declared end's function takes the configuration's sort (`GeneratedTopCell`, or the
        // sort of its one root cell), which exists once the configuration is expanded. Until
        // then the module that declares such a function states the sort as a parse aid of its
        // own, which k-rust's reader of K text adds for every cell sort a production names and
        // the loader drops after expansion.
        if module.sentences().iter().any(|sentence| {
            matches!(
                sentence,
                DefinitionSentence::Production(production)
                    if production.attributes().iter().any(|attribute| {
                        matches!(attribute, DefinitionProductionAttribute::End { .. })
                    })
            )
        }) {
            let mut attributes = NativeAttributes::default();
            attributes.insert("temporary-cell-sort-decl", json!(""));
            local_sentences.push(std::sync::Arc::new(
                native_definition::Sentence::SyntaxSort {
                    parameters: Vec::new(),
                    sort: NativeSort::new(self.configuration_sort()),
                    attributes,
                },
            ));
        }
        let mut imports = builtin_imports(module, ImportPolicy::NativeFrontend.for_module(module))
            .into_iter()
            .map(str::to_owned)
            .collect::<BTreeSet<_>>();
        imports.extend(
            module
                .imports()
                .iter()
                .map(|import| import.as_str().to_owned()),
        );
        Ok(FlatModule {
            name: module_name,
            imports: imports
                .into_iter()
                .map(|name| FlatImport { name, public: true })
                .collect(),
            local_sentences,
            attributes: module_attributes(module),
        })
    }

    fn sort(
        &self,
        sort: &DefinitionSortRef,
        origin: &NodeOrigin,
    ) -> Result<NativeSort, AdapterError> {
        Ok(match sort {
            DefinitionSortRef::Declared(symbol) => {
                NativeSort::new(self.symbol_name(symbol, origin)?)
            }
            DefinitionSortRef::Builtin(sort) => NativeSort::new(sort.k_name()),
            DefinitionSortRef::Cell(cell) | DefinitionSortRef::LeafCell(cell) => NativeSort::new(
                krs_ir_levels::k_surface::cell_sort_name(self.cell_name(cell, origin)?).as_str(),
            ),
            DefinitionSortRef::CellCollection(cell) => NativeSort::new(
                self.index
                    .cell_collection_sort_name(cell)
                    .ok_or_else(|| AdapterError::MissingReference {
                        key: origin.key().clone(),
                        kind: "collection cell",
                        target: cell.as_str().to_owned(),
                    })?
                    .as_str(),
            ),
            // A sort parameter occurs only in its production's signature,
            // where k-rust reads it by name (KF-027).
            DefinitionSortRef::Parameter(name) => NativeSort::new(name.as_str()),
        })
    }

    fn group_name(
        &self,
        group: &ProductionGroupId,
        origin: &NodeOrigin,
    ) -> Result<String, AdapterError> {
        self.index
            .group_name(group)
            .map(str::to_owned)
            .ok_or_else(|| AdapterError::MissingReference {
                key: origin.key().clone(),
                kind: "production group",
                target: group.as_str().to_owned(),
            })
    }

    /// The labels a `syntax priority` or associativity tag naming `group` stands for.
    ///
    /// K's outer loader resolves such a tag to the labels of the productions that declare the
    /// group, sorted, before it builds the flat definition, and rejects a tag no production carries;
    /// k-rust's priority and associativity relations, and the KORE attributes derived from them,
    /// read those labels.
    fn group_tags(
        &self,
        group: &ProductionGroupId,
        origin: &NodeOrigin,
    ) -> Result<impl Iterator<Item = String> + '_, AdapterError> {
        let name = self.group_name(group, origin)?;
        self.group_members
            .get(group)
            .map(|labels| labels.iter().cloned())
            .ok_or_else(|| AdapterError::EmptyProductionGroup {
                key: origin.key().clone(),
                group: name,
            })
    }

    fn context_alias_name(
        &self,
        alias: &StableItemId,
        origin: &NodeOrigin,
    ) -> Result<String, AdapterError> {
        self.index
            .context_alias_name(alias)
            .map(str::to_owned)
            .ok_or_else(|| AdapterError::MissingReference {
                key: origin.key().clone(),
                kind: "context alias",
                target: alias.to_string(),
            })
    }

    fn cell_name(&self, cell: &SymbolId, origin: &NodeOrigin) -> Result<&str, AdapterError> {
        self.index
            .cell_name(cell)
            .ok_or_else(|| AdapterError::MissingReference {
                key: origin.key().clone(),
                kind: "configuration cell",
                target: cell.as_str().to_owned(),
            })
    }

    fn symbol_name(&self, symbol: &SymbolId, origin: &NodeOrigin) -> Result<&str, AdapterError> {
        self.index
            .symbol_name(symbol)
            .ok_or_else(|| AdapterError::MissingSymbol {
                key: origin.key().clone(),
                symbol: symbol.clone(),
            })
    }

    fn map_origin(
        &mut self,
        origin: &NodeOrigin,
        module: &str,
        place: NativeNodePlace,
        producer: SentenceProducer,
    ) {
        self.origins.push(OriginMapping {
            key: origin.key().clone(),
            origin: origin.clone(),
            module: module.to_owned(),
            place,
            producer,
        });
    }

    fn map_sentence_origin(
        &mut self,
        origin: &NodeOrigin,
        module: &str,
        index: usize,
        role: SentenceNodeRole,
    ) {
        self.map_origin(
            origin,
            module,
            NativeNodePlace::Sentence { index, role },
            SentenceProducer::Lowered,
        );
    }
}

/// The spec modules `name` imports, transitively, including itself.
fn spec_closure(ir: &DefinitionIr, name: &str) -> Result<BTreeSet<String>, AdapterError> {
    let find = |name: &str| {
        ir.modules()
            .iter()
            .find(|module| module.is_spec() && module.id().as_str() == name)
    };
    let Some(root) = find(name) else {
        let main = ir
            .modules()
            .iter()
            .find(|module| module.id() == ir.main_module())
            .expect("validated Definition IR contains its main module");
        return Err(AdapterError::MissingReference {
            key: main.origin().key().clone(),
            kind: "spec module",
            target: name.to_owned(),
        });
    };
    let mut closure = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(module) = pending.pop() {
        if closure.insert(module.id().as_str().to_owned()) {
            pending.extend(
                module
                    .imports()
                    .iter()
                    .filter_map(|import| find(import.as_str())),
            );
        }
    }
    Ok(closure)
}

/// The labels of the productions that declare each production group, across the whole definition.
///
/// This is the IR form of the definition-wide tag index K's outer loader builds: a production
/// joins every group it declares under the label the adapter gives it. A token production has no
/// label (see [`Adapter::production`]), so, as in K, it never stands for a tag.
fn group_member_labels(ir: &DefinitionIr) -> BTreeMap<ProductionGroupId, BTreeSet<String>> {
    let mut members = BTreeMap::<ProductionGroupId, BTreeSet<String>>::new();
    for module in ir.modules() {
        for sentence in module.sentences() {
            let DefinitionSentence::Production(production) = sentence else {
                continue;
            };
            if production
                .attributes()
                .iter()
                .any(|attribute| matches!(attribute, DefinitionProductionAttribute::Token { .. }))
            {
                continue;
            }
            for attribute in production.attributes() {
                if let DefinitionProductionAttribute::Group { group, .. } = attribute {
                    members
                        .entry(group.clone())
                        .or_default()
                        .insert(production.symbol().emitted_name().to_owned());
                }
            }
        }
    }
    members
}

fn is_claim(sentence: &DefinitionSentence) -> bool {
    match sentence {
        DefinitionSentence::Rule(rule) => rule.claim().is_some(),
        DefinitionSentence::Raw(raw) => raw.kind == krs_ir::RawSentenceKind::Claim,
        _ => false,
    }
}

/// The attributes that say where the author wrote a sentence, when it has a place (`placed`,
/// [`krs_ir_levels::place`]): `Source`, the name of its origin's authored file
/// (`<package>/<path>`, [`krs_ir_levels::place::file_name`]), and `Location(L1,C1,L2,C2)`, the
/// span of the item it was written at in that file ([`krs_ir_levels::place::item_span`]):
/// one-based lines and Unicode-scalar columns, `L2,C2` just after the item's last character.
/// None for a sentence KRS derives, which no item of the author's is.
fn place_attributes(origin: &NodeOrigin, placed: bool) -> NativeAttributes {
    let mut attributes = NativeAttributes::default();
    if placed && let Some(range) = krs_ir_levels::place::authored_range(origin) {
        attributes.insert(
            native_definition::SOURCE_ATTRIBUTE,
            json!(krs_ir_levels::place::file_name(&range.file)),
        );
        if let Some(span) = krs_ir_levels::place::item_span(origin) {
            attributes.insert(native_definition::LOCATION_ATTRIBUTE, json!(span));
        }
    }
    attributes
}

/// A module's attributes: `Source`, the authored file of the module's origin, and for a spec
/// module `Location`, the span of its `mod` item. A Rust module lives in one file, so the file
/// is true of every module. A spec module's origin is its `mod`'s name, whose item is the `mod`;
/// a package's main module is no item (it holds the crate's items) and borrows its first item's
/// origin, so it has no span of its own.
fn module_attributes(module: &krs_ir_levels::DefinitionModule) -> NativeAttributes {
    let mut attributes = NativeAttributes::default();
    if let Some(range) = krs_ir_levels::place::authored_range(module.origin()) {
        attributes.insert(
            native_definition::SOURCE_ATTRIBUTE,
            json!(krs_ir_levels::place::file_name(&range.file)),
        );
        if module.is_spec()
            && let Some(span) = krs_ir_levels::place::item_span(module.origin())
        {
            attributes.insert(native_definition::LOCATION_ATTRIBUTE, json!(span));
        }
    }
    attributes
}

#[cfg(test)]
mod catalog_tests;
#[cfg(test)]
mod place_tests;
#[cfg(test)]
mod tests;
