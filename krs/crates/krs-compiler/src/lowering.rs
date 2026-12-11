use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use krs_diagnostic::{Diagnostic, Label, Location, ToDiagnostic, codes};
use krs_ir::{
    ApplicationRef, CellAttribute, CellContentFrame, CellPost, CellSortArgument,
    ConfigurationClause, ConfigurationRoot, FixedCell, FixedCellClause, FixedCellContent,
    FixedCellPattern, FixedConfiguration, FixedConfigurationPattern, FixedConfigurationRewrite,
    FixedConfigurationVariable, FixedInitializerCell, FixedInitializerContent,
    GrammarProductionItemKind, GroupAssociativitySentence, IntLiterals, IrIdentityError,
    LayoutSentence, LexicalSentence, ModuleId, NodeOrigin, OriginFrame, OriginStack,
    PrecedenceRelation, ProductionAttribute, ProductionContextAliasReference,
    ProductionFieldReference, ProductionGroupId, ProductionResultSort, SentenceKind, SourceMapKey,
    StableItemId, StableText, TransformationOriginKind, lower_hex,
};
use krs_ir_levels::ModuleRole;
use krs_ir_levels::{
    ContextAliasSentence, DeclarationPath, DefinitionClaim, DefinitionIr, DefinitionModule,
    DefinitionRuleCondition, DefinitionScopedBinder, DefinitionSentence, DefinitionSimplification,
    DefinitionSimplificationPriority, DefinitionSortRef, DefinitionTerm, DefinitionValidationError,
    LabelId, LabelIdentity, ProductionGroupIdentity, ProductionItem, ProductionSentence,
    RuleBodyRef, RuleSentence, SemanticConfiguration, SemanticModule, SemanticProduction,
    SemanticSortRef, SemanticSubsort, SemanticTerm, SemanticTermKind, SemanticTheory,
    SemanticVariable, SubsortSentence, SymbolId, SymbolIdentity, SymbolKind, SyntaxSortSentence,
    k_surface::{ImportPolicy, builtin_imports},
};
use sha2::{Digest, Sha256};

use crate::partition::{
    CONFIGURATION_SUFFIX, ConfigurationObstacle, ConfigurationVisibility, ModulePlacement,
    Partition, PartitionError, is_framework_module, production_display_name,
    program_syntax_module_name,
};
use crate::{SourceMap, SymbolMap};

/// A checked Definition IR and the target-neutral sidecars shared by adapters.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweredDefinition {
    definition: DefinitionIr,
    symbol_map: SymbolMap,
    source_map: SourceMap,
    partition: Partition,
    /// The semantic node each Definition IR node lowers from, by source-map key; in process only.
    semantic_keys: BTreeMap<SourceMapKey, SourceMapKey>,
}

impl LoweredDefinition {
    /// Returns the sole checked meaning consumed by frontend adapters.
    #[must_use]
    pub const fn definition(&self) -> &DefinitionIr {
        &self.definition
    }

    /// Returns the deterministic map of Definition IR identities to emitted names.
    #[must_use]
    pub const fn symbol_map(&self) -> &SymbolMap {
        &self.symbol_map
    }

    /// Returns the adapter-independent source map. Generated ranges are added by emitters.
    #[must_use]
    pub const fn source_map(&self) -> &SourceMap {
        &self.source_map
    }

    /// The Definition IR and its source map, owned, without the other sidecars: what a command
    /// that executes the definition reads of a lowering.
    #[must_use]
    pub fn into_definition_and_source_map(self) -> (DefinitionIr, SourceMap) {
        (self.definition, self.source_map)
    }

    /// Returns the program-syntax partition of every package.
    #[must_use]
    pub const fn partition(&self) -> &Partition {
        &self.partition
    }

    /// The source-map key of the semantic node the Definition IR node `key` lowers from.
    #[must_use]
    pub fn semantic_key(&self, key: &SourceMapKey) -> Option<&SourceMapKey> {
        self.semantic_keys.get(key)
    }

    /// Every Definition IR node's semantic node, by source-map key.
    #[must_use]
    pub const fn semantic_keys(&self) -> &BTreeMap<SourceMapKey, SourceMapKey> {
        &self.semantic_keys
    }
}

/// Namespace whose generated identity or emitted name must be unique.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollisionNamespace {
    /// Semantic modules.
    Module,
    /// Definition symbol identities.
    SymbolId,
    /// Emitted sort names, and emitted production symbols: K's two namespaces of sorts and of
    /// symbols, claimed apart, under one name since they report alike.
    EmittedSymbol,
    /// Emitted cell names: a cell `<k>` is no sort and no symbol, so a function `K` (symbol
    /// `k`) is another name.
    EmittedCell,
    /// The sorts K generates for the cells, one per cell name (`<call-stack>` has `CallStackCell`),
    /// which two cell names can share (`<call-stack>` and `<callStack>`, `<T>` and `<t>`).
    EmittedCellSort,
    /// Emitted rule and context-alias labels.
    EmittedLabel,
    /// Definition label identities.
    LabelId,
}

impl fmt::Display for CollisionNamespace {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Module => "module",
            Self::SymbolId => "symbol ID",
            Self::EmittedSymbol => "emitted symbol",
            Self::EmittedCell => "emitted cell",
            Self::EmittedCellSort => "cell sort",
            Self::EmittedLabel => "emitted label",
            Self::LabelId => "label ID",
        })
    }
}

/// Typed failure at the semantic-to-Definition boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LoweringError {
    /// Lowering does not support this otherwise-valid semantic shape.
    UnsupportedShape {
        /// Stable node family.
        node: &'static str,
        /// Deterministic explanatory detail.
        detail: String,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// Authored syntax is not representable by the production-template subset.
    InvalidProductionTemplate {
        /// Constructor whose template failed.
        production: Box<StableItemId>,
        /// Deterministic explanatory detail.
        detail: String,
    },
    /// A semantic name cannot be rendered as parseable canonical K source.
    InvalidEmittedName {
        /// Name role.
        role: &'static str,
        /// Rejected text.
        value: String,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
        /// The authored declaration of the name (a sort, a production, a cell's field), where
        /// the error is located; `None` for a name KRS derives from no one declaration.
        origin: Option<Box<OriginStack>>,
    },
    /// Two semantic declarations selected the same Definition identity or emitted name.
    NameCollision {
        /// Colliding namespace.
        namespace: CollisionNamespace,
        /// Colliding generated value.
        value: String,
        /// First stable owner.
        first: String,
        /// Second stable owner.
        second: String,
        /// Exact parser-owned authored provenance for the first owner.
        first_origin: Box<OriginStack>,
        /// Exact parser-owned authored provenance for the second owner.
        second_origin: OriginStack,
    },
    /// A production's symbol is a name K generates itself for the
    /// definition's sorts or cells, such as the sort predicate `isExpr`.
    GeneratedSymbolCollision {
        /// The production's symbol.
        value: String,
        /// The production.
        owner: String,
        /// What K generates under that name.
        generated: String,
        /// Exact parser-owned authored provenance for the production.
        origin: OriginStack,
    },
    /// An authored declaration takes a K name that K itself declares or reads otherwise: a
    /// symbol of one of K's builtin modules the definition sees, one of K's own sorts or the
    /// sorts it generates for the definition's cells, a cell K generates, or a sentence keyword
    /// as a terminal.
    ReservedKName {
        /// The K name.
        value: String,
        /// The declaration.
        owner: String,
        /// What the name is in K.
        reserved: String,
        /// How to give the declaration another name.
        help: &'static str,
        /// Exact parser-owned authored provenance for the declaration.
        origin: OriginStack,
    },
    /// A syntactic list's derived cons or terminator symbol collides with
    /// another production's symbol (KF-020, R11).
    ListSymbolCollision {
        /// The `#[k::syntax_list]` enum, which names the derived symbols.
        list: String,
        /// The other production.
        other: String,
        /// Exact parser-owned authored provenance for the second owner.
        second_origin: OriginStack,
    },
    /// Two generated Definition nodes selected the same source-map key.
    SourceMapCollision {
        /// The key both selected.
        key: SourceMapKey,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// A generated path-free IR identity was rejected by the frozen IR API.
    InvalidGeneratedIdentity {
        /// The IR API's explanation.
        detail: String,
        /// The item the error arose in: the innermost enclosing frame that knows one names it.
        item: Option<Box<StableItemId>>,
    },
    /// Final target-neutral validation rejected the constructed Definition IR.
    InvalidDefinition {
        /// The validator's error.
        error: DefinitionValidationError,
        /// The exact authored range of the innermost term the validator was checking, if any.
        range: Option<Box<krs_ir::SourceRange>>,
        /// The item whose sentence the validator was checking, if any.
        item: Option<Box<StableItemId>>,
    },
    /// A sidecar could not be derived honestly from the constructed Definition IR.
    InvalidSidecar(String),
    /// The program-syntax partition is invalid.
    Partition(PartitionError),
}

impl fmt::Display for LoweringError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedShape { node, detail, .. } => {
                write!(formatter, "unsupported {node} shape: {detail}")
            }
            Self::InvalidProductionTemplate { production, detail } => {
                write!(
                    formatter,
                    "invalid syntax template for {production}: {detail}"
                )
            }
            Self::InvalidEmittedName { role, value, .. } => {
                write!(formatter, "{role} name {value:?} is not canonical K syntax")
            }
            Self::NameCollision {
                namespace,
                value,
                first,
                second,
                ..
            } => write!(
                formatter,
                "{namespace} name collision for {value:?} between {first} and {second}"
            ),
            Self::GeneratedSymbolCollision {
                value,
                owner,
                generated,
                ..
            } => write!(
                formatter,
                "{owner} has the symbol {value:?}, which K generates as {generated}"
            ),
            Self::ReservedKName {
                value,
                owner,
                reserved,
                ..
            } => write!(
                formatter,
                "{owner} has the K name {value:?}, which {reserved}"
            ),
            Self::ListSymbolCollision { list, other, .. } => {
                let base = lower_camel(list);
                write!(
                    formatter,
                    "syntactic list `{list}` derives the symbols `{base}Cons`/`{base}Nil`, which collide with `{other}`; rename the enum or the other production"
                )
            }
            Self::SourceMapCollision { key, .. } => {
                write!(
                    formatter,
                    "generated source-map key collision at {}",
                    key.as_str()
                )
            }
            Self::InvalidGeneratedIdentity { detail, .. } => formatter.write_str(detail),
            Self::InvalidDefinition { error, .. } => {
                write!(formatter, "invalid lowered Definition IR: {error}")
            }
            Self::InvalidSidecar(detail) => write!(formatter, "invalid lowered sidecar: {detail}"),
            Self::Partition(error) => error.fmt(formatter),
        }
    }
}

impl ToDiagnostic for LoweringError {
    fn to_diagnostic(&self) -> Diagnostic {
        let code = match self {
            Self::UnsupportedShape { .. } => codes::analysis::UNSUPPORTED_SHAPE,
            Self::InvalidProductionTemplate { .. } => codes::analysis::INVALID_PRODUCTION_TEMPLATE,
            Self::InvalidEmittedName { .. } => codes::analysis::INVALID_EMITTED_NAME,
            Self::NameCollision { namespace, .. } => match namespace {
                CollisionNamespace::EmittedSymbol => codes::analysis::SYMBOL_NAME_COLLISION,
                CollisionNamespace::EmittedCell | CollisionNamespace::EmittedCellSort => {
                    codes::analysis::DUPLICATE_CELL_NAME
                }
                CollisionNamespace::Module
                | CollisionNamespace::SymbolId
                | CollisionNamespace::EmittedLabel
                | CollisionNamespace::LabelId => codes::analysis::NAME_COLLISION,
            },
            Self::ListSymbolCollision { .. }
            | Self::GeneratedSymbolCollision { .. }
            | Self::ReservedKName { .. } => codes::analysis::SYMBOL_NAME_COLLISION,
            Self::SourceMapCollision { .. } => codes::analysis::SOURCE_MAP_COLLISION,
            Self::InvalidGeneratedIdentity { .. } => codes::analysis::INVALID_GENERATED_IDENTITY,
            Self::InvalidDefinition { .. } => codes::analysis::INVALID_DEFINITION,
            Self::InvalidSidecar(_) => codes::analysis::INVALID_SIDECAR,
            Self::Partition(PartitionError::MixedGroup { .. }) => codes::partition::MIXED_GROUP,
            Self::Partition(PartitionError::SignedIntegerLeak { .. }) => {
                codes::partition::SIGNED_INTEGER_LEAK
            }
            Self::Partition(PartitionError::ConfigurationVisibility(_)) => {
                codes::partition::CONFIGURATION_VISIBILITY
            }
        };
        let location = match self {
            Self::NameCollision { second_origin, .. }
            | Self::ListSymbolCollision { second_origin, .. }
            | Self::GeneratedSymbolCollision {
                origin: second_origin,
                ..
            }
            | Self::ReservedKName {
                origin: second_origin,
                ..
            } => second_origin
                .exact_authored_range()
                .map_or(Location::None, Location::Source),
            Self::InvalidDefinition { range, .. } => range
                .as_deref()
                .cloned()
                .map_or(Location::None, Location::Source),
            Self::InvalidEmittedName {
                origin: Some(origin),
                ..
            } => origin
                .exact_authored_range()
                .map_or(Location::None, Location::Source),
            Self::Partition(PartitionError::MixedGroup { origin, .. }) => origin
                .origin()
                .exact_authored_range()
                .map_or(Location::None, Location::Source),
            // No authored text is the subject: generated K, a sidecar, or a whole module.
            Self::UnsupportedShape { .. }
            | Self::InvalidProductionTemplate { .. }
            | Self::InvalidEmittedName { origin: None, .. }
            | Self::SourceMapCollision { .. }
            | Self::InvalidGeneratedIdentity { .. }
            | Self::InvalidSidecar(_)
            | Self::Partition(
                PartitionError::SignedIntegerLeak { .. }
                | PartitionError::ConfigurationVisibility(_),
            ) => Location::None,
        };
        let unlocated = matches!(location, Location::None);
        let mut diagnostic = Diagnostic::error(code, self.to_string(), location);
        if unlocated && let Some(item) = self.subject_item() {
            diagnostic = diagnostic.with_item(item.to_string());
        }
        if let Self::NameCollision { first_origin, .. } = self
            && let Some(range) = first_origin.exact_authored_range()
        {
            diagnostic = diagnostic.with_secondary(
                Label::new(Location::Source(range)).with_message("the first owner of the name"),
            );
        }
        match self {
            Self::NameCollision {
                namespace: CollisionNamespace::EmittedSymbol,
                ..
            } => {
                diagnostic = diagnostic.with_help(
                    "rename one of the declarations, or give one production another symbol with `#[k::symbol(\"path::Name\")]`; KRS never renames a symbol to resolve a collision",
                );
            }
            Self::GeneratedSymbolCollision { .. } => {
                diagnostic = diagnostic.with_help(
                    "rename the production, or give it another symbol with `#[k::symbol(\"path::Name\")]`",
                );
            }
            Self::ReservedKName { help, .. } => {
                diagnostic = diagnostic.with_help(*help);
            }
            _ => {}
        }
        diagnostic
    }
}

impl Error for LoweringError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidDefinition { error, .. } => Some(error),
            _ => None,
        }
    }
}

impl From<DefinitionValidationError> for LoweringError {
    fn from(value: DefinitionValidationError) -> Self {
        Self::InvalidDefinition {
            error: value,
            range: None,
            item: None,
        }
    }
}

impl From<IrIdentityError> for LoweringError {
    fn from(value: IrIdentityError) -> Self {
        Self::InvalidGeneratedIdentity {
            detail: value.to_string(),
            item: None,
        }
    }
}

impl LoweringError {
    /// An unsupported-shape error about no item yet: the sentence being lowered names it.
    fn unsupported_shape(node: &'static str, detail: impl Into<String>) -> Self {
        Self::UnsupportedShape {
            node,
            detail: detail.into(),
            item: None,
        }
    }

    /// The item the error is about, when it names one: an error without a range names its item
    /// instead, so a tool can still group it. A collision is located at its second owner and
    /// names both owners; a sidecar or partition failure is about the whole definition.
    #[must_use]
    pub fn subject_item(&self) -> Option<&StableItemId> {
        match self {
            Self::UnsupportedShape { item, .. }
            | Self::InvalidEmittedName { item, .. }
            | Self::SourceMapCollision { item, .. }
            | Self::InvalidGeneratedIdentity { item, .. }
            | Self::InvalidDefinition { item, .. } => item.as_deref(),
            Self::InvalidProductionTemplate { production, .. } => Some(production),
            Self::NameCollision { .. }
            | Self::GeneratedSymbolCollision { .. }
            | Self::ReservedKName { .. }
            | Self::ListSymbolCollision { .. }
            | Self::InvalidSidecar(_)
            | Self::Partition(
                PartitionError::MixedGroup { .. } | PartitionError::SignedIntegerLeak { .. },
            ) => None,
            Self::Partition(PartitionError::ConfigurationVisibility(hidden)) => {
                hidden.item.as_ref()
            }
        }
    }

    /// This error about `item` when it names none yet: the lowering of each sentence names the
    /// sentence's item, so the innermost frame that knows an item names it.
    #[must_use]
    pub fn within(mut self, item: &StableItemId) -> Self {
        match &mut self {
            Self::UnsupportedShape { item: slot, .. }
            | Self::InvalidEmittedName { item: slot, .. }
            | Self::SourceMapCollision { item: slot, .. }
            | Self::InvalidGeneratedIdentity { item: slot, .. }
            | Self::InvalidDefinition { item: slot, .. } => {
                if slot.is_none() {
                    *slot = Some(Box::new(item.clone()));
                }
            }
            Self::InvalidProductionTemplate { .. }
            | Self::NameCollision { .. }
            | Self::GeneratedSymbolCollision { .. }
            | Self::ReservedKName { .. }
            | Self::ListSymbolCollision { .. }
            | Self::InvalidSidecar(_)
            | Self::Partition(_) => {}
        }
        self
    }
}

/// Lowers one sentence of `item`, and a failure names the item.
fn of_item<T>(
    item: &StableItemId,
    lower: impl FnOnce() -> Result<T, LoweringError>,
) -> Result<T, LoweringError> {
    lower().map_err(|error| error.within(item))
}

/// Deterministically lowers a semantic theory to Definition IR.
///
/// One preflight pass assigns every module, symbol, and label identity and
/// rejects collisions before [`DefinitionIr`] construction. Every copied node
/// receives a fresh source-map key and an honest range-free `definition_ir`
/// transformation frame.
///
/// # Errors
///
/// Returns [`LoweringError`] for unsupported shapes, invalid templates or
/// names, naming/source-map collisions, or a failed Definition IR invariant.
pub fn lower_semantic_theory(theory: &SemanticTheory) -> Result<LoweredDefinition, LoweringError> {
    let partition = Partition::of(theory).map_err(LoweringError::Partition)?;
    let mut names = NamingPass::run(theory)?;
    let declarations = configuration_declarations(theory, &partition, &names)?;
    let partition =
        partition.with_configuration(configuration_report(theory, &names, &declarations));
    if let Some(split) = names.configuration.as_mut() {
        split.declares = declarations.productions;
        split.subsorts = declarations.subsorts;
        split.supplies = declarations.supplies;
    }
    let mut origins = OriginPass::default();
    let mut declared_production_groups = BTreeSet::new();
    let mut lowered_modules = Vec::new();
    let stdin = crate::console::stdin_cells(theory);
    for module in theory.modules() {
        let mut lower = |part| {
            lower_module(
                module,
                part,
                &names,
                &mut origins,
                &mut declared_production_groups,
                &stdin,
            )
        };
        if module.is_spec() {
            lowered_modules.push(lower(ModulePart::Whole)?.into_spec());
        } else if let Some(placement) = partition.module(module.id()) {
            // The program-syntax module is lowered first so that each group
            // with a program-syntax member is declared there.
            let syntax = lower(ModulePart::ProgramSyntax(placement))?
                .into_program_syntax(module.int_literals());
            let semantics = lower(ModulePart::Semantics(placement))?;
            let semantics = with_raw_builtin_sorts(semantics, Some(&syntax));
            lowered_modules.push(syntax);
            lowered_modules.push(semantics);
            if let Some(split) = names
                .configuration
                .as_ref()
                .filter(|split| split.configured == *module.id())
            {
                lowered_modules.push(lower_configuration_module(
                    theory,
                    module,
                    split,
                    &names,
                    &mut origins,
                    &mut declared_production_groups,
                )?);
            }
        } else {
            lowered_modules.push(with_raw_builtin_sorts(lower(ModulePart::Whole)?, None));
        }
    }
    check_signed_integer_leak(&lowered_modules)?;
    check_builtin_names(&lowered_modules, &names)?;
    if let Some(split) = &names.configuration {
        check_configuration_visibility(&lowered_modules, split)?;
    }
    let main_module = names.module(select_main_module(theory)?.id())?;
    // A validator failure is located at the innermost term the validator was checking, and
    // names the item whose sentence it was checking.
    let definition =
        DefinitionIr::new_located(main_module, lowered_modules).map_err(|failure| {
            let krs_ir_levels::DefinitionFailure { error, item, at } = *failure;
            LoweringError::InvalidDefinition {
                error,
                range: at
                    .and_then(|origin| origin.origin().exact_authored_range())
                    .map(Box::new),
                item: item.map(Box::new),
            }
        })?;
    let definition = definition
        .with_crate_names(theory.crate_names().iter().cloned())
        .map_err(|error| {
            LoweringError::unsupported_shape("package crate names", error.to_string())
        })?;
    let symbol_map = SymbolMap::from_definition(&definition)
        .map_err(|error| LoweringError::InvalidSidecar(error.to_string()))?;
    let source_map = SourceMap::from_definition(&definition)
        .map_err(|error| LoweringError::InvalidSidecar(error.to_string()))?;
    Ok(LoweredDefinition {
        definition,
        symbol_map,
        source_map,
        partition,
        semantic_keys: origins.semantic_keys,
    })
}

/// Records on each raw sentence of `module` every builtin sort its package
/// mentions (in `module` and its program-syntax module `syntax`), so the module
/// imports their full K modules: raw text is opaque and may use any of their
/// operations.
fn with_raw_builtin_sorts(
    module: DefinitionModule,
    syntax: Option<&DefinitionModule>,
) -> DefinitionModule {
    if !module
        .sentences()
        .iter()
        .any(|sentence| matches!(sentence, DefinitionSentence::Raw(_)))
    {
        return module;
    }
    let mut sorts = krs_ir_levels::k_surface::builtin_sorts(&module);
    if let Some(syntax) = syntax {
        sorts.extend(krs_ir_levels::k_surface::builtin_sorts(syntax));
    }
    module.map_sentences(|sentence| match sentence {
        DefinitionSentence::Raw(mut raw) => {
            raw.builtin_sorts.clone_from(&sorts);
            DefinitionSentence::Raw(raw)
        }
        other => other,
    })
}

/// Which part of a package module one Definition module holds.
#[derive(Clone, Copy)]
enum ModulePart<'a> {
    /// The unpartitioned framework module.
    Whole,
    /// `<NS>-SYNTAX`: sort declarations and the program-syntax grammar.
    ProgramSyntax(&'a ModulePlacement),
    /// `<NS>`: the rest of the grammar, the configuration, and the rules.
    Semantics(&'a ModulePlacement),
}

impl ModulePart<'_> {
    const fn has_sorts(self) -> bool {
        !matches!(self, Self::Semantics(_))
    }

    const fn has_semantics(self) -> bool {
        !matches!(self, Self::ProgramSyntax(_))
    }

    fn has(self, is_syntax: impl FnOnce(&ModulePlacement) -> bool) -> bool {
        match self {
            Self::Whole => true,
            Self::ProgramSyntax(placement) => is_syntax(placement),
            Self::Semantics(placement) => !is_syntax(placement),
        }
    }
}

/// Rejects an `int-literals = "unsigned"` program-syntax module that reaches
/// a signed program-syntax module importing `INT-SYNTAX`: K imports are
/// unions, so the signed literal would become program syntax.
fn check_signed_integer_leak(modules: &[DefinitionModule]) -> Result<(), LoweringError> {
    let syntax_modules = modules
        .iter()
        .filter(|module| module.role() == ModuleRole::ProgramSyntax)
        .map(|module| (module.id(), module))
        .collect::<BTreeMap<_, _>>();
    for module in syntax_modules.values() {
        if module.int_literals() != IntLiterals::Unsigned {
            continue;
        }
        let mut pending = module.imports().iter().collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        while let Some(import) = pending.pop() {
            if !seen.insert(import) {
                continue;
            }
            let Some(imported) = syntax_modules.get(import) else {
                continue;
            };
            if imported.int_literals() == IntLiterals::Signed
                && builtin_imports(imported, ImportPolicy::ProgramSyntax).contains("INT-SYNTAX")
            {
                return Err(LoweringError::Partition(
                    PartitionError::SignedIntegerLeak {
                        module: module.id().as_str().to_owned(),
                        signed: imported.id().as_str().to_owned(),
                    },
                ));
            }
            pending.extend(imported.imports());
        }
    }
    Ok(())
}

/// Refuses an authored sort or production that takes the name of a sort or symbol of a builtin
/// module the definition imports ([`crate::k_reserved`]): a symbol names one production in the
/// modules a definition imports, and a sort one sort, so the authored declaration would add to
/// K's. A module with a configuration imports `MAP` (K reads its initial values from a map).
fn check_builtin_names(
    modules: &[DefinitionModule],
    names: &NamingPass,
) -> Result<(), LoweringError> {
    let mut imports = BTreeSet::new();
    for module in modules {
        for policy in [ImportPolicy::SourceText, ImportPolicy::NativeFrontend] {
            imports.extend(builtin_imports(module, policy));
        }
        if module
            .sentences()
            .iter()
            .any(|sentence| matches!(sentence, DefinitionSentence::Configuration(_)))
        {
            imports.insert("MAP");
        }
    }
    let sorts = crate::k_reserved::imported_sorts(&imports);
    let symbols = crate::k_reserved::imported_symbols(&imports);
    let reserved = names
        .named_sorts
        .iter()
        .filter_map(|named| Some((named, sorts.get(named.0.as_str())?)))
        .chain(
            names
                .named_productions
                .iter()
                .filter_map(|named| Some((named, symbols.get(named.0.as_str())?))),
        )
        .next();
    match reserved {
        Some(((value, owner, origin), reserved)) => Err(LoweringError::ReservedKName {
            value: value.clone(),
            owner: owner.clone(),
            reserved: reserved.clone(),
            help: "rename the declaration, or give it another K name with `#[k::symbol(\"path::Name\")]`",
            origin: origin.clone(),
        }),
        None => Ok(()),
    }
}

#[derive(Default)]
struct NamingPass {
    modules: BTreeMap<ModuleId, ModuleId>,
    syntax_modules: BTreeMap<ModuleId, ModuleId>,
    sorts: BTreeMap<StableItemId, SymbolIdentity>,
    productions: BTreeMap<StableItemId, SymbolIdentity>,
    fixed_cells: BTreeMap<krs_ir::SemanticId, SymbolId>,
    /// Nested cells by nominal declaration, naming group-cell sorts.
    group_cells: BTreeMap<StableItemId, SymbolId>,
    rules: BTreeMap<StableItemId, LabelIdentity>,
    /// The root of every overload family member, including each root itself.
    overload_roots: BTreeMap<StableItemId, StableItemId>,
    /// The configured module's configuration module, when a dependency
    /// package's rules import the configured module back (FU-18).
    configuration: Option<ConfigurationSplit>,
    /// The keys each function evaluated in one instance of a Map collection receives.
    instance_keys: crate::instance_keys::InstanceKeys,
    /// The functions of the ends declared on a constructor: each is declared with one field,
    /// the pattern its equations place at the head of the main computation cell.
    end_heads: BTreeSet<StableItemId>,
    /// Each authored sort's K name, with the sort and its provenance.
    named_sorts: Vec<(String, String, OriginStack)>,
    /// Each production's symbol, with the production and its provenance.
    named_productions: Vec<(String, String, OriginStack)>,
    /// Compiler-synthesized monomorphic token conversion productions
    /// (`STRING.token2string` / `STRING.string2token`) for user `#[k::token]`
    /// sorts, keyed by `(sort_id, operation)` in deterministic order.
    token_conversions: BTreeMap<(StableItemId, krs_ir::TokenOperation), SynthesizedTokenConversion>,
}

/// One compiler-synthesized monomorphic token conversion production for a user
/// `#[k::token]` sort in Definition IR.
#[derive(Clone, Debug)]
struct SynthesizedTokenConversion {
    /// Assigned Definition IR symbol identity (`krsTokenToString_<hash>` / `krsTokenFromString_<hash>`).
    symbol: SymbolIdentity,
    /// The Semantic module that declares the user token sort.
    owner_module: ModuleId,
    /// Whether every use stays inside `owner_module` (not split config, not spec, not other modules).
    private: bool,
    /// Whether a split configuration module uses this conversion and therefore declares it.
    in_configuration_module: bool,
}

/// The configuration of the configured module `<NS>`, moved into a module
/// `<NS>-CONFIGURATION` of its own (FU-18).
///
/// A dependency package's rules name the definition's cells, so its module
/// imports the configured module, which imports the dependency back: K
/// rejects the cycle. Rust crates cannot depend on each other cyclically, so
/// such an import exists only for the configuration. The dependency's module
/// imports `<NS>-CONFIGURATION` instead, which imports `<NS>-SYNTAX` and every
/// import of `<NS>` that does not reach `<NS>`, and `<NS>` imports it too.
///
/// The configuration sentence may name only productions declared in its
/// module's import closure. A production's declaration needs only its sorts,
/// which the program-syntax modules declare, and its equations are rules of
/// the definition, which the initial term is evaluated in. So
/// `<NS>-CONFIGURATION` declares each production the configuration names
/// that its imports do not supply ([`configuration_declarations`]): the
/// equations stay in the module of the production's package, which reaches
/// `<NS>-CONFIGURATION` and so sees the declaration.
///
/// The configuration sentence is also typed in its module: a term may stand
/// where another sort is expected only by subsort sentences the module holds
/// or imports. A subsort sentence needs only its two sorts. So
/// `<NS>-CONFIGURATION` holds each subsort sentence the configuration's
/// typing reads that its imports do not supply ([`configuration_subsort_uses`]).
struct ConfigurationSplit {
    /// The configured semantic module.
    configured: ModuleId,
    /// The emitted configuration module.
    id: ModuleId,
    /// The modules whose import of `configured` closes a cycle.
    dependents: BTreeSet<ModuleId>,
    /// Every module other than `configured` that reaches `configured`.
    reaching: BTreeSet<ModuleId>,
    /// The productions the configuration module declares in place of their
    /// packages' semantics modules.
    declares: BTreeSet<StableItemId>,
    /// The subsort sentences the configuration module holds in place of
    /// their packages' semantics modules: each by its module and its index
    /// in the module's order.
    subsorts: BTreeSet<(ModuleId, usize)>,
    /// The semantics modules the configuration module imports beyond the
    /// configured module's own imports: each holds a production the
    /// configuration names or a subsort sentence its typing reads, and does
    /// not reach the configured module.
    supplies: BTreeSet<ModuleId>,
    /// The configured module's origin.
    origin: NodeOrigin,
}

impl ConfigurationSplit {
    /// Finds the dependency modules that import the configured module back,
    /// and every module that reaches the configured module.
    fn of(theory: &SemanticTheory) -> Result<Option<Self>, LoweringError> {
        let definition = theory
            .modules()
            .iter()
            .filter(|module| !module.is_spec())
            .map(|module| (module.id(), module))
            .collect::<BTreeMap<_, _>>();
        let Some((configured, origin)) = definition
            .values()
            .find(|module| module.configuration().is_some())
            .map(|module| (module.id().clone(), module.origin().clone()))
        else {
            return Ok(None);
        };
        // The modules `start` imports transitively; an import of the
        // configured module by a module in `cut` is not followed.
        let reach = |start: &ModuleId, cut: &BTreeSet<ModuleId>| {
            let mut seen = BTreeSet::new();
            let mut pending = vec![start];
            while let Some(id) = pending.pop() {
                let Some(module) = definition.get(id) else {
                    continue;
                };
                for import in module.imports() {
                    if !(cut.contains(id) && *import == configured) && seen.insert(import.clone()) {
                        pending.push(import);
                    }
                }
            }
            seen
        };
        let from_configured = reach(&configured, &BTreeSet::new());
        let dependents = definition
            .iter()
            .filter(|(id, module)| {
                from_configured.contains(**id) && module.imports().contains(&configured)
            })
            .map(|(id, _)| (*id).clone())
            .collect::<BTreeSet<_>>();
        if dependents.is_empty() {
            return Ok(None);
        }
        if let Some(id) = definition
            .keys()
            .find(|id| reach(id, &dependents).contains(**id))
        {
            return Err(LoweringError::unsupported_shape(
                "module import",
                format!(
                    "`{id}` imports itself through a cycle that does not pass through the configuration"
                ),
            ));
        }
        let reaching = definition
            .keys()
            .filter(|id| ***id != configured && reach(id, &BTreeSet::new()).contains(&configured))
            .map(|id| (*id).clone())
            .collect();
        let id = ModuleId::new(format!("{configured}{CONFIGURATION_SUFFIX}"))?;
        Ok(Some(Self {
            configured,
            id,
            dependents,
            reaching,
            declares: BTreeSet::new(),
            subsorts: BTreeSet::new(),
            supplies: BTreeSet::new(),
            origin,
        }))
    }

    /// The module `module`'s import of `import` names at Definition level:
    /// the configuration module when it closes a cycle.
    fn is_cut(&self, module: &ModuleId, import: &ModuleId) -> bool {
        *import == self.configured && self.dependents.contains(module)
    }
}

impl NamingPass {
    #[expect(
        clippy::too_many_lines,
        reason = "Keeps naming and collision checks together for all semantic item kinds."
    )]
    fn run(theory: &SemanticTheory) -> Result<Self, LoweringError> {
        let mut pass = Self {
            instance_keys: crate::instance_keys::InstanceKeys::of(theory.modules()),
            end_heads: theory
                .modules()
                .iter()
                .flat_map(SemanticModule::productions)
                .filter(|production| {
                    crate::ends::semantic_mark(production)
                        .is_some_and(|mark| mark.form == krs_ir::EndForm::Constructor)
                })
                .map(|production| production.id().clone())
                .collect(),
            ..Self::default()
        };
        let mut identities = Claims::new();
        // K's namespaces: sorts, symbols and cells are three, so each is claimed apart.
        let mut sort_claims = Claims::new();
        let mut emitted = Claims::new();
        let mut cell_claims = Claims::new();
        let mut cell_sort_claims = Claims::new();
        let mut labels = Claims::new();
        let mut modules = Claims::new();
        let mut list_owners = BTreeMap::<String, String>::new();
        let mut production_displays = BTreeMap::<String, String>::new();
        let mut production_symbols = Vec::<(String, String, OriginStack)>::new();
        let mut sort_names = Vec::<(String, String, OriginStack)>::new();
        let mut cells = Vec::<(String, Option<krs_ir::CellCollectionType>)>::new();
        let mut alias_spellings = Claims::new();

        for module in theory.modules() {
            validate_module_name(module.id().as_str())?;
            claim(
                &mut modules,
                module.id().as_str().to_owned(),
                format!("semantic module {}", module.id().as_str()),
                CollisionNamespace::Module,
                module.origin(),
            )?;
            pass.modules
                .insert(module.id().clone(), module.id().clone());
            if !is_framework_module(module.id()) && !module.is_spec() {
                let syntax = program_syntax_module_name(module.id().as_str());
                validate_module_name(&syntax)?;
                claim(
                    &mut modules,
                    syntax.clone(),
                    format!("program-syntax module of {}", module.id().as_str()),
                    CollisionNamespace::Module,
                    module.origin(),
                )?;
                pass.syntax_modules
                    .insert(module.id().clone(), ModuleId::new(syntax)?);
            }
            for sort in module.sorts() {
                let owner = stable_symbol_text(sort.id(), sort.explicit_symbol());
                let id = SymbolId::new(format!("sort:{}", lower_hex(owner.as_bytes())))?;
                let name = sort.explicit_symbol().map_or_else(
                    || sort.id().item_name().to_owned(),
                    |symbol| symbol.final_component().to_owned(),
                );
                validate_sort_name(&name, sort.origin().origin())
                    .map_err(|error| error.within(sort.id()))?;
                claim(
                    &mut identities,
                    id.as_str().to_owned(),
                    owner.clone(),
                    CollisionNamespace::SymbolId,
                    sort.origin(),
                )?;
                let description = format!(
                    "sort `{}` of {}",
                    rust_item_path(sort.id(), sort.id().item_name()),
                    sort.id().package().k_namespace()
                );
                if !is_framework_module(module.id()) {
                    sort_names.push((
                        name.clone(),
                        description.clone(),
                        sort.origin().origin().clone(),
                    ));
                }
                claim(
                    &mut sort_claims,
                    name.clone(),
                    description,
                    CollisionNamespace::EmittedSymbol,
                    sort.origin(),
                )?;
                pass.sorts.insert(
                    sort.id().clone(),
                    SymbolIdentity::new(id, name, SymbolKind::Sort)?
                        .with_declaration(declaration_path(theory, sort.id())?),
                );
            }
            for production in module.productions() {
                let owner = stable_symbol_text(production.id(), production.explicit_symbol());
                let id = SymbolId::new(format!("production:{}", lower_hex(owner.as_bytes())))?;
                let name = production_symbol_name(production, &owner);
                validate_label_name_at(
                    "production symbol",
                    &name,
                    Some(production.origin().origin()),
                )
                .map_err(|error| error.within(production.id()))?;
                claim(
                    &mut identities,
                    id.as_str().to_owned(),
                    owner.clone(),
                    CollisionNamespace::SymbolId,
                    production.origin(),
                )?;
                let display = production_display_name(production.id());
                let list = list_enum_name(production).map(str::to_owned);
                let description = production_owner(production, &display);
                if let Some(keyword) =
                    production
                        .items()
                        .iter()
                        .find_map(|item| match item.kind() {
                            GrammarProductionItemKind::Terminal { text } => {
                                crate::k_reserved::sentence_keyword(text)
                            }
                            _ => None,
                        })
                {
                    return Err(LoweringError::ReservedKName {
                        value: keyword.to_owned(),
                        owner: description,
                        reserved: format!(
                            "is a terminal K reads as a sentence keyword: K ends a sentence's text at a bare `{keyword}`, so a rule or claim that applies the production would end there"
                        ),
                        help: "spell the terminal otherwise, or rename the function whose name gives it",
                        origin: production.origin().origin().clone(),
                    });
                }
                production_symbols.push((
                    name.clone(),
                    description.clone(),
                    production.origin().origin().clone(),
                ));
                let claimed = claim(
                    &mut emitted,
                    name.clone(),
                    description,
                    CollisionNamespace::EmittedSymbol,
                    production.origin(),
                );
                if claimed.is_err() {
                    // R11: name the syntactic list whose derived symbol clashes.
                    let collision = match (&list, list_owners.get(&name)) {
                        (Some(list), _) => Some((
                            list.clone(),
                            production_displays.get(&name).cloned().unwrap_or_default(),
                        )),
                        (None, Some(list)) => Some((list.clone(), display.clone())),
                        (None, None) => None,
                    };
                    if let Some((list, other)) = collision {
                        return Err(LoweringError::ListSymbolCollision {
                            list,
                            other,
                            second_origin: production.origin().origin().clone(),
                        });
                    }
                    claimed?;
                }
                if let Some(list) = list {
                    list_owners.insert(name.clone(), list);
                }
                production_displays.insert(name.clone(), display);
                let symbol = SymbolIdentity::new(id, name, SymbolKind::Production)?;
                pass.productions.insert(
                    production.id().clone(),
                    if production.id().is_generated_production() {
                        symbol
                    } else {
                        symbol.with_declaration(declaration_path(theory, production.id())?)
                    },
                );
            }
            if let Some(configuration) = module.configuration() {
                name_fixed_cells(
                    configuration.cells(),
                    &mut pass.fixed_cells,
                    &mut pass.group_cells,
                    &mut identities,
                    &mut cell_claims,
                    &mut cell_sort_claims,
                    &mut cells,
                )?;
            }
            // Context aliases that share a name are one evaluation
            // strategy (K instantiates every alias with the strict label),
            // so the name is claimed once, by the first of them.
            let mut alias_names = BTreeSet::new();
            for alias in module.context_aliases() {
                validate_label_name("context alias", alias.name())
                    .map_err(|error| error.within(alias.id()))?;
                if !alias_names.insert(alias.name().to_owned()) {
                    continue;
                }
                claim(
                    &mut labels,
                    alias.name().to_owned(),
                    stable_item_text(alias.id()),
                    CollisionNamespace::EmittedLabel,
                    alias.origin(),
                )?;
                // K spells the name without `_` (`before_any` is `beforeAny`), so two names that
                // differ only there would be one K name and one evaluation strategy.
                claim(
                    &mut alias_spellings,
                    crate::emit::k_label_name(alias.name()),
                    format!("context alias `{}`", alias.name()),
                    CollisionNamespace::EmittedLabel,
                    alias.origin(),
                )?;
            }
            // A pattern's part is labelled as every claim is, so that it lowers alike; it stays
            // apart from the module's rules at every level.
            for rule in module.rules().iter().chain(module.pattern_parts()) {
                let owner = stable_item_text(rule.id());
                let id = LabelId::new(format!("rule:{}", lower_hex(owner.as_bytes())))?;
                let name = rule.label().map_or_else(
                    || match rule.relational_body() {
                        // A context's label (KF-021) defaults to its fn
                        // name with `_` written `-`; K derives the labels of
                        // its heat and cool rules from it. Here and for a
                        // configuration rule, an item name no K label spells
                        // (a non-ASCII letter) takes the hash label, as a
                        // term rule's does: a name is an identifier, not label text.
                        _ if rule.kind() == SentenceKind::Context => {
                            Some(rule.id().item_name().replace('_', "-"))
                                .filter(|name| validate_label_name("rule label", name).is_ok())
                                .unwrap_or_else(|| {
                                    LabelIdentity::fallback_name(&short_hash(&owner))
                                })
                        }
                        RuleBodyRef::Term(_) | RuleBodyRef::Predicate(_) => {
                            readable_rule_label(rule.id()).unwrap_or_else(|| {
                                LabelIdentity::fallback_name(&short_hash(&owner))
                            })
                        }
                        RuleBodyRef::Configuration { .. } => {
                            Some(lower_camel(rule.id().item_name()))
                                .filter(|name| validate_label_name("rule label", name).is_ok())
                                .unwrap_or_else(|| {
                                    LabelIdentity::fallback_name(&short_hash(&owner))
                                })
                        }
                    },
                    |label| label.name().to_owned(),
                );
                validate_label_name("rule label", &name)
                    .map_err(|error| error.within(rule.id()))?;
                claim(
                    &mut labels,
                    id.as_str().to_owned(),
                    owner.clone(),
                    CollisionNamespace::LabelId,
                    rule.origin(),
                )?;
                claim(
                    &mut labels,
                    name.clone(),
                    owner,
                    CollisionNamespace::EmittedLabel,
                    rule.origin(),
                )?;
                pass.rules
                    .insert(rule.id().clone(), LabelIdentity::new(id, name)?);
            }
        }
        if let Some(split) = ConfigurationSplit::of(theory)? {
            validate_module_name(split.id.as_str())?;
            claim(
                &mut modules,
                split.id.as_str().to_owned(),
                format!("configuration module of {}", split.configured.as_str()),
                CollisionNamespace::Module,
                &split.origin,
            )?;
            pass.configuration = Some(split);
        }
        let cell_names = cells
            .iter()
            .map(|(cell, _)| cell.clone())
            .collect::<Vec<_>>();
        let generated = k_generated_symbols(
            pass.sorts
                .values()
                .map(|sort| sort.emitted_name().to_owned())
                .collect(),
            &cell_names,
        );
        let reserved_sorts = crate::k_reserved::reserved_sorts(&cells);
        for (value, owner, origin) in &sort_names {
            if let Some(reserved) = reserved_sorts.get(value) {
                return Err(LoweringError::ReservedKName {
                    value: value.clone(),
                    owner: owner.clone(),
                    reserved: reserved.clone(),
                    help: "rename the sort, or give it another K name with `#[k::symbol(\"path::Name\")]`",
                    origin: origin.clone(),
                });
            }
        }
        pass.named_sorts = sort_names;
        pass.named_productions.clone_from(&production_symbols);
        for (value, owner, origin) in production_symbols {
            if let Some(generated) = generated.get(&value) {
                return Err(LoweringError::GeneratedSymbolCollision {
                    value,
                    owner,
                    generated: generated.clone(),
                    origin,
                });
            }
        }
        pass.overload_roots = overload_roots(theory)?;
        pass.token_conversions = plan_token_conversions(
            theory,
            &pass,
            &mut identities,
            &mut emitted,
            &generated,
        )?;
        Ok(pass)
    }

    /// Returns the synthesized token conversion symbol for `(sort, operation)`.
    fn token_conversion(
        &self,
        sort: &StableItemId,
        operation: krs_ir::TokenOperation,
    ) -> Result<&SymbolIdentity, LoweringError> {
        self.token_conversions
            .get(&(sort.clone(), operation))
            .map(|entry| &entry.symbol)
            .ok_or_else(|| {
                LoweringError::unsupported_shape(
                    "token conversion reference",
                    format!("no synthesized token conversion for {sort} ({operation})"),
                )
            })
    }

    /// Returns the symbol of the overload family root of `id`, when `id`
    /// belongs to a family.
    fn overload_root(&self, id: &StableItemId) -> Result<Option<SymbolId>, LoweringError> {
        self.overload_roots
            .get(id)
            .map(|root| Ok(self.production(root)?.id().clone()))
            .transpose()
    }

    fn sort(&self, id: &StableItemId) -> Result<SymbolIdentity, LoweringError> {
        self.sorts.get(id).cloned().ok_or_else(|| {
            LoweringError::unsupported_shape("sort reference", format!("no naming entry for {id}"))
        })
    }

    fn sort_id(&self, id: &StableItemId) -> Result<SymbolId, LoweringError> {
        Ok(self.sort(id)?.id().clone())
    }

    fn group_cell(&self, declaration: &StableItemId) -> Result<SymbolId, LoweringError> {
        self.group_cells.get(declaration).cloned().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "cell sort reference",
                format!("{declaration} is not the declaration of a configuration cell"),
            )
        })
    }

    fn fixed_cell(&self, cell: &krs_ir::SemanticId) -> Result<SymbolId, LoweringError> {
        self.fixed_cells.get(cell).cloned().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "cell sort reference",
                format!("{cell} is not a cell of the configuration"),
            )
        })
    }

    fn production(&self, id: &StableItemId) -> Result<SymbolIdentity, LoweringError> {
        self.productions.get(id).cloned().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "production reference",
                format!("no naming entry for {id}"),
            )
        })
    }

    /// The configuration module of `configured`, when its configuration has
    /// a module of its own (FU-18).
    fn configuration_module(&self, configured: &ModuleId) -> Option<&ModuleId> {
        self.configuration
            .as_ref()
            .filter(|split| split.configured == *configured)
            .map(|split| &split.id)
    }

    /// Whether the configuration module declares `production` in place of
    /// its package's semantics module.
    fn configuration_declares(&self, production: &StableItemId) -> bool {
        self.configuration
            .as_ref()
            .is_some_and(|split| split.declares.contains(production))
    }

    /// Whether the configuration module holds the subsort sentence at
    /// `index` of `module` in place of the module's semantics module.
    fn configuration_holds_subsort(&self, module: &ModuleId, index: usize) -> bool {
        self.configuration
            .as_ref()
            .is_some_and(|split| split.subsorts.contains(&(module.clone(), index)))
    }

    /// Whether `module`'s import of `import` exists only for the
    /// configuration and would close a cycle (FU-18).
    fn is_configuration_cut(&self, module: &ModuleId, import: &ModuleId) -> bool {
        self.configuration
            .as_ref()
            .is_some_and(|split| split.is_cut(module, import))
    }

    /// The Definition module a semantics module imports for `import`.
    fn semantics_import(
        &self,
        module: &ModuleId,
        import: &ModuleId,
    ) -> Result<ModuleId, LoweringError> {
        match &self.configuration {
            Some(split) if split.is_cut(module, import) => Ok(split.id.clone()),
            _ => self.module(import),
        }
    }

    fn module(&self, id: &ModuleId) -> Result<ModuleId, LoweringError> {
        self.modules.get(id).cloned().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "module reference",
                format!("no naming entry for {id}"),
            )
        })
    }

    /// Returns the module a program-syntax module imports for `id`: its
    /// `<NS>-SYNTAX` module, or the framework module itself.
    fn syntax_module(&self, id: &ModuleId) -> Result<ModuleId, LoweringError> {
        if is_framework_module(id) {
            return self.module(id);
        }
        self.syntax_modules.get(id).cloned().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "module reference",
                format!("no program-syntax naming entry for {id}"),
            )
        })
    }
}

fn name_fixed_cells(
    cells: &[FixedCell<SemanticSortRef, krs_ir::SemanticId>],
    lowered: &mut BTreeMap<krs_ir::SemanticId, SymbolId>,
    groups: &mut BTreeMap<StableItemId, SymbolId>,
    identities: &mut Claims,
    cell_claims: &mut Claims,
    cell_sort_claims: &mut Claims,
    named: &mut Vec<(String, Option<krs_ir::CellCollectionType>)>,
) -> Result<(), LoweringError> {
    for cell in cells {
        let owner = format!("configuration cell {}", cell.id().as_str());
        let id = SymbolId::new(format!("cell:{}", lower_hex(cell.id().as_str().as_bytes())))?;
        validate_cell_name(cell.name(), cell.origin().origin())?;
        if let Some((_, reserved)) = crate::k_reserved::K_CELLS
            .iter()
            .find(|(name, _)| *name == cell.name())
        {
            return Err(LoweringError::ReservedKName {
                value: cell.name().to_owned(),
                owner: format!("the cell `{}`", cell.field().unwrap_or(cell.name())),
                reserved: (*reserved).to_owned(),
                help: "give the cell another K name with `#[k::cell(name = \"..\")]`",
                origin: cell.origin().origin().clone(),
            });
        }
        // K names a cell's sort after the cell (`<call-stack>` has `CallStackCell`), so a cell
        // whose sort is the sort of a cell K adds takes K's sort.
        let sort = krs_ir_levels::k_surface::cell_sort_name(cell.name());
        if let Some((added, reserved)) = crate::k_reserved::K_CELLS
            .iter()
            .find(|(name, _)| krs_ir_levels::k_surface::cell_sort_name(name) == sort)
        {
            return Err(LoweringError::ReservedKName {
                value: cell.name().to_owned(),
                owner: format!("the cell `{}`", cell.field().unwrap_or(cell.name())),
                reserved: format!(
                    "K generates as the sort `{sort}` of `<{added}>`, the cell K {}",
                    reserved.strip_prefix("K ").unwrap_or(reserved)
                ),
                help: "give the cell another K name with `#[k::cell(name = \"..\")]`",
                origin: cell.origin().origin().clone(),
            });
        }
        named.push((cell.name().to_owned(), cell.collection_type()));
        claim(
            identities,
            id.as_str().to_owned(),
            owner.clone(),
            CollisionNamespace::SymbolId,
            cell.origin(),
        )?;
        let cell_owner = match cell.field() {
            Some(field) if field != cell.name() => {
                format!("the cell `<{}>` (field `{field}`)", cell.name())
            }
            _ => format!("the cell `<{}>`", cell.name()),
        };
        claim(
            cell_claims,
            cell.name().to_owned(),
            cell_owner.clone(),
            CollisionNamespace::EmittedCell,
            cell.origin(),
        )?;
        claim(
            cell_sort_claims,
            sort,
            cell_owner,
            CollisionNamespace::EmittedCellSort,
            cell.origin(),
        )?;
        if let Some(declaration) = cell.declaration() {
            groups.insert(declaration.clone(), id.clone());
        }
        lowered.insert(cell.id().clone(), id);
        if let FixedCellContent::Children { children } = cell.content() {
            name_fixed_cells(
                children,
                lowered,
                groups,
                identities,
                cell_claims,
                cell_sort_claims,
                named,
            )?;
        }
    }
    Ok(())
}

#[derive(Default)]
struct OriginPass {
    /// Each Definition IR key this pass gave, with the semantic key it lowers from.
    semantic_keys: BTreeMap<SourceMapKey, SourceMapKey>,
    /// The term the sentence being lowered passes for each Map collection's key, by collection
    /// cell ([`crate::instance_keys`]).
    keys: BTreeMap<krs_ir::SemanticId, KeyArgument>,
}

/// The term a sentence passes a function for one instance key.
#[derive(Clone)]
struct KeyArgument {
    sort: DefinitionSortRef,
    kind: KeyArgumentKind,
}

#[derive(Clone)]
enum KeyArgumentKind {
    Variable(krs_ir::SemanticId),
    Token(String),
}

impl KeyArgument {
    fn term(self, origin: NodeOrigin) -> Result<DefinitionTerm, LoweringError> {
        Ok(match self.kind {
            KeyArgumentKind::Variable(variable) => {
                DefinitionTerm::variable(origin, self.sort, variable)
            }
            KeyArgumentKind::Token(value) => DefinitionTerm::token(origin, self.sort, value)?,
        })
    }
}

impl OriginPass {
    fn lower(
        &mut self,
        semantic: &NodeOrigin,
        role: &'static str,
        item: Option<&StableItemId>,
        discriminator: Option<&str>,
    ) -> Result<NodeOrigin, LoweringError> {
        let mut seed = format!("{role}\0{}", semantic.key().as_str());
        if let Some(discriminator) = discriminator {
            seed.push('\0');
            seed.push_str(discriminator);
        }
        let key = SourceMapKey::new(format!("def.{role}.{}", short_hash(&seed)))?;
        if self
            .semantic_keys
            .insert(key.clone(), semantic.key().clone())
            .is_some()
        {
            return Err(LoweringError::SourceMapCollision {
                key,
                item: item.cloned().map(Box::new),
            });
        }
        let mut stack = semantic.origin().clone();
        stack.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: item.cloned(),
            label: Some(role.to_owned()),
        });
        Ok(NodeOrigin::new(key, stack))
    }

    /// [`Self::lower`] for a node this pass inserts: the inserted frame goes
    /// before the Definition IR frame, which stays last because readers take
    /// the last frame's item as the sentence's.
    fn lower_inserted(
        &mut self,
        semantic: &NodeOrigin,
        role: &'static str,
        item: Option<&StableItemId>,
        discriminator: Option<&str>,
        kind: krs_ir::InsertedNode,
    ) -> Result<NodeOrigin, LoweringError> {
        let mut stack = semantic.origin().clone();
        if stack.inserted().is_none() {
            stack.push(OriginFrame::inserted(kind, None));
        }
        self.lower(
            &NodeOrigin::new(semantic.key().clone(), stack),
            role,
            item,
            discriminator,
        )
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "Keeps module sentence lowering in source order in one traversal."
)]
fn lower_module(
    module: &SemanticModule,
    part: ModulePart<'_>,
    names: &NamingPass,
    origins: &mut OriginPass,
    declared_production_groups: &mut BTreeSet<ProductionGroupId>,
    stdin: &BTreeSet<krs_ir::SemanticId>,
) -> Result<DefinitionModule, LoweringError> {
    let mut sentences = Vec::new();
    let mut group_origins = BTreeMap::<ProductionGroupId, &NodeOrigin>::new();
    let productions = module
        .productions()
        .iter()
        .filter(|production| part.has(|placement| placement.production_is_syntax(production.id())))
        .filter(|production| !names.configuration_declares(production.id()))
        .collect::<Vec<_>>();
    for production in &productions {
        for attribute in production.attributes() {
            if let ProductionAttribute::Group { origin, group } = attribute {
                group_origins.entry(group.clone()).or_insert(origin);
            }
        }
    }
    let production_groups = group_origins
        .into_iter()
        .filter(|(group, _)| declared_production_groups.insert(group.clone()))
        .map(|(group, origin)| {
            let emitted_name = format!("krsgroup-{}", short_hash(group.as_str()));
            Ok(ProductionGroupIdentity::new(
                origins.lower(origin, "production-group", None, Some(group.as_str()))?,
                group,
                emitted_name,
            )?)
        })
        .collect::<Result<Vec<_>, LoweringError>>()?;
    let sorts = if part.has_sorts() {
        module.sorts()
    } else {
        &[]
    };
    for sort in sorts {
        sentences.push(of_item(sort.id(), || {
            Ok(DefinitionSentence::SyntaxSort(SyntaxSortSentence::new(
                origins.lower(sort.origin(), "syntax-sort", Some(sort.id()), None)?,
                names.sort(sort.id())?,
            )?))
        })?);
    }
    for (_, subsort) in module
        .subsorts()
        .iter()
        .enumerate()
        .filter(|(index, _)| part.has(|placement| placement.subsort_is_syntax(*index)))
        .filter(|(index, _)| !names.configuration_holds_subsort(module.id(), *index))
    {
        sentences.push(lower_subsort_sentence(subsort, names, origins)?);
    }

    for production in productions {
        sentences.push(lower_production_sentence(production, names, origins)?);
    }

    if part.has_semantics() {
        for sort in module.sorts() {
            for operation in krs_ir::TokenOperation::ALL {
                if let Some(entry) = names.token_conversions.get(&(sort.id().clone(), operation))
                    && entry.owner_module == *module.id()
                    && !entry.in_configuration_module
                {
                    sentences.push(lower_token_conversion_production(
                        sort, operation, entry, names, origins,
                    )?);
                }
            }
        }
    }

    for (index, precedence) in module
        .precedences()
        .iter()
        .enumerate()
        .filter(|(index, _)| part.has(|placement| placement.precedence_is_syntax(*index)))
    {
        sentences.push(DefinitionSentence::Precedence(
            PrecedenceRelation::new(
                origins.lower(
                    precedence.origin(),
                    "precedence",
                    None,
                    Some(&index.to_string()),
                )?,
                precedence.higher().to_vec(),
                precedence.lower().to_vec(),
            )
            .map_err(|error| LoweringError::unsupported_shape("precedence", error.to_string()))?,
        ));
    }
    for (index, associativity) in module
        .associativities()
        .iter()
        .enumerate()
        .filter(|(index, _)| part.has(|placement| placement.associativity_is_syntax(*index)))
    {
        sentences.push(DefinitionSentence::Associativity(
            GroupAssociativitySentence::new(
                origins.lower(
                    associativity.origin(),
                    "associativity",
                    None,
                    Some(&index.to_string()),
                )?,
                associativity.associativity(),
                associativity.groups().to_vec(),
            )
            .map_err(|error| {
                LoweringError::unsupported_shape("associativity", error.to_string())
            })?,
        ));
    }

    // Lexicals and layout scan programs, so they live with the program
    // syntax (KF-004).
    if part.has_sorts() {
        for lexical in module.lexicals() {
            sentences.push(DefinitionSentence::Lexical(
                LexicalSentence::new(
                    origins.lower(lexical.origin(), "lexical", None, Some(lexical.name()))?,
                    lexical.name(),
                    lexical.regex(),
                )
                .map_err(|error| LoweringError::unsupported_shape("lexical", error.to_string()))?,
            ));
        }
        for (index, layout) in module.layouts().iter().enumerate() {
            sentences.push(DefinitionSentence::Layout(
                LayoutSentence::new(
                    origins.lower(layout.origin(), "layout", None, Some(&index.to_string()))?,
                    layout.regex(),
                )
                .map_err(|error| LoweringError::unsupported_shape("layout", error.to_string()))?,
            ));
        }
    }

    if !part.has_semantics() {
        let id = names.syntax_module(module.id())?;
        // A dependency's program syntax never needs the configured package's.
        let imports = module
            .imports()
            .iter()
            .filter(|import| !names.is_configuration_cut(module.id(), import))
            .map(|import| names.syntax_module(import))
            .collect::<Result<BTreeSet<_>, _>>()?;
        return Ok(DefinitionModule::new(
            origins.lower(module.origin(), "module", None, Some(id.as_str()))?,
            id,
            imports.into_iter().collect(),
            production_groups,
            sentences,
        ));
    }

    if let Some(configuration) = module.configuration()
        && names.configuration_module(module.id()).is_none()
    {
        sentences.push(lower_configuration(configuration, names, origins)?);
    }

    for alias in module.context_aliases() {
        sentences.push(of_item(alias.id(), || {
            Ok(DefinitionSentence::ContextAlias(
                ContextAliasSentence::new(
                    origins.lower(alias.origin(), "context-alias", Some(alias.id()), None)?,
                    alias.id().clone(),
                    origins.lower(
                        alias.name_origin(),
                        "context-alias-name",
                        Some(alias.id()),
                        None,
                    )?,
                    alias.name().to_owned(),
                    origins.lower(
                        alias.here_origin(),
                        "context-alias-here",
                        Some(alias.id()),
                        None,
                    )?,
                    alias.here().clone(),
                    lower_variables(alias.variables(), names)?,
                    lower_configuration_pattern(alias.body(), names, origins)?,
                )
                .with_result(
                    alias
                        .result()
                        .map(|result| -> Result<_, LoweringError> {
                            Ok(krs_ir_levels::IrEvaluationResult::new(
                                origins.lower(
                                    result.origin(),
                                    "context-alias-result",
                                    Some(alias.id()),
                                    None,
                                )?,
                                lower_sort_ref(result.sort(), names)?,
                            ))
                        })
                        .transpose()?,
                ),
            ))
        })?);
    }

    for rule in module.rules().iter().chain(module.pattern_parts()) {
        sentences.push(of_item(rule.id(), || {
            Ok(DefinitionSentence::Rule(lower_rule_sentence(
                rule, names, origins, stdin,
            )?))
        })?);
    }

    for raw in module.raw_sentences() {
        sentences.push(DefinitionSentence::Raw(krs_ir::RawSentence {
            origin: origins.lower(&raw.origin, "raw-k", None, None)?,
            kind: raw.kind,
            text: raw.text.clone(),
            line: raw.line,
            column: raw.column,
            text_start: raw.text_start,
            builtin_sorts: BTreeSet::new(),
        }));
    }

    let mut imports = module
        .imports()
        .iter()
        .map(|import| names.semantics_import(module.id(), import))
        .collect::<Result<BTreeSet<_>, _>>()?;
    if matches!(part, ModulePart::Semantics(_)) {
        imports.insert(names.syntax_module(module.id())?);
    }
    if let Some(configuration) = names.configuration_module(module.id()) {
        imports.insert(configuration.clone());
    }
    Ok(DefinitionModule::new(
        origins.lower(module.origin(), "module", None, Some(module.id().as_str()))?,
        names.module(module.id())?,
        imports.into_iter().collect(),
        production_groups,
        sentences,
    ))
}

/// Lowers one subsort sentence of the semantic theory to its Definition IR sentence.
fn lower_subsort_sentence(
    subsort: &SemanticSubsort,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionSentence, LoweringError> {
    let item = match subsort.subsort() {
        SemanticSortRef::Declared(item) => Some(item),
        SemanticSortRef::Builtin(_)
        | SemanticSortRef::Cell(_)
        | SemanticSortRef::LeafCell(_)
        | SemanticSortRef::CellCollection(_)
        | SemanticSortRef::Parameter(_) => None,
    };
    Ok(DefinitionSentence::Subsort(SubsortSentence::new(
        origins.lower(
            subsort.origin(),
            "subsort",
            item,
            Some(&format!(
                "{}<:{}",
                subsort.subsort().stable_text(),
                subsort.supersort().stable_text()
            )),
        )?,
        lower_sort_ref(subsort.subsort(), names)?,
        lower_sort_ref(subsort.supersort(), names)?,
    )))
}

/// Lowers one production of the semantic theory to its Definition IR sentence.
fn lower_production_sentence(
    production: &SemanticProduction,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionSentence, LoweringError> {
    of_item(production.id(), || {
        Ok(DefinitionSentence::Production(
            ProductionSentence::new(
                origins.lower(
                    production.origin(),
                    "production",
                    Some(production.id()),
                    None,
                )?,
                names.production(production.id())?,
                lower_sort_ref(production.result_sort(), names)?,
                [
                    lower_production_items(production, names, origins)?,
                    key_items(production, names, origins)?,
                ]
                .concat(),
                lower_production_attributes(production, names, origins)?,
            )?
            .with_parameters(production.parameters().to_vec())
            .with_arguments(
                production
                    .field_arguments()
                    .iter()
                    .filter(|_| !names.end_heads.contains(production.id()))
                    .map(|(field, arguments)| {
                        Ok((field.clone(), lower_cell_arguments(arguments, names)?))
                    })
                    .collect::<Result<_, LoweringError>>()?,
                lower_cell_arguments(production.result_arguments(), names)?,
            ),
        ))
    })
}

/// Lowers one rule of the semantic theory to its Definition IR sentence, with the stream cells
/// `stdin` read as stream cells unless the rule is a claim.
fn lower_rule_sentence(
    rule: &krs_ir_levels::SemanticRule,
    names: &NamingPass,
    origins: &mut OriginPass,
    stdin: &BTreeSet<krs_ir::SemanticId>,
) -> Result<RuleSentence, LoweringError> {
    // A claim keeps its stream cells as ordinary List cells (see `crate::console`).
    let stdin = if rule.claim().is_some() {
        &BTreeSet::new()
    } else {
        stdin
    };
    let dropped = match rule.relational_body() {
        RuleBodyRef::Configuration { body, .. } => stdin_read_remainders(body, stdin),
        // The equation that makes a constructor's end `false` elsewhere takes any head: the
        // wildcard it writes for the head is no variable of the sentence lowered from it.
        RuleBodyRef::Term(body) => end_head_pattern(body, names)
            .and_then(|head| match head.kind() {
                SemanticTermKind::Variable { variable }
                    if variable.kind() == krs_ir::SemanticIdKind::Wildcard =>
                {
                    Some(BTreeSet::from([variable.clone()]))
                }
                _ => None,
            })
            .unwrap_or_default(),
        RuleBodyRef::Predicate(_) => BTreeSet::new(),
    };
    let (keys, key_variables, bound, replaced) = sentence_keys(rule, names)?;
    let kept = rule
        .variables()
        .iter()
        .filter(|variable| !dropped.contains(variable.id()) && !replaced.contains(variable.id()))
        .cloned()
        .collect::<Vec<_>>();
    let mut variables = lower_variables(&kept, names)?;
    variables.extend(key_variables);
    let outer = std::mem::replace(&mut origins.keys, keys);
    let sentence = lower_rule_sentence_body(rule, variables, &bound, names, origins, stdin);
    origins.keys = outer;
    sentence
}

/// [`lower_rule_sentence`] with its `variables` lowered and the keys it passes bound
/// ([`OriginPass::keys`]; `bound`, the key cells it binds to its holders' variables).
fn lower_rule_sentence_body(
    rule: &krs_ir_levels::SemanticRule,
    variables: Vec<krs_ir_levels::DefinitionVariable>,
    bound: &[(krs_ir::SemanticId, krs_ir::SemanticId, DefinitionSortRef)],
    names: &NamingPass,
    origins: &mut OriginPass,
    stdin: &BTreeSet<krs_ir::SemanticId>,
) -> Result<RuleSentence, LoweringError> {
    let label = names.rules.get(rule.id()).cloned().ok_or_else(|| {
        LoweringError::unsupported_shape("rule", format!("no naming entry for {}", rule.id()))
    })?;
    let rule_origin = rule.label().map_or(rule.origin(), |value| value.origin());
    let origin = origins.lower(rule_origin, "rule", Some(rule.id()), None)?;
    let mut end_context = None;
    let sentence = match rule.relational_body() {
        // An equation of a constructor's end: the head its function is declared with is the
        // head of the main computation cell, which the equation reads as its function context.
        RuleBodyRef::Term(body) if end_head_pattern(body, names).is_some() => {
            let (rewrite, context) = end_head_rewrite(body, rule.id(), names, origins)?;
            end_context = context;
            RuleSentence::new(origin, label, rule.kind(), variables, rewrite)?
        }
        // A term rule at the head of the main cell that passes the keys of the instances
        // holding the main cell is written as the main cell's clause, beside the key cells.
        RuleBodyRef::Term(body) if names.instance_keys.completes(rule) => {
            let lowered = main_cell_rewrite(body, rule.id(), names, origins)?;
            RuleSentence::new_configuration(
                origin,
                label,
                krs_ir::ConfigurationSentenceKind::Transition,
                variables,
                bind_key_clauses(lowered, bound, body.origin(), rule.id(), names, origins)?,
            )
        }
        RuleBodyRef::Term(body) => RuleSentence::new(
            origin,
            label,
            rule.kind(),
            variables,
            lower_rule_rewrite(body, names, origins)?,
        )?,
        RuleBodyRef::Configuration { kind, body } => {
            let lowered = lower_configuration_rewrite(body, names, origins, stdin)?;
            RuleSentence::new_configuration(
                origin,
                label,
                kind,
                variables,
                bind_key_clauses(lowered, bound, body.origin(), rule.id(), names, origins)?,
            )
        }
        RuleBodyRef::Predicate(body) => RuleSentence::new_predicate(
            origin,
            label,
            variables,
            krs_ir_levels::IrPredicateRewrite::new(
                origins.lower(body.origin(), "predicate-rewrite", Some(rule.id()), None)?,
                lower_predicate(body.lhs(), rule.id(), names, origins)?,
                lower_predicate(body.rhs(), rule.id(), names, origins)?,
            ),
        ),
    };
    let sentence = lower_rule_metadata(sentence, rule, names, origins)?;
    if end_context.is_some() {
        return Ok(sentence.with_function_context(end_context));
    }
    match (sentence.function_context(), rule.function_context()) {
        (Some(context), Some(semantic)) if !bound.is_empty() => {
            let context =
                bind_key_cells(context, bound, semantic.origin(), rule.id(), names, origins)?;
            Ok(sentence.with_function_context(Some(context)))
        }
        _ => Ok(sentence),
    }
}

/// The naming of a lowered theory, kept to lower one rule of it again: a rule lowered here is
/// the sentence [`lower_semantic_theory`] gives it, under the same symbols, labels and keys.
pub(crate) struct RuleLowering {
    names: NamingPass,
    stdin: BTreeSet<krs_ir::SemanticId>,
}

impl RuleLowering {
    /// The synthesized token conversion labels, with their semantic operation and sort.
    pub(crate) fn token_conversions(
        &self,
    ) -> impl Iterator<Item = (&str, krs_ir::TokenOperation, &StableItemId)> {
        self.names
            .token_conversions
            .iter()
            .map(|((sort, operation), entry)| (entry.symbol.emitted_name(), *operation, sort))
    }

    /// The naming of `theory`, as [`lower_semantic_theory`] computes it.
    pub(crate) fn new(theory: &SemanticTheory) -> Result<Self, LoweringError> {
        Ok(Self {
            names: NamingPass::run(theory)?,
            stdin: crate::console::stdin_cells(theory),
        })
    }

    /// The Definition IR sentence of `rule`, and the semantic key of each of its nodes.
    pub(crate) fn lower(
        &self,
        rule: &krs_ir_levels::SemanticRule,
    ) -> Result<(RuleSentence, BTreeMap<SourceMapKey, SourceMapKey>), LoweringError> {
        let mut origins = OriginPass::default();
        let sentence = lower_rule_sentence(rule, &self.names, &mut origins, &self.stdin)?;
        Ok((sentence, origins.semantic_keys))
    }

    /// The symbol of each production, by its declaration.
    pub(crate) const fn productions(&self) -> &BTreeMap<StableItemId, SymbolIdentity> {
        &self.names.productions
    }

    /// The number of instance keys the function `production` receives after its own arguments
    /// ([`crate::instance_keys`]); zero for a production that receives none.
    pub(crate) fn instance_keys(&self, production: &StableItemId) -> usize {
        self.names.instance_keys.function(production).len()
    }

    /// The cell sort symbol of each nested cell's declaration.
    pub(crate) const fn group_cells(&self) -> &BTreeMap<StableItemId, SymbolId> {
        &self.names.group_cells
    }

    /// The fixed cell of each cell identity.
    pub(crate) const fn fixed_cells(&self) -> &BTreeMap<krs_ir::SemanticId, SymbolId> {
        &self.names.fixed_cells
    }

    /// The lowered sort of `sort`.
    pub(crate) fn sort(&self, sort: &SemanticSortRef) -> Result<DefinitionSortRef, LoweringError> {
        lower_sort_ref(sort, &self.names)
    }
}

/// What the configuration module holds in place of packages' semantics
/// modules, and what it imports for the same purpose.
#[derive(Default)]
struct ConfigurationDeclarations {
    /// The productions the configuration module declares.
    productions: BTreeSet<StableItemId>,
    /// The subsort sentences the configuration module holds, each by its
    /// module and its index in the module's order.
    subsorts: BTreeSet<(ModuleId, usize)>,
    /// The semantics modules the configuration module imports beyond the
    /// configured module's own imports.
    supplies: BTreeSet<ModuleId>,
}

/// The sentences the configuration module holds and the semantics modules it
/// imports beyond the configured module's own imports, when the configuration
/// has a module of its own.
///
/// A K module sees its own sentences and those of the modules it imports,
/// and the configuration sentence is read in its module. It depends on the
/// declaration of each sort it names, on the declaration of each production
/// its initial terms apply, and on each subsort sentence by which one of its
/// terms stands where another sort is expected
/// ([`configuration_subsort_uses`]). The configuration module must hold or
/// import each of them.
///
/// The configuration module's imports supply the program syntax of every
/// package the configured package reaches, which declares every sort, and
/// the whole of each package that does not reach the configured package. A
/// production or subsort sentence the configuration depends on that is in
/// neither is in a semantics module at or above the configuration. When that
/// module does not reach the configured one, the configuration module
/// imports it. Otherwise the configuration module holds the sentence itself:
/// a production's declaration and a subsort sentence each need only their
/// sorts. A production is refused when one of its sorts is a cell sort or a
/// sentence of its package orders its group.
///
/// A use that sentences the configuration module already sees justify moves
/// no sentence. Otherwise every subsort sentence on a chain from the term's
/// sort to the expected one is held or imported.
///
/// # Errors
///
/// Returns [`PartitionError::ConfigurationVisibility`] for a production the
/// configuration module can neither import nor declare.
fn configuration_declarations(
    theory: &SemanticTheory,
    partition: &Partition,
    names: &NamingPass,
) -> Result<ConfigurationDeclarations, LoweringError> {
    let Some(split) = &names.configuration else {
        return Ok(ConfigurationDeclarations::default());
    };
    let modules = theory
        .modules()
        .iter()
        .filter(|module| !module.is_spec())
        .map(|module| (module.id(), module))
        .collect::<BTreeMap<_, _>>();
    let Some(configuration) = modules
        .get(&split.configured)
        .and_then(|module| module.configuration())
    else {
        return Ok(ConfigurationDeclarations::default());
    };
    // The symbols are read from the lowered sentence, as the check of the
    // lowered modules reads them; this lowering's origins are discarded.
    let DefinitionSentence::Configuration(sentence) =
        lower_configuration(configuration, names, &mut OriginPass::default())?
    else {
        return Ok(ConfigurationDeclarations::default());
    };
    let mentioned = krs_ir_levels::k_surface::configuration_symbols(&sentence);
    // The modules the configuration module imports whole.
    let mut whole = BTreeSet::new();
    let mut pending = modules
        .get(&split.configured)
        .into_iter()
        .flat_map(|module| module.imports())
        .filter(|import| !split.reaching.contains(*import))
        .collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        if whole.insert(id)
            && let Some(module) = modules.get(id)
        {
            pending.extend(module.imports());
        }
    }
    let mut declares = BTreeSet::new();
    let mut supplies = BTreeSet::new();
    for module in theory.modules().iter().filter(|module| !module.is_spec()) {
        if whole.contains(module.id()) {
            continue;
        }
        // The framework module is not partitioned: every program-syntax
        // module reaches it whole.
        let Some(placement) = partition.module(module.id()) else {
            continue;
        };
        let above = *module.id() == split.configured || split.reaching.contains(module.id());
        for production in module.productions() {
            if !mentioned.contains(names.production(production.id())?.id())
                || placement.production_is_syntax(production.id())
            {
                continue;
            }
            if !above {
                supplies.insert(module.id().clone());
                continue;
            }
            if let Some(obstacle) = configuration_obstacle(module, production) {
                return Err(LoweringError::Partition(configuration_visibility(
                    split,
                    names.production(production.id())?.emitted_name().to_owned(),
                    Some(module),
                    obstacle,
                    Some(production),
                )));
            }
            declares.insert(production.id().clone());
            // A syntactic list's cons and terminator are one K sentence.
            for other in module.productions() {
                if list_cons(other) == Some(production.id())
                    || list_cons(production) == Some(other.id())
                {
                    declares.insert(other.id().clone());
                }
            }
        }
    }
    for entry in names.token_conversions.values() {
        if !entry.in_configuration_module
            && mentioned.contains(entry.symbol.id())
            && !whole.contains(&entry.owner_module)
        {
            supplies.insert(entry.owner_module.clone());
        }
    }
    let subsorts = configuration_subsorts(
        theory,
        partition,
        names,
        split,
        &sentence,
        &whole,
        &mut supplies,
    )?;
    Ok(ConfigurationDeclarations {
        productions: declares,
        subsorts,
        supplies,
    })
}

/// The subsort sentences the configuration module holds in place of their
/// packages' semantics modules, each by its module and its index in the
/// module's order; `supplies` gains each module the configuration module
/// imports for a subsort sentence instead ([`configuration_declarations`]).
///
/// `sentence` is the lowered configuration, and `whole` the modules the
/// configuration module imports whole.
fn configuration_subsorts(
    theory: &SemanticTheory,
    partition: &Partition,
    names: &NamingPass,
    split: &ConfigurationSplit,
    sentence: &krs_ir_levels::ConfigurationSentence,
    whole: &BTreeSet<&ModuleId>,
    supplies: &mut BTreeSet<ModuleId>,
) -> Result<BTreeSet<(ModuleId, usize)>, LoweringError> {
    let mentioned = krs_ir_levels::k_surface::configuration_symbols(sentence);
    let mut applied = BTreeMap::new();
    for production in theory
        .modules()
        .iter()
        .filter(|module| !module.is_spec())
        .flat_map(SemanticModule::productions)
    {
        let symbol = names.production(production.id())?;
        if mentioned.contains(symbol.id())
            && let DefinitionSentence::Production(lowered) =
                lower_production_sentence(production, names, &mut OriginPass::default())?
        {
            applied.insert(symbol.id().clone(), lowered);
        }
    }
    let k_item = theory
        .modules()
        .iter()
        .filter(|module| is_framework_module(module.id()))
        .flat_map(SemanticModule::sorts)
        .find(|sort| sort.id().item_name() == K_ITEM)
        .map(|sort| names.sort(sort.id()))
        .transpose()?;
    let uses =
        configuration_subsort_uses(sentence, &applied, k_item.as_ref().map(SymbolIdentity::id));
    let mut edges = Vec::new();
    for module in theory.modules().iter().filter(|module| !module.is_spec()) {
        // A program-syntax module, the framework module and a module
        // imported whole are below the configuration.
        let placement = partition
            .module(module.id())
            .filter(|_| !whole.contains(module.id()));
        for (index, subsort) in module.subsorts().iter().enumerate() {
            edges.push(SubsortEdge {
                subsort: lower_sort_ref(subsort.subsort(), names)?,
                supersort: lower_sort_ref(subsort.supersort(), names)?,
                holder: placement
                    .filter(|placement| !placement.subsort_is_syntax(index))
                    .map(|_| (module.id(), index)),
            });
        }
    }
    let seen = edges
        .iter()
        .filter(|edge| edge.holder.is_none())
        .collect::<Vec<_>>();
    let every = edges.iter().collect::<Vec<_>>();
    let mut subsorts = BTreeSet::new();
    for (found, required) in &uses {
        if has_chain(&seen, found, required) {
            continue;
        }
        for (module, index) in chain_edges(&every, found, required)
            .into_iter()
            .filter_map(|edge| edge.holder)
        {
            if *module == split.configured || split.reaching.contains(module) {
                subsorts.insert((module.clone(), index));
            } else {
                supplies.insert(module.clone());
            }
        }
    }
    Ok(subsorts)
}

/// The item name of the framework sort every other sort but `K` is a subsort of.
const K_ITEM: &str = "KItem";

/// One subsort sentence of the theory, at Definition level.
struct SubsortEdge<H> {
    subsort: DefinitionSortRef,
    supersort: DefinitionSortRef,
    /// What tells the sentence apart from those the configuration module
    /// sees through its imports; `None` for a sentence it sees.
    holder: Option<H>,
}

/// The sorts `sort` reaches along `edges`, upwards or `down`wards, with itself.
fn sort_closure<'a, H>(
    edges: &[&'a SubsortEdge<H>],
    sort: &'a DefinitionSortRef,
    down: bool,
) -> BTreeSet<&'a DefinitionSortRef> {
    let mut reached = BTreeSet::from([sort]);
    let mut pending = vec![sort];
    while let Some(sort) = pending.pop() {
        for edge in edges {
            let (from, to) = if down {
                (&edge.supersort, &edge.subsort)
            } else {
                (&edge.subsort, &edge.supersort)
            };
            if from == sort && reached.insert(to) {
                pending.push(to);
            }
        }
    }
    reached
}

/// Whether `edges` make `found` a subsort of `required`.
fn has_chain<'a, H>(
    edges: &[&'a SubsortEdge<H>],
    found: &'a DefinitionSortRef,
    required: &'a DefinitionSortRef,
) -> bool {
    sort_closure(edges, found, false).contains(required)
}

/// Every sentence of `edges` on a chain from `found` up to `required`.
fn chain_edges<'a, H>(
    edges: &[&'a SubsortEdge<H>],
    found: &'a DefinitionSortRef,
    required: &'a DefinitionSortRef,
) -> Vec<&'a SubsortEdge<H>> {
    let above = sort_closure(edges, found, false);
    let below = sort_closure(edges, required, true);
    edges
        .iter()
        .copied()
        .filter(|edge| above.contains(&edge.subsort) && below.contains(&edge.supersort))
        .collect()
}

/// The uses of the subsort order in the typing of `configuration`: each pair
/// of the sort of a term and the different sort its position expects.
///
/// The positions are those the Definition IR's typing judges by the subsort
/// order: a leaf cell's content at the cell's sort, which the emitted
/// configuration states by a cast; an input's default at the input's sort; an
/// argument at the sort its production, at the application's instance, or its
/// builtin operation declares; and the two sides of a rewrite, an aliased
/// pattern and an alternative at the sort of the term they form. `applied`
/// holds the productions the configuration applies.
///
/// A position that expects `K` or `KItem` is left out: every sort but `K` is
/// a `KItem` in every K module, by no sentence of the definition.
fn configuration_subsort_uses(
    configuration: &krs_ir_levels::ConfigurationSentence,
    applied: &BTreeMap<SymbolId, ProductionSentence>,
    k_item: Option<&SymbolId>,
) -> BTreeSet<(DefinitionSortRef, DefinitionSortRef)> {
    let mut uses = SubsortUses {
        applied,
        k_item,
        found: BTreeSet::new(),
    };
    uses.cells(configuration.cells(), configuration.initializer());
    for variable in configuration.variables() {
        if let Some(default) = variable.default() {
            uses.place(default, variable.sort());
            uses.term(default);
        }
    }
    uses.found
}

/// The walk of [`configuration_subsort_uses`].
struct SubsortUses<'a> {
    applied: &'a BTreeMap<SymbolId, ProductionSentence>,
    k_item: Option<&'a SymbolId>,
    found: BTreeSet<(DefinitionSortRef, DefinitionSortRef)>,
}
impl SubsortUses<'_> {
    fn place(&mut self, term: &DefinitionTerm, required: &DefinitionSortRef) {
        let automatic = match required {
            DefinitionSortRef::Builtin(krs_ir::BuiltinSort::KSequence) => true,
            DefinitionSortRef::Declared(sort) => Some(sort) == self.k_item,
            _ => false,
        };
        if !automatic && term.sort() != required {
            self.found.insert((term.sort().clone(), required.clone()));
        }
    }

    fn term(&mut self, term: &DefinitionTerm) {
        match term.kind() {
            krs_ir_levels::DefinitionTermKind::Application {
                application: ApplicationRef::Declared(symbol),
                arguments,
                instance,
                ..
            } => {
                if let Some(production) = self.applied.get(symbol) {
                    let sorts = production
                        .items()
                        .iter()
                        .filter_map(|item| match item.kind() {
                            GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                            GrammarProductionItemKind::Terminal { .. }
                            | GrammarProductionItemKind::RegexTerminal { .. } => None,
                        });
                    for (argument, sort) in arguments.iter().zip(sorts) {
                        let sort = match sort {
                            DefinitionSortRef::Parameter(name) => production
                                .parameters()
                                .iter()
                                .position(|parameter| parameter == name)
                                .and_then(|index| instance.get(index))
                                .unwrap_or(sort),
                            _ => sort,
                        };
                        self.place(argument, &sort.clone());
                    }
                }
            }
            krs_ir_levels::DefinitionTermKind::Application {
                application: ApplicationRef::Builtin(operation),
                arguments,
                ..
            } => {
                for (argument, sort) in arguments.iter().zip(operation.argument_sorts()) {
                    match sort {
                        krs_ir::OperationSort::Builtin(sort) => {
                            self.place(argument, &DefinitionSortRef::Builtin(*sort));
                        }
                        // The operation's instance is its result's sort.
                        krs_ir::OperationSort::Parameter
                            if matches!(
                                operation.result_sort(),
                                krs_ir::OperationSort::Parameter
                            ) =>
                        {
                            self.place(argument, term.sort());
                        }
                        krs_ir::OperationSort::Parameter | krs_ir::OperationSort::K => {}
                    }
                }
            }
            krs_ir_levels::DefinitionTermKind::Rewrite { from, to } => {
                self.place(from, term.sort());
                self.place(to, term.sort());
            }
            krs_ir_levels::DefinitionTermKind::As { pattern, .. } => {
                self.place(pattern, term.sort());
            }
            krs_ir_levels::DefinitionTermKind::Or { alternatives } => {
                for alternative in alternatives {
                    self.place(alternative, term.sort());
                }
            }
            _ => {}
        }
        for child in term.children() {
            self.term(child);
        }
    }

    fn cells(
        &mut self,
        cells: &[FixedCell<DefinitionSortRef, SymbolId>],
        initializer: &[FixedInitializerCell<SymbolId, DefinitionTerm>],
    ) {
        for cell in cells {
            let Some(value) = initializer.iter().find(|value| value.cell() == cell.id()) else {
                continue;
            };
            match (cell.content(), value.content()) {
                (FixedCellContent::Term { sort, .. }, FixedInitializerContent::Term { term }) => {
                    self.place(term, sort);
                    self.term(term);
                }
                (
                    FixedCellContent::Children { children },
                    FixedInitializerContent::Children { children: values },
                ) => self.cells(children, values),
                _ => {}
            }
        }
    }
}

/// The hoisted sentences `krs check --partition` reports.
fn configuration_report(
    theory: &SemanticTheory,
    names: &NamingPass,
    declarations: &ConfigurationDeclarations,
) -> Option<crate::partition::ConfigurationReport> {
    let split = names.configuration.as_ref()?;
    let mut held = Vec::new();
    for module in theory.modules().iter().filter(|module| !module.is_spec()) {
        for (index, subsort) in module.subsorts().iter().enumerate() {
            if declarations
                .subsorts
                .contains(&(module.id().clone(), index))
            {
                held.push((
                    format!(
                        "subsort {} ::= {}",
                        crate::partition::sort_display(subsort.supersort()),
                        crate::partition::sort_display(subsort.subsort())
                    ),
                    module.id().clone(),
                ));
            }
        }
        for production in module.productions() {
            if declarations.productions.contains(production.id()) {
                held.push((
                    format!("production {}", production_display_name(production.id())),
                    module.id().clone(),
                ));
            }
        }
    }
    (!held.is_empty()).then(|| crate::partition::ConfigurationReport::new(split.id.clone(), held))
}

/// The cons production of the syntactic list `production` terminates.
fn list_cons(production: &SemanticProduction) -> Option<&StableItemId> {
    production
        .attributes()
        .iter()
        .find_map(|attribute| match attribute {
            ProductionAttribute::ListTerminator { cons, .. } => Some(cons),
            _ => None,
        })
}

/// The groups of `production`.
fn production_groups(production: &SemanticProduction) -> impl Iterator<Item = &ProductionGroupId> {
    production
        .attributes()
        .iter()
        .filter_map(|attribute| match attribute {
            ProductionAttribute::Group { group, .. } => Some(group),
            _ => None,
        })
}

/// Whether a precedence or associativity sentence of `module` names `group`.
fn group_is_ordered(module: &SemanticModule, group: &ProductionGroupId) -> bool {
    module.precedences().iter().any(|precedence| {
        precedence
            .higher()
            .iter()
            .chain(precedence.lower())
            .any(|ordered| ordered == group)
    }) || module
        .associativities()
        .iter()
        .any(|associativity| associativity.groups().contains(group))
}

/// Why the configuration module cannot declare `production` of `module`.
fn configuration_obstacle(
    module: &SemanticModule,
    production: &SemanticProduction,
) -> Option<ConfigurationObstacle> {
    let cell_sort = std::iter::once(production.result_sort())
        .chain(
            production
                .items()
                .iter()
                .filter_map(|item| match item.kind() {
                    GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                    GrammarProductionItemKind::Terminal { .. }
                    | GrammarProductionItemKind::RegexTerminal { .. } => None,
                }),
        )
        .find(|sort| {
            matches!(
                sort,
                SemanticSortRef::Cell(_)
                    | SemanticSortRef::LeafCell(_)
                    | SemanticSortRef::CellCollection(_)
            )
        });
    if let Some(sort) = cell_sort {
        return Some(ConfigurationObstacle::CellSort {
            sort: crate::partition::sort_display(sort),
        });
    }
    production_groups(production)
        .any(|group| group_is_ordered(module, group))
        .then_some(ConfigurationObstacle::OrderedGroup)
}

/// The error for a symbol the configuration names that its module can
/// neither import nor declare.
fn configuration_visibility(
    split: &ConfigurationSplit,
    symbol: String,
    owner: Option<&SemanticModule>,
    obstacle: ConfigurationObstacle,
    production: Option<&SemanticProduction>,
) -> PartitionError {
    // Program syntax is an arrangement that works only when every production
    // the sentences order with this one can be program syntax too: a
    // sentence is in the program-syntax module only when each group it names
    // has a member there.
    let program = match (&obstacle, owner, production) {
        (ConfigurationObstacle::OrderedGroup, Some(module), Some(production)) => {
            let mut groups = production_groups(production).collect::<BTreeSet<_>>();
            loop {
                let before = groups.len();
                for precedence in module.precedences() {
                    let named = || precedence.higher().iter().chain(precedence.lower());
                    if named().any(|group| groups.contains(group)) {
                        groups.extend(named());
                    }
                }
                for associativity in module.associativities() {
                    if associativity
                        .groups()
                        .iter()
                        .any(|group| groups.contains(group))
                    {
                        groups.extend(associativity.groups());
                    }
                }
                if groups.len() == before {
                    break;
                }
            }
            module
                .productions()
                .iter()
                .filter(|member| production_groups(member).any(|group| groups.contains(group)))
                .all(crate::partition::could_be_program_syntax)
        }
        _ => false,
    };
    PartitionError::ConfigurationVisibility(Box::new(ConfigurationVisibility {
        module: split.id.as_str().to_owned(),
        configured: split.configured.as_str().to_owned(),
        dependents: split
            .dependents
            .iter()
            .map(|id| id.as_str().to_owned())
            .collect(),
        symbol,
        owner: owner.map(|module| module.id().as_str().to_owned()),
        obstacle,
        program,
        item: production.map(|production| production.id().clone()),
    }))
}

/// Lowers the configured module's configuration into its own module
/// (FU-18), which imports the module's program syntax, every import of the
/// module that does not reach it, and the modules `split` supplies, and
/// holds the subsort sentences and declares the productions `split` names.
fn lower_configuration_module(
    theory: &SemanticTheory,
    module: &SemanticModule,
    split: &ConfigurationSplit,
    names: &NamingPass,
    origins: &mut OriginPass,
    declared_production_groups: &mut BTreeSet<ProductionGroupId>,
) -> Result<DefinitionModule, LoweringError> {
    let configuration = module.configuration().ok_or_else(|| {
        LoweringError::unsupported_shape(
            "configuration module",
            format!("{} has no configuration", module.id()),
        )
    })?;
    let mut sentences = Vec::new();
    for owner in theory.modules().iter().filter(|module| !module.is_spec()) {
        for (index, subsort) in owner.subsorts().iter().enumerate() {
            if split.subsorts.contains(&(owner.id().clone(), index)) {
                sentences.push(lower_subsort_sentence(subsort, names, origins)?);
            }
        }
    }
    let mut production_groups_declared = Vec::new();
    for production in theory
        .modules()
        .iter()
        .filter(|module| !module.is_spec())
        .flat_map(SemanticModule::productions)
        .filter(|production| split.declares.contains(production.id()))
    {
        for attribute in production.attributes() {
            if let ProductionAttribute::Group { origin, group } = attribute
                && declared_production_groups.insert(group.clone())
            {
                let emitted_name = format!("krsgroup-{}", short_hash(group.as_str()));
                production_groups_declared.push(ProductionGroupIdentity::new(
                    origins.lower(origin, "production-group", None, Some(group.as_str()))?,
                    group.clone(),
                    emitted_name,
                )?);
            }
        }
        sentences.push(lower_production_sentence(production, names, origins)?);
    }
    sentences.push(lower_configuration(configuration, names, origins)?);
    for owner in theory.modules().iter().filter(|module| !module.is_spec()) {
        for sort in owner.sorts() {
            for operation in krs_ir::TokenOperation::ALL {
                if let Some(entry) = names.token_conversions.get(&(sort.id().clone(), operation))
                    && entry.in_configuration_module
                {
                    sentences.push(lower_token_conversion_production(
                        sort, operation, entry, names, origins,
                    )?);
                }
            }
        }
    }
    let mut imports = BTreeSet::from([names.syntax_module(module.id())?]);
    for import in module.imports() {
        if !split.reaching.contains(import) {
            imports.insert(names.module(import)?);
        }
    }
    for import in &split.supplies {
        imports.insert(names.module(import)?);
    }
    Ok(DefinitionModule::new(
        origins.lower(
            module.origin(),
            "configuration-module",
            None,
            Some(split.id.as_str()),
        )?,
        split.id.clone(),
        imports.into_iter().collect(),
        production_groups_declared,
        sentences,
    ))
}

/// Requires every sort and production the configuration names to be
/// declared in its configuration module or that module's import closure
/// (FU-18), and every subsort sentence its typing reads to be held there.
/// [`configuration_declarations`] arranges it for every production and
/// subsort sentence of the theory, so this is the check of what it arranged.
fn check_configuration_visibility(
    modules: &[DefinitionModule],
    split: &ConfigurationSplit,
) -> Result<(), LoweringError> {
    let by_id = modules
        .iter()
        .map(|module| (module.id(), module))
        .collect::<BTreeMap<_, _>>();
    let Some(configuration_module) = by_id.get(&split.id) else {
        return Ok(());
    };
    let mut visible = BTreeSet::new();
    let mut seen = BTreeSet::from([&split.id]);
    let mut pending = vec![*configuration_module];
    while let Some(module) = pending.pop() {
        for sentence in module.sentences() {
            match sentence {
                DefinitionSentence::SyntaxSort(sentence) => {
                    visible.insert(sentence.symbol().id().clone());
                }
                DefinitionSentence::Production(sentence) => {
                    visible.insert(sentence.symbol().id().clone());
                }
                _ => {}
            }
        }
        for import in module.imports() {
            if seen.insert(import)
                && let Some(imported) = by_id.get(import)
            {
                pending.push(imported);
            }
        }
    }
    let Some(configuration) = configuration_module
        .sentences()
        .iter()
        .find_map(|sentence| match sentence {
            DefinitionSentence::Configuration(configuration) => Some(configuration),
            _ => None,
        })
    else {
        return Ok(());
    };
    let names = modules
        .iter()
        .flat_map(DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::SyntaxSort(sentence) => Some(sentence.symbol()),
            DefinitionSentence::Production(sentence) => Some(sentence.symbol()),
            _ => None,
        })
        .map(|symbol| (symbol.id(), symbol.emitted_name()))
        .collect::<BTreeMap<_, _>>();
    if let Some(hidden) = krs_ir_levels::k_surface::configuration_symbols(configuration)
        .into_iter()
        .find(|symbol| !visible.contains(symbol))
    {
        return Err(LoweringError::Partition(configuration_visibility(
            split,
            names
                .get(&hidden)
                .map_or_else(|| hidden.as_str().to_owned(), |name| (*name).to_owned()),
            None,
            ConfigurationObstacle::Undeclared,
            None,
        )));
    }
    check_configuration_subsorts(modules, split, configuration, &seen, &names)
}

/// Requires each use of the subsort order in the configuration's typing
/// that the definition's subsort sentences justify to be justified by those
/// of `seen`, the configuration module and the modules it imports. `names`
/// holds each symbol's emitted name.
fn check_configuration_subsorts(
    modules: &[DefinitionModule],
    split: &ConfigurationSplit,
    configuration: &krs_ir_levels::ConfigurationSentence,
    seen: &BTreeSet<&ModuleId>,
    names: &BTreeMap<&SymbolId, &str>,
) -> Result<(), LoweringError> {
    let productions = modules
        .iter()
        .flat_map(DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Production(sentence) => {
                Some((sentence.symbol().id().clone(), sentence.clone()))
            }
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let k_item = modules
        .iter()
        .filter(|module| is_framework_module(module.id()))
        .flat_map(DefinitionModule::sentences)
        .find_map(|sentence| match sentence {
            DefinitionSentence::SyntaxSort(sentence)
                if sentence.symbol().emitted_name() == K_ITEM =>
            {
                Some(sentence.symbol().id())
            }
            _ => None,
        });
    let edges = modules
        .iter()
        .flat_map(|module| {
            module
                .sentences()
                .iter()
                .filter_map(|sentence| match sentence {
                    DefinitionSentence::Subsort(sentence) => Some(SubsortEdge {
                        subsort: sentence.subsort().clone(),
                        supersort: sentence.supersort().clone(),
                        holder: (!seen.contains(module.id())).then_some(()),
                    }),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    let every = edges.iter().collect::<Vec<_>>();
    let held = edges
        .iter()
        .filter(|edge| edge.holder.is_none())
        .collect::<Vec<_>>();
    let display = |sort: &DefinitionSortRef| match sort {
        DefinitionSortRef::Declared(id) => names
            .get(id)
            .map_or_else(|| id.as_str().to_owned(), |name| (*name).to_owned()),
        DefinitionSortRef::Builtin(sort) => sort.k_name().to_owned(),
        other => format!("{other:?}"),
    };
    for (found, required) in configuration_subsort_uses(configuration, &productions, k_item) {
        if has_chain(&every, &found, &required) && !has_chain(&held, &found, &required) {
            return Err(LoweringError::Partition(configuration_visibility(
                split,
                display(&found),
                None,
                ConfigurationObstacle::Subsort {
                    supersort: display(&required),
                },
                None,
            )));
        }
    }
    Ok(())
}

fn lower_configuration(
    configuration: &SemanticConfiguration,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionSentence, LoweringError> {
    Ok(DefinitionSentence::Configuration(
        lower_fixed_configuration(configuration, names, origins)?,
    ))
}

fn lower_fixed_configuration(
    configuration: &FixedConfiguration<SemanticSortRef, krs_ir::SemanticId, SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<FixedConfiguration<DefinitionSortRef, SymbolId, DefinitionTerm>, LoweringError> {
    FixedConfiguration::new(
        origins.lower(
            configuration.origin(),
            "configuration",
            None,
            Some(configuration.id().as_str()),
        )?,
        configuration.id().clone(),
        lower_configuration_root(configuration.root(), origins)?,
        lower_fixed_cells(configuration.cells(), names, origins)?,
        origins.lower(
            configuration.initializer_origin(),
            "initializer",
            None,
            Some(configuration.initializer_id().as_str()),
        )?,
        configuration.initializer_id().clone(),
        configuration
            .variables()
            .iter()
            .map(|variable| {
                FixedConfigurationVariable::new(
                    origins.lower(
                        variable.origin(),
                        "configuration-variable",
                        None,
                        Some(variable.id().as_str()),
                    )?,
                    variable.id().clone(),
                    variable.external_name().to_owned(),
                    lower_sort_ref(variable.sort(), names)?,
                    variable.is_main(),
                )
                .map_err(state_shape_error)
                .and_then(|lowered| {
                    let lowered =
                        lowered.with_arguments(lower_cell_arguments(variable.arguments(), names)?);
                    // An input's default is lowered as the initializer's terms are.
                    Ok(match variable.default() {
                        Some(default) => lowered.with_default(lower_term(default, names, origins)?),
                        None => lowered,
                    })
                })
            })
            .collect::<Result<Vec<_>, _>>()?,
        lower_initializer_cells(configuration.initializer(), names, origins)?,
    )
    .map_err(state_shape_error)
}

fn lower_configuration_root(
    root: &ConfigurationRoot,
    origins: &mut OriginPass,
) -> Result<ConfigurationRoot, LoweringError> {
    match root {
        ConfigurationRoot::GeneratedTop => Ok(ConfigurationRoot::GeneratedTop),
        ConfigurationRoot::Named { origin, name } => ConfigurationRoot::named(
            origins.lower(origin, "configuration-root", None, Some(name))?,
            name.clone(),
        )
        .map_err(state_shape_error),
    }
}

fn lower_cell_attributes(
    attributes: &[CellAttribute],
    origins: &mut OriginPass,
) -> Result<Vec<CellAttribute>, LoweringError> {
    attributes
        .iter()
        .map(|attribute| match attribute {
            CellAttribute::Color { origin, value } => CellAttribute::color(
                origins.lower(origin, "cell-attribute", None, Some(value.as_str()))?,
                value.as_str(),
            )
            .map_err(state_shape_error),
            CellAttribute::Multiplicity { origin, value } => Ok(CellAttribute::multiplicity(
                origins.lower(origin, "cell-attribute", None, Some(value.as_str()))?,
                *value,
            )),
            CellAttribute::CollectionType { origin, value } => Ok(CellAttribute::collection_type(
                origins.lower(origin, "cell-attribute", None, Some(value.as_str()))?,
                *value,
            )),
            CellAttribute::Stream { origin, value } => Ok(CellAttribute::stream(
                origins.lower(origin, "cell-attribute", None, Some(value.as_str()))?,
                *value,
            )),
            CellAttribute::Exit { origin } => Ok(CellAttribute::exit(origins.lower(
                origin,
                "cell-attribute",
                None,
                Some("exit"),
            )?)),
            CellAttribute::Initial { origin } => Ok(CellAttribute::initial(origins.lower(
                origin,
                "cell-attribute",
                None,
                Some("initial"),
            )?)),
            CellAttribute::Unobservable { origin } => Ok(CellAttribute::unobservable(
                origins.lower(origin, "cell-attribute", None, Some("unobservable"))?,
            )),
        })
        .collect()
}

fn lower_fixed_cells(
    cells: &[FixedCell<SemanticSortRef, krs_ir::SemanticId>],
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<FixedCell<DefinitionSortRef, SymbolId>>, LoweringError> {
    cells
        .iter()
        .map(|cell| {
            let symbol = names.fixed_cells.get(cell.id()).cloned().ok_or_else(|| {
                LoweringError::unsupported_shape(
                    "configuration cell",
                    format!("no naming entry for {}", cell.id()),
                )
            })?;
            let origin = origins.lower(cell.origin(), "cell", None, Some(cell.id().as_str()))?;
            let attributes = lower_cell_attributes(cell.attributes(), origins)?;
            let lowered = match cell.content() {
                FixedCellContent::Term { sort, arguments } => FixedCell::leaf(
                    origin,
                    symbol,
                    cell.name(),
                    attributes,
                    lower_sort_ref(sort, names)?,
                )
                .map_err(state_shape_error)?
                .with_arguments(lower_cell_arguments(arguments, names)?),
                FixedCellContent::Children { children } => FixedCell::nested(
                    origin,
                    symbol,
                    cell.name(),
                    attributes,
                    lower_fixed_cells(children, names, origins)?,
                )
                .map_err(state_shape_error)?,
            };
            Ok(match cell.field() {
                Some(field) => lowered.with_field(field),
                None => lowered,
            })
        })
        .collect()
}

fn lower_cell_arguments(
    arguments: &[CellSortArgument<SemanticSortRef>],
    names: &NamingPass,
) -> Result<Vec<CellSortArgument<DefinitionSortRef>>, LoweringError> {
    arguments
        .iter()
        .map(|argument| {
            Ok(CellSortArgument {
                sort: lower_sort_ref(&argument.sort, names)?,
                arguments: lower_cell_arguments(&argument.arguments, names)?,
            })
        })
        .collect()
}

fn lower_initializer_cells(
    cells: &[FixedInitializerCell<krs_ir::SemanticId, SemanticTerm>],
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<FixedInitializerCell<SymbolId, DefinitionTerm>>, LoweringError> {
    cells
        .iter()
        .map(|cell| {
            let symbol = lower_cell_id(cell.cell(), names)?;
            let origin = origins.lower(
                cell.origin(),
                "initializer-cell",
                None,
                Some(cell.cell().as_str()),
            )?;
            match cell.content() {
                FixedInitializerContent::Term { term } => Ok(FixedInitializerCell::term(
                    origin,
                    symbol,
                    lower_term(term, names, origins)?,
                )),
                FixedInitializerContent::Children { children } => FixedInitializerCell::children(
                    origin,
                    symbol,
                    lower_initializer_cells(children, names, origins)?,
                )
                .map_err(state_shape_error),
            }
        })
        .collect()
}

fn lower_cell_id(id: &krs_ir::SemanticId, names: &NamingPass) -> Result<SymbolId, LoweringError> {
    names.fixed_cells.get(id).cloned().ok_or_else(|| {
        LoweringError::unsupported_shape(
            "configuration cell reference",
            format!("no naming entry for {id}"),
        )
    })
}

fn lower_frame(
    frame: &CellContentFrame,
    origins: &mut OriginPass,
) -> Result<CellContentFrame, LoweringError> {
    match frame {
        CellContentFrame::Exact => Ok(CellContentFrame::Exact),
        CellContentFrame::KSequenceTail { origin, binding } => {
            Ok(CellContentFrame::KSequenceTail {
                origin: origins.lower(
                    origin,
                    "cell-frame",
                    None,
                    binding.as_ref().map(krs_ir::SemanticId::as_str),
                )?,
                binding: binding.clone(),
            })
        }
        CellContentFrame::MapRemainder { origin, binding } => Ok(CellContentFrame::MapRemainder {
            origin: origins.lower(
                origin,
                "cell-frame",
                None,
                binding.as_ref().map(krs_ir::SemanticId::as_str),
            )?,
            binding: binding.clone(),
        }),
        CellContentFrame::ListRemainder { origin } => Ok(CellContentFrame::ListRemainder {
            origin: origins.lower(origin, "cell-frame", None, None)?,
        }),
        CellContentFrame::MovedMapRemainder { origin, binding } => {
            Ok(CellContentFrame::MovedMapRemainder {
                origin: origins.lower(origin, "cell-frame", None, Some(binding.as_str()))?,
                binding: binding.clone(),
            })
        }
    }
}

fn lower_configuration_pattern(
    pattern: &FixedConfigurationPattern<krs_ir::SemanticId, SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<FixedConfigurationPattern<SymbolId, DefinitionTerm>, LoweringError> {
    FixedConfigurationPattern::new(
        origins.lower(
            pattern.origin(),
            "configuration-pattern",
            None,
            Some(pattern.configuration().as_str()),
        )?,
        pattern.configuration().clone(),
        pattern
            .cells()
            .iter()
            .map(|cell| {
                Ok(FixedCellPattern::new(
                    origins.lower(
                        cell.origin(),
                        "cell-clause",
                        None,
                        Some(cell.cell().as_str()),
                    )?,
                    lower_cell_id(cell.cell(), names)?,
                    lower_term(cell.pattern(), names, origins)?,
                    lower_frame(cell.frame(), origins)?,
                ))
            })
            .collect::<Result<Vec<_>, LoweringError>>()?,
        pattern
            .omitted_siblings()
            .iter()
            .map(|cell| lower_cell_id(cell, names))
            .collect::<Result<Vec<_>, _>>()?,
    )
    .map_err(state_shape_error)
}

/// The remainder bindings of the stdin stream reads in `rewrite`, which lowering drops.
fn stdin_read_remainders(
    rewrite: &FixedConfigurationRewrite<krs_ir::SemanticId, SemanticTerm>,
    stdin: &BTreeSet<krs_ir::SemanticId>,
) -> BTreeSet<krs_ir::SemanticId> {
    let clauses = rewrite.clauses();
    (0..clauses.len())
        .filter(|index| stdin.contains(clauses[*index].cell()))
        .filter_map(|index| crate::console::stdin_read(clauses, index))
        .map(|read| read.rest.clone())
        .collect()
}

/// A stdin stream read as K's stream rules unblock it: `ListItem(V) => .List` with an unbound
/// list remainder (`crate::console`).
fn lower_stdin_read(
    clause: &FixedCellClause<krs_ir::SemanticId, SemanticTerm>,
    item: &SemanticTerm,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<FixedCellClause<SymbolId, DefinitionTerm>, LoweringError> {
    let CellPost::Replace { term: after } = clause.after() else {
        unreachable!("a stdin read replaces the cell's content");
    };
    Ok(FixedCellClause::new(
        origins.lower(
            clause.origin(),
            "cell-clause",
            None,
            Some(clause.cell().as_str()),
        )?,
        lower_cell_id(clause.cell(), names)?,
        lower_term(item, names, origins)?,
        CellPost::Replace {
            term: DefinitionTerm::list(
                origins.lower(after.origin(), "stdin-list-empty", None, None)?,
                DefinitionSortRef::Builtin(krs_ir::BuiltinSort::List),
                krs_ir_levels::ListOperands::Empty,
            ),
        },
        // The rest of the input stream, which the language keeps and no
        // token denotes.
        CellContentFrame::ListRemainder {
            origin: origins.lower_inserted(
                clause.origin(),
                "stdin-list-remainder",
                None,
                None,
                krs_ir::InsertedNode::CellFrame,
            )?,
        },
    ))
}

fn lower_configuration_rewrite(
    rewrite: &FixedConfigurationRewrite<krs_ir::SemanticId, SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
    stdin: &BTreeSet<krs_ir::SemanticId>,
) -> Result<FixedConfigurationRewrite<SymbolId, DefinitionTerm>, LoweringError> {
    FixedConfigurationRewrite::new(
        origins.lower(
            rewrite.origin(),
            "configuration-rewrite",
            None,
            Some(rewrite.configuration().as_str()),
        )?,
        rewrite.configuration().clone(),
        rewrite
            .clauses()
            .iter()
            .enumerate()
            .map(|(index, clause)| {
                if stdin.contains(clause.cell())
                    && let Some(read) = crate::console::stdin_read(rewrite.clauses(), index)
                    && let Some(fixed) = clause.as_fixed()
                {
                    return lower_stdin_read(fixed, read.item, names, origins)
                        .map(ConfigurationClause::Fixed);
                }
                match clause {
                    ConfigurationClause::Fixed(clause) => {
                        lower_fixed_clause(clause, names, origins).map(ConfigurationClause::Fixed)
                    }
                    ConfigurationClause::Optional(clause) => {
                        lower_optional_clause(clause, names, origins)
                    }
                    ConfigurationClause::Instances(clause) => {
                        lower_instances_clause(clause, names, origins)
                    }
                }
            })
            .collect::<Result<Vec<_>, LoweringError>>()?,
        rewrite
            .omitted_siblings()
            .iter()
            .map(|cell| lower_cell_id(cell, names))
            .collect::<Result<Vec<_>, _>>()?,
    )
    .map_err(state_shape_error)
}

fn lower_fixed_clause(
    clause: &FixedCellClause<krs_ir::SemanticId, SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<FixedCellClause<SymbolId, DefinitionTerm>, LoweringError> {
    Ok(FixedCellClause::new(
        origins.lower(
            clause.origin(),
            "cell-clause",
            None,
            Some(clause.cell().as_str()),
        )?,
        lower_cell_id(clause.cell(), names)?,
        lower_term(clause.before(), names, origins)?,
        match clause.after() {
            CellPost::Preserve => CellPost::Preserve,
            CellPost::Local => CellPost::Local,
            CellPost::Replace { term } => CellPost::Replace {
                term: lower_term(term, names, origins)?,
            },
        },
        lower_frame(clause.frame(), origins)?,
    )
    .with_kind(clause.kind()))
}

fn lower_presence(
    presence: &krs_ir::Presence<SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<krs_ir::Presence<DefinitionTerm>, LoweringError> {
    Ok(match presence {
        krs_ir::Presence::Present { term } => krs_ir::Presence::Present {
            term: lower_term(term, names, origins)?,
        },
        krs_ir::Presence::Absent => krs_ir::Presence::Absent,
    })
}

/// Lowers an optional (`?`) cell's clause (KF-023).
fn lower_optional_clause(
    clause: &krs_ir::OptionalCellClause<krs_ir::SemanticId, SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<ConfigurationClause<SymbolId, DefinitionTerm>, LoweringError> {
    Ok(ConfigurationClause::Optional(
        krs_ir::OptionalCellClause::new(
            origins.lower(
                clause.origin(),
                "optional-cell-clause",
                None,
                Some(clause.cell().as_str()),
            )?,
            lower_cell_id(clause.cell(), names)?,
            clause.kind(),
            lower_presence(clause.before(), names, origins)?,
            clause
                .after()
                .map(|after| lower_presence(after, names, origins))
                .transpose()?,
            lower_frame(clause.frame(), origins)?,
        ),
    ))
}

fn lower_instance_children(
    children: &[krs_ir::InstanceChild<krs_ir::SemanticId, SemanticTerm>],
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<krs_ir::InstanceChild<SymbolId, DefinitionTerm>>, LoweringError> {
    children
        .iter()
        .map(|child| {
            Ok(krs_ir::InstanceChild::new(
                origins.lower(
                    child.origin(),
                    "instance-child",
                    None,
                    Some(child.cell().as_str()),
                )?,
                lower_cell_id(child.cell(), names)?,
                child.kind(),
                lower_term(child.term(), names, origins)?,
                lower_frame(child.frame(), origins)?,
            ))
        })
        .collect()
}

/// Lowers a collection (`*`) cell's clause (KF-023).
fn lower_instances_clause(
    clause: &krs_ir::InstancesClause<krs_ir::SemanticId, SemanticTerm>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<ConfigurationClause<SymbolId, DefinitionTerm>, LoweringError> {
    let lower_segment =
        |instances: &[krs_ir::InstanceClause<krs_ir::SemanticId, SemanticTerm>],
         origins: &mut OriginPass| {
            instances
                .iter()
                .map(|instance| {
                    Ok(match instance {
                        krs_ir::InstanceClause::Kept {
                            origin,
                            label,
                            children,
                            open,
                        } => krs_ir::InstanceClause::Kept {
                            origin: origins.lower(origin, "instance", None, label.as_deref())?,
                            label: label.clone(),
                            children: children
                                .iter()
                                .map(|child| lower_fixed_clause(child, names, origins))
                                .collect::<Result<Vec<_>, LoweringError>>()?,
                            open: *open,
                        },
                        krs_ir::InstanceClause::Removed {
                            origin,
                            label,
                            children,
                            open,
                        } => krs_ir::InstanceClause::Removed {
                            origin: origins.lower(origin, "instance", None, label.as_deref())?,
                            label: label.clone(),
                            children: lower_instance_children(children, names, origins)?,
                            open: *open,
                        },
                        krs_ir::InstanceClause::Created {
                            origin,
                            children,
                            defaults,
                        } => krs_ir::InstanceClause::Created {
                            origin: origins.lower(origin, "instance", None, None)?,
                            children: lower_instance_children(children, names, origins)?,
                            defaults: *defaults,
                        },
                    })
                })
                .collect::<Result<Vec<_>, LoweringError>>()
        };
    let origin = origins.lower(
        clause.origin(),
        "instances-clause",
        None,
        Some(clause.cell().as_str()),
    )?;
    let front = lower_segment(clause.front(), origins)?;
    let back = lower_segment(clause.back(), origins)?;
    Ok(ConfigurationClause::Instances(
        krs_ir::InstancesClause::new(
            origin,
            lower_cell_id(clause.cell(), names)?,
            clause.ordering(),
            front,
            back,
            clause.is_open(),
        ),
    ))
}

#[expect(
    clippy::needless_pass_by_value,
    reason = "Matches the owned error argument required by Result::map_err."
)]
fn state_shape_error(error: krs_ir::StateShapeError) -> LoweringError {
    LoweringError::unsupported_shape("fixed state", error.to_string())
}

#[expect(
    clippy::too_many_lines,
    reason = "Every rule key is lowered in one ordered pass beside its origin."
)]
fn lower_rule_metadata(
    mut sentence: RuleSentence,
    rule: &krs_ir_levels::SemanticRule,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<RuleSentence, LoweringError> {
    sentence = sentence.with_priority(
        rule.priority()
            .map(|priority| -> Result<_, LoweringError> {
                Ok(priority.with_origin(origins.lower(
                    priority.origin(),
                    "rule-priority",
                    Some(rule.id()),
                    None,
                )?))
            })
            .transpose()?,
    )?;
    sentence = sentence.with_anywhere(
        rule.anywhere()
            .map(|origin| origins.lower(origin, "rule-anywhere", Some(rule.id()), None))
            .transpose()?,
    )?;
    sentence = sentence.with_simplification(
        rule.simplification()
            .map(|simplification| -> Result<_, LoweringError> {
                Ok(DefinitionSimplification::new(
                    origins.lower(
                        simplification.origin(),
                        "simplification",
                        Some(rule.id()),
                        None,
                    )?,
                    simplification
                        .priority()
                        .map(|priority| -> Result<_, LoweringError> {
                            Ok(DefinitionSimplificationPriority::new(
                                origins.lower(
                                    priority.origin(),
                                    "simplification-priority",
                                    Some(rule.id()),
                                    None,
                                )?,
                                priority.value(),
                            ))
                        })
                        .transpose()?,
                ))
            })
            .transpose()?,
    );
    sentence = sentence.with_requires(
        rule.requires()
            .map(|condition| {
                lower_rule_condition(condition, rule.id(), names, origins, "rule-condition")
            })
            .transpose()?,
    )?;
    sentence = sentence.with_claim(
        rule.claim()
            .map(|claim| lower_claim(claim, rule.id(), names, origins))
            .transpose()?,
    );
    // A claim keeps its historical origin roles; a transition names its own.
    let (existential_role, ensures_role) = if rule.kind() == SentenceKind::Claim {
        ("claim-existential", "claim-ensures")
    } else {
        ("rule-existential", "rule-ensures")
    };
    sentence = sentence
        .with_existentials(lower_claim_binders(
            rule.existentials(),
            rule.id(),
            names,
            origins,
            existential_role,
        )?)
        .with_ensures(
            rule.ensures()
                .map(|condition| {
                    lower_rule_condition(condition, rule.id(), names, origins, ensures_role)
                })
                .transpose()?,
        )
        .with_fresh(lower_claim_binders(
            rule.fresh(),
            rule.id(),
            names,
            origins,
            "rule-fresh",
        )?)
        .with_restriction(
            rule.restriction()
                .map(|restriction| lower_restriction(restriction, rule.id(), origins))
                .transpose()?,
        )
        .with_unbound_variables(
            rule.unbound_variables()
                .map(|unbound| lower_unbound_variables(unbound, rule.id(), origins))
                .transpose()?,
        )
        .with_function_context(
            rule.function_context()
                .map(|context| lower_function_context(context, rule.id(), names, origins))
                .transpose()?,
        )
        .with_evaluation(
            rule.evaluation()
                .map(|step| lower_evaluation_step(step, rule.id(), names, origins))
                .transpose()?,
        );
    Ok(sentence)
}

/// Lowers the `heat` or `cool` key of a transition (KF-014); the hole keeps
/// its sentence-local variable identity.
fn lower_evaluation_step(
    step: &krs_ir_levels::SemanticEvaluationStep,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<krs_ir_levels::DefinitionEvaluationStep, LoweringError> {
    let result = step
        .result()
        .map(|result| -> Result<_, LoweringError> {
            Ok(krs_ir_levels::IrEvaluationResult::new(
                origins.lower(result.origin(), "rule-result-sort", Some(item), None)?,
                lower_sort_ref(result.sort(), names)?,
            ))
        })
        .transpose()?;
    Ok(krs_ir_levels::DefinitionEvaluationStep::new(
        origins.lower(step.origin(), "rule-evaluation", Some(item), None)?,
        step.kind(),
        origins.lower(step.hole_origin(), "rule-hole", Some(item), None)?,
        step.hole().clone(),
        result,
    ))
}

/// Lowers `unbound_variables = [..]` of a desugar clause (KF-046); variable
/// identities are sentence-local and unchanged.
fn lower_unbound_variables(
    unbound: &krs_ir_levels::IrUnboundVariables,
    item: &StableItemId,
    origins: &mut OriginPass,
) -> Result<krs_ir_levels::IrUnboundVariables, LoweringError> {
    let origin = origins.lower(unbound.origin(), "unbound-variables", Some(item), None)?;
    let variables = unbound
        .variables()
        .iter()
        .enumerate()
        .map(|(ordinal, variable)| {
            Ok(krs_ir_levels::IrUnboundVariable::new(
                origins.lower(
                    variable.origin(),
                    "unbound-variable",
                    Some(item),
                    Some(&ordinal.to_string()),
                )?,
                variable.id().cloned(),
            ))
        })
        .collect::<Result<Vec<_>, LoweringError>>()?;
    Ok(krs_ir_levels::IrUnboundVariables::new(origin, variables))
}

/// Lowers an equation's function context (KF-025): its parameter origin and
/// its one-sided cells.
fn lower_function_context(
    context: &krs_ir_levels::SemanticFunctionContext,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<krs_ir_levels::DefinitionFunctionContext, LoweringError> {
    Ok(krs_ir_levels::IrFunctionContext::new(
        origins.lower(context.origin(), "function-context", Some(item), None)?,
        lower_configuration_pattern(context.cells(), names, origins)?,
    ))
}

/// Lowers the `concrete`, `symbolic`, and `smt_lemma` keys (KF-043); binder
/// identities are sentence-local and unchanged.
fn lower_restriction(
    restriction: &krs_ir_levels::IrMatchRestriction,
    item: &StableItemId,
    origins: &mut OriginPass,
) -> Result<krs_ir_levels::IrMatchRestriction, LoweringError> {
    let mut ordinal = 0_usize;
    let mut lower_key = |key: Option<&krs_ir_levels::IrRestriction>,
                         role: &'static str|
     -> Result<Option<krs_ir_levels::IrRestriction>, LoweringError> {
        key.map(|key| {
            let origin = origins.lower(key.origin(), role, Some(item), None)?;
            let variables = key
                .variables()
                .iter()
                .map(|variable| {
                    let discriminator = ordinal.to_string();
                    ordinal += 1;
                    Ok(krs_ir_levels::IrRestrictionVariable::new(
                        origins.lower(
                            variable.origin(),
                            "restriction-variable",
                            Some(item),
                            Some(&discriminator),
                        )?,
                        variable.id().clone(),
                    ))
                })
                .collect::<Result<Vec<_>, LoweringError>>()?;
            Ok(krs_ir_levels::IrRestriction::new(origin, variables))
        })
        .transpose()
    };
    let concrete = lower_key(restriction.concrete(), "restriction-concrete")?;
    let symbolic = lower_key(restriction.symbolic(), "restriction-symbolic")?;
    let smt_lemma = restriction
        .smt_lemma()
        .map(|origin| origins.lower(origin, "smt-lemma", Some(item), None))
        .transpose()?;
    Ok(krs_ir_levels::IrMatchRestriction::new(
        concrete, symbolic, smt_lemma,
    ))
}

fn lower_rule_condition(
    condition: &krs_ir_levels::SemanticCondition,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
    role: &'static str,
) -> Result<krs_ir_levels::DefinitionCondition, LoweringError> {
    Ok(match condition {
        krs_ir_levels::IrCondition::Bool(condition) => {
            krs_ir_levels::IrCondition::Bool(DefinitionRuleCondition::new(
                origins.lower(condition.origin(), role, Some(item), None)?,
                lower_term(condition.term(), names, origins)?,
            ))
        }
        krs_ir_levels::IrCondition::Predicate(predicate) => {
            krs_ir_levels::IrCondition::Predicate(lower_predicate(predicate, item, names, origins)?)
        }
    })
}

/// Lowers one matching-logic predicate (KF-039); its binders keep their
/// sentence-local identities.
fn lower_predicate(
    predicate: &krs_ir_levels::SemanticMlPredicate,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<krs_ir_levels::DefinitionMlPredicate, LoweringError> {
    use krs_ir_levels::IrMlKind;
    let origin = origins.lower(predicate.origin(), "ml-connective", Some(item), None)?;
    let lower = |inner: &krs_ir_levels::SemanticMlPredicate,
                 origins: &mut OriginPass|
     -> Result<Box<krs_ir_levels::DefinitionMlPredicate>, LoweringError> {
        Ok(Box::new(lower_predicate(inner, item, names, origins)?))
    };
    let kind = match predicate.kind() {
        IrMlKind::Top => IrMlKind::Top,
        IrMlKind::Bottom => IrMlKind::Bottom,
        IrMlKind::Not { operand } => IrMlKind::Not {
            operand: lower(operand, origins)?,
        },
        IrMlKind::And { left, right } => IrMlKind::And {
            left: lower(left, origins)?,
            right: lower(right, origins)?,
        },
        IrMlKind::Or { left, right } => IrMlKind::Or {
            left: lower(left, origins)?,
            right: lower(right, origins)?,
        },
        IrMlKind::Implies { left, right } => IrMlKind::Implies {
            left: lower(left, origins)?,
            right: lower(right, origins)?,
        },
        IrMlKind::Equals {
            operand_sort,
            left,
            right,
        } => IrMlKind::Equals {
            operand_sort: lower_sort_ref(operand_sort, names)?,
            left: Box::new(lower_term(left, names, origins)?),
            right: Box::new(lower_term(right, names, origins)?),
        },
        IrMlKind::Ceil { operand_sort, term } => IrMlKind::Ceil {
            operand_sort: lower_sort_ref(operand_sort, names)?,
            term: Box::new(lower_term(term, names, origins)?),
        },
        IrMlKind::Exists { binder, body } => IrMlKind::Exists {
            binder: DefinitionScopedBinder::new(
                origins.lower(binder.origin(), "ml-exists-binder", Some(item), None)?,
                origins.lower(
                    binder.name_origin(),
                    "ml-exists-binder-name",
                    Some(item),
                    None,
                )?,
                binder.id().clone(),
                origins.lower(
                    binder.sort_origin(),
                    "ml-exists-binder-sort",
                    Some(item),
                    None,
                )?,
                lower_sort_ref(binder.sort(), names)?,
            ),
            body: lower(body, origins)?,
        },
    };
    Ok(krs_ir_levels::IrMlPredicate::new(origin, kind))
}

fn lower_claim(
    claim: &krs_ir_levels::SemanticClaim,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionClaim, LoweringError> {
    Ok(DefinitionClaim::new(
        origins.lower(claim.modality_origin(), "claim-modality", Some(item), None)?,
        claim.modality(),
        claim
            .circularity_origin()
            .map(|origin| origins.lower(origin, "claim-circularity", Some(item), None))
            .transpose()?,
        lower_claim_binders(claim.universals(), item, names, origins, "claim-universal")?,
    )
    .with_trusted_origin(
        claim
            .trusted_origin()
            .map(|origin| origins.lower(origin, "claim-trusted", Some(item), None))
            .transpose()?,
    )
    .with_pattern(claim.pattern().cloned()))
}

fn lower_claim_binders(
    binders: &[krs_ir_levels::SemanticScopedBinder],
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
    role: &'static str,
) -> Result<Vec<DefinitionScopedBinder>, LoweringError> {
    binders
        .iter()
        .enumerate()
        .map(|(index, binder)| {
            let discriminator = index.to_string();
            Ok(DefinitionScopedBinder::new(
                origins.lower(binder.origin(), role, Some(item), Some(&discriminator))?,
                origins.lower(
                    binder.name_origin(),
                    "claim-binder-name",
                    Some(item),
                    Some(&discriminator),
                )?,
                binder.id().clone(),
                origins.lower(
                    binder.sort_origin(),
                    "claim-binder-sort",
                    Some(item),
                    Some(&discriminator),
                )?,
                lower_sort_ref(binder.sort(), names)?,
            ))
        })
        .collect()
}

fn lower_variables(
    variables: &[SemanticVariable],
    names: &NamingPass,
) -> Result<Vec<krs_ir_levels::DefinitionVariable>, LoweringError> {
    variables
        .iter()
        .map(|variable| {
            Ok(krs_ir_levels::DefinitionVariable::new(
                variable.id().clone(),
                lower_sort_ref(variable.sort(), names)?,
            ))
        })
        .collect()
}

/// The Definition IR sort lowering gives each Semantic sort of `theory`, by the naming that
/// lowering performs.
///
/// # Errors
///
/// Returns the lowering error of a theory whose names collide.
#[cfg(feature = "test-support")]
pub(crate) fn definition_sort_names(
    theory: &SemanticTheory,
) -> Result<
    impl Fn(&SemanticSortRef) -> Result<DefinitionSortRef, LoweringError> + use<>,
    LoweringError,
> {
    let names = NamingPass::run(theory)?;
    Ok(move |sort: &SemanticSortRef| lower_sort_ref(sort, &names))
}

fn lower_sort_ref(
    sort: &SemanticSortRef,
    names: &NamingPass,
) -> Result<DefinitionSortRef, LoweringError> {
    match sort {
        SemanticSortRef::Declared(id) => Ok(DefinitionSortRef::Declared(names.sort_id(id)?)),
        SemanticSortRef::Builtin(sort) => Ok(DefinitionSortRef::Builtin(*sort)),
        SemanticSortRef::Cell(declaration) => {
            Ok(DefinitionSortRef::Cell(names.group_cell(declaration)?))
        }
        SemanticSortRef::LeafCell(cell) => Ok(DefinitionSortRef::LeafCell(names.fixed_cell(cell)?)),
        SemanticSortRef::CellCollection(cell) => {
            Ok(DefinitionSortRef::CellCollection(names.fixed_cell(cell)?))
        }
        SemanticSortRef::Parameter(name) => Ok(DefinitionSortRef::Parameter(name.clone())),
    }
}

fn lower_production_items(
    production: &SemanticProduction,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<ProductionItem>, LoweringError> {
    // The one field of a constructor's end function is the pattern its equations place at the
    // head of the main computation cell ([`end_head_rewrite`]), no argument of the function.
    let end_head = names.end_heads.contains(production.id());
    production
        .items()
        .iter()
        .enumerate()
        .filter(|(_, item)| {
            !(end_head && matches!(item.kind(), GrammarProductionItemKind::NonTerminal { .. }))
        })
        .map(|(index, item)| {
            let origin = origins.lower(
                item.origin(),
                "production-item",
                Some(production.id()),
                Some(&index.to_string()),
            )?;
            match item.kind() {
                GrammarProductionItemKind::Terminal { text } => {
                    ProductionItem::terminal(origin, text.clone()).map_err(|error| {
                        LoweringError::InvalidProductionTemplate {
                            production: Box::new(production.id().clone()),
                            detail: error.to_string(),
                        }
                    })
                }
                GrammarProductionItemKind::NonTerminal { field, sort } => {
                    Ok(ProductionItem::non_terminal(
                        origin,
                        field.clone(),
                        lower_sort_ref(sort, names)?,
                    ))
                }
                GrammarProductionItemKind::RegexTerminal {
                    precede_regex,
                    regex,
                    follow_regex,
                } => ProductionItem::regex_terminal(
                    origin,
                    precede_regex.clone(),
                    regex.clone(),
                    follow_regex.clone(),
                )
                .map_err(|error| LoweringError::InvalidProductionTemplate {
                    production: Box::new(production.id().clone()),
                    detail: error.to_string(),
                }),
            }
        })
        .collect()
}

/// The items of the keys a function evaluated in one instance receives after its own arguments
/// ([`crate::instance_keys`]), one per Map collection, outermost first:
/// `#instance ( Key , .. )`, each key at its key cell's sort, after the authored items, so that
/// its own arguments keep their positions.
fn key_items(
    production: &SemanticProduction,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<ProductionItem>, LoweringError> {
    let holders = names.instance_keys.function(production.id());
    if holders.is_empty() {
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    let origin = |origins: &mut OriginPass, index: usize| {
        origins.lower_inserted(
            production.origin(),
            "instance-key-item",
            Some(production.id()),
            Some(&index.to_string()),
            krs_ir::InsertedNode::GeneratedBinder,
        )
    };
    let terminal = |origin: NodeOrigin, text: &str| {
        ProductionItem::terminal(origin, text).map_err(|error| {
            LoweringError::InvalidProductionTemplate {
                production: Box::new(production.id().clone()),
                detail: error.to_string(),
            }
        })
    };
    items.push(terminal(origin(origins, 0)?, "#instance")?);
    items.push(terminal(origin(origins, 1)?, "(")?);
    for (index, holder) in holders.iter().enumerate() {
        let holder = names.instance_keys.holder(holder).ok_or_else(|| {
            LoweringError::unsupported_shape(
                "instance key",
                format!("{holder} is no Map collection"),
            )
        })?;
        let sort = holder.sort.as_ref().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "instance key",
                format!("the key of {} is a group of cells", holder.name),
            )
        })?;
        if index != 0 {
            items.push(terminal(origin(origins, 2 * index + 1)?, ",")?);
        }
        items.push(ProductionItem::non_terminal(
            origin(origins, 2 * index + 2)?,
            krs_ir::ProductionFieldId::new(holder.field())?,
            lower_sort_ref(sort, names)?,
        ));
    }
    items.push(terminal(origin(origins, 2 * holders.len() + 1)?, ")")?);
    Ok(items)
}

/// The keys a function evaluated in one instance receives, applied at `term`: the terms the
/// sentence being lowered passes for them ([`OriginPass::keys`]).
fn key_arguments(
    term: &SemanticTerm,
    production: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<DefinitionTerm>, LoweringError> {
    names
        .instance_keys
        .function(production)
        .iter()
        .map(|holder| {
            let argument = origins.keys.get(holder).cloned().ok_or_else(|| {
                LoweringError::unsupported_shape(
                    "instance key",
                    format!(
                        "{production} is applied where no key of the instances of {holder} is bound"
                    ),
                )
            })?;
            let origin = origins.lower_inserted(
                term.origin(),
                "instance-key",
                None,
                Some(holder.as_str()),
                krs_ir::InsertedNode::GeneratedBinder,
            )?;
            argument.term(origin)
        })
        .collect()
}

/// The sentence's bindings of the keys it passes ([`crate::instance_keys::KeyBinding`]): the
/// term passed for each Map collection, the variables to declare, each key cell to bind to the
/// holder's variable, with that variable and its sort, and the wildcards those variables replace
/// ([`crate::instance_keys::KeyBinding::replaces`]), which the sentence no longer declares.
#[expect(
    clippy::type_complexity,
    reason = "The four results are consumed once, each at its own place in lowering."
)]
fn sentence_keys(
    rule: &krs_ir_levels::SemanticRule,
    names: &NamingPass,
) -> Result<
    (
        BTreeMap<krs_ir::SemanticId, KeyArgument>,
        Vec<krs_ir_levels::DefinitionVariable>,
        Vec<(krs_ir::SemanticId, krs_ir::SemanticId, DefinitionSortRef)>,
        BTreeSet<krs_ir::SemanticId>,
    ),
    LoweringError,
> {
    use crate::instance_keys::KeyTerm;
    let bindings = names.instance_keys.bindings(rule).map_err(|refusal| {
        LoweringError::unsupported_shape(
            "instance key",
            format!(
                "{} cannot pass the keys of its instance: {refusal:?}",
                rule.id()
            ),
        )
    })?;
    let mut keys = BTreeMap::new();
    let mut variables = Vec::new();
    let mut bound = Vec::new();
    let mut replaced = BTreeSet::new();
    for binding in bindings {
        replaced.extend(binding.replaces);
        let holder = names.instance_keys.holder(&binding.holder).ok_or_else(|| {
            LoweringError::unsupported_shape(
                "instance key",
                format!("{} is no Map collection", binding.holder),
            )
        })?;
        let sort = holder
            .sort
            .as_ref()
            .ok_or_else(|| {
                LoweringError::unsupported_shape(
                    "instance key",
                    format!("the key of {} is a group of cells", holder.name),
                )
            })
            .and_then(|sort| lower_sort_ref(sort, names))?;
        let kind = match binding.term {
            KeyTerm::Variable(variable) => {
                if binding.bind {
                    bound.push((holder.key.clone(), variable.clone(), sort.clone()));
                }
                if !rule
                    .variables()
                    .iter()
                    .any(|declared| *declared.id() == variable)
                {
                    variables.push(krs_ir_levels::DefinitionVariable::new(
                        variable.clone(),
                        sort.clone(),
                    ));
                }
                KeyArgumentKind::Variable(variable)
            }
            KeyTerm::Token(token) => {
                let SemanticTermKind::Token { value } = token.kind() else {
                    unreachable!("a key literal is a token");
                };
                KeyArgumentKind::Token(written_token(token.sort(), value))
            }
        };
        keys.insert(binding.holder, KeyArgument { sort, kind });
    }
    Ok((keys, variables, bound, replaced))
}

/// `entry`, an entry that steps one instance, with that instance's key cell `key` matched by
/// `binder`: its child for the cell, which matches it with a wildcard, takes `binder`, and
/// otherwise `added`, given exactly then, reads the cell beside the instance's other children.
fn bind_stepped_key(
    entry: &krs_ir::InstancesClause<SymbolId, DefinitionTerm>,
    key: &SymbolId,
    binder: &DefinitionTerm,
    added: Option<&FixedCellClause<SymbolId, DefinitionTerm>>,
) -> krs_ir::InstancesClause<SymbolId, DefinitionTerm> {
    let bind = |instance: &krs_ir::InstanceClause<SymbolId, DefinitionTerm>| match instance {
        krs_ir::InstanceClause::Kept {
            origin,
            label,
            children,
            open,
        } => {
            let mut children = children.clone();
            match children.iter_mut().find(|child| child.cell() == key) {
                Some(child) => {
                    *child = FixedCellClause::new(
                        child.origin().clone(),
                        key.clone(),
                        binder.clone(),
                        child.after().clone(),
                        child.frame().clone(),
                    )
                    .with_kind(child.kind());
                }
                None => children.extend(added.cloned()),
            }
            krs_ir::InstanceClause::Kept {
                origin: origin.clone(),
                label: label.clone(),
                children,
                open: *open,
            }
        }
        other => other.clone(),
    };
    krs_ir::InstancesClause::new(
        entry.origin().clone(),
        entry.cell().clone(),
        entry.ordering(),
        entry.front().iter().map(bind).collect(),
        entry.back().iter().map(bind).collect(),
        entry.is_open(),
    )
}

/// `body` with each key cell of `bound` matched by its holder's variable: where the rule matches
/// the cell with a wildcard, the variable replaces it, and otherwise a clause KRS adds reads the
/// cell. The key cell lies in the instance of its holder the rule is about: where an entry of the
/// holder steps that instance ([`krs_ir::InstancesClause::stepped_instance`]), the cell is a
/// child of the entry's instance, and otherwise a clause of the rule. `semantic` is the rule
/// body's origin, which the added nodes lower from.
fn bind_key_clauses(
    body: FixedConfigurationRewrite<SymbolId, DefinitionTerm>,
    bound: &[(krs_ir::SemanticId, krs_ir::SemanticId, DefinitionSortRef)],
    semantic: &NodeOrigin,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<FixedConfigurationRewrite<SymbolId, DefinitionTerm>, LoweringError> {
    if bound.is_empty() {
        return Ok(body);
    }
    let mut clauses = body.clauses().to_vec();
    let mut omitted = body.omitted_siblings().to_vec();
    for (cell, variable, sort) in bound {
        let symbol = lower_cell_id(cell, names)?;
        let binder = DefinitionTerm::variable(
            key_origin(origins, semantic, "instance-key-binder", item, cell)?,
            sort.clone(),
            variable.clone(),
        );
        omitted.retain(|omitted| *omitted != symbol);
        let holder = names
            .instance_keys
            .key_holder(cell)
            .map(|holder| lower_cell_id(holder, names))
            .transpose()?;
        if let Some(entry) = clauses.iter_mut().find_map(|clause| match clause {
            ConfigurationClause::Instances(entry)
                if Some(entry.cell()) == holder.as_ref() && entry.stepped_instance().is_some() =>
            {
                Some(entry)
            }
            _ => None,
        }) {
            let written = matches!(
                entry.stepped_instance(),
                Some(krs_ir::InstanceClause::Kept { children, .. })
                    if children.iter().any(|child| *child.cell() == symbol)
            );
            let added = if written {
                None
            } else {
                Some(FixedCellClause::new(
                    key_origin(origins, semantic, "instance-key-cell", item, cell)?,
                    symbol.clone(),
                    binder.clone(),
                    CellPost::Preserve,
                    CellContentFrame::Exact,
                ))
            };
            *entry = bind_stepped_key(entry, &symbol, &binder, added.as_ref());
            continue;
        }
        match clauses.iter_mut().find(|clause| *clause.cell() == symbol) {
            Some(ConfigurationClause::Fixed(clause)) => {
                *clause = FixedCellClause::new(
                    clause.origin().clone(),
                    symbol,
                    binder,
                    clause.after().clone(),
                    clause.frame().clone(),
                )
                .with_kind(clause.kind());
            }
            Some(_) => {
                return Err(LoweringError::unsupported_shape(
                    "instance key",
                    format!("the key cell {cell} is written as no leaf clause"),
                ));
            }
            None => clauses.push(ConfigurationClause::Fixed(FixedCellClause::new(
                key_origin(origins, semantic, "instance-key-cell", item, cell)?,
                symbol,
                binder,
                CellPost::Preserve,
                CellContentFrame::Exact,
            ))),
        }
    }
    FixedConfigurationRewrite::new(
        body.origin().clone(),
        body.configuration().clone(),
        clauses,
        omitted,
    )
    .map_err(state_shape_error)
}

/// A term rule's rewrite `body` as the clause of the main cell it runs at, the head of the
/// computation: `<k> FROM => TO ... </k>`, or the single-body rule's term in place, with every
/// other leaf cell of the configuration left as it is. K completes a term rule to the same
/// clause; writing it lets the sentence name the key cells of the instances holding the main
/// cell ([`bind_key_clauses`]).
fn main_cell_rewrite(
    body: &krs_ir_levels::IrRewrite<krs_ir_levels::SemanticLevel>,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<FixedConfigurationRewrite<SymbolId, DefinitionTerm>, LoweringError> {
    let main = names.instance_keys.main().ok_or_else(|| {
        LoweringError::unsupported_shape(
            "instance key",
            format!("{item} passes instance keys from a configuration without one main cell"),
        )
    })?;
    let semantic = body.origin();
    let inserted = |origins: &mut OriginPass, role: &'static str| {
        origins.lower_inserted(
            semantic,
            role,
            Some(item),
            None,
            krs_ir::InsertedNode::CellFrame,
        )
    };
    let sequence = |origin: NodeOrigin, term: DefinitionTerm| {
        DefinitionTerm::k_sequence(origin, term.sort().clone(), vec![term])
    };
    let (before, after) = if let Some(local) = body.local_term() {
        let local = lower_term(local, names, origins)?;
        (
            sequence(inserted(origins, "main-cell-subject")?, local),
            CellPost::Local,
        )
    } else {
        let from = lower_term(body.from(), names, origins)?;
        let to = lower_term(body.to(), names, origins)?;
        (
            sequence(inserted(origins, "main-cell-subject")?, from),
            CellPost::Replace {
                term: sequence(inserted(origins, "main-cell-result")?, to),
            },
        )
    };
    let cell = lower_cell_id(&main.cell, names)?;
    let clause = FixedCellClause::new(
        inserted(origins, "main-cell-clause")?,
        cell.clone(),
        before,
        after,
        CellContentFrame::KSequenceTail {
            origin: inserted(origins, "main-cell-tail")?,
            binding: None,
        },
    );
    let omitted = main
        .leaves
        .iter()
        .filter(|leaf| **leaf != main.cell)
        .map(|leaf| lower_cell_id(leaf, names))
        .collect::<Result<Vec<_>, _>>()?;
    FixedConfigurationRewrite::new(
        inserted(origins, "main-cell-rewrite")?,
        main.configuration.clone(),
        vec![ConfigurationClause::Fixed(clause)],
        omitted,
    )
    .map_err(state_shape_error)
}

/// The head pattern of an equation of a constructor's end: the one argument its left side
/// applies the end's function to.
fn end_head_pattern<'b>(
    body: &'b krs_ir_levels::IrRewrite<krs_ir_levels::SemanticLevel>,
    names: &NamingPass,
) -> Option<&'b SemanticTerm> {
    if body.local_term().is_some() {
        return None;
    }
    match body.from().kind() {
        SemanticTermKind::Application {
            application: ApplicationRef::Declared(function),
            arguments,
            ..
        } if names.end_heads.contains(function) => arguments.first(),
        _ => None,
    }
}

/// The rewrite and function context of an equation of a constructor's end.
///
/// The end's function is declared with one field, the head: `endHalt(HEAD) => true` says the
/// end holds where the main computation cell starts with `HEAD`. The function the definition
/// has takes the whole configuration, so the equation is the function applied to nothing more,
/// reading the main cell `<k> HEAD ... </k>` as its context, every other cell left as it is. A
/// head that is a wildcard reads no cell: the equation takes any configuration.
fn end_head_rewrite(
    body: &krs_ir_levels::IrRewrite<krs_ir_levels::SemanticLevel>,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<
    (
        DefinitionTerm,
        Option<krs_ir_levels::DefinitionFunctionContext>,
    ),
    LoweringError,
> {
    let lowered = lower_term(body.from(), names, origins)?;
    let krs_ir_levels::DefinitionTermKind::Application {
        application,
        arguments,
        ..
    } = lowered.kind()
    else {
        return Err(LoweringError::unsupported_shape(
            "declared end",
            format!("{item} does not apply its end's function"),
        ));
    };
    let [head] = arguments.as_slice() else {
        return Err(LoweringError::unsupported_shape(
            "declared end",
            format!("{item} applies its end's function to no one head"),
        ));
    };
    let from = DefinitionTerm::application(
        lowered.origin().clone(),
        lowered.sort().clone(),
        application.clone(),
        Vec::new(),
    );
    let rewrite = DefinitionTerm::rewrite(
        origins.lower(body.origin(), "term", None, None)?,
        lower_sort_ref(body.sort(), names)?,
        from,
        lower_term(body.to(), names, origins)?,
    )?;
    if matches!(
        head.kind(),
        krs_ir_levels::DefinitionTermKind::Variable { variable }
            if variable.kind() == krs_ir::SemanticIdKind::Wildcard
    ) {
        return Ok((rewrite, None));
    }
    let main = names.instance_keys.main().ok_or_else(|| {
        LoweringError::unsupported_shape(
            "declared end",
            format!("{item} is a constructor's end in a configuration without one main cell"),
        )
    })?;
    let semantic = body.origin();
    let mut inserted = |role: &'static str| {
        origins.lower_inserted(
            semantic,
            role,
            Some(item),
            None,
            krs_ir::InsertedNode::CellFrame,
        )
    };
    let cell = FixedCellPattern::new(
        inserted("end-main-cell")?,
        lower_cell_id(&main.cell, names)?,
        DefinitionTerm::k_sequence(
            inserted("end-main-cell-subject")?,
            head.sort().clone(),
            vec![head.clone()],
        ),
        CellContentFrame::KSequenceTail {
            origin: inserted("end-main-cell-tail")?,
            binding: None,
        },
    );
    let omitted = main
        .leaves
        .iter()
        .filter(|leaf| **leaf != main.cell)
        .map(|leaf| lower_cell_id(leaf, names))
        .collect::<Result<Vec<_>, _>>()?;
    let cells = FixedConfigurationPattern::new(
        inserted("end-main-cell-pattern")?,
        main.configuration.clone(),
        vec![cell],
        omitted,
    )
    .map_err(state_shape_error)?;
    Ok((
        rewrite,
        Some(krs_ir_levels::IrFunctionContext::new(
            inserted("end-context")?,
            cells,
        )),
    ))
}

/// [`bind_key_clauses`] for an equation's function context: its cells.
fn bind_key_cells(
    context: &krs_ir_levels::DefinitionFunctionContext,
    bound: &[(krs_ir::SemanticId, krs_ir::SemanticId, DefinitionSortRef)],
    semantic: &NodeOrigin,
    item: &StableItemId,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<krs_ir_levels::DefinitionFunctionContext, LoweringError> {
    let pattern = context.cells();
    let mut cells = pattern.cells().to_vec();
    let mut omitted = pattern.omitted_siblings().to_vec();
    for (cell, variable, sort) in bound {
        let symbol = lower_cell_id(cell, names)?;
        let binder = DefinitionTerm::variable(
            key_origin(origins, semantic, "instance-key-binder", item, cell)?,
            sort.clone(),
            variable.clone(),
        );
        omitted.retain(|omitted| *omitted != symbol);
        match cells.iter_mut().find(|pattern| *pattern.cell() == symbol) {
            Some(pattern) => {
                *pattern = FixedCellPattern::new(
                    pattern.origin().clone(),
                    symbol,
                    binder,
                    pattern.frame().clone(),
                );
            }
            None => cells.push(FixedCellPattern::new(
                key_origin(origins, semantic, "instance-key-cell", item, cell)?,
                symbol,
                binder,
                CellContentFrame::Exact,
            )),
        }
    }
    Ok(krs_ir_levels::IrFunctionContext::new(
        context.origin().clone(),
        FixedConfigurationPattern::new(
            pattern.origin().clone(),
            pattern.configuration().clone(),
            cells,
            omitted,
        )
        .map_err(state_shape_error)?,
    ))
}

/// The origin of a node KRS adds to bind the key cell `cell`, lowered from `semantic`.
fn key_origin(
    origins: &mut OriginPass,
    semantic: &NodeOrigin,
    role: &'static str,
    item: &StableItemId,
    cell: &krs_ir::SemanticId,
) -> Result<NodeOrigin, LoweringError> {
    origins.lower_inserted(
        semantic,
        role,
        Some(item),
        Some(cell.as_str()),
        krs_ir::InsertedNode::GeneratedBinder,
    )
}

fn lower_production_attributes(
    production: &SemanticProduction,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<krs_ir_levels::DefinitionProductionAttribute>, LoweringError> {
    let mut attributes = lower_authored_production_attributes(production, names, origins)?;
    // A production whose Rust item is not `pub` is K `private`: only its own
    // module, `<NS>`, sees it, so neither programs nor dependents nor proof
    // modules can name it.
    //
    // A production the configuration module declares is named by two
    // modules, that one and its package's, which holds its equations and
    // rules, so it cannot be `private`. Rust visibility still keeps every
    // other package's KRS sentences from naming it.
    //
    // A function of a declared end is named by no sentence of any module, and is applied by
    // tools from outside every module, so no module's visibility applies to it.
    if crate::partition::is_private(production)
        && !names.configuration_declares(production.id())
        && crate::ends::semantic_mark(production).is_none()
    {
        let origin = origins.lower(
            production.origin(),
            "production-private",
            Some(production.id()),
            None,
        )?;
        let position = attributes
            .iter()
            .position(|attribute| !matches!(attribute, ProductionAttribute::Documentation { .. }))
            .unwrap_or(attributes.len());
        attributes.insert(position, ProductionAttribute::Private { origin });
    }
    // An overload family's root carries the family key too: K identifies a
    // family by the root's symbol, and the root declares it.
    let marked = production
        .attributes()
        .iter()
        .any(|attribute| matches!(attribute, ProductionAttribute::Overload { .. }));
    if !marked && let Some(root) = names.overload_root(production.id())? {
        let origin = origins.lower(
            production.origin(),
            "production-overload-root",
            Some(production.id()),
            None,
        )?;
        let position = attributes
            .iter()
            .position(|attribute| {
                matches!(
                    attribute,
                    ProductionAttribute::Color { .. }
                        | ProductionAttribute::Colors { .. }
                        | ProductionAttribute::Format { .. }
                        | ProductionAttribute::Strictness { .. }
                )
            })
            .unwrap_or(attributes.len());
        attributes.insert(
            position,
            ProductionAttribute::Overload {
                origin,
                target: root,
            },
        );
    }
    Ok(attributes)
}

#[expect(
    clippy::too_many_lines,
    reason = "Keeps exhaustive production attribute lowering in one match."
)]
fn lower_authored_production_attributes(
    production: &SemanticProduction,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<Vec<krs_ir_levels::DefinitionProductionAttribute>, LoweringError> {
    production
        .attributes()
        .iter()
        .enumerate()
        // `internal` and `program` select the module a production is placed
        // in, and `skipped_operand` silences KRS lints; none is a K attribute.
        // `assumed` and `underspecified` are kept on Definition IR for audit
        // reports and sidecars and stripped during K emission.
        .filter(|(_, attribute)| {
            !matches!(
                attribute,
                ProductionAttribute::Internal { .. }
                    | ProductionAttribute::Program { .. }
                    | ProductionAttribute::SkippedOperand { .. }
            )
        })
        .map(|(index, attribute)| {
            let origin = origins.lower(
                attribute.origin(),
                "production-attribute",
                Some(production.id()),
                Some(&index.to_string()),
            )?;
            Ok(match attribute {
                ProductionAttribute::Documentation { text, .. } => {
                    ProductionAttribute::Documentation {
                        origin,
                        text: text.clone(),
                    }
                }
                ProductionAttribute::Function { .. } => ProductionAttribute::Function { origin },
                ProductionAttribute::Total { .. } => ProductionAttribute::Total { origin },
                ProductionAttribute::Hook { operation, .. } => ProductionAttribute::Hook {
                    origin,
                    operation: *operation,
                },
                ProductionAttribute::TokenHook { operation, .. } => {
                    ProductionAttribute::TokenHook {
                        origin,
                        operation: *operation,
                    }
                }
                ProductionAttribute::Alias { recursive, .. } => ProductionAttribute::Alias {
                    origin,
                    recursive: *recursive,
                },
                ProductionAttribute::Desugar { recursive, .. } => ProductionAttribute::Desugar {
                    origin,
                    recursive: *recursive,
                },
                ProductionAttribute::Token {
                    lexical_precedence, ..
                } => ProductionAttribute::Token {
                    origin,
                    lexical_precedence: *lexical_precedence,
                },
                ProductionAttribute::Group { group, .. } => ProductionAttribute::Group {
                    origin,
                    group: group.clone(),
                },
                ProductionAttribute::Bracket { .. } => ProductionAttribute::Bracket { origin },
                ProductionAttribute::Avoid { .. } => ProductionAttribute::Avoid { origin },
                ProductionAttribute::Prefer { .. } => ProductionAttribute::Prefer { origin },
                ProductionAttribute::Memo { .. } => ProductionAttribute::Memo { origin },
                ProductionAttribute::End {
                    class,
                    role,
                    form,
                    item,
                    ..
                } => ProductionAttribute::End {
                    origin,
                    class: *class,
                    role: *role,
                    form: *form,
                    item: item.clone(),
                },
                ProductionAttribute::FreshGenerator { .. } => {
                    ProductionAttribute::FreshGenerator { origin }
                }
                ProductionAttribute::Smtlib { symbol, .. } => ProductionAttribute::Smtlib {
                    origin,
                    symbol: symbol.clone(),
                },
                ProductionAttribute::SmtHook { template, .. } => ProductionAttribute::SmtHook {
                    origin,
                    template: template.clone(),
                },
                ProductionAttribute::ListCons {
                    separator,
                    non_empty,
                    terminator,
                    ..
                } => ProductionAttribute::ListCons {
                    origin,
                    separator: separator.clone(),
                    non_empty: *non_empty,
                    terminator: names.production(terminator)?.id().clone(),
                },
                ProductionAttribute::ListTerminator { cons, .. } => {
                    ProductionAttribute::ListTerminator {
                        origin,
                        cons: names.production(cons)?.id().clone(),
                    }
                }
                ProductionAttribute::RawHook {
                    namespace, name, ..
                } => ProductionAttribute::RawHook {
                    origin,
                    namespace: namespace.clone(),
                    name: name.clone(),
                },
                ProductionAttribute::ProjectHook {
                    package,
                    rust_path,
                    namespace,
                    name,
                    signature,
                    ..
                } => ProductionAttribute::ProjectHook {
                    origin,
                    package: package.clone(),
                    rust_path: rust_path.clone(),
                    namespace: namespace.clone(),
                    name: name.clone(),
                    signature: signature.clone(),
                },
                ProductionAttribute::Overload { .. } => ProductionAttribute::Overload {
                    origin,
                    target: names.overload_root(production.id())?.ok_or_else(|| {
                        LoweringError::unsupported_shape(
                            "overload family",
                            format!("{} has no overload root", production.id()),
                        )
                    })?,
                },
                ProductionAttribute::Format { fragments, .. } => ProductionAttribute::Format {
                    origin,
                    fragments: fragments.clone(),
                },
                ProductionAttribute::Color { value, .. } => ProductionAttribute::Color {
                    origin,
                    value: value.clone(),
                },
                ProductionAttribute::Colors { values, .. } => ProductionAttribute::Colors {
                    origin,
                    values: values.clone(),
                },
                // No K attribute, and kept: the reports of a proof or audit list the functions
                // whose totality is the author's word or whose equations are intentionally partial.
                ProductionAttribute::Assumed { reason, .. } => ProductionAttribute::Assumed {
                    origin,
                    reason: reason.clone(),
                },
                ProductionAttribute::Underspecified { reason, .. } => {
                    ProductionAttribute::Underspecified {
                        origin,
                        reason: reason.clone(),
                    }
                }
                ProductionAttribute::Internal { .. }
                | ProductionAttribute::Program { .. }
                | ProductionAttribute::SkippedOperand { .. } => {
                    unreachable!("KRS-only attributes are filtered above")
                }
                ProductionAttribute::Private { .. } => {
                    return Err(LoweringError::unsupported_shape(
                        "production attribute",
                        "`private` is derived from Rust visibility, not authored".to_owned(),
                    ));
                }
                ProductionAttribute::Strictness {
                    kind,
                    using,
                    fields,
                    result_sort,
                    ..
                } => ProductionAttribute::Strictness {
                    origin,
                    kind: *kind,
                    using: using
                        .as_ref()
                        .map(|using| -> Result<_, LoweringError> {
                            Ok(ProductionContextAliasReference::new(
                                origins.lower(
                                    using.origin(),
                                    "production-strictness-using",
                                    Some(production.id()),
                                    None,
                                )?,
                                using.alias().clone(),
                            ))
                        })
                        .transpose()?,
                    fields: fields
                        .iter()
                        .enumerate()
                        .map(|(field_index, field)| {
                            Ok(ProductionFieldReference::new(
                                origins.lower(
                                    field.origin(),
                                    "production-strictness-field",
                                    Some(production.id()),
                                    Some(&field_index.to_string()),
                                )?,
                                field.field().clone(),
                            ))
                        })
                        .collect::<Result<Vec<_>, LoweringError>>()?,
                    result_sort: ProductionResultSort::new(
                        origins.lower(
                            result_sort.origin(),
                            "production-result-sort",
                            Some(production.id()),
                            None,
                        )?,
                        lower_sort_ref(result_sort.sort(), names)?,
                    ),
                },
            })
        })
        .collect()
}

fn lower_rule_rewrite(
    body: &krs_ir_levels::IrRewrite<krs_ir_levels::SemanticLevel>,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionTerm, LoweringError> {
    // A single-body rule (KF-011) lowers its authored term.
    if let Some(local) = body.local_term() {
        return lower_term(local, names, origins);
    }
    let origin = origins.lower(body.origin(), "term", None, None)?;
    Ok(DefinitionTerm::rewrite(
        origin,
        lower_sort_ref(body.sort(), names)?,
        lower_term(body.from(), names, origins)?,
        lower_term(body.to(), names, origins)?,
    )?)
}

/// The text of a token of `sort` whose value the semantic IR carries as `value`, as every route
/// reads it. A Bytes value has one spelling wherever KRS writes it, the one a program writes and
/// `krs run` prints ([`krs_ir::bytes_token::program_spelling`], `b"ab"`), rather than the
/// transport's `b"\x61\x62"`: static expansion compares tokens as they are written, so a term
/// KRS writes meets a static clause's subject KRS writes, and a program's `b"ab"` meets it too.
fn written_token(sort: &SemanticSortRef, value: &str) -> String {
    if *sort == SemanticSortRef::Builtin(krs_ir::BuiltinSort::Bytes)
        && let Ok(bytes) = krs_ir::bytes_token::decode(value)
    {
        return krs_ir::bytes_token::program_spelling(&bytes);
    }
    value.to_owned()
}

#[expect(
    clippy::too_many_lines,
    reason = "Exhaustive lowering over the closed semantic term sum."
)]
fn lower_term(
    term: &SemanticTerm,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionTerm, LoweringError> {
    // An occurrence of a name KRS made for no token is inserted, and so is
    // an alias KRS adds under such a name (a record update's hidden field
    // over the field's pattern, `( P #as SavedPc )` for the field `pc` of `saved`): its own bytes are
    // the parentheses, `#as` and the name, all KRS's, while the pattern is
    // a node of its own. The rest of an authored `..` renders that token,
    // and a lookup's fresh name is marked with its guard.
    let origin = match term.kind() {
        SemanticTermKind::Variable { variable }
        | SemanticTermKind::As {
            alias: variable, ..
        } if variable.is_generated_name() && !variable.is_rest_name() => origins.lower_inserted(
            term.origin(),
            "term",
            None,
            None,
            krs_ir::InsertedNode::GeneratedBinder,
        )?,
        _ => origins.lower(term.origin(), "term", None, None)?,
    };
    match term.kind() {
        SemanticTermKind::Variable { variable } => Ok(DefinitionTerm::variable(
            origin,
            lower_sort_ref(term.sort(), names)?,
            variable.clone(),
        )),
        SemanticTermKind::Application {
            application,
            arguments,
            instance,
            head_instance_fixed,
        } => Ok(DefinitionTerm::parametric_application(
            origin,
            lower_sort_ref(term.sort(), names)?,
            match application {
                ApplicationRef::Declared(production) => {
                    ApplicationRef::Declared(names.production(production)?.id().clone())
                }
                ApplicationRef::Builtin(operation) => ApplicationRef::Builtin(*operation),
                ApplicationRef::Generated(operation) => match operation {
                    krs_ir::GeneratedOperation::TokenToString(SemanticSortRef::Declared(sort)) => {
                        ApplicationRef::Declared(
                            names
                                .token_conversion(sort, krs_ir::TokenOperation::ToString)?
                                .id()
                                .clone(),
                        )
                    }
                    krs_ir::GeneratedOperation::TokenFromString(SemanticSortRef::Declared(
                        sort,
                    )) => ApplicationRef::Declared(
                        names
                            .token_conversion(sort, krs_ir::TokenOperation::FromString)?
                            .id()
                            .clone(),
                    ),
                    _ => ApplicationRef::Generated(
                        operation.try_map_sort(|sort| lower_sort_ref(sort, names))?,
                    ),
                },
            },
            {
                let mut lowered = arguments
                    .iter()
                    .map(|argument| lower_term(argument, names, origins))
                    .collect::<Result<Vec<_>, _>>()?;
                // A function evaluated in one instance receives its keys after its own
                // arguments.
                if let ApplicationRef::Declared(production) = application {
                    lowered.extend(key_arguments(term, production, names, origins)?);
                }
                lowered
            },
            instance
                .iter()
                .map(|sort| lower_sort_ref(sort, names))
                .collect::<Result<Vec<_>, _>>()?,
            *head_instance_fixed,
        )),
        SemanticTermKind::Token { value } => Ok(DefinitionTerm::token(
            origin,
            lower_sort_ref(term.sort(), names)?,
            written_token(term.sort(), value),
        )?),
        SemanticTermKind::KSequence { item_sort, items } => Ok(DefinitionTerm::k_sequence(
            origin,
            lower_sort_ref(item_sort, names)?,
            items
                .iter()
                .map(|item| lower_term(item, names, origins))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        SemanticTermKind::Rewrite { from, to } => Ok(DefinitionTerm::rewrite(
            origin,
            lower_sort_ref(term.sort(), names)?,
            lower_term(from, names, origins)?,
            lower_term(to, names, origins)?,
        )?),
        SemanticTermKind::Map(operands) => Ok(DefinitionTerm::typed_map(
            origin,
            lower_sort_ref(term.sort(), names)?,
            operands.try_map_ref(|operand| lower_term(operand, names, origins))?,
        )),
        SemanticTermKind::List(operands) => Ok(DefinitionTerm::list(
            origin,
            lower_sort_ref(term.sort(), names)?,
            operands.try_map_ref(|operand| lower_term(operand, names, origins))?,
        )),
        SemanticTermKind::Set(operands) => Ok(DefinitionTerm::set(
            origin,
            lower_sort_ref(term.sort(), names)?,
            operands.try_map_ref(|operand| lower_term(operand, names, origins))?,
        )),
        SemanticTermKind::Cell { cell, children } => Ok(DefinitionTerm::cell(
            origin,
            lower_sort_ref(term.sort(), names)?,
            lower_cell_id(cell, names)?,
            children
                .iter()
                .map(|child| lower_term(child, names, origins))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        SemanticTermKind::As { alias, pattern } => Ok(DefinitionTerm::pattern_as(
            origin,
            lower_sort_ref(term.sort(), names)?,
            alias.clone(),
            lower_term(pattern, names, origins)?,
        )),
        SemanticTermKind::Or { alternatives } => Ok(DefinitionTerm::pattern_or(
            origin,
            lower_sort_ref(term.sort(), names)?,
            alternatives.try_map_ref(|alternative| lower_term(alternative, names, origins))?,
        )),
        SemanticTermKind::Matches {
            subject,
            pattern,
            binds,
        } => Ok(DefinitionTerm::matches(
            origin,
            lower_sort_ref(term.sort(), names)?,
            lower_term(subject, names, origins)?,
            lower_term(pattern, names, origins)?,
            binds.clone(),
        )),
        SemanticTermKind::Let {
            pattern,
            value,
            body,
            binds,
        } => Ok(DefinitionTerm::let_binding(
            origin,
            lower_sort_ref(term.sort(), names)?,
            lower_term(pattern, names, origins)?,
            lower_term(value, names, origins)?,
            lower_term(body, names, origins)?,
            binds.clone(),
        )),
    }
}

/// Maps every overload family member and root to the root its `overload`
/// targets lead to. The semantic pass has rejected dangling targets and
/// cycles; they fail here too rather than loop.
///
/// A strict list's value list (KF-020) joins the strict list's families
/// without an authored `overload`. K writes one key on a `List{..}`
/// sentence and copies it to the generated terminator, so a list
/// terminator's key is its cons's root, as on the textual route.
fn overload_roots(
    theory: &SemanticTheory,
) -> Result<BTreeMap<StableItemId, StableItemId>, LoweringError> {
    let mut targets = theory
        .modules()
        .iter()
        .flat_map(SemanticModule::productions)
        .filter_map(|production| {
            production
                .attributes()
                .iter()
                .find_map(|attribute| match attribute {
                    ProductionAttribute::Overload { target, .. } => {
                        Some((production.id().clone(), target.clone()))
                    }
                    _ => None,
                })
        })
        .collect::<BTreeMap<_, _>>();
    targets.extend(crate::semantic::value_list_overloads(theory.modules()));
    let mut roots = BTreeMap::new();
    for member in targets.keys() {
        let mut root = member;
        let mut seen = BTreeSet::from([member]);
        while let Some(next) = targets.get(root) {
            if !seen.insert(next) {
                return Err(LoweringError::unsupported_shape(
                    "overload family",
                    format!("the overload targets of {member} form a cycle"),
                ));
            }
            root = next;
        }
        roots.insert(member.clone(), root.clone());
        roots.insert(root.clone(), root.clone());
    }
    for production in theory
        .modules()
        .iter()
        .flat_map(SemanticModule::productions)
    {
        let cons = production
            .attributes()
            .iter()
            .find_map(|attribute| match attribute {
                ProductionAttribute::ListTerminator { cons, .. } => Some(cons),
                _ => None,
            });
        if let Some(cons) = cons
            && roots.contains_key(production.id())
            && let Some(root) = roots.get(cons).cloned()
        {
            roots.insert(production.id().clone(), root);
        }
    }
    Ok(roots)
}

fn select_main_module(theory: &SemanticTheory) -> Result<&SemanticModule, LoweringError> {
    main_semantic_module(theory.modules()).ok_or_else(|| {
        let configured = theory
            .modules()
            .iter()
            .filter(|module| module.configuration().is_some())
            .count();
        LoweringError::unsupported_shape(
            "main module",
            format!("expected one configured module, found {configured}"),
        )
    })
}

/// The definition's main module: the one module that no other definition
/// module imports, when it imports the configured module transitively (a
/// package that only adds tokens to a language it depends on, such as a
/// verification package, KF-041); otherwise the configured module. Spec
/// modules are never the main module.
pub(crate) fn main_semantic_module(modules: &[SemanticModule]) -> Option<&SemanticModule> {
    let definition = modules
        .iter()
        .filter(|module| !module.is_spec())
        .collect::<Vec<_>>();
    let configured = match definition
        .iter()
        .filter(|module| module.configuration().is_some())
        .collect::<Vec<_>>()
        .as_slice()
    {
        [module] => **module,
        _ => return None,
    };
    let imported = definition
        .iter()
        .flat_map(|module| module.imports())
        .collect::<BTreeSet<_>>();
    let tops = definition
        .iter()
        .filter(|module| !imported.contains(module.id()))
        .collect::<Vec<_>>();
    if let [top] = tops.as_slice() {
        let mut seen = BTreeSet::new();
        let mut stack = vec![top.id()];
        while let Some(id) = stack.pop() {
            if id == configured.id() {
                return Some(top);
            }
            if seen.insert(id)
                && let Some(module) = definition.iter().find(|module| module.id() == id)
            {
                stack.extend(module.imports());
            }
        }
    }
    Some(configured)
}

fn collect_token_conversions_in_term(
    term: &SemanticTerm,
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    match term.kind() {
        SemanticTermKind::Variable { .. } | SemanticTermKind::Token { .. } => {}
        SemanticTermKind::Application {
            application,
            arguments,
            ..
        } => {
            if let ApplicationRef::Generated(operation) = application {
                match operation {
                    krs_ir::GeneratedOperation::TokenToString(SemanticSortRef::Declared(sort)) => {
                        uses.insert((sort.clone(), krs_ir::TokenOperation::ToString));
                    }
                    krs_ir::GeneratedOperation::TokenFromString(SemanticSortRef::Declared(
                        sort,
                    )) => {
                        uses.insert((sort.clone(), krs_ir::TokenOperation::FromString));
                    }
                    _ => {}
                }
            }
            for argument in arguments {
                collect_token_conversions_in_term(argument, uses);
            }
        }
        SemanticTermKind::KSequence { items, .. } => {
            for item in items {
                collect_token_conversions_in_term(item, uses);
            }
        }
        SemanticTermKind::Map(operands) => {
            for operand in operands.operands() {
                collect_token_conversions_in_term(operand, uses);
            }
        }
        SemanticTermKind::List(operands) => {
            for operand in operands.operands() {
                collect_token_conversions_in_term(operand, uses);
            }
        }
        SemanticTermKind::Set(operands) => {
            for operand in operands.operands() {
                collect_token_conversions_in_term(operand, uses);
            }
        }
        SemanticTermKind::Cell { children, .. } => {
            for child in children {
                collect_token_conversions_in_term(child, uses);
            }
        }
        SemanticTermKind::Rewrite { from, to } => {
            collect_token_conversions_in_term(from, uses);
            collect_token_conversions_in_term(to, uses);
        }
        SemanticTermKind::As { pattern, .. } => {
            collect_token_conversions_in_term(pattern, uses);
        }
        SemanticTermKind::Or { alternatives } => {
            for alternative in alternatives {
                collect_token_conversions_in_term(alternative, uses);
            }
        }
        SemanticTermKind::Matches {
            subject, pattern, ..
        } => {
            collect_token_conversions_in_term(subject, uses);
            collect_token_conversions_in_term(pattern, uses);
        }
        SemanticTermKind::Let {
            pattern,
            value,
            body,
            ..
        } => {
            collect_token_conversions_in_term(pattern, uses);
            collect_token_conversions_in_term(value, uses);
            collect_token_conversions_in_term(body, uses);
        }
    }
}

fn collect_token_conversions_in_predicate(
    predicate: &krs_ir_levels::SemanticMlPredicate,
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    predicate.visit(&mut |node| match node.kind() {
        krs_ir_levels::IrMlKind::Equals { left, right, .. } => {
            collect_token_conversions_in_term(left, uses);
            collect_token_conversions_in_term(right, uses);
        }
        krs_ir_levels::IrMlKind::Ceil { term, .. } => {
            collect_token_conversions_in_term(term, uses);
        }
        krs_ir_levels::IrMlKind::Top
        | krs_ir_levels::IrMlKind::Bottom
        | krs_ir_levels::IrMlKind::Not { .. }
        | krs_ir_levels::IrMlKind::And { .. }
        | krs_ir_levels::IrMlKind::Or { .. }
        | krs_ir_levels::IrMlKind::Implies { .. }
        | krs_ir_levels::IrMlKind::Exists { .. } => {}
    });
}

fn collect_token_conversions_in_fixed_cell_clause(
    clause: &FixedCellClause<krs_ir::SemanticId, SemanticTerm>,
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    collect_token_conversions_in_term(clause.before(), uses);
    match clause.after() {
        CellPost::Preserve | CellPost::Local => {}
        CellPost::Replace { term } => collect_token_conversions_in_term(term, uses),
    }
}

fn collect_token_conversions_in_configuration_rewrite(
    body: &FixedConfigurationRewrite<krs_ir::SemanticId, SemanticTerm>,
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    for clause in body.clauses() {
        match clause {
            ConfigurationClause::Fixed(fixed) => {
                collect_token_conversions_in_fixed_cell_clause(fixed, uses);
            }
            ConfigurationClause::Instances(entry) => {
                for instance in entry.instances() {
                    match instance {
                        krs_ir::InstanceClause::Kept { children, .. } => {
                            for child in children {
                                collect_token_conversions_in_fixed_cell_clause(child, uses);
                            }
                        }
                        krs_ir::InstanceClause::Removed { children, .. }
                        | krs_ir::InstanceClause::Created { children, .. } => {
                            for child in children {
                                collect_token_conversions_in_term(child.term(), uses);
                            }
                        }
                    }
                }
            }
            ConfigurationClause::Optional(optional) => {
                for presence in std::iter::once(optional.before()).chain(optional.after()) {
                    if let krs_ir::Presence::Present { term } = presence {
                        collect_token_conversions_in_term(term, uses);
                    }
                }
            }
        }
    }
}

fn collect_token_conversions_in_configuration_pattern(
    pattern: &FixedConfigurationPattern<krs_ir::SemanticId, SemanticTerm>,
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    for cell in pattern.cells() {
        collect_token_conversions_in_term(cell.pattern(), uses);
    }
}

fn collect_token_conversions_in_initializer_cells(
    cells: &[FixedInitializerCell<krs_ir::SemanticId, SemanticTerm>],
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    for cell in cells {
        match cell.content() {
            FixedInitializerContent::Term { term } => {
                collect_token_conversions_in_term(term, uses);
            }
            FixedInitializerContent::Children { children } => {
                collect_token_conversions_in_initializer_cells(children, uses);
            }
        }
    }
}

fn collect_token_conversions_in_rule(
    rule: &krs_ir_levels::SemanticRule,
    uses: &mut BTreeSet<(StableItemId, krs_ir::TokenOperation)>,
) {
    match rule.relational_body() {
        RuleBodyRef::Term(body) => {
            collect_token_conversions_in_term(body.from(), uses);
            collect_token_conversions_in_term(body.to(), uses);
        }
        RuleBodyRef::Configuration { body, .. } => {
            collect_token_conversions_in_configuration_rewrite(body, uses);
        }
        RuleBodyRef::Predicate(body) => {
            collect_token_conversions_in_predicate(body.lhs(), uses);
            collect_token_conversions_in_predicate(body.rhs(), uses);
        }
    }
    if let Some(context) = rule.function_context() {
        collect_token_conversions_in_configuration_pattern(context.cells(), uses);
    }
    for condition in rule.requires().into_iter().chain(rule.ensures()) {
        match condition {
            krs_ir_levels::SemanticCondition::Bool(condition) => {
                collect_token_conversions_in_term(condition.term(), uses);
            }
            krs_ir_levels::SemanticCondition::Predicate(predicate) => {
                collect_token_conversions_in_predicate(predicate, uses);
            }
        }
    }
}

/// Scans `theory` for every user `#[k::token]` sort conversion (`TokenToString` /
/// `TokenFromString`), deduplicates per `(sort, operation)` in deterministic order,
/// and assigns each synthesized monomorphic production its `SymbolIdentity`, owning
/// module, and visibility.
#[expect(
    clippy::too_many_lines,
    reason = "Scans every module's rules, context aliases, and configuration initializers once to synthesize deduplicated token conversions with exact visibility."
)]
fn plan_token_conversions(
    theory: &SemanticTheory,
    pass: &NamingPass,
    identities: &mut Claims,
    emitted: &mut Claims,
    generated: &BTreeMap<String, String>,
) -> Result<
    BTreeMap<(StableItemId, krs_ir::TokenOperation), SynthesizedTokenConversion>,
    LoweringError,
> {
    let mut sort_owners = BTreeMap::<StableItemId, (&ModuleId, &krs_ir_levels::SemanticSort)>::new();
    for module in theory.modules() {
        for sort in module.sorts() {
            sort_owners.insert(sort.id().clone(), (module.id(), sort));
        }
    }
    #[derive(Default)]
    struct TokenConversionUsage {
        users: BTreeSet<ModuleId>,
        used_in_split_config: bool,
        used_in_loose_claim: bool,
    }
    let mut usage =
        BTreeMap::<(StableItemId, krs_ir::TokenOperation), TokenConversionUsage>::new();
    for module in theory.modules() {
        let mut module_uses = BTreeSet::new();
        let mut loose_claim_uses = BTreeSet::new();
        for alias in module.context_aliases() {
            collect_token_conversions_in_configuration_pattern(alias.body(), &mut module_uses);
        }
        for rule in module.rules().iter().chain(module.pattern_parts()) {
            collect_token_conversions_in_rule(rule, &mut module_uses);
            if !module.is_spec() && rule.kind() == krs_ir::SentenceKind::Claim {
                collect_token_conversions_in_rule(rule, &mut loose_claim_uses);
            }
        }
        let mut config_uses = BTreeSet::new();
        if let Some(configuration) = module.configuration() {
            collect_token_conversions_in_initializer_cells(
                configuration.initializer(),
                &mut config_uses,
            );
            for variable in configuration.variables() {
                if let Some(default) = variable.default() {
                    collect_token_conversions_in_term(default, &mut config_uses);
                }
            }
        }
        let split_config = pass.configuration_module(module.id()).is_some();
        for key in module_uses {
            usage
                .entry(key)
                .or_default()
                .users
                .insert(module.id().clone());
        }
        for key in loose_claim_uses {
            usage.entry(key).or_default().used_in_loose_claim = true;
        }
        for key in config_uses {
            let entry = usage.entry(key).or_default();
            entry.users.insert(module.id().clone());
            entry.used_in_split_config |= split_config;
        }
    }
    let mut planned = BTreeMap::new();
    for ((sort_id, operation), use_info) in usage {
        let (owner_module, sort_decl) = sort_owners.get(&sort_id).copied().ok_or_else(|| {
            LoweringError::unsupported_shape(
                "token conversion sort",
                format!("no declaring module for token sort {sort_id}"),
            )
        })?;
        let owner = stable_symbol_text(sort_decl.id(), sort_decl.explicit_symbol());
        let (tag, prefix) = match operation {
            krs_ir::TokenOperation::ToString => ("to-string", "krsTokenToString"),
            krs_ir::TokenOperation::FromString => ("from-string", "krsTokenFromString"),
        };
        let id = SymbolId::new(format!(
            "token-conversion:{tag}:{}",
            lower_hex(owner.as_bytes())
        ))?;
        let name = format!("{prefix}_{}", short_hash(&owner));
        validate_label_name_at("production symbol", &name, Some(sort_decl.origin().origin()))
            .map_err(|error| error.within(sort_decl.id()))?;
        let description = format!(
            "synthesized `{}` for token sort `{}`",
            operation.spec().k_hook,
            sort_decl.id().item_name()
        );
        claim(
            identities,
            id.as_str().to_owned(),
            description.clone(),
            CollisionNamespace::SymbolId,
            sort_decl.origin(),
        )?;
        claim(
            emitted,
            name.clone(),
            description.clone(),
            CollisionNamespace::EmittedSymbol,
            sort_decl.origin(),
        )?;
        if let Some(clash) = generated.get(&name) {
            return Err(LoweringError::GeneratedSymbolCollision {
                value: name,
                owner: description,
                generated: clash.clone(),
                origin: sort_decl.origin().origin().clone(),
            });
        }
        let symbol = SymbolIdentity::new(id, name, SymbolKind::Production)?;
        let in_configuration_module = use_info.used_in_split_config
            && pass.configuration.as_ref().is_some_and(|split| {
                split.configured == *owner_module || split.reaching.contains(owner_module)
            });
        // Mark `private` when every use lives strictly inside the declaring semantics module.
        // If a spec module, loose claim (emitted in `<MAIN>-SPEC`), dependent package module,
        // or split configuration module uses the conversion, keep it exported from `<NS>`
        // (never in `<NS>-SYNTAX`, so never program syntax).
        let private = !in_configuration_module
            && !use_info.used_in_split_config
            && !use_info.used_in_loose_claim
            && use_info.users.len() == 1
            && use_info.users.contains(owner_module);
        planned.insert(
            (sort_id, operation),
            SynthesizedTokenConversion {
                symbol,
                owner_module: owner_module.clone(),
                private,
                in_configuration_module,
            },
        );
    }
    Ok(planned)
}

/// Synthesizes a monomorphic `[function, total, (private), hook(STRING.token2string | STRING.string2token)]`
/// production in Definition IR for a user `#[k::token]` sort.
fn lower_token_conversion_production(
    sort: &krs_ir_levels::SemanticSort,
    operation: krs_ir::TokenOperation,
    entry: &SynthesizedTokenConversion,
    names: &NamingPass,
    origins: &mut OriginPass,
) -> Result<DefinitionSentence, LoweringError> {
    let tag = match operation {
        krs_ir::TokenOperation::ToString => "to-string",
        krs_ir::TokenOperation::FromString => "from-string",
    };
    let sort_ref = DefinitionSortRef::Declared(names.sort_id(sort.id())?);
    let string_ref = DefinitionSortRef::Builtin(krs_ir::BuiltinSort::String);
    let (arg_sort, result_sort) = match operation {
        krs_ir::TokenOperation::ToString => (sort_ref, string_ref),
        krs_ir::TokenOperation::FromString => (string_ref, sort_ref),
    };
    let at = |role: &'static str, origins: &mut OriginPass| {
        origins.lower(sort.origin(), role, Some(sort.id()), Some(tag))
    };
    let items = vec![
        ProductionItem::terminal(
            at("token-conversion-name", origins)?,
            entry.symbol.emitted_name(),
        )
        .map_err(|error| LoweringError::unsupported_shape("token conversion", error.to_string()))?,
        ProductionItem::terminal(at("token-conversion-open", origins)?, "(").map_err(|error| {
            LoweringError::unsupported_shape("token conversion", error.to_string())
        })?,
        ProductionItem::non_terminal(
            at("token-conversion-arg", origins)?,
            krs_ir::ProductionFieldId::new("arg").expect("valid field id"),
            arg_sort,
        ),
        ProductionItem::terminal(at("token-conversion-close", origins)?, ")").map_err(|error| {
            LoweringError::unsupported_shape("token conversion", error.to_string())
        })?,
    ];
    let mut attributes = vec![
        ProductionAttribute::Function {
            origin: at("token-conversion-function", origins)?,
        },
        ProductionAttribute::Total {
            origin: at("token-conversion-total", origins)?,
        },
    ];
    if entry.private {
        attributes.push(ProductionAttribute::Private {
            origin: at("token-conversion-private", origins)?,
        });
    }
    attributes.push(ProductionAttribute::TokenHook {
        origin: at("token-conversion-hook", origins)?,
        operation,
    });
    let sentence = ProductionSentence::new(
        at("token-conversion", origins)?,
        entry.symbol.clone(),
        result_sort,
        items,
        attributes,
    )
    .map_err(|error| LoweringError::unsupported_shape("token conversion", error.to_string()))?;
    Ok(DefinitionSentence::Production(sentence))
}

/// Claimed names: each name's owner and its authored provenance.
type Claims = BTreeMap<String, (String, OriginStack)>;

/// Claims `value` for `owner`; a name has one owner, and a second claim is
/// an error naming both, never a rename.
fn claim(
    names: &mut Claims,
    value: String,
    owner: String,
    namespace: CollisionNamespace,
    second_origin: &NodeOrigin,
) -> Result<(), LoweringError> {
    if let Some((first, first_origin)) = names.get(&value) {
        return Err(LoweringError::NameCollision {
            namespace,
            value,
            first: first.clone(),
            second: owner,
            first_origin: Box::new(first_origin.clone()),
            second_origin: second_origin.origin().clone(),
        });
    }
    names.insert(value, (owner, second_origin.origin().clone()));
    Ok(())
}

fn validate_module_name(value: &str) -> Result<(), LoweringError> {
    let valid = value
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_uppercase())
        && value
            .bytes()
            .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'-');
    if valid {
        Ok(())
    } else {
        Err(LoweringError::InvalidEmittedName {
            role: "module",
            value: value.to_owned(),
            item: None,
            origin: None,
        })
    }
}

fn validate_sort_name(value: &str, origin: &OriginStack) -> Result<(), LoweringError> {
    let valid = value
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_uppercase())
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_');
    if valid {
        Ok(())
    } else {
        Err(LoweringError::InvalidEmittedName {
            role: "sort",
            value: value.to_owned(),
            item: None,
            origin: Some(Box::new(origin.clone())),
        })
    }
}

/// A K cell name: an ASCII letter, then ASCII letters, digits and `-` (K's `#CellName`,
/// `[a-zA-Z][a-zA-Z0-9\-]*`). Each name K spells is one KRS emits; a name whose generated sort
/// another cell's name also gives is refused by the cell-sort claim ([`name_fixed_cells`]).
fn validate_cell_name(value: &str, origin: &OriginStack) -> Result<(), LoweringError> {
    let valid = value
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic())
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-');
    if valid {
        Ok(())
    } else {
        Err(LoweringError::InvalidEmittedName {
            role: "cell",
            value: value.to_owned(),
            item: None,
            origin: Some(Box::new(origin.clone())),
        })
    }
}

fn validate_label_name(role: &'static str, value: &str) -> Result<(), LoweringError> {
    validate_label_name_at(role, value, None)
}

/// [`validate_label_name`], the error located at the declaration `origin` names.
fn validate_label_name_at(
    role: &'static str,
    value: &str,
    origin: Option<&OriginStack>,
) -> Result<(), LoweringError> {
    let valid = value
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'));
    if valid {
        Ok(())
    } else {
        Err(LoweringError::InvalidEmittedName {
            role,
            value: value.to_owned(),
            item: None,
            origin: origin.map(|origin| Box::new(origin.clone())),
        })
    }
}

/// The default label of an unlabelled term or predicate rule: the item's path, its components
/// joined by `--`, `<namespace>--<module>--…--<item>` (`nat--plus_zero`,
/// `sm83--interrupt--interrupt_vector_3`).
///
/// The namespace is written with ASCII uppercase lowered and `-` written `_`, and every other
/// component is an ASCII Rust identifier, so no component holds a `-`: splitting the label at
/// `--` gives back the components, and lowering the namespace is inverted by raising it and
/// writing `_` as `-`, since a namespace holds no lowercase letter and no `_`. So the spelling is
/// injective on the namespace, the module path, and the item name. The item kind is left out: a
/// default-labelled item is a fn of its module's value namespace, where Rust allows one item of
/// a name, and two items that still meet in one label are refused by the label claim, naming
/// both, never renamed. A hash label, `krsRule_<hex>`, holds no `-`, so the two spellings never
/// meet.
///
/// `None` when the identity has no such spelling: a nonempty disambiguator (the equations of a
/// lifted local function), the generated production's item name, or a namespace, module, or item
/// name outside those characters; the label is then the hash of the identity.
pub(crate) fn readable_rule_label(id: &StableItemId) -> Option<String> {
    let identifier = |value: &str| {
        value
            .bytes()
            .next()
            .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
            && value
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    };
    let namespace = id.package().k_namespace();
    let canonical_namespace = namespace
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_uppercase())
        && namespace
            .bytes()
            .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'-');
    if !id.disambiguator().is_empty()
        || id.is_generated_production()
        || !canonical_namespace
        || !id
            .module_path()
            .iter()
            .all(|component| identifier(component))
        || !identifier(id.item_name())
    {
        return None;
    }
    let mut label = namespace.to_ascii_lowercase().replace('-', "_");
    for component in id
        .module_path()
        .iter()
        .map(String::as_str)
        .chain([id.item_name()])
    {
        label.push_str("--");
        label.push_str(component);
    }
    Some(label)
}

pub(crate) fn stable_item_text(id: &StableItemId) -> String {
    let mut text = String::new();
    push_component(&mut text, id.package().k_namespace());
    for component in id.module_path() {
        push_component(&mut text, component);
    }
    push_component(&mut text, id.item_name());
    push_component(&mut text, &id.item_kind().stable_text());
    push_component(&mut text, id.disambiguator());
    text
}

fn stable_symbol_text(id: &StableItemId, explicit: Option<&krs_ir::ExplicitSymbol>) -> String {
    let Some(explicit) = explicit else {
        return stable_item_text(id);
    };

    // The explicit path is the whole public identity: an enum variant's
    // `enum:<Enum>` disambiguator is left out, so renaming the enum keeps the
    // pinned identity, and a variant and a struct pinned to one path collide.
    // Every other declaration's disambiguator is empty already.
    let mut text = String::new();
    push_component(&mut text, id.package().k_namespace());
    for component in explicit.as_str().split("::") {
        push_component(&mut text, component);
    }
    push_component(&mut text, &id.item_kind().stable_text());
    push_component(&mut text, "");
    text
}

/// The `#[k::syntax_list]` enum of a list production, which names its
/// symbols: `lowerCamel(Enum) + "Cons"` and `+ "Nil"` (KF-020, R11).
fn list_enum_name(production: &krs_ir_levels::SemanticProduction) -> Option<&str> {
    let is_list = production.attributes().iter().any(|attribute| {
        matches!(
            attribute,
            ProductionAttribute::ListCons { .. } | ProductionAttribute::ListTerminator { .. }
        )
    });
    match production.result_sort() {
        krs_ir_levels::SemanticSortRef::Declared(sort) if is_list => Some(sort.item_name()),
        _ => None,
    }
}

/// `display` prefixed with the item's Rust module path below the crate root
/// (`first::Collision`), so a collision diagnostic tells apart two
/// same-named declarations of one package in different modules.
/// The KRS declaration path of an authored item: its crate, module path, and
/// name, with an enum variant's enum before the variant.
fn declaration_path(
    theory: &SemanticTheory,
    id: &StableItemId,
) -> Result<DeclarationPath, LoweringError> {
    let crate_name = theory.crate_name(id.package());
    let segments = id
        .module_path()
        .iter()
        .map(String::as_str)
        .chain(enum_family(id))
        .chain([id.item_name()]);
    Ok(DeclarationPath::new(crate_name, segments)?)
}

fn rust_item_path(id: &StableItemId, display: &str) -> String {
    id.module_path()
        .iter()
        .map(String::as_str)
        .chain([display])
        .collect::<Vec<_>>()
        .join("::")
}

/// The enum of an enum-variant production.
fn enum_family(id: &StableItemId) -> Option<&str> {
    id.disambiguator()
        .strip_prefix(krs_ir::ENUM_VARIANT_DISAMBIGUATOR_PREFIX)
}

/// A production's emitted symbol, which depends only on its own declaration
/// (never on which other productions exist):
///
/// - a syntactic list's cons and terminator: `lowerCamel(Enum)` + `Cons`/`Nil`;
/// - an explicit `#[k::symbol("path::Name")]`: `lowerCamel(Name)`;
/// - a generated token or bracket production: a hash of its identity;
/// - an enum variant: `lowerCamel(Enum)` + `Variant` (`Op::Add` is `opAdd`);
/// - a struct: `lowerCamel(Struct)`.
///
/// Two productions that derive one symbol are a collision error; no symbol
/// is ever renamed to make room for another.
fn production_symbol_name(production: &krs_ir_levels::SemanticProduction, owner: &str) -> String {
    if let Some(list) = list_enum_name(production) {
        let is_cons = production
            .attributes()
            .iter()
            .any(|attribute| matches!(attribute, ProductionAttribute::ListCons { .. }));
        let suffix = if is_cons { "Cons" } else { "Nil" };
        return format!("{}{suffix}", lower_camel(list));
    }
    if let Some(symbol) = production.explicit_symbol() {
        return lower_camel(symbol.final_component());
    }
    if production.id().is_generated_production() {
        SymbolIdentity::generated_production_name(&short_hash(owner))
    } else if let Some(family) = enum_family(production.id()) {
        format!("{}{}", lower_camel(family), production.id().item_name())
    } else {
        lower_camel(production.id().item_name())
    }
}

/// A production in a collision diagnostic: its Rust path and package, and
/// how its symbol was derived.
fn production_owner(production: &krs_ir_levels::SemanticProduction, display: &str) -> String {
    let path = rust_item_path(production.id(), display);
    let namespace = production.id().package().k_namespace();
    let derivation = if let Some(symbol) = production.explicit_symbol() {
        format!(" (pinned by `#[k::symbol(\"{}\")]`)", symbol.as_str())
    } else if let Some(family) = enum_family(production.id()).filter(|_| {
        list_enum_name(production).is_none() && !production.id().is_generated_production()
    }) {
        format!(
            " (enum `{family}` + variant `{}`)",
            production.id().item_name()
        )
    } else {
        String::new()
    };
    format!("production `{path}` of {namespace}{derivation}")
}

/// The symbols K generates itself for a definition's sorts and cells, each
/// with what K generates it as. A production may not take one of them.
///
/// Every sort `S` has the predicate `isS`. Every cell sort `C` (`<k>` has
/// `KCell`, and K adds `GeneratedTopCell` and `GeneratedCounterCell`) also
/// has the sorts `COpt` and `CFragment` and the symbols `initC`, `noC`, and
/// `getC`.
fn k_generated_symbols(sorts: Vec<String>, cells: &[String]) -> BTreeMap<String, String> {
    let mut sorts = sorts;
    sorts.extend(
        krs_ir::BuiltinSort::ALL
            .iter()
            .map(|sort| sort.k_name().to_owned()),
    );
    sorts.extend(["K", "KItem", "KResult", "KConfigVar"].map(str::to_owned));
    let cell_sorts = cells
        .iter()
        .map(|cell| krs_ir_levels::k_surface::cell_sort_name(cell))
        .chain(["GeneratedTopCell", "GeneratedCounterCell"].map(str::to_owned))
        .collect::<BTreeSet<_>>();
    let mut generated = BTreeMap::new();
    for cell in &cell_sorts {
        for (prefix, role) in [
            ("init", "the initializer"),
            ("no", "the empty value"),
            ("get", "the projection"),
        ] {
            generated.insert(
                format!("{prefix}{cell}"),
                format!("{role} of the cell sort `{cell}`"),
            );
        }
        sorts.extend([
            cell.clone(),
            format!("{cell}Opt"),
            format!("{cell}Fragment"),
        ]);
    }
    for sort in sorts {
        generated.insert(
            format!("is{sort}"),
            format!("the sort predicate of `{sort}`"),
        );
    }
    generated
}

fn push_component(output: &mut String, value: &str) {
    output.push_str(&value.len().to_string());
    output.push(':');
    output.push_str(value);
}

pub(crate) fn short_hash(value: &str) -> String {
    let digest = Sha256::digest(value.as_bytes());
    lower_hex(&digest[..12])
}

fn lower_camel(value: &str) -> String {
    let mut characters = value.chars();
    match characters.next() {
        Some(first) => first.to_lowercase().chain(characters).collect(),
        None => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use krs_ir::{ExplicitSymbol, ItemKind, StableItemId};

    use super::{
        CollisionNamespace, LoweringError, claim, readable_rule_label, short_hash,
        stable_item_text, stable_symbol_text, validate_label_name,
    };
    use krs_diagnostic::{Location, ToDiagnostic, codes};
    use std::collections::BTreeMap;

    fn item(module: &str, name: &str, kind: ItemKind) -> StableItemId {
        krs_ir::testing::item_in(
            krs_ir::testing::package("KRS-STABLE-NAMES", "fixture"),
            module,
            name,
            kind,
        )
    }

    #[test]
    fn a_sentence_names_the_item_of_an_error_raised_lowering_it() {
        let rule = item("rules", "step", ItemKind::Rule);
        let other = item("rules", "other", ItemKind::Rule);
        let error = super::of_item(&rule, || -> Result<(), LoweringError> {
            Err(LoweringError::unsupported_shape("rule", "detail"))
        })
        .unwrap_err()
        .within(&other);
        assert_eq!(error.subject_item(), Some(&rule));
        let diagnostic = error.to_diagnostic();
        assert!(matches!(diagnostic.primary.location, Location::None));
        assert_eq!(diagnostic.item, Some(rule.to_string()));
        // A sidecar failure is about the whole definition.
        let sidecar = LoweringError::InvalidSidecar("detail".to_owned()).within(&rule);
        assert_eq!(sidecar.subject_item(), None);
    }

    #[test]
    fn collision_namespace_selects_the_code_and_preserves_the_second_origin() {
        let origin = krs_ir::NodeOrigin::new(
            krs_ir::SourceMapKey::new("sem.collision").unwrap(),
            krs_ir::testing::authored(3, 8),
        );
        let expected_range = origin.origin().exact_authored_range().unwrap();
        for (namespace, code, text) in [
            (
                CollisionNamespace::EmittedSymbol,
                codes::analysis::SYMBOL_NAME_COLLISION,
                "emitted symbol",
            ),
            (
                CollisionNamespace::EmittedCell,
                codes::analysis::DUPLICATE_CELL_NAME,
                "emitted cell",
            ),
            (
                CollisionNamespace::EmittedLabel,
                codes::analysis::NAME_COLLISION,
                "emitted label",
            ),
            (
                CollisionNamespace::Module,
                codes::analysis::NAME_COLLISION,
                "module",
            ),
            (
                CollisionNamespace::SymbolId,
                codes::analysis::NAME_COLLISION,
                "symbol ID",
            ),
            (
                CollisionNamespace::LabelId,
                codes::analysis::NAME_COLLISION,
                "label ID",
            ),
        ] {
            let mut names = BTreeMap::new();
            claim(
                &mut names,
                "same".to_owned(),
                "first".to_owned(),
                namespace,
                &origin,
            )
            .unwrap();
            let error = claim(
                &mut names,
                "same".to_owned(),
                "second".to_owned(),
                namespace,
                &origin,
            )
            .unwrap_err();
            assert!(matches!(error, LoweringError::NameCollision { .. }));
            let diagnostic = error.to_diagnostic();
            assert_eq!(diagnostic.code, code);
            assert_eq!(
                diagnostic.message,
                format!("{text} name collision for \"same\" between first and second")
            );
            let Location::Source(actual) = diagnostic.primary.location else {
                panic!("missing second collision owner range");
            };
            assert_eq!(actual, expected_range);
            assert!(diagnostic.notes.is_empty());
            let [first] = diagnostic.secondary.as_slice() else {
                panic!("missing first collision owner range");
            };
            let Location::Source(first_range) = &first.location else {
                panic!("first collision owner has no source range");
            };
            assert_eq!(*first_range, expected_range);
            assert_eq!(
                diagnostic.help.len(),
                usize::from(namespace == CollisionNamespace::EmittedSymbol)
            );
        }
    }

    fn rule_item(
        namespace: &str,
        modules: &[&str],
        name: &str,
        kind: ItemKind,
        disambiguator: &str,
    ) -> StableItemId {
        StableItemId::new(
            krs_ir::testing::package(namespace, "fixture"),
            modules.iter().copied(),
            name,
            kind,
            disambiguator,
        )
        .unwrap()
    }

    /// The identity a readable label spells: the namespace, the module path, and the item name.
    fn decode(label: &str) -> (String, Vec<String>, String) {
        let mut components = label.split("--").map(str::to_owned).collect::<Vec<_>>();
        let item = components.pop().unwrap();
        let namespace = components.remove(0).to_ascii_uppercase().replace('_', "-");
        (namespace, components, item)
    }

    #[test]
    fn a_default_label_spells_the_item_path() {
        for (namespace, modules, name, kind, expected) in [
            (
                "NAT",
                &[][..],
                "plus_zero",
                ItemKind::Equation,
                "nat--plus_zero",
            ),
            (
                "SM83-CORE",
                &["cpu", "alu"][..],
                "add_carry_1",
                ItemKind::Equation,
                "sm83_core--cpu--alu--add_carry_1",
            ),
            (
                "SM83",
                &["interrupt"][..],
                "interrupt_vector_3",
                ItemKind::Equation,
                "sm83--interrupt--interrupt_vector_3",
            ),
            ("NAT", &[][..], "step", ItemKind::Rule, "nat--step"),
            (
                "NAT",
                &[][..],
                "Shift_2",
                ItemKind::Simplification,
                "nat--Shift_2",
            ),
        ] {
            let id = rule_item(namespace, modules, name, kind, "");
            let label = readable_rule_label(&id).unwrap();
            assert_eq!(label, expected);
            validate_label_name("rule label", &label).unwrap();
        }
    }

    #[test]
    fn an_identity_without_a_readable_spelling_keeps_the_hash_label() {
        for id in [
            // A non-ASCII item name.
            rule_item("NAT", &[], "plus_zéro", ItemKind::Equation, ""),
            // A non-ASCII module.
            rule_item("NAT", &["módulo"], "plus_zero", ItemKind::Equation, ""),
            // The equations of a lifted local function.
            rule_item(
                "NAT",
                &[],
                "__krs_generated_semantic_production",
                ItemKind::Equation,
                "",
            ),
            rule_item("NAT", &[], "plus_zero", ItemKind::Equation, "local:0a"),
        ] {
            assert_eq!(readable_rule_label(&id), None, "{id:?}");
            let fallback =
                krs_ir_levels::LabelIdentity::fallback_name(&short_hash(&stable_item_text(&id)));
            assert!(!fallback.contains('-'), "{fallback}");
        }
    }

    #[test]
    fn distinct_items_get_distinct_default_labels_that_decode_to_them() {
        let identities = [
            ("A-B", vec![], "x"),
            ("A", vec!["b"], "x"),
            ("A", vec!["b_"], "x"),
            ("A", vec!["b"], "_x"),
            ("A", vec![], "b__x"),
            ("A", vec!["b", "c"], "x"),
            ("A", vec!["b_c"], "x"),
            ("A-B-C", vec![], "x"),
            ("A--B", vec![], "x"),
            ("A9", vec![], "x"),
            ("NAT", vec![], "plus_zero"),
            ("NAT", vec![], "Plus_zero"),
        ];
        let mut seen = std::collections::BTreeMap::new();
        for (namespace, modules, name) in &identities {
            let id = rule_item(namespace, modules, name, ItemKind::Equation, "");
            let label = readable_rule_label(&id).unwrap();
            assert_eq!(
                decode(&label),
                (
                    (*namespace).to_owned(),
                    modules.iter().map(|module| (*module).to_owned()).collect(),
                    (*name).to_owned()
                ),
                "{label}"
            );
            if let Some(previous) = seen.insert(label.clone(), (namespace, modules, name)) {
                panic!(
                    "{label} spells both {previous:?} and {:?}",
                    (namespace, modules, name)
                );
            }
        }
    }

    fn production(
        name: &str,
        family: Option<&str>,
        explicit: Option<&str>,
    ) -> krs_ir_levels::SemanticProduction {
        let id = StableItemId::new(
            krs_ir::testing::package("KRS-STABLE-NAMES", "fixture"),
            ["api"],
            name,
            ItemKind::Constructor,
            family.map_or_else(String::new, |family| format!("enum:{family}")),
        )
        .unwrap();
        krs_ir_levels::SemanticProduction::with_api(
            krs_ir::testing::origin("sem.production"),
            id,
            krs_ir_levels::SemanticSortRef::Builtin(krs_ir::BuiltinSort::Int),
            vec![
                krs_ir::GrammarProductionItem::terminal(
                    krs_ir::testing::origin("sem.terminal"),
                    "t",
                )
                .unwrap(),
            ],
            Vec::new(),
            krs_ir::RustVisibility::Inherited,
            explicit.map(|symbol| ExplicitSymbol::new(symbol).unwrap()),
        )
        .unwrap()
    }

    fn symbol(production: &krs_ir_levels::SemanticProduction) -> String {
        let owner = stable_symbol_text(production.id(), production.explicit_symbol());
        super::production_symbol_name(production, &owner)
    }

    #[test]
    fn a_symbol_depends_only_on_its_own_declaration() {
        // A variant is always qualified by its enum, whatever else the
        // definition declares; a struct keeps its own name.
        assert_eq!(symbol(&production("Add", Some("Op"), None)), "opAdd");
        assert_eq!(
            symbol(&production("Dot", Some("ExpSyntax"), None)),
            "expSyntaxDot"
        );
        assert_eq!(
            symbol(&production("Dot", Some("LValSyntax"), None)),
            "lValSyntaxDot"
        );
        assert_eq!(
            symbol(&production("Update8", Some("Instruction"), None)),
            "instructionUpdate8"
        );
        assert_eq!(symbol(&production("Dot", None, None)), "dot");
        // `#[k::symbol]` names the production by its final path component.
        assert_eq!(
            symbol(&production("Add", Some("Op"), Some("api::Plus"))),
            "plus"
        );
        // A struct whose name is the concatenation derives the same symbol:
        // the naming pass rejects the pair instead of renaming either one.
        assert_eq!(symbol(&production("OpAdd", None, None)), "opAdd");
    }

    #[test]
    fn an_explicit_symbol_is_the_whole_identity_of_a_variant() {
        let variant = production("Add", Some("Op"), Some("api::Plus"));
        let renamed_enum = production("Add", Some("Operator"), Some("api::Plus"));
        let structure = production("Plus", None, Some("api::Plus"));
        let text = stable_symbol_text(variant.id(), variant.explicit_symbol());
        assert_eq!(
            text,
            stable_symbol_text(renamed_enum.id(), renamed_enum.explicit_symbol())
        );
        assert_eq!(
            text,
            stable_symbol_text(structure.id(), structure.explicit_symbol())
        );
        let implicit = production("Add", Some("Op"), None);
        assert_ne!(
            stable_symbol_text(implicit.id(), None),
            stable_symbol_text(production("Add", Some("Operator"), None).id(), None)
        );
    }

    #[test]
    fn k_generated_symbols_cover_sort_predicates_and_cell_operations() {
        let generated = super::k_generated_symbols(
            vec!["Expr".to_owned()],
            &["k".to_owned(), "call-stack".to_owned()],
        );
        for name in [
            "isExpr",
            "isInt",
            "isKItem",
            "isKCell",
            "isKCellOpt",
            "isKCellFragment",
            "initKCell",
            "noKCell",
            "getKCell",
            "initCallStackCell",
            "isGeneratedTopCell",
            "initGeneratedTopCell",
            "getGeneratedCounterCell",
        ] {
            assert!(generated.contains_key(name), "{name} is not reserved");
        }
        assert_eq!(generated["isExpr"], "the sort predicate of `Expr`");
        assert!(!generated.contains_key("isZero"));
        assert!(!generated.contains_key("expr"));
    }

    #[test]
    fn explicit_symbol_replaces_the_rust_path_in_stable_identity() {
        let baseline_sort = item("api", "Expr", ItemKind::Sort);
        let moved_sort = item("moved_api", "Expr", ItemKind::Sort);
        let baseline_production = item("api", "PublicValue", ItemKind::Constructor);
        let moved_production = item("moved_api", "PublicValue", ItemKind::Constructor);

        assert_ne!(
            stable_symbol_text(&baseline_sort, None),
            stable_symbol_text(&moved_sort, None),
        );
        assert_eq!(
            stable_symbol_text(&baseline_sort, None),
            stable_symbol_text(
                &moved_sort,
                Some(&ExplicitSymbol::new("api::Expr").unwrap()),
            ),
        );
        assert_eq!(
            stable_symbol_text(&baseline_production, None),
            stable_symbol_text(
                &moved_production,
                Some(&ExplicitSymbol::new("api::PublicValue").unwrap()),
            ),
        );
    }

    #[test]
    fn collision_owners_name_the_rust_module_path() {
        assert_eq!(
            super::rust_item_path(
                &item("first", "Collision", ItemKind::Constructor),
                "Collision"
            ),
            "first::Collision"
        );
        let root = StableItemId::new(
            krs_ir::testing::package("KRS-STABLE-NAMES", "fixture"),
            Vec::<String>::new(),
            "Dot",
            ItemKind::Constructor,
            "",
        )
        .unwrap();
        assert_eq!(
            super::rust_item_path(&root, "ExpSyntax::Dot"),
            "ExpSyntax::Dot"
        );
    }
}
