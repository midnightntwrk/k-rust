//! Resolved, target-neutral KRS semantic IR.
//!
//! This representation records KRS meaning after descriptor collection and
//! name resolution. It deliberately contains neither generated K names nor
//! frontend-specific production metadata; those belong to Definition IR and
//! adapters respectively.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use serde::{Deserialize, Deserializer, Serialize};

use crate::ir_level::SemanticLevel;
use crate::ir_validation::{
    ValidationFailure, collect_configuration_nodes, in_item, insert_k_item_parents, insert_node,
    require_kind, require_sort, validate_context_alias, validate_context_alias_frames,
    validate_fixed_configuration, validate_initializer_cell_references, validate_precedence_order,
    validate_production_shape, validate_rule, validate_rule_cell_references,
    validate_subsort_order, validate_term_cell_references,
};
use krs_ir::sorted::{SortKey, SortedByKey};
use krs_ir::{
    ApplicationRef, BuiltinOperation, BuiltinSort, CellSortArgument, FixedConfiguration,
    FixedConfigurationRewrite, GrammarProductionItem, GrammarProductionItemKind,
    GroupAssociativitySentence, HookOperation, ItemKind, ListOperation, MapOperation, ModuleId,
    NodeOrigin, PackageCrateName, PackageId, PrecedenceRelation, ProductionAttribute,
    ProductionGroupId, SchemaVersion, SemanticId, SentenceKind, SetOperation, SourceMapKey,
    StableItemId,
};

impl SortKey for SemanticModule {
    type Key = ModuleId;
    fn sort_key(&self) -> &Self::Key {
        &self.id
    }
}

macro_rules! semantic_id_key {
    ($($type:ty),+ $(,)?) => {$ (
        impl SortKey for $type {
            type Key = StableItemId;
            fn sort_key(&self) -> &Self::Key { &self.id }
        }
    )+};
}

semantic_id_key!(
    SemanticSort,
    SemanticProduction,
    SemanticContextAlias,
    SemanticRule
);

impl SortKey for SemanticSubsort {
    type Key = Self;
    fn sort_key(&self) -> &Self::Key {
        self
    }
}

/// Authored or compiler-provided semantic application reference.
pub type SemanticApplicationRef = ApplicationRef<StableItemId, SemanticSortRef>;

/// A semantic grammar item carrying typed sort references.
pub type SemanticProductionItem = GrammarProductionItem<SemanticSortRef>;

/// Classified semantic production metadata.
pub type SemanticProductionAttribute = ProductionAttribute<SemanticSortRef, StableItemId>;

/// A resolved sort reference in semantic IR.
pub type SemanticSortRef = crate::IrSortRef<StableItemId, SemanticId>;

/// A checked resolved semantic theory.
///
/// Its JSON is `{schema_version, provenance, modules, crate_names}`: the nodes' origin
/// stacks refer to the provenance tables ([`krs_ir::provenance_table`]), and `crate_names`,
/// omitted when empty, records the crate name of each package whose library's crate name is
/// not its default ([`PackageCrateName`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticTheory {
    schema_version: SchemaVersion,
    modules: SortedByKey<SemanticModule>,
    crate_names: Vec<PackageCrateName>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SemanticTheoryWire {
    schema_version: SchemaVersion,
    modules: Vec<SemanticModule>,
    #[serde(default)]
    crate_names: Vec<PackageCrateName>,
}

impl<'de> Deserialize<'de> for SemanticTheory {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let wire = krs_ir::provenance_table::deserialize_root::<Self, SemanticTheoryWire, D>(
            deserializer,
        )?;
        if wire.schema_version != SchemaVersion::CURRENT {
            return Err(serde::de::Error::custom(unsupported_semantic_schema(
                wire.schema_version,
            )));
        }
        Self::new(wire.modules)
            .map_err(serde::de::Error::custom)?
            .with_crate_names(wire.crate_names)
            .map_err(serde::de::Error::custom)
    }
}

impl krs_ir::provenance_table::ArtifactRoot for SemanticTheory {
    const NAME: &'static str = "SemanticTheory";
    const VERSION_FIELD: &'static str = "schema_version";
    const BODY_FIELDS: usize = 2;
    type Version = SchemaVersion;

    fn version(&self) -> &SchemaVersion {
        &self.schema_version
    }

    fn serialize_body<M: serde::ser::SerializeStruct>(
        &self,
        fields: &mut M,
    ) -> Result<(), M::Error> {
        fields.serialize_field("modules", &self.modules)?;
        if self.crate_names.is_empty() {
            fields.skip_field("crate_names")?;
        } else {
            fields.serialize_field("crate_names", &self.crate_names)?;
        }
        Ok(())
    }

    fn check_version(version: &serde_json::Value) -> Result<(), String> {
        let version = SchemaVersion::deserialize(version).map_err(|error| error.to_string())?;
        if version == SchemaVersion::CURRENT {
            Ok(())
        } else {
            Err(unsupported_semantic_schema(version))
        }
    }
}

fn unsupported_semantic_schema(version: SchemaVersion) -> String {
    format!(
        "unsupported Semantic IR schema {}; expected {}",
        version.0,
        SchemaVersion::CURRENT.0
    )
}

impl Serialize for SemanticTheory {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        krs_ir::provenance_table::serialize_root(self, serializer)
    }
}

/// A failed [`SemanticTheory`] validation: the error, the item whose sentence failed, and where.
pub type SemanticFailure = ValidationFailure<SemanticValidationError>;

impl SemanticTheory {
    /// Validates a complete theory. Exactly one configuration is required.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError`] for any invalid graph invariant.
    pub fn new(modules: Vec<SemanticModule>) -> Result<Self, SemanticValidationError> {
        Self::new_located(modules).map_err(|failure| failure.error)
    }

    /// As [`Self::new`], and a failure names the item whose sentence failed and the innermost
    /// node a term walk failed in that the author's text locates.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    pub fn new_located(modules: Vec<SemanticModule>) -> Result<Self, Box<SemanticFailure>> {
        let theory = Self {
            schema_version: SchemaVersion::CURRENT,
            modules: SortedByKey::new(modules),
            crate_names: Vec::new(),
        };
        crate::ir_validation::located(|| theory.validate())?;
        Ok(theory)
    }

    /// The theory with `names` as the crate names of its packages whose libraries' crate names
    /// are not their defaults.
    ///
    /// # Errors
    ///
    /// Returns [`krs_ir::IdentityError::DuplicateCrateNameRecord`] when `names` records two crate
    /// names for one package.
    pub fn with_crate_names(
        mut self,
        names: impl IntoIterator<Item = PackageCrateName>,
    ) -> Result<Self, krs_ir::IdentityError> {
        self.crate_names = krs_ir::canonical_crate_names(names)?;
        Ok(self)
    }

    /// The crate names of the packages whose libraries' crate names are not their defaults, in
    /// package order.
    #[must_use]
    pub fn crate_names(&self) -> &[PackageCrateName] {
        &self.crate_names
    }

    /// The crate name of `package`'s library, by which its items are named: the one the theory
    /// records for it, or else its default crate name ([`PackageId::default_crate_name`]).
    #[must_use]
    pub fn crate_name(&self, package: &PackageId) -> String {
        krs_ir::crate_name_in(&self.crate_names, package)
    }

    /// Rebuilds the theory and its modules from permuted set-like inputs.
    ///
    /// # Panics
    ///
    /// Panics if this validated theory cannot be rebuilt.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn permute_sets(&self, seed: u64) -> Self {
        let mut modules = self
            .modules
            .iter()
            .map(|module| module.permute_sets(seed))
            .collect::<Vec<_>>();
        krs_ir::testing::permute(&mut modules, seed);
        let mut crate_names = self.crate_names.clone();
        krs_ir::testing::permute(&mut crate_names, seed);
        Self::new(modules)
            .map_err(|error| error.to_string())
            .and_then(|theory| {
                theory
                    .with_crate_names(crate_names)
                    .map_err(|error| error.to_string())
            })
            .unwrap_or_else(|error| {
                panic!("SemanticTheory seed {seed}: permuted rebuild failed: {error}")
            })
    }

    /// The validator's subsort judge: whether a term of `candidate` may stand where
    /// `expected` is required, by the graph its validation checks the theory against.
    #[cfg(feature = "test-support")]
    pub fn subsort_judge(&self) -> impl Fn(&SemanticSortRef, &SemanticSortRef) -> bool + use<> {
        let parents = self.judging_sort_parents();
        move |candidate, expected| {
            crate::ir_validation::is_subsort::<SemanticLevel>(candidate, expected, &parents)
        }
    }

    /// The graph the validator judges subsorts by: the theory's subsort sentences, completed
    /// with K's `S <: KItem` when the theory declares the framework's `KItem`.
    fn judging_sort_parents(&self) -> BTreeMap<SemanticSortRef, Vec<SemanticSortRef>> {
        let mut sort_parents = BTreeMap::<SemanticSortRef, Vec<SemanticSortRef>>::new();
        for subsort in self.modules.iter().flat_map(|module| &module.subsorts) {
            sort_parents
                .entry(subsort.subsort.clone())
                .or_default()
                .push(subsort.supersort.clone());
        }
        let fixed_configuration = self
            .modules
            .iter()
            .find_map(|module| module.configuration.as_ref());
        let k_item = self.framework_k_item();
        insert_k_item_parents::<_, SemanticLevel>(
            fixed_configuration,
            k_item,
            self.modules
                .iter()
                .flat_map(|module| &module.sorts)
                .map(|sort| sort.id.clone()),
            &mut sort_parents,
        );
        sort_parents
    }

    /// The framework's `KItem`, when the theory declares it.
    fn framework_k_item(&self) -> Option<SemanticSortRef> {
        crate::definedness::framework_k_item(&self.modules)
    }

    /// Returns the IR schema version.
    #[must_use]
    pub const fn schema_version(&self) -> SchemaVersion {
        self.schema_version
    }

    /// Returns modules in canonical ID order.
    #[must_use]
    pub fn modules(&self) -> &[SemanticModule] {
        &self.modules
    }

    /// Returns deterministic, path-free JSON with one trailing newline.
    ///
    /// # Errors
    ///
    /// Returns a JSON encoding error if the serde data model cannot be encoded.
    pub fn to_canonical_json(&self) -> serde_json::Result<String> {
        krs_ir::json::to_canonical_string(self)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "One ordered pass checks whole-theory identities, references, and rule invariants."
    )]
    fn validate(&self) -> Result<(), Box<SemanticFailure>> {
        if self.modules.is_empty() {
            return Err(SemanticValidationError::EmptyTheory.into());
        }

        let mut module_ids = BTreeSet::new();
        let mut node_keys = BTreeSet::new();
        let mut declarations = BTreeMap::new();
        let mut production_signatures = BTreeMap::new();
        let mut functional_productions = BTreeSet::new();
        let mut alias_productions = BTreeSet::new();
        let mut desugar_productions = BTreeSet::new();
        let mut groups = BTreeSet::new();
        let mut semantic_ids = BTreeSet::new();
        let mut cell_ids = BTreeSet::new();
        let mut configurations = 0_usize;

        for module in &self.modules {
            insert_unique(
                &mut module_ids,
                module.id.clone(),
                krs_ir::SemanticIdentityKind::Module,
                module.id.as_str(),
            )?;
            insert_node::<SemanticLevel>(&mut node_keys, module.origin.key())?;
            for sort in &module.sorts {
                in_item(Some(&sort.id), || {
                    validate_item_kind(&sort.id, ItemKind::Sort)?;
                    insert_declaration(&mut declarations, &sort.id)?;
                    insert_node::<SemanticLevel>(&mut node_keys, sort.origin.key())
                })?;
            }
            for subsort in &module.subsorts {
                insert_node::<SemanticLevel>(&mut node_keys, subsort.origin.key())?;
            }
            for production in &module.productions {
                in_item(Some(&production.id), || {
                    validate_item_kind(&production.id, ItemKind::Constructor)?;
                    insert_declaration(&mut declarations, &production.id)?;
                    insert_node::<SemanticLevel>(&mut node_keys, production.origin.key())?;
                    validate_production_shape::<SemanticLevel>(
                        &production.id,
                        &production.result_sort,
                        &production.items,
                        &production.attributes,
                    )?;
                    if production
                        .attributes
                        .iter()
                        .any(|attribute| matches!(attribute, ProductionAttribute::Function { .. }))
                    {
                        functional_productions.insert(production.id.clone());
                    }
                    if production
                        .attributes
                        .iter()
                        .any(|attribute| matches!(attribute, ProductionAttribute::Alias { .. }))
                    {
                        alias_productions.insert(production.id.clone());
                    }
                    if production
                        .attributes
                        .iter()
                        .any(|attribute| matches!(attribute, ProductionAttribute::Desugar { .. }))
                    {
                        desugar_productions.insert(production.id.clone());
                    }
                    for item in &production.items {
                        insert_node::<SemanticLevel>(&mut node_keys, item.origin().key())?;
                    }
                    for attribute in &production.attributes {
                        insert_node::<SemanticLevel>(&mut node_keys, attribute.origin().key())?;
                        if let ProductionAttribute::Strictness {
                            using,
                            fields,
                            result_sort,
                            ..
                        } = attribute
                        {
                            if let Some(using) = using {
                                insert_node::<SemanticLevel>(&mut node_keys, using.origin().key())?;
                            }
                            for field in fields {
                                insert_node::<SemanticLevel>(&mut node_keys, field.origin().key())?;
                            }
                            insert_node::<SemanticLevel>(
                                &mut node_keys,
                                result_sort.origin().key(),
                            )?;
                        }
                        if let ProductionAttribute::Group { group, .. } = attribute {
                            groups.insert(group.clone());
                        }
                    }
                    crate::ir_validation::insert_production_signature::<SemanticLevel>(
                        &mut production_signatures,
                        production.id.clone(),
                        (
                            production.result_sort.clone(),
                            production.parameters.clone(),
                            production
                                .items
                                .iter()
                                .filter_map(|item| match item.kind() {
                                    GrammarProductionItemKind::NonTerminal { sort, .. } => {
                                        Some(sort.clone())
                                    }
                                    GrammarProductionItemKind::Terminal { .. }
                                    | GrammarProductionItemKind::RegexTerminal { .. } => None,
                                })
                                .collect(),
                        ),
                    )?;
                    Ok(())
                })?;
            }
            for precedence in &module.precedences {
                insert_node::<SemanticLevel>(&mut node_keys, precedence.origin().key())?;
            }
            for associativity in &module.associativities {
                insert_node::<SemanticLevel>(&mut node_keys, associativity.origin().key())?;
            }
            for lexical in &module.lexicals {
                insert_node::<SemanticLevel>(&mut node_keys, lexical.origin().key())?;
            }
            for layout in &module.layouts {
                insert_node::<SemanticLevel>(&mut node_keys, layout.origin().key())?;
            }
            // A deserialized module is not partitioned by its constructor: its rules never hold
            // a `k::patterns!` part, and its parts are parts (the Definition IR's check).
            if module.rules.iter().any(is_pattern_part)
                || !module.patterns.iter().all(is_pattern_part)
            {
                return Err(SemanticValidationError::InvalidPatternParts(module.id.clone()).into());
            }
            for rule in module.sentences() {
                in_item(Some(&rule.id), || {
                    let expected = rule.kind().item_kind();
                    validate_item_kind(&rule.id, expected)?;
                    insert_declaration(&mut declarations, &rule.id)?;
                    insert_node::<SemanticLevel>(&mut node_keys, rule.origin.key())
                })?;
            }
            for alias in &module.context_aliases {
                in_item(Some(&alias.id), || {
                    validate_item_kind(&alias.id, ItemKind::ContextAlias)?;
                    insert_declaration(&mut declarations, &alias.id)?;
                    insert_node::<SemanticLevel>(&mut node_keys, alias.origin.key())?;
                    insert_node::<SemanticLevel>(&mut node_keys, alias.name_origin.key())?;
                    insert_node::<SemanticLevel>(&mut node_keys, alias.here_origin.key())
                })?;
            }
            if let Some(configuration) = &module.configuration {
                configurations += 1;
                insert_semantic_id(
                    &mut semantic_ids,
                    configuration.id(),
                    krs_ir::SemanticIdentityKind::Configuration,
                )?;
                insert_semantic_id(
                    &mut semantic_ids,
                    configuration.initializer_id(),
                    krs_ir::SemanticIdentityKind::Initializer,
                )?;
                insert_node::<SemanticLevel>(&mut node_keys, configuration.origin().key())?;
                insert_node::<SemanticLevel>(
                    &mut node_keys,
                    configuration.initializer_origin().key(),
                )?;
                collect_configuration_nodes::<SemanticLevel>(
                    configuration,
                    &mut (&mut semantic_ids, &mut cell_ids),
                    &mut node_keys,
                )?;
            }
        }

        if configurations != 1 {
            return Err(SemanticValidationError::ConfigurationCount(configurations).into());
        }
        let fixed_configuration = self
            .modules
            .iter()
            .find_map(|module| module.configuration.as_ref());
        let sort_parents = self.judging_sort_parents();
        let definedness_sorts = crate::definedness::Sorts::of_modules(&self.modules);

        for module in &self.modules {
            for import in &module.imports {
                if !module_ids.contains(import) {
                    return Err(SemanticValidationError::DanglingModule(import.clone()).into());
                }
            }
            for subsort in &module.subsorts {
                require_sort::<SemanticLevel>(&declarations, &subsort.subsort)?;
                require_sort::<SemanticLevel>(&declarations, &subsort.supersort)?;
            }
            for production in &module.productions {
                in_item(Some(&production.id), || {
                    require_sort::<SemanticLevel>(&declarations, &production.result_sort)?;
                    for item in &production.items {
                        if let GrammarProductionItemKind::NonTerminal { sort, .. } = item.kind() {
                            require_sort::<SemanticLevel>(&declarations, sort)?;
                        }
                    }
                    crate::ir_validation::require_production_arguments::<SemanticLevel>(
                        &declarations,
                        &production.id,
                        &production.result_sort,
                        &production.items,
                        &production.field_arguments,
                        &production.result_arguments,
                    )?;
                    for attribute in &production.attributes {
                        if let ProductionAttribute::Strictness { result_sort, .. } = attribute {
                            require_sort::<SemanticLevel>(&declarations, result_sort.sort())?;
                        }
                        if let ProductionAttribute::Strictness {
                            using: Some(alias), ..
                        } = attribute
                        {
                            require_kind::<SemanticLevel>(
                                &declarations,
                                alias.alias(),
                                ItemKind::ContextAlias,
                            )?;
                        }
                        if matches!(
                            attribute,
                            ProductionAttribute::Private { .. }
                                | ProductionAttribute::TokenHook { .. }
                        ) {
                            return Err(
                                SemanticValidationError::DefinitionOnlyProductionAttribute(
                                    Box::new(production.id.clone()),
                                ),
                            );
                        }
                        if let ProductionAttribute::Overload { target, .. }
                        | ProductionAttribute::ListCons {
                            terminator: target, ..
                        }
                        | ProductionAttribute::ListTerminator { cons: target, .. } = attribute
                        {
                            require_kind::<SemanticLevel>(
                                &declarations,
                                target,
                                ItemKind::Constructor,
                            )?;
                        }
                    }
                    Ok(())
                })?;
            }
            for precedence in &module.precedences {
                for group in precedence.higher().iter().chain(precedence.lower()) {
                    if !groups.contains(group) {
                        return Err(SemanticValidationError::DanglingProductionGroup(
                            group.clone(),
                        )
                        .into());
                    }
                }
            }
            for associativity in &module.associativities {
                for group in associativity.groups() {
                    if !groups.contains(group) {
                        return Err(SemanticValidationError::DanglingProductionGroup(
                            group.clone(),
                        )
                        .into());
                    }
                }
            }
            if let Some(configuration) = &module.configuration {
                validate_fixed_configuration::<SemanticLevel>(
                    configuration,
                    &declarations,
                    &production_signatures,
                    &sort_parents,
                    &cell_ids,
                    &mut node_keys,
                )?;
            }
            for rule in module.sentences() {
                in_item(Some(&rule.id), || {
                    validate_rule::<SemanticLevel>(
                        rule,
                        fixed_configuration,
                        &declarations,
                        &production_signatures,
                        &functional_productions,
                        &alias_productions,
                        &desugar_productions,
                        &sort_parents,
                        &cell_ids,
                        &mut node_keys,
                    )
                })?;
            }
        }
        validate_precedence_order::<SemanticLevel>(&self.modules)?;
        validate_subsort_order::<SemanticLevel>(&sort_parents)?;
        for module in &self.modules {
            if let Some(configuration) = &module.configuration {
                validate_initializer_cell_references::<SemanticLevel>(
                    configuration.initializer(),
                    &declarations,
                    &cell_ids,
                )?;
            }
            for rule in module.sentences() {
                in_item(Some(&rule.id), || {
                    validate_rule_cell_references::<SemanticLevel>(rule, &declarations, &cell_ids)
                })?;
                in_item(Some(&rule.id), || {
                    validate_definedness(rule, &definedness_sorts)
                })?;
            }
            for alias in &module.context_aliases {
                in_item(Some(&alias.id), || {
                    validate_context_alias::<SemanticLevel>(
                        alias,
                        &declarations,
                        &production_signatures,
                        &sort_parents,
                        &cell_ids,
                        &mut node_keys,
                    )?;
                    for cell in alias.body().cells() {
                        validate_term_cell_references::<SemanticLevel>(
                            cell.pattern(),
                            &declarations,
                            &cell_ids,
                        )?;
                    }
                    validate_context_alias_frames::<SemanticLevel>(
                        alias,
                        fixed_configuration,
                        &declarations,
                    )
                })?;
            }
        }
        let sorts = self
            .modules
            .iter()
            .flat_map(|module| &module.sorts)
            .map(|sort| {
                let name = sort.explicit_symbol.as_ref().map_or_else(
                    || sort.id.item_name(),
                    krs_ir::ExplicitSymbol::final_component,
                );
                (&sort.id, name)
            })
            .collect();
        let productions = self
            .modules
            .iter()
            .flat_map(|module| &module.productions)
            .map(|production| crate::ir_validation::ProductionView {
                result_sort: &production.result_sort,
                items: &production.items,
                attributes: &production.attributes,
            });
        crate::ir_validation::validate_hook_constructor_requirements::<SemanticLevel>(
            &sorts,
            productions,
        )?;
        crate::ir_validation::validate_semantic_token_operations(&self.modules)?;
        Ok(())
    }
}

#[cfg(feature = "test-support")]
impl krs_ir::testing::CanonicalContract for SemanticTheory {
    fn permute_sets(&self, seed: u64) -> Self {
        Self::permute_sets(self, seed)
    }

    fn to_canonical_json(&self) -> serde_json::Result<String> {
        Self::to_canonical_json(self)
    }
}

/// One resolved module. Imports are a set; declaration vectors are sentence
/// collections and are canonically sorted without reordering nested semantic data.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticModule {
    origin: NodeOrigin,
    id: ModuleId,
    imports: BTreeSet<ModuleId>,
    sorts: SortedByKey<SemanticSort>,
    subsorts: SortedByKey<SemanticSubsort>,
    productions: SortedByKey<SemanticProduction>,
    precedences: SortedByKey<PrecedenceRelation>,
    associativities: SortedByKey<GroupAssociativitySentence>,
    #[serde(skip_serializing_if = "Option::is_none")]
    configuration: Option<SemanticConfiguration>,
    context_aliases: SortedByKey<SemanticContextAlias>,
    rules: SortedByKey<SemanticRule>,
    /// The parts of the module's `k::patterns!` chains (FB-49): claims whose subject is a
    /// part's set of states, kept apart so that no reader of [`Self::rules`] ever sees one as
    /// a claim of the definition ([`Self::pattern_parts`]).
    #[serde(default, skip_serializing_if = "is_empty_sentences")]
    patterns: SortedByKey<SemanticRule>,
    #[serde(default, skip_serializing_if = "is_signed")]
    int_literals: krs_ir::IntLiterals,
    #[serde(default, skip_serializing_if = "is_empty_sentences")]
    lexicals: SortedByKey<krs_ir::LexicalSentence>,
    #[serde(default, skip_serializing_if = "is_empty_sentences")]
    layouts: SortedByKey<krs_ir::LayoutSentence>,
    /// `k::raw_k!` sentences, ordered by origin.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    raw_sentences: Vec<krs_ir::RawSentence>,
    /// Whether this is an author spec module (KF-041): a K proof module that
    /// holds claims, simplification lemmas, and tokens, imports the
    /// definition explicitly, and is never part of the definition itself.
    #[serde(default, skip_serializing_if = "is_false")]
    spec: bool,
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's skip_serializing_if passes the field by reference."
)]
fn is_false(value: &bool) -> bool {
    !*value
}

fn is_empty_sentences<T>(value: &SortedByKey<T>) -> bool {
    value.is_empty()
}

/// Whether `rule` is a part of a `k::patterns!` chain.
fn is_pattern_part(rule: &SemanticRule) -> bool {
    rule.claim().is_some_and(|claim| claim.pattern().is_some())
}

#[cfg(feature = "test-support")]
fn permuted<T: Clone>(values: &[T], seed: u64) -> Vec<T> {
    let mut values = values.to_vec();
    krs_ir::testing::permute(&mut values, seed);
    values
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's skip_serializing_if passes the field by reference."
)]
fn is_signed(value: &krs_ir::IntLiterals) -> bool {
    *value == krs_ir::IntLiterals::Signed
}

impl SemanticModule {
    /// Creates a module. Cross-module references are checked by
    /// [`SemanticTheory::new`].
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "The constructor explicitly supplies every semantic module sentence collection."
    )]
    pub fn new(
        origin: NodeOrigin,
        id: ModuleId,
        imports: Vec<ModuleId>,
        sorts: Vec<SemanticSort>,
        subsorts: Vec<SemanticSubsort>,
        productions: Vec<SemanticProduction>,
        precedences: Vec<PrecedenceRelation>,
        associativities: Vec<GroupAssociativitySentence>,
        configuration: Option<SemanticConfiguration>,
        rules: Vec<SemanticRule>,
    ) -> Self {
        Self::new_with_context_aliases(
            origin,
            id,
            imports,
            sorts,
            subsorts,
            productions,
            precedences,
            associativities,
            configuration,
            Vec::new(),
            rules,
        )
    }

    /// Creates a module including source-level context aliases.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "The constructor explicitly supplies module sentence collections and context aliases."
    )]
    pub fn new_with_context_aliases(
        origin: NodeOrigin,
        id: ModuleId,
        imports: Vec<ModuleId>,
        sorts: Vec<SemanticSort>,
        subsorts: Vec<SemanticSubsort>,
        productions: Vec<SemanticProduction>,
        precedences: Vec<PrecedenceRelation>,
        associativities: Vec<GroupAssociativitySentence>,
        configuration: Option<SemanticConfiguration>,
        context_aliases: Vec<SemanticContextAlias>,
        rules: Vec<SemanticRule>,
    ) -> Self {
        Self {
            origin,
            id,
            imports: imports.into_iter().collect(),
            sorts: SortedByKey::new(sorts),
            subsorts: SortedByKey::new(subsorts),
            productions: SortedByKey::new(productions),
            precedences: SortedByKey::new(precedences),
            associativities: SortedByKey::new(associativities),
            configuration,
            context_aliases: SortedByKey::new(context_aliases),
            rules: SortedByKey::default(),
            patterns: SortedByKey::default(),
            int_literals: krs_ir::IntLiterals::Signed,
            lexicals: SortedByKey::default(),
            layouts: SortedByKey::default(),
            raw_sentences: Vec::new(),
            spec: false,
        }
        .with_rules(rules)
    }

    /// Marks this module as an author spec module (KF-041).
    #[must_use]
    pub const fn into_spec(mut self) -> Self {
        self.spec = true;
        self
    }

    /// Whether this is an author spec module (KF-041).
    #[must_use]
    pub const fn is_spec(&self) -> bool {
        self.spec
    }

    /// Replaces the module's rules.
    #[must_use]
    pub fn with_rules(mut self, rules: Vec<SemanticRule>) -> Self {
        let (parts, rules): (Vec<_>, Vec<_>) = rules.into_iter().partition(is_pattern_part);
        self.rules = SortedByKey::new(rules);
        if !parts.is_empty() {
            let mut patterns = self.patterns.iter().cloned().collect::<Vec<_>>();
            patterns.extend(parts);
            self.patterns = SortedByKey::new(patterns);
        }
        self
    }

    /// The parts of the module's `k::patterns!` chains, which [`Self::rules`] never holds.
    #[must_use]
    pub fn pattern_parts(&self) -> &[SemanticRule] {
        &self.patterns
    }

    /// Every sentence of the module that has a condition: its rules, then the parts of its
    /// `k::patterns!` chains.
    ///
    /// A rule's condition and a part's condition mean the same thing, the states at which the
    /// condition is true, so a pass that rewrites conditions and the validation that checks its
    /// result both read this one sequence; [`Self::with_sentences`] writes it back.
    pub fn sentences(&self) -> impl Iterator<Item = &SemanticRule> {
        self.rules.iter().chain(&self.patterns)
    }

    /// Replaces the module's rules and the parts of its `k::patterns!` chains by `sentences`,
    /// each kept in the list its kind names ([`Self::sentences`]).
    #[must_use]
    pub fn with_sentences(mut self, sentences: Vec<SemanticRule>) -> Self {
        let (parts, rules): (Vec<_>, Vec<_>) = sentences.into_iter().partition(is_pattern_part);
        self.rules = SortedByKey::new(rules);
        self.patterns = SortedByKey::new(parts);
        self
    }

    /// Replaces the module's productions.
    #[must_use]
    pub fn with_productions(mut self, productions: Vec<SemanticProduction>) -> Self {
        self.productions = SortedByKey::new(productions);
        self
    }

    /// Sets the module's named lexicals (`k::lexical!`).
    #[must_use]
    pub fn with_lexicals(mut self, lexicals: Vec<krs_ir::LexicalSentence>) -> Self {
        self.lexicals = SortedByKey::new(lexicals);
        self
    }

    /// Sets the module's layout regexes (`k::layout!`).
    #[must_use]
    pub fn with_layouts(mut self, layouts: Vec<krs_ir::LayoutSentence>) -> Self {
        self.layouts = SortedByKey::new(layouts);
        self
    }

    /// Returns the module's named lexicals.
    #[must_use]
    pub fn lexicals(&self) -> &[krs_ir::LexicalSentence] {
        &self.lexicals
    }

    /// Returns the module's layout regexes.
    #[must_use]
    pub fn layouts(&self) -> &[krs_ir::LayoutSentence] {
        &self.layouts
    }

    /// Sets the module's `k::raw_k!` sentences, ordered by origin.
    #[must_use]
    pub fn with_raw_sentences(mut self, mut raw_sentences: Vec<krs_ir::RawSentence>) -> Self {
        raw_sentences.sort();
        self.raw_sentences = raw_sentences;
        self
    }

    /// Returns the module's `k::raw_k!` sentences, ordered by origin.
    #[must_use]
    pub fn raw_sentences(&self) -> &[krs_ir::RawSentence] {
        &self.raw_sentences
    }

    /// Adds `imports` to the modules this module imports. Cross-module references are checked
    /// by [`SemanticTheory::new`].
    pub fn add_imports(&mut self, imports: impl IntoIterator<Item = ModuleId>) {
        self.imports.extend(imports);
    }

    /// Sets the package's program-syntax integer literal module.
    #[must_use]
    pub const fn with_int_literals(mut self, int_literals: krs_ir::IntLiterals) -> Self {
        self.int_literals = int_literals;
        self
    }

    /// Returns the package's program-syntax integer literal module.
    #[must_use]
    pub const fn int_literals(&self) -> krs_ir::IntLiterals {
        self.int_literals
    }

    /// Rebuilds every set-like module collection from permuted inputs.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn permute_sets(&self, seed: u64) -> Self {
        let mut imports = self.imports.iter().cloned().collect::<Vec<_>>();
        let mut sorts = self.sorts.iter().cloned().collect::<Vec<_>>();
        let mut subsorts = self.subsorts.iter().cloned().collect::<Vec<_>>();
        let mut productions = self.productions.iter().cloned().collect::<Vec<_>>();
        let mut precedences = self.precedences.iter().cloned().collect::<Vec<_>>();
        let mut associativities = self.associativities.iter().cloned().collect::<Vec<_>>();
        let mut context_aliases = self.context_aliases.iter().cloned().collect::<Vec<_>>();
        let mut rules = self.rules.iter().cloned().collect::<Vec<_>>();
        krs_ir::testing::permute(&mut imports, seed);
        krs_ir::testing::permute(&mut sorts, seed);
        krs_ir::testing::permute(&mut subsorts, seed);
        krs_ir::testing::permute(&mut productions, seed);
        krs_ir::testing::permute(&mut precedences, seed);
        krs_ir::testing::permute(&mut associativities, seed);
        krs_ir::testing::permute(&mut context_aliases, seed);
        krs_ir::testing::permute(&mut rules, seed);
        let module = Self::new_with_context_aliases(
            self.origin.clone(),
            self.id.clone(),
            imports,
            sorts,
            subsorts,
            productions,
            precedences,
            associativities,
            self.configuration.clone(),
            context_aliases,
            rules,
        )
        .with_int_literals(self.int_literals)
        .with_lexicals(permuted(&self.lexicals, seed))
        .with_layouts(permuted(&self.layouts, seed))
        .with_raw_sentences(self.raw_sentences.clone());
        if self.spec {
            module.into_spec()
        } else {
            module
        }
    }

    /// Returns this module's stable identity.
    #[must_use]
    pub const fn id(&self) -> &ModuleId {
        &self.id
    }
    /// Returns its origin.
    #[must_use]
    pub const fn origin(&self) -> &NodeOrigin {
        &self.origin
    }
    /// Returns set-valued imports.
    #[must_use]
    pub const fn imports(&self) -> &BTreeSet<ModuleId> {
        &self.imports
    }
    /// Returns sort declarations.
    #[must_use]
    pub fn sorts(&self) -> &[SemanticSort] {
        &self.sorts
    }
    /// Returns direct typed subsort edges.
    #[must_use]
    pub fn subsorts(&self) -> &[SemanticSubsort] {
        &self.subsorts
    }
    /// Returns productions.
    #[must_use]
    pub fn productions(&self) -> &[SemanticProduction] {
        &self.productions
    }
    /// Returns direct production-group precedence relations.
    #[must_use]
    pub fn precedences(&self) -> &[PrecedenceRelation] {
        &self.precedences
    }
    /// Returns group-associativity sentences.
    #[must_use]
    pub fn associativities(&self) -> &[GroupAssociativitySentence] {
        &self.associativities
    }
    /// Returns the optional module-local configuration.
    #[must_use]
    pub const fn configuration(&self) -> Option<&SemanticConfiguration> {
        self.configuration.as_ref()
    }
    /// Returns one-sided reusable context templates.
    #[must_use]
    pub fn context_aliases(&self) -> &[SemanticContextAlias] {
        &self.context_aliases
    }
    /// Returns relational sentences.
    #[must_use]
    pub fn rules(&self) -> &[SemanticRule] {
        &self.rules
    }
}

/// A resolved authored open sort declaration.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticSort {
    origin: NodeOrigin,
    id: StableItemId,
    #[serde(default, skip_serializing_if = "krs_ir::RustVisibility::is_inherited")]
    visibility: krs_ir::RustVisibility,
    #[serde(skip_serializing_if = "Option::is_none")]
    explicit_symbol: Option<krs_ir::ExplicitSymbol>,
}

impl SemanticSort {
    /// Creates a semantic sort declaration.
    #[must_use]
    pub const fn new(origin: NodeOrigin, id: StableItemId) -> Self {
        Self {
            origin,
            id,
            visibility: krs_ir::RustVisibility::Inherited,
            explicit_symbol: None,
        }
    }
    /// Creates a semantic sort with exact author-facing API metadata.
    #[must_use]
    pub const fn with_api(
        origin: NodeOrigin,
        id: StableItemId,
        visibility: krs_ir::RustVisibility,
        explicit_symbol: Option<krs_ir::ExplicitSymbol>,
    ) -> Self {
        Self {
            origin,
            id,
            visibility,
            explicit_symbol,
        }
    }
    /// Returns the authored sort ID.
    #[must_use]
    pub const fn id(&self) -> &StableItemId {
        &self.id
    }
    /// Returns the origin.
    #[must_use]
    pub const fn origin(&self) -> &NodeOrigin {
        &self.origin
    }
    /// Returns exact authored Rust visibility.
    #[must_use]
    pub const fn visibility(&self) -> &krs_ir::RustVisibility {
        &self.visibility
    }
    /// Returns the optional explicit stable public identity.
    #[must_use]
    pub const fn explicit_symbol(&self) -> Option<&krs_ir::ExplicitSymbol> {
        self.explicit_symbol.as_ref()
    }
}

/// One direct typed subsort edge.
/// Either endpoint may be compiler-provided.
pub type SemanticSubsort = crate::IrSubsort<crate::SemanticLevel>;

/// A resolved nominal production with classified object grammar.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticProduction {
    origin: NodeOrigin,
    id: StableItemId,
    result_sort: SemanticSortRef,
    items: Vec<SemanticProductionItem>,
    attributes: Vec<SemanticProductionAttribute>,
    #[serde(default, skip_serializing_if = "krs_ir::RustVisibility::is_inherited")]
    visibility: krs_ir::RustVisibility,
    #[serde(skip_serializing_if = "Option::is_none")]
    explicit_symbol: Option<krs_ir::ExplicitSymbol>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    parameters: Vec<crate::SortParameterId>,
    /// The element types of each field declared at a typed collection, by field; a field
    /// declared without them has no entry.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    field_arguments: BTreeMap<krs_ir::ProductionFieldId, Vec<CellSortArgument<SemanticSortRef>>>,
    /// The element types of a function's typed collection result; empty otherwise.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    result_arguments: Vec<CellSortArgument<SemanticSortRef>>,
}

impl SemanticProduction {
    /// Creates and locally validates a classified production.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError`] for an invalid production shape.
    pub fn new(
        origin: NodeOrigin,
        id: StableItemId,
        result_sort: SemanticSortRef,
        items: Vec<SemanticProductionItem>,
        attributes: Vec<SemanticProductionAttribute>,
    ) -> Result<Self, SemanticValidationError> {
        validate_production_shape::<SemanticLevel>(&id, &result_sort, &items, &attributes)?;
        Ok(Self {
            origin,
            id,
            result_sort,
            items,
            attributes,
            visibility: krs_ir::RustVisibility::Inherited,
            explicit_symbol: None,
            parameters: Vec::new(),
            field_arguments: BTreeMap::new(),
            result_arguments: Vec::new(),
        })
    }
    /// Creates and validates a production with exact author-facing API metadata.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError`] for an invalid production shape.
    pub fn with_api(
        origin: NodeOrigin,
        id: StableItemId,
        result_sort: SemanticSortRef,
        items: Vec<SemanticProductionItem>,
        attributes: Vec<SemanticProductionAttribute>,
        visibility: krs_ir::RustVisibility,
        explicit_symbol: Option<krs_ir::ExplicitSymbol>,
    ) -> Result<Self, SemanticValidationError> {
        validate_production_shape::<SemanticLevel>(&id, &result_sort, &items, &attributes)?;
        Ok(Self {
            origin,
            id,
            result_sort,
            items,
            attributes,
            visibility,
            explicit_symbol,
            parameters: Vec::new(),
            field_arguments: BTreeMap::new(),
            result_arguments: Vec::new(),
        })
    }
    /// Declares the production's sort parameters, in declaration order: K's
    /// `syntax {S, T}` (KF-027).
    #[must_use]
    pub fn with_parameters(mut self, parameters: Vec<crate::SortParameterId>) -> Self {
        self.parameters = parameters;
        self
    }
    /// Returns the sort parameters of a parametric production; empty for
    /// every other production (KF-027).
    #[must_use]
    pub fn parameters(&self) -> &[crate::SortParameterId] {
        &self.parameters
    }
    /// Declares the element types of the fields and of the result that the
    /// production's declaration states for its typed collections. K erases
    /// them; they type every value at those positions, as a cell's element
    /// types do. [`SemanticTheory::new`] checks that each typed field is a
    /// field of the production and that every element type fits its sort.
    #[must_use]
    pub fn with_arguments(
        mut self,
        field_arguments: BTreeMap<
            krs_ir::ProductionFieldId,
            Vec<CellSortArgument<SemanticSortRef>>,
        >,
        result_arguments: Vec<CellSortArgument<SemanticSortRef>>,
    ) -> Self {
        self.field_arguments = field_arguments;
        self.result_arguments = result_arguments;
        self
    }
    /// Returns the element types of each typed field, by field.
    #[must_use]
    pub const fn field_arguments(
        &self,
    ) -> &BTreeMap<krs_ir::ProductionFieldId, Vec<CellSortArgument<SemanticSortRef>>> {
        &self.field_arguments
    }
    /// Returns the element types of a function's typed collection result;
    /// empty otherwise.
    #[must_use]
    pub fn result_arguments(&self) -> &[CellSortArgument<SemanticSortRef>] {
        &self.result_arguments
    }
    /// Returns the authored production ID.
    #[must_use]
    pub const fn id(&self) -> &StableItemId {
        &self.id
    }
    /// Returns the origin.
    #[must_use]
    pub const fn origin(&self) -> &NodeOrigin {
        &self.origin
    }
    /// Returns the result sort.
    #[must_use]
    pub const fn result_sort(&self) -> &SemanticSortRef {
        &self.result_sort
    }
    /// Returns ordered grammar items.
    #[must_use]
    pub fn items(&self) -> &[SemanticProductionItem] {
        &self.items
    }
    /// Returns classified production attributes.
    #[must_use]
    pub fn attributes(&self) -> &[SemanticProductionAttribute] {
        &self.attributes
    }
    /// Returns exact authored Rust visibility.
    #[must_use]
    pub const fn visibility(&self) -> &krs_ir::RustVisibility {
        &self.visibility
    }
    /// Returns the optional explicit stable public identity.
    #[must_use]
    pub const fn explicit_symbol(&self) -> Option<&krs_ir::ExplicitSymbol> {
        self.explicit_symbol.as_ref()
    }
}

/// The one fixed, possibly nested, configuration tree of a semantic theory.
pub type SemanticConfiguration = FixedConfiguration<SemanticSortRef, SemanticId, SemanticTerm>;

/// A resolved rule variable declaration.
pub type SemanticVariable = crate::IrVariable<crate::SemanticLevel>;

/// One provenance-bearing explicit emitted K rule label.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticRuleLabel {
    origin: NodeOrigin,
    name: String,
}

/// One provenance-bearing object-language Boolean rule condition.
pub type SemanticRuleCondition = crate::IrRuleCondition<crate::SemanticLevel>;

/// One `requires` or `ensures` condition: an object-language Bool term or a
/// matching-logic predicate (KF-039).
pub type SemanticCondition = crate::IrCondition<crate::SemanticLevel>;

/// One matching-logic predicate (KF-039).
pub type SemanticMlPredicate = crate::IrMlPredicate<crate::SemanticLevel>;

/// One explicitly scoped claim binder declaration.
pub type SemanticScopedBinder = crate::IrScopedBinder<crate::SemanticLevel>;

/// The `heat` or `cool` key of a semantic transition (KF-014).
pub type SemanticEvaluationStep = crate::IrEvaluationStep<crate::SemanticLevel>;

/// Typed reachability metadata present only on claims.
pub type SemanticClaim = crate::IrClaim<crate::SemanticLevel>;

/// One explicit equation or transition-rule priority.
pub type SemanticRulePriority = crate::IrRulePriority;

/// Simplifier classification and optional ordering hint.
pub type SemanticSimplification = crate::IrSimplification;

/// One numeric simplification ordering hint.
pub type SemanticSimplificationPriority = crate::IrSimplificationPriority;

impl SemanticRuleLabel {
    /// Creates a portable explicit K rule label.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError::InvalidRuleLabel`] for invalid text.
    pub fn new(
        origin: NodeOrigin,
        name: impl Into<String>,
    ) -> Result<Self, SemanticValidationError> {
        let name = name.into();
        if !krs_ir::transport::grammar::valid_rule_label_name(&name) {
            return Err(SemanticValidationError::InvalidRuleLabel(name));
        }
        Ok(Self { origin, name })
    }

    /// Returns exact authored label-literal provenance.
    #[must_use]
    pub const fn origin(&self) -> &NodeOrigin {
        &self.origin
    }

    /// Returns the exact emitted K label.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }
}

/// The check-only `nondet = group` key of a transition.
///
/// Rules of one group may overlap at one priority: the overlap check skips
/// their pairs and validates the group instead. A group is scoped to the
/// package of its rules. It never reaches Definition IR or emitted K.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticNondetGroup {
    origin: NodeOrigin,
    name: String,
}

impl SemanticNondetGroup {
    /// Creates a group key with its authored identifier provenance.
    #[must_use]
    pub fn new(origin: NodeOrigin, name: impl Into<String>) -> Self {
        Self {
            origin,
            name: name.into(),
        }
    }

    /// Returns the authored identifier provenance.
    #[must_use]
    pub const fn origin(&self) -> &NodeOrigin {
        &self.origin
    }

    /// Returns the authored group identifier.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }
}

/// One relational semantic sentence.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Deserialize)]
#[serde(
    deny_unknown_fields,
    try_from = "SemanticRuleWire<'static, crate::ir_level::RuleBodyWire<SemanticLevel>>"
)]
pub struct SemanticRule {
    origin: NodeOrigin,
    id: StableItemId,
    label: Option<SemanticRuleLabel>,
    requires: Option<SemanticCondition>,
    priority: Option<SemanticRulePriority>,
    simplification: Option<SemanticSimplification>,
    claim: Option<SemanticClaim>,
    nondet_group: Option<SemanticNondetGroup>,
    anywhere: Option<NodeOrigin>,
    existentials: Vec<SemanticScopedBinder>,
    ensures: Option<SemanticCondition>,
    fresh: Vec<SemanticScopedBinder>,
    restriction: Option<crate::IrMatchRestriction>,
    unbound_variables: Option<crate::IrUnboundVariables>,
    function_context: Option<crate::IrFunctionContext<crate::SemanticLevel>>,
    evaluation: Option<SemanticEvaluationStep>,
    variables: Vec<SemanticVariable>,
    content: crate::ir_level::RuleContent<crate::SemanticLevel>,
}

impl Serialize for SemanticRule {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        SemanticRuleWire {
            origin: Cow::Borrowed(&self.origin),
            id: Cow::Borrowed(&self.id),
            kind: self.kind(),
            label: self.label.as_ref().map(Cow::Borrowed),
            requires: self.requires.as_ref().map(Cow::Borrowed),
            priority: self.priority.as_ref().map(Cow::Borrowed),
            simplification: self.simplification.as_ref().map(Cow::Borrowed),
            claim: self.claim.as_ref().map(Cow::Borrowed),
            nondet_group: self.nondet_group.as_ref().map(Cow::Borrowed),
            anywhere: self.anywhere.as_ref().map(Cow::Borrowed),
            existentials: Cow::Borrowed(&self.existentials),
            ensures: self.ensures.as_ref().map(Cow::Borrowed),
            fresh: Cow::Borrowed(&self.fresh),
            restriction: self.restriction.as_ref().map(Cow::Borrowed),
            unbound_variables: self.unbound_variables.as_ref().map(Cow::Borrowed),
            function_context: self.function_context.as_ref().map(Cow::Borrowed),
            evaluation: self.evaluation.as_ref().map(Cow::Borrowed),
            variables: Cow::Borrowed(&self.variables),
            body: self.relational_body(),
        }
        .serialize(serializer)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(rename = "SemanticRule", deny_unknown_fields)]
struct SemanticRuleWire<'a, B> {
    origin: Cow<'a, NodeOrigin>,
    id: Cow<'a, StableItemId>,
    kind: SentenceKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    label: Option<Cow<'a, SemanticRuleLabel>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    requires: Option<Cow<'a, SemanticCondition>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    priority: Option<Cow<'a, SemanticRulePriority>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    simplification: Option<Cow<'a, SemanticSimplification>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    claim: Option<Cow<'a, SemanticClaim>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    nondet_group: Option<Cow<'a, SemanticNondetGroup>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    anywhere: Option<Cow<'a, NodeOrigin>>,
    #[serde(default, skip_serializing_if = "crate::ir_level::is_empty_slice")]
    existentials: Cow<'a, [SemanticScopedBinder]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ensures: Option<Cow<'a, SemanticCondition>>,
    #[serde(default, skip_serializing_if = "crate::ir_level::is_empty_slice")]
    fresh: Cow<'a, [SemanticScopedBinder]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    restriction: Option<Cow<'a, crate::IrMatchRestriction>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    unbound_variables: Option<Cow<'a, crate::IrUnboundVariables>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    function_context: Option<Cow<'a, crate::IrFunctionContext<crate::SemanticLevel>>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    evaluation: Option<Cow<'a, SemanticEvaluationStep>>,
    variables: Cow<'a, [SemanticVariable]>,
    body: B,
}

impl TryFrom<SemanticRuleWire<'static, crate::ir_level::RuleBodyWire<SemanticLevel>>>
    for SemanticRule
{
    type Error = SemanticValidationError;
    fn try_from(
        value: SemanticRuleWire<'static, crate::ir_level::RuleBodyWire<SemanticLevel>>,
    ) -> Result<Self, Self::Error> {
        let content = value.body.refine(value.kind).map_err(|error| match error {
            crate::ir_level::RuleBodyRefinementError::NotRewrite => {
                SemanticValidationError::RuleBodyNotRewrite(Box::new(value.id.as_ref().clone()))
            }
            crate::ir_level::RuleBodyRefinementError::InvalidPredicateKind => {
                SemanticValidationError::InvalidSimplificationRoot(Box::new(
                    value.id.as_ref().clone(),
                ))
            }
            crate::ir_level::RuleBodyRefinementError::InvalidConfigurationKind => {
                if matches!(value.kind, SentenceKind::Alias | SentenceKind::Desugar) {
                    SemanticValidationError::InvalidAliasRoot(Box::new(value.id.as_ref().clone()))
                } else {
                    SemanticValidationError::InvalidSimplificationRoot(Box::new(
                        value.id.as_ref().clone(),
                    ))
                }
            }
        })?;
        Ok(Self {
            origin: value.origin.into_owned(),
            id: value.id.into_owned(),
            label: value.label.map(Cow::into_owned),
            requires: value.requires.map(Cow::into_owned),
            priority: value.priority.map(Cow::into_owned),
            simplification: value.simplification.map(Cow::into_owned),
            claim: value.claim.map(Cow::into_owned),
            nondet_group: value.nondet_group.map(Cow::into_owned),
            anywhere: value.anywhere.map(Cow::into_owned),
            existentials: value.existentials.into_owned(),
            ensures: value.ensures.map(Cow::into_owned),
            fresh: value.fresh.into_owned(),
            restriction: value.restriction.map(Cow::into_owned),
            unbound_variables: value.unbound_variables.map(Cow::into_owned),
            function_context: value.function_context.map(Cow::into_owned),
            evaluation: value.evaluation.map(Cow::into_owned),
            variables: value.variables.into_owned(),
            content,
        })
    }
}

/// One source-level, one-sided reusable fixed-configuration context template.
pub type SemanticContextAlias = crate::IrContextAlias<crate::SemanticLevel>;

/// The read-only configuration context of a semantic equation (KF-025).
pub type SemanticFunctionContext = crate::IrFunctionContext<crate::SemanticLevel>;

/// Structured relational body of one ordinary labeled semantic rule.
pub type SemanticRuleBody = crate::IrRuleBody<crate::SemanticLevel>;

impl SemanticRule {
    /// Creates a rule with an explicitly structured rewrite body.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError`] when the body is not a rewrite.
    pub fn new(
        origin: NodeOrigin,
        id: StableItemId,
        kind: SentenceKind,
        variables: Vec<SemanticVariable>,
        body: SemanticTerm,
    ) -> Result<Self, SemanticValidationError> {
        let body = crate::ir_level::rule_body(kind, body)
            .map_err(|_| SemanticValidationError::RuleBodyNotRewrite(Box::new(id.clone())))?;
        Ok(Self {
            origin,
            id,
            label: None,
            requires: None,
            priority: None,
            simplification: None,
            claim: None,
            nondet_group: None,
            anywhere: None,
            existentials: Vec::new(),
            ensures: None,
            fresh: Vec::new(),
            restriction: None,
            unbound_variables: None,
            function_context: None,
            variables,
            content: crate::ir_level::RuleContent::Term { kind, body },
            evaluation: None,
        })
    }

    /// Creates a predicate simplification (KF-039): one matching-logic
    /// predicate rewritten to another.
    #[must_use]
    pub fn new_predicate(
        origin: NodeOrigin,
        id: StableItemId,
        variables: Vec<SemanticVariable>,
        body: crate::IrPredicateRewrite<SemanticLevel>,
    ) -> Self {
        Self {
            origin,
            id,
            label: None,
            requires: None,
            priority: None,
            simplification: None,
            claim: None,
            nondet_group: None,
            anywhere: None,
            existentials: Vec::new(),
            ensures: None,
            fresh: Vec::new(),
            restriction: None,
            unbound_variables: None,
            function_context: None,
            variables,
            content: crate::ir_level::RuleContent::Predicate {
                body: Box::new(body),
            },
            evaluation: None,
        }
    }

    /// Creates one labeled simultaneous fixed-configuration rewrite.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError`] when the stable item kind does not
    /// agree with the sentence kind.
    pub fn new_configuration(
        origin: NodeOrigin,
        id: StableItemId,
        kind: SentenceKind,
        variables: Vec<SemanticVariable>,
        body: FixedConfigurationRewrite<SemanticId, SemanticTerm>,
    ) -> Result<Self, SemanticValidationError> {
        let kind = krs_ir::ConfigurationSentenceKind::try_from(kind).map_err(|_| {
            if matches!(kind, SentenceKind::Alias | SentenceKind::Desugar) {
                SemanticValidationError::InvalidAliasRoot(Box::new(id.clone()))
            } else {
                SemanticValidationError::InvalidSimplificationRoot(Box::new(id.clone()))
            }
        })?;
        let expected = kind.item_kind();
        if id.item_kind() != expected {
            return Err(SemanticValidationError::WrongItemKind {
                id: Box::new(id.clone()),
                expected,
                actual: id.item_kind(),
            });
        }
        Ok(Self {
            origin,
            id,
            label: None,
            requires: None,
            priority: None,
            simplification: None,
            claim: None,
            nondet_group: None,
            anywhere: None,
            existentials: Vec::new(),
            ensures: None,
            fresh: Vec::new(),
            restriction: None,
            unbound_variables: None,
            function_context: None,
            variables,
            content: crate::ir_level::RuleContent::Configuration { kind, body },
            evaluation: None,
        })
    }
    /// Returns the authored sentence ID.
    #[must_use]
    pub const fn id(&self) -> &StableItemId {
        &self.id
    }
    /// Returns the origin.
    #[must_use]
    pub const fn origin(&self) -> &NodeOrigin {
        &self.origin
    }
    /// Returns the explicit sentence kind.
    #[must_use]
    pub const fn kind(&self) -> SentenceKind {
        self.content.kind()
    }
    /// Attaches an explicit equation or transition-rule priority.
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError::InvalidRulePriority`] when priority
    /// metadata is attached to anything other than an equation or transition.
    pub fn with_priority(
        mut self,
        priority: Option<SemanticRulePriority>,
    ) -> Result<Self, SemanticValidationError> {
        if priority.is_some()
            && !matches!(
                self.kind(),
                SentenceKind::Equation | SentenceKind::Transition
            )
        {
            return Err(SemanticValidationError::InvalidRulePriority(Box::new(
                self.id.clone(),
            )));
        }
        self.priority = priority;
        Ok(self)
    }
    /// Returns the explicit priority.
    #[must_use]
    pub const fn priority(&self) -> Option<&SemanticRulePriority> {
        self.priority.as_ref()
    }
    /// Attaches the check-only nondeterminism group of a transition.
    #[must_use]
    pub fn with_nondet_group(mut self, group: Option<SemanticNondetGroup>) -> Self {
        self.nondet_group = group;
        self
    }
    /// Returns the check-only nondeterminism group.
    #[must_use]
    pub const fn nondet_group(&self) -> Option<&SemanticNondetGroup> {
        self.nondet_group.as_ref()
    }
    /// Marks a term-shaped transition as an anywhere rule, with the marker's provenance.
    #[must_use]
    pub fn with_anywhere(mut self, origin: Option<NodeOrigin>) -> Self {
        self.anywhere = origin;
        self
    }
    /// Returns the `anywhere` marker provenance of an anywhere rule.
    #[must_use]
    pub const fn anywhere(&self) -> Option<&NodeOrigin> {
        self.anywhere.as_ref()
    }
    /// Attaches the `heat` or `cool` key of a transition (KF-014); IR
    /// validation checks that it is a transition without priority, anywhere
    /// marker, or fresh binders whose hole is a left-hand binder.
    #[must_use]
    pub fn with_evaluation(mut self, evaluation: Option<SemanticEvaluationStep>) -> Self {
        self.evaluation = evaluation;
        self
    }
    /// Returns the `heat` or `cool` key of a heating or cooling transition.
    #[must_use]
    pub const fn evaluation(&self) -> Option<&SemanticEvaluationStep> {
        self.evaluation.as_ref()
    }
    /// Attaches typed simplification metadata.
    #[must_use]
    pub fn with_simplification(mut self, value: Option<SemanticSimplification>) -> Self {
        self.simplification = value;
        self
    }
    /// Returns simplification metadata.
    #[must_use]
    pub const fn simplification(&self) -> Option<&SemanticSimplification> {
        self.simplification.as_ref()
    }
    /// Attaches result-scoped existential binders (`#[k::exists]`) of a transition or claim.
    #[must_use]
    pub fn with_existentials(mut self, existentials: Vec<SemanticScopedBinder>) -> Self {
        self.existentials = existentials;
        self
    }
    /// Returns the result-scoped existential binders.
    #[must_use]
    pub fn existentials(&self) -> &[SemanticScopedBinder] {
        &self.existentials
    }
    /// Attaches the fresh binders (`#[k::fresh]`, K's `!X`) of a transition.
    #[must_use]
    pub fn with_fresh(mut self, fresh: Vec<SemanticScopedBinder>) -> Self {
        self.fresh = fresh;
        self
    }
    /// Returns the fresh binders.
    #[must_use]
    pub fn fresh(&self) -> &[SemanticScopedBinder] {
        &self.fresh
    }
    /// Attaches the `concrete`, `symbolic`, and `smt_lemma` keys of an equation or simplification.
    #[must_use]
    pub fn with_restriction(mut self, restriction: Option<crate::IrMatchRestriction>) -> Self {
        self.restriction = restriction;
        self
    }
    /// Returns the `concrete`, `symbolic`, and `smt_lemma` keys.
    #[must_use]
    pub const fn restriction(&self) -> Option<&crate::IrMatchRestriction> {
        self.restriction.as_ref()
    }
    /// Attaches `unbound_variables = [..]` of a desugar clause (KF-046).
    #[must_use]
    pub fn with_unbound_variables(
        mut self,
        unbound_variables: Option<crate::IrUnboundVariables>,
    ) -> Self {
        self.unbound_variables = unbound_variables;
        self
    }
    /// Returns `unbound_variables = [..]` of a desugar clause.
    #[must_use]
    pub const fn unbound_variables(&self) -> Option<&crate::IrUnboundVariables> {
        self.unbound_variables.as_ref()
    }

    /// Records an equation's read-only configuration context (KF-025).
    #[must_use]
    pub fn with_function_context(
        mut self,
        function_context: Option<crate::IrFunctionContext<crate::SemanticLevel>>,
    ) -> Self {
        self.function_context = function_context;
        self
    }

    /// Returns an equation's read-only configuration context (KF-025).
    #[must_use]
    pub const fn function_context(
        &self,
    ) -> Option<&crate::IrFunctionContext<crate::SemanticLevel>> {
        self.function_context.as_ref()
    }
    /// Attaches the postcondition (`#[k::ensures]`) of a transition or claim:
    /// an object Bool, or a matching-logic predicate on a claim (KF-039).
    #[must_use]
    pub fn with_ensures(mut self, ensures: Option<SemanticCondition>) -> Self {
        self.ensures = ensures;
        self
    }
    /// Returns the postcondition.
    #[must_use]
    pub const fn ensures(&self) -> Option<&SemanticCondition> {
        self.ensures.as_ref()
    }
    /// Attaches typed claim-only metadata.
    #[must_use]
    pub fn with_claim(mut self, claim: Option<SemanticClaim>) -> Self {
        self.claim = claim;
        self
    }
    /// Returns typed claim-only metadata.
    #[must_use]
    pub const fn claim(&self) -> Option<&SemanticClaim> {
        self.claim.as_ref()
    }
    /// Attaches one already-validated explicit emitted K label.
    #[must_use]
    pub fn with_label(mut self, label: Option<SemanticRuleLabel>) -> Self {
        self.label = label;
        self
    }
    /// Returns the explicit emitted K label, when authored.
    #[must_use]
    pub const fn label(&self) -> Option<&SemanticRuleLabel> {
        self.label.as_ref()
    }
    /// Attaches an applicability condition: an object-language Boolean, or a
    /// matching-logic predicate on a claim or simplification (KF-039).
    ///
    /// # Errors
    ///
    /// Returns [`SemanticValidationError::RuleConditionSortMismatch`] when
    /// a Boolean condition does not have exactly the builtin `Bool` sort.
    pub fn with_requires(
        mut self,
        requires: Option<SemanticCondition>,
    ) -> Result<Self, SemanticValidationError> {
        if requires
            .as_ref()
            .and_then(crate::IrCondition::as_bool)
            .is_some_and(|condition| {
                condition.term().sort() != &SemanticSortRef::Builtin(BuiltinSort::Bool)
            })
        {
            return Err(SemanticValidationError::RuleConditionSortMismatch);
        }
        self.requires = requires;
        Ok(self)
    }
    /// Returns the applicability condition.
    #[must_use]
    pub const fn requires(&self) -> Option<&SemanticCondition> {
        self.requires.as_ref()
    }
    /// Returns variables in binder order.
    #[must_use]
    pub fn variables(&self) -> &[SemanticVariable] {
        &self.variables
    }
    /// Replaces the rule's binders.
    #[must_use]
    pub fn with_variables(mut self, variables: Vec<SemanticVariable>) -> Self {
        self.variables = variables;
        self
    }
    /// The same rule with every object term of its body and of its `requires` and `ensures`
    /// conditions replaced by `map`'s image of it: the body's first (a rewrite's pre-pattern before
    /// its post-term, a configuration rewrite's clauses in order), then `requires`, then `ensures`.
    /// Everything else, its binders among it, is kept.
    ///
    /// # Errors
    ///
    /// Returns the first error `map` returns.
    pub fn try_map_terms<E>(
        &self,
        map: &mut impl FnMut(&SemanticTerm) -> Result<SemanticTerm, E>,
    ) -> Result<Self, E> {
        let content = self.content.try_map_terms(map)?;
        let requires = self
            .requires
            .as_ref()
            .map(|condition| condition.try_map_terms(map))
            .transpose()?;
        let ensures = self
            .ensures
            .as_ref()
            .map(|condition| condition.try_map_terms(map))
            .transpose()?;
        Ok(Self {
            requires,
            ensures,
            content,
            ..self.clone()
        })
    }
    /// Returns a static clause as KRS emits it (KF-028), in this rule's place
    /// or beside it: under `id`, with `from` as the left side of its term
    /// rewrite, `variables` as its binders, and every other node's origin
    /// mapped by `origin` (kept for the rule it replaces, given fresh
    /// source-map keys for a sibling). `None` for a rule with no term rewrite
    /// or a single-body rule's (KF-011), or one with a part no static clause
    /// has: a label, a condition, a priority, an evaluation or a claim's,
    /// an equation's or a simplification's keys.
    #[must_use]
    pub fn restated(
        &self,
        id: StableItemId,
        from: SemanticTerm,
        variables: Vec<SemanticVariable>,
        origin: &mut impl FnMut(&NodeOrigin) -> NodeOrigin,
    ) -> Option<Self> {
        let crate::ir_level::RuleContent::Term { kind, body } = &self.content else {
            return None;
        };
        if self.label.is_some()
            || self.requires.is_some()
            || self.priority.is_some()
            || self.simplification.is_some()
            || self.claim.is_some()
            || self.nondet_group.is_some()
            || self.anywhere.is_some()
            || !self.existentials.is_empty()
            || self.ensures.is_some()
            || !self.fresh.is_empty()
            || self.restriction.is_some()
            || self.function_context.is_some()
            || self.evaluation.is_some()
        {
            return None;
        }
        let body = body.with_from(from, origin)?;
        let unbound_variables =
            self.unbound_variables
                .as_ref()
                .map(|unbound| crate::IrUnboundVariables {
                    origin: origin(&unbound.origin),
                    variables: unbound
                        .variables
                        .iter()
                        .map(|variable| crate::IrUnboundVariable {
                            origin: origin(&variable.origin),
                            id: variable.id.clone(),
                        })
                        .collect(),
                });
        Some(Self {
            origin: origin(&self.origin),
            id,
            unbound_variables,
            variables,
            content: crate::ir_level::RuleContent::Term { kind: *kind, body },
            ..self.clone()
        })
    }
    /// The same rule with its term rewrite replaced by `body`, every other part kept.
    ///
    /// # Errors
    ///
    /// [`SemanticValidationError::RuleBodyNotRewrite`] when the rule's body is not a term
    /// rewrite.
    pub fn with_term_body(
        mut self,
        body: crate::IrRewrite<crate::SemanticLevel>,
    ) -> Result<Self, SemanticValidationError> {
        match &mut self.content {
            crate::ir_level::RuleContent::Term { body: own, .. } => {
                *own = body;
                Ok(self)
            }
            crate::ir_level::RuleContent::Configuration { .. }
            | crate::ir_level::RuleContent::Predicate { .. } => Err(
                SemanticValidationError::RuleBodyNotRewrite(Box::new(self.id.clone())),
            ),
        }
    }

    /// The same rule with its configuration rewrite replaced by `body`, every other part kept.
    ///
    /// # Errors
    ///
    /// [`SemanticValidationError::RuleBodyNotRewrite`] when the rule's body is not a
    /// configuration rewrite.
    pub fn with_configuration_body(
        mut self,
        body: FixedConfigurationRewrite<SemanticId, SemanticTerm>,
    ) -> Result<Self, SemanticValidationError> {
        match &mut self.content {
            crate::ir_level::RuleContent::Configuration { body: own, .. } => {
                *own = body;
                Ok(self)
            }
            crate::ir_level::RuleContent::Term { .. }
            | crate::ir_level::RuleContent::Predicate { .. } => Err(
                SemanticValidationError::RuleBodyNotRewrite(Box::new(self.id.clone())),
            ),
        }
    }

    /// Borrows the term rewrite, when present.
    #[must_use]
    pub fn body(&self) -> Option<&crate::IrRewrite<crate::SemanticLevel>> {
        match &self.content {
            crate::ir_level::RuleContent::Term { body, .. } => Some(body),
            crate::ir_level::RuleContent::Configuration { .. }
            | crate::ir_level::RuleContent::Predicate { .. } => None,
        }
    }

    /// Returns the typed relational body.
    #[must_use]
    pub const fn relational_body(&self) -> crate::ir_level::RuleBodyRef<'_, crate::SemanticLevel> {
        self.content.body()
    }
}

/// A typed semantic term whose nested nodes retain their own origins and keys.
pub type SemanticTerm = crate::IrTerm<crate::SemanticLevel>;

/// A Semantic IR configuration variable's default is a Semantic IR term.
impl krs_ir::LevelTerm for SemanticSortRef {
    type Term = SemanticTerm;
}

/// Structured target-neutral semantic term forms.
pub type SemanticTermKind = crate::IrTermKind<crate::SemanticLevel>;

/// Typed failure while constructing or validating semantic IR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticValidationError {
    /// No module was supplied.
    EmptyTheory,
    /// A module's rules hold a `k::patterns!` part, or its parts hold another rule.
    InvalidPatternParts(ModuleId),
    /// A textual field was blank.
    EmptyText(krs_ir::IrField),
    /// A set-like identity was repeated.
    DuplicateId {
        /// Identity namespace.
        kind: krs_ir::SemanticIdentityKind,
        /// Debug-stable identity text.
        id: String,
    },
    /// A source-map key was used by two nodes.
    DuplicateSourceMapKey(SourceMapKey),
    /// An import names no module.
    DanglingModule(ModuleId),
    /// An item reference names no declaration.
    DanglingItem(Box<StableItemId>),
    /// A cell reference names no registered fixed cell.
    DanglingCell(SemanticId),
    /// An item is used in a namespace other than its declaration kind.
    WrongItemKind {
        /// Referenced item.
        id: Box<StableItemId>,
        /// Required namespace.
        expected: ItemKind,
        /// Actual namespace.
        actual: ItemKind,
    },
    /// A grammar production contained no items.
    EmptyProduction(Box<StableItemId>),
    /// The same classified attribute family occurred more than once.
    DuplicateProductionAttribute(krs_ir::ProductionAttributeFamily),
    /// Token metadata was attached to a non-regex production.
    InvalidTokenProduction,
    /// A regex terminal lacked token metadata.
    RegexWithoutToken,
    /// Strictness named no field or an unknown/repeated field.
    InvalidStrictnessField,
    /// Format metadata was empty or referenced a nonexistent item.
    InvalidFormat,
    /// An `smtlib` symbol was not an SMT-LIB simple symbol, or an `smt_hook`
    /// template was empty or named a field the production does not have.
    InvalidSmtMetadata,
    /// Colour metadata was invalid: an empty colour or one containing `,` or
    /// `)`, a `colors` list whose length is not the terminal count plus the
    /// number of `%c`, or `%c`/`%r` without a colour.
    InvalidColors,
    /// A production was marked both `internal` and `program`.
    InternalWithProgram,
    /// A production was marked both `prefer` and `avoid`.
    PreferAndAvoid,
    /// A production was marked both `alias` and `desugar` (KF-028).
    AliasWithDesugar,
    /// A token or bracket production was marked `prefer`.
    PreferOnParseOnlyProduction,
    /// A function, token, or bracket production carried `overload`.
    InvalidOverloadProduction,
    /// A syntactic-list cons or terminator production had the wrong items or
    /// metadata (KF-020).
    InvalidListProduction,
    /// A Semantic production carried `private`, which lowering derives from
    /// Rust visibility.
    DefinitionOnlyProductionAttribute(Box<StableItemId>),
    /// A bracket production did not have exactly one nonterminal.
    InvalidBracketProduction,
    /// Total metadata occurred without function metadata.
    InvalidFunctionProduction,
    /// A typed hook's declared result or argument sorts did not match its catalog signature.
    InvalidHookSignature(HookOperation),
    /// A project hook's function (`hook = my_hooks::f`) does not take the production's argument
    /// sorts or give its result sort.
    InvalidProjectHookSignature {
        /// The hook, `NAMESPACE.name`.
        hook: String,
        /// Where the function and the production differ.
        mismatch: String,
    },
    /// A production declared `total` names a project hook whose function is partial
    /// (`-> Option<T>`): a total function has a value on every argument.
    PartialProjectHookOnTotalFunction(String),
    /// A hook reads or builds terms of a constructor requirement, and the sort the production
    /// uses for them is not the declared sort of the requirement's name with exactly one
    /// constructor of the requirement's fields.
    InvalidHookConstructorRequirement {
        /// The hook, `NAMESPACE.name`: a catalog hook's or a project hook's.
        hook: String,
        /// The sort the production uses for the requirement's terms: the requirement's name
        /// where the production states none, or where the stated sort is not a declared one.
        sort: String,
        /// The constructor shape the hook's function requires.
        requirement: Box<krs_ir::HookConstructorRequirement>,
        /// Constructors of `sort` whose argument sorts are the requirement's fields, in the
        /// theory.
        matching_constructors: usize,
    },
    /// Alias and function metadata occurred on the same production.
    InvalidAliasProduction,
    /// A precedence or associativity sentence referenced no production group.
    DanglingProductionGroup(ProductionGroupId),
    /// The strict production-group precedence relation contained a cycle.
    PrecedenceCycle(ProductionGroupId),
    /// The strict subsort relation contained a cycle.
    SubsortCycle(Box<SemanticSortRef>),
    /// A theory requires exactly one selected configuration.
    ConfigurationCount(usize),
    /// A variable was declared more than once.
    DuplicateVariable(SemanticId),
    /// A term references no in-scope variable.
    DanglingVariable(SemanticId),
    /// A variable reference carries the wrong resolved sort.
    VariableSortMismatch(SemanticId),
    /// Declared variables and variables used by a sentence differ.
    VariableClosure,
    /// An application references something other than a production.
    DanglingProduction(Box<StableItemId>),
    /// An application's result/argument signature differs from its production.
    ApplicationSignature(Box<StableItemId>),
    /// A compiler-provided operation application has the wrong signature.
    BuiltinApplicationSignature(BuiltinOperation),
    /// A generated sort predicate or projection has the wrong signature.
    GeneratedApplicationSignature,
    /// A term has a production's sort parameter as its sort (KF-027).
    ParameterSortInTerm,
    /// A rewrite's endpoints do not share its sort.
    RewriteSortMismatch,
    /// `alias @ pattern` (#as) outside a pre-pattern.
    InvalidPatternAs,
    /// `A | B` (#Or) outside a pre-pattern, or with alternatives binding different variables.
    InvalidPatternOr,
    /// Map items joined with a rest, `(K |-> V) REST`, outside a pre-pattern or a local
    /// pattern, or with a rest that is no `Map`.
    InvalidMapRest,
    /// `alias @ pattern` at a sort its alias or pattern does not have.
    PatternAsSortMismatch,
    /// `A | B` at a sort an alternative does not inject into.
    PatternOrSortMismatch,
    /// `k::matches!` (:=K) outside a post-term or condition, at a sort
    /// other than Bool, or with local binders that are not exactly its
    /// pattern's named variables or that occur outside it.
    InvalidMatches,
    /// `let` (#let) outside a post-term or condition, at a sort other than
    /// its body's, or with local binders that are not exactly its pattern's
    /// named variables or that occur outside its pattern and body.
    InvalidLet,
    /// A matching-logic predicate (KF-039) is misplaced (in the condition
    /// of a transition or equation, or the ensures of a simplification), a
    /// predicate rewrite is not a simplification rooted at `#Equals` or
    /// `#Ceil`, an operand is not at its node's operand sort, or an
    /// `#Exists` binder is not a sentence variable of its sort used only in
    /// its body.
    InvalidMlPredicate,
    /// A local rewrite (KF-011) outside the subject of a single-body rule,
    /// nested in another rewrite, or a single-body clause without one.
    InvalidLocalRewrite,
    /// A K sequence node did not carry the builtin computation sort.
    SequenceSortMismatch,
    /// A K sequence item is not a subsort of the declared item sort.
    SequenceItemSortMismatch,
    /// Rule construction was given a non-rewrite term.
    RuleBodyNotRewrite(Box<StableItemId>),
    /// An equation left-hand side is not headed by an authored function.
    InvalidEquationRoot(Box<StableItemId>),
    /// An alias left-hand side is not headed by an authored alias production.
    InvalidAliasRoot(Box<StableItemId>),
    /// A simplification left-hand side is not headed by a function or builtin function.
    InvalidSimplificationRoot(Box<StableItemId>),
    /// Simplification metadata disagrees with the sentence kind.
    InvalidSimplificationMetadata(Box<StableItemId>),
    /// Rule priority metadata occurred on an unsupported sentence kind.
    InvalidRulePriority(Box<StableItemId>),
    /// Claim metadata presence disagrees with the sentence kind.
    InvalidClaimMetadata(Box<StableItemId>),
    /// A claim omitted its mandatory explicit authored label.
    ClaimLabelRequired(Box<StableItemId>),
    /// A claim used an ordinary term rewrite instead of a configuration rewrite.
    ClaimBodyNotConfiguration(Box<StableItemId>),
    /// A claim binder is repeated, absent from the sentence scope, or has the wrong sort.
    InvalidClaimBinder(SemanticId),
    /// An existential binder occurs in the sentence's left-hand side or `requires` condition.
    ExistentialScopeViolation(SemanticId),
    /// An existential binder is unused in the sentence's right-hand side and `ensures` condition.
    UnusedExistential(SemanticId),
    /// Existential binders or an `ensures` condition occurred on a sentence other than a transition or claim.
    InvalidRuleExistentials(Box<StableItemId>),
    /// Fresh binders occurred on a sentence other than a transition, or on an anywhere rule.
    InvalidRuleFresh(Box<StableItemId>),
    /// `concrete`, `symbolic`, or `smt_lemma` occurred on a sentence other than an equation
    /// or simplification, or named a binder that is not a left-hand variable.
    InvalidMatchRestriction(Box<StableItemId>),
    /// `unbound_variables` occurred on a sentence other than a term-shaped desugar clause,
    /// or listed a variable the left-hand side binds or the right-hand side does not use.
    InvalidUnboundVariables(Box<StableItemId>),
    /// A function context occurred on a sentence other than an equation, or
    /// selects another configuration (KF-025).
    InvalidFunctionContext(Box<StableItemId>),
    /// A heat or cool key occurred on a sentence other than a transition, beside a
    /// priority, anywhere marker, or fresh binder, or with a hole that is not a
    /// left-hand binder (KF-014).
    InvalidEvaluationStep(Box<StableItemId>),
    /// A fresh binder occurs in the sentence's left-hand side or `requires` condition, or nowhere on its right.
    FreshScopeViolation(SemanticId),
    /// A rule condition did not have exactly the builtin `Bool` sort.
    RuleConditionSortMismatch,
    /// A partial construct ([`crate::definedness::requirements`]: a projection, a builtin
    /// operation with a stated domain, a refutable `let`; not a user function's application) is
    /// evaluated where no test that it has a value precedes it: in a condition with no earlier
    /// conjunct testing it, or in a pattern that matches evaluated terms (NT-37).
    UnguardedPartialConstruct(crate::definedness::Place),
    /// A static alias clause carried a runtime condition.
    AliasCondition,
    /// An explicit emitted K rule label was invalid.
    InvalidRuleLabel(String),
    /// A structured fixed initializer did not mirror its declaration tree.
    InitializerTreeMismatch,
    /// A structured initializer leaf term has the wrong sort.
    InitializerLeafSortMismatch,
    /// An input's default has neither its variable's sort nor a subsort.
    InputDefaultSortMismatch,
    /// A leaf cell's, a configuration variable's, or a production position's
    /// element types do not fit its sort: a `Map` takes two, a `List` or
    /// `Set` one, and any other sort none.
    CellArgumentArity,
    /// A production declares element types for a field it does not have,
    /// or an empty list of them for one of its fields.
    ProductionArgumentField(Box<StableItemId>),
    /// A Map term did not carry builtin Map sort.
    MapSortMismatch,
    /// A Map operation had a wrong result or operand sort.
    MapOperationSignature(MapOperation),
    /// A List operation had a wrong result or operand sort.
    ListOperationSignature(ListOperation),
    /// A Set operation had a wrong result or operand sort.
    SetOperationSignature(SetOperation),
    /// A configuration rule exists without a general fixed configuration.
    ConfigurationRuleWithoutFixedConfiguration(Box<StableItemId>),
    /// A configuration rule names a different fixed configuration.
    ConfigurationRuleTargetMismatch(Box<StableItemId>),
    /// A cell rule references a missing/non-leaf cell or incomplete frame.
    InvalidCellFraming,
    /// A leaf cell clause's term sort is not a subsort of the cell's
    /// content sort.
    CellContentSortMismatch,
    /// A cell-content frame is incompatible with its leaf sort.
    CellFrameSortMismatch,
    /// A context-alias frame is incompatible with its leaf-cell sort.
    ContextAliasFrameSortMismatch,
    /// A context-alias frame binding is absent or has the wrong sort.
    ContextAliasFrameBindingMismatch(SemanticId),
    /// Context-alias declarations differ from term and frame uses.
    ContextAliasVariableClosure,
    /// A named sequence/map frame binding is absent or has the wrong sort.
    CellFrameBindingMismatch(SemanticId),
}

impl fmt::Display for SemanticValidationError {
    #[expect(
        clippy::too_many_lines,
        reason = "Exhaustive formatting keeps each semantic validation message with its variant."
    )]
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyTheory => formatter.write_str("semantic theory must contain a module"),
            Self::InvalidPatternParts(id) => write!(
                formatter,
                "module {id} holds a pattern part among its rules, or a rule among its pattern parts"
            ),
            Self::EmptyText(field) => write!(formatter, "{field} must not be empty"),
            Self::DuplicateId { kind, id } => write!(formatter, "duplicate {kind} ID {id}"),
            Self::DuplicateSourceMapKey(key) => write!(formatter, "duplicate source-map key {key}"),
            Self::DanglingModule(id) => {
                write!(formatter, "dangling module reference {id}")
            }
            Self::DanglingItem(id) => write!(formatter, "dangling item reference {id}"),
            Self::DanglingCell(id) => write!(
                formatter,
                "cell reference `{id}` has no fixed-cell declaration"
            ),
            Self::WrongItemKind {
                id,
                expected,
                actual,
            } => write!(
                formatter,
                "item {id} has kind {actual}, expected {expected}"
            ),
            Self::EmptyProduction(id) => write!(formatter, "production {id} has no items"),
            Self::DuplicateProductionAttribute(attribute) => {
                write!(formatter, "production repeats {attribute} metadata")
            }
            Self::InvalidTokenProduction => formatter.write_str(
                "token metadata requires exactly one regex or terminal item, and `prec` a regex",
            ),
            Self::RegexWithoutToken => {
                formatter.write_str("regex grammar items require classified token metadata")
            }
            Self::InvalidStrictnessField => formatter
                .write_str("strictness fields must be nonempty, distinct named nonterminals"),
            Self::InvalidFormat => formatter.write_str(
                "format metadata must be nonempty and reference existing production items",
            ),
            Self::InvalidSmtMetadata => formatter.write_str(
                "an smtlib symbol must be an SMT-LIB simple symbol, and an smt-hook template must be nonempty and name only nonterminal fields",
            ),
            Self::InvalidColors => formatter.write_str(
                "colour metadata must name nonempty colours without `,` or `)`; `colors` needs one colour per terminal and per `%c`, and `%c`/`%r` need a colour",
            ),
            Self::InternalWithProgram => {
                formatter.write_str("a production cannot be both `internal` and `program`")
            }
            Self::PreferAndAvoid => {
                formatter.write_str("a production is either preferred or avoided, not both")
            }
            Self::AliasWithDesugar => {
                formatter.write_str("a production is an alias or a desugar, not both")
            }
            Self::DefinitionOnlyProductionAttribute(id) => write!(
                formatter,
                "production {id} carries `private`, which lowering derives from Rust visibility"
            ),
            Self::InvalidOverloadProduction => formatter.write_str(
                "`overload` relates constructor productions; a function, token, or bracket production cannot carry it",
            ),
            Self::InvalidListProduction => formatter.write_str(
                "a syntactic-list cons production has items `[head, separator?, tail]` with the tail of its own sort, and its terminator has the single terminal `.Sort`; neither is a function, token, bracket, or alias",
            ),
            Self::PreferOnParseOnlyProduction => {
                formatter.write_str("`prefer` applies only to constructor and function productions, not to token or bracket productions")
            }
            Self::InvalidBracketProduction => formatter
                .write_str("bracket metadata requires exactly one nonterminal grammar item"),
            Self::DanglingProductionGroup(group) => {
                write!(formatter, "dangling production group {group}")
            }
            Self::PrecedenceCycle(group) => write!(
                formatter,
                "production-group precedence contains a cycle through {group}"
            ),
            Self::SubsortCycle(sort) => {
                write!(
                    formatter,
                    "subsort relation contains a cycle through {sort}"
                )
            }
            Self::ConfigurationCount(count) => write!(
                formatter,
                "semantic theory requires exactly one configuration, found {count}"
            ),
            Self::DuplicateVariable(id) => {
                write!(formatter, "duplicate variable {id}")
            }
            Self::DanglingVariable(id) => write!(formatter, "dangling variable {id}"),
            Self::VariableSortMismatch(id) => {
                write!(formatter, "variable {id} is referenced with the wrong sort")
            }
            Self::VariableClosure => {
                formatter.write_str("declared variables must exactly match sentence uses")
            }
            Self::DanglingProduction(id) => {
                write!(formatter, "dangling production reference {id}")
            }
            Self::ApplicationSignature(id) => write!(
                formatter,
                "application does not match production signature {id}"
            ),
            Self::BuiltinApplicationSignature(operation) => write!(
                formatter,
                "application does not match builtin signature {operation}"
            ),
            Self::GeneratedApplicationSignature => formatter.write_str(
                "a sort predicate takes one argument and has sort Bool; a sort projection takes one argument and has its target sort",
            ),
            Self::ParameterSortInTerm => formatter.write_str(
                "a sort parameter occurs only in its production's signature; a term has its instance's sort",
            ),
            Self::RewriteSortMismatch => {
                formatter.write_str("rewrite endpoint sorts must equal the rewrite sort")
            }
            Self::InvalidPatternAs => formatter.write_str(
                "`alias @ pattern` (#as) occurs only in pre-patterns",
            ),
            Self::PatternAsSortMismatch => formatter.write_str(
                "an `alias @ pattern` (#as) node's sort is not its alias variable's, or its pattern's sort does not inject into it",
            ),
            Self::PatternOrSortMismatch => formatter.write_str(
                "an alternative of an `A | B` (#Or) node does not inject into the node's sort",
            ),
            Self::InvalidPatternOr => formatter.write_str(
                "`A | B` (#Or) occurs only in pre-patterns, and every alternative binds the same variables besides those its match binds outside it",
            ),
            Self::InvalidMapRest => formatter.write_str(
                "map items joined with a rest (`(K |-> V) REST`) occur only in pre-patterns and local patterns, and the rest is a `Map`",
            ),
            Self::InvalidMatches => formatter.write_str(
                "`k::matches!` (:=K) occurs only in post-terms and conditions, at sort Bool, and its local binders are exactly its pattern's named variables, each bound by one pattern and used nowhere else",
            ),
            Self::InvalidMlPredicate => formatter.write_str(
                "a matching-logic predicate occurs only in claim conditions, simplification requires conditions, and predicate simplifications rooted at #Equals or #Ceil, with operands at their node's operand sort and #Exists binders used only in their body",
            ),
            Self::InvalidLet => formatter.write_str(
                "`let` (#let) occurs only in post-terms and conditions, at its body's sort, its pattern neither aliases nor has alternatives, and its local binders are exactly its pattern's named variables, used only in its pattern and body",
            ),
            Self::InvalidLocalRewrite => formatter.write_str(
                "a local rewrite occurs strictly inside what a single-body clause states, the rule's subject term or a cell's content (a cell's whole content rewritten is the clause's before and after), never inside another rewrite, and has a right side `.K` only where K is admissible: a whole K-sequence item, which it removes, or a place of sort K",
            ),
            Self::SequenceSortMismatch => {
                formatter.write_str("K sequence term must have builtin K-sequence sort")
            }
            Self::SequenceItemSortMismatch => {
                formatter.write_str("K sequence item must be a subsort of its item sort")
            }
            Self::RuleBodyNotRewrite(id) => write!(formatter, "rule {id} body must be a rewrite"),
            Self::InvalidEquationRoot(id) => write!(
                formatter,
                "equation {id} must be headed by a functional production"
            ),
            Self::InvalidAliasRoot(id) => write!(
                formatter,
                "alias or desugar clause {id} must be headed by a production with the same mode, `alias` or `desugar`"
            ),
            Self::InvalidSimplificationRoot(id) => write!(
                formatter,
                "simplification `{}` must be rooted at a function or builtin function",
                id.item_name()
            ),
            Self::InvalidSimplificationMetadata(id) => write!(
                formatter,
                "simplification metadata disagrees with sentence `{}`",
                id.item_name()
            ),
            Self::InvalidRulePriority(id) => write!(
                formatter,
                "rule priority is invalid on {} sentence `{}`: only an equation or a transition takes one, and an `owise` one has the value 200",
                id.item_kind(),
                id.item_name()
            ),
            Self::InvalidClaimMetadata(id) => write!(
                formatter,
                "claim metadata disagrees with sentence `{}`",
                id.item_name()
            ),
            Self::ClaimLabelRequired(id) => write!(
                formatter,
                "claim `{}` requires an explicit authored label",
                id.item_name()
            ),
            Self::ClaimBodyNotConfiguration(id) => write!(
                formatter,
                "claim `{}` requires a configuration rewrite body",
                id.item_name()
            ),
            Self::InvalidClaimBinder(id) => write!(
                formatter,
                "claim binder {id} is repeated, unbound, or has the wrong sort"
            ),
            Self::ExistentialScopeViolation(id) => write!(
                formatter,
                "existential binder {id} cannot occur in the left-hand side or requires condition"
            ),
            Self::UnusedExistential(id) => write!(
                formatter,
                "existential binder {id} must occur in the right-hand side or ensures condition"
            ),
            Self::InvalidRuleExistentials(id) => write!(
                formatter,
                "existential results and ensures are allowed only on claims and transition rules, not on `{}`",
                id.item_name()
            ),
            Self::InvalidEvaluationStep(id) => write!(
                formatter,
                "heat and cool are allowed only on transition rules without priority, anywhere, or fresh binders whose hole is a left-hand binder, not on `{}`",
                id.item_name()
            ),
            Self::InvalidRuleFresh(id) => write!(
                formatter,
                "fresh binders are allowed only on transition rules that are not anywhere rules, not on `{}`",
                id.item_name()
            ),
            Self::InvalidMatchRestriction(id) => write!(
                formatter,
                "concrete, symbolic, and smt_lemma are allowed only on equations and simplifications, naming left-hand binders, not on `{}`",
                id.item_name()
            ),
            Self::InvalidUnboundVariables(id) => write!(
                formatter,
                "unbound_variables is allowed only on desugar clauses, naming right-hand variables the left-hand side does not bind, not on `{}`",
                id.item_name()
            ),
            Self::InvalidFunctionContext(id) => write!(
                formatter,
                "a function context is allowed only on an equation, over the fixed configuration, not on `{}`",
                id.item_name()
            ),
            Self::FreshScopeViolation(id) => write!(
                formatter,
                "fresh binder {id} must occur in the right-hand side or ensures condition, and never in the left-hand side or requires condition"
            ),
            Self::RuleConditionSortMismatch => {
                formatter.write_str("rule condition must have builtin Bool sort")
            }
            Self::UnguardedPartialConstruct(crate::definedness::Place::Condition) => formatter.write_str(
                "a partial construct (a sort projection, a read KRS projects, an application of a builtin operation whose domain the catalog states, or a `let` whose pattern may not match) stands in a condition with no test that it has a value before it",
            ),
            Self::UnguardedPartialConstruct(crate::definedness::Place::Pattern) => formatter.write_str(
                "a partial construct (a sort projection, a read KRS projects, an application of a builtin operation whose domain the catalog states, or a `let` whose pattern may not match) stands in a pattern that matches evaluated terms, which evaluates it before any condition could test it",
            ),
            Self::AliasCondition => {
                formatter.write_str("static alias and desugar clauses cannot carry requires conditions")
            }
            Self::InvalidFunctionProduction => {
                formatter.write_str("total metadata requires function metadata")
            }
            Self::InvalidHookSignature(operation) => {
                write!(
                    formatter,
                    "hook has invalid production signature {operation}"
                )
            }
            Self::InvalidProjectHookSignature { hook, mismatch } => write!(
                formatter,
                "the production's argument and result sorts do not match the signature of its hook {hook}: {mismatch}"
            ),
            Self::PartialProjectHookOnTotalFunction(hook) => write!(
                formatter,
                "the production is declared `total`, but the function of its hook {hook} is partial (it returns `Option<T>`), so some arguments may have no value; declare the production `partial`, or give the function a value on every argument"
            ),
            Self::InvalidHookConstructorRequirement {
                hook,
                sort,
                requirement,
                matching_constructors,
            } => write!(
                formatter,
                "hook {hook} requires a unique {requirement} constructor; sort {sort} has {matching_constructors} matching constructors"
            ),
            Self::InvalidAliasProduction => {
                formatter.write_str("alias metadata cannot be combined with function metadata")
            }
            Self::InvalidRuleLabel(label) => {
                write!(formatter, "invalid explicit K rule label {label}")
            }
            Self::InitializerTreeMismatch => {
                formatter.write_str("initializer tree must exactly mirror the fixed cell tree")
            }
            Self::InitializerLeafSortMismatch => {
                formatter.write_str("initializer leaf term must match its cell content sort")
            }
            Self::InputDefaultSortMismatch => formatter.write_str(
                "a configuration variable's default must have the variable's sort or a subsort",
            ),
            Self::CellArgumentArity => formatter.write_str(
                "the element types of a cell, a configuration variable, or a production's field or result must be two for a Map, one for a List or Set, and none for any other sort",
            ),
            Self::ProductionArgumentField(id) => write!(
                formatter,
                "production {id} declares element types for a field it does not have, or none for a field it lists"
            ),
            Self::MapSortMismatch => formatter.write_str("Map term must have builtin Map sort"),
            Self::MapOperationSignature(operation) => {
                write!(formatter, "{operation} has an invalid signature")
            }
            Self::ListOperationSignature(operation) => {
                write!(formatter, "{operation} has an invalid signature")
            }
            Self::SetOperationSignature(operation) => {
                write!(formatter, "{operation} has an invalid signature")
            }
            Self::ConfigurationRuleWithoutFixedConfiguration(id) => write!(
                formatter,
                "configuration rule {id} requires a general fixed configuration"
            ),
            Self::ConfigurationRuleTargetMismatch(id) => write!(
                formatter,
                "configuration rule {id} names a different fixed configuration"
            ),
            Self::InvalidCellFraming => formatter.write_str(
                "configuration rewrite must mention or explicitly omit every fixed leaf cell",
            ),
            Self::ContextAliasFrameSortMismatch => {
                formatter.write_str("context-alias frame is incompatible with its leaf-cell sort")
            }
            Self::ContextAliasFrameBindingMismatch(id) => write!(
                formatter,
                "context-alias frame binding `{id}` is absent or has the wrong sort"
            ),
            Self::ContextAliasVariableClosure => {
                formatter.write_str("context-alias declarations differ from term and frame uses")
            }
            Self::CellContentSortMismatch => {
                formatter.write_str("cell content sort is not a subsort of the cell's sort")
            }
            Self::CellFrameSortMismatch => {
                formatter.write_str("cell-content frame is incompatible with cell sort")
            }
            Self::CellFrameBindingMismatch(id) => write!(
                formatter,
                "cell-frame binding {id} is missing or has the wrong sort"
            ),
        }
    }
}

impl Error for SemanticValidationError {}

/// Every partial construct `rule` evaluates is preceded by its test ([`crate::definedness`]).
fn validate_definedness(
    rule: &SemanticRule,
    sorts: &crate::definedness::Sorts,
) -> Result<(), SemanticValidationError> {
    match crate::definedness::unguarded(rule, sorts) {
        None => Ok(()),
        Some(unguarded) => {
            crate::failure_site::report(&unguarded.construct);
            Err(SemanticValidationError::UnguardedPartialConstruct(
                unguarded.place,
            ))
        }
    }
}

fn validate_item_kind(
    id: &StableItemId,
    expected: ItemKind,
) -> Result<(), SemanticValidationError> {
    crate::ir_validation::expect_kind::<SemanticLevel>(id, id.item_kind(), expected)
}

fn insert_unique<T: Ord>(
    set: &mut BTreeSet<T>,
    value: T,
    kind: krs_ir::SemanticIdentityKind,
    display: &str,
) -> Result<(), SemanticValidationError> {
    if set.insert(value) {
        Ok(())
    } else {
        Err(SemanticValidationError::DuplicateId {
            kind,
            id: display.into(),
        })
    }
}

fn insert_declaration(
    map: &mut BTreeMap<StableItemId, ItemKind>,
    id: &StableItemId,
) -> Result<(), SemanticValidationError> {
    if map.insert(id.clone(), id.item_kind()).is_some() {
        return Err(SemanticValidationError::DuplicateId {
            kind: krs_ir::SemanticIdentityKind::Declaration,
            id: id.to_string(),
        });
    }
    Ok(())
}

fn insert_semantic_id(
    set: &mut BTreeSet<SemanticId>,
    id: &SemanticId,
    kind: krs_ir::SemanticIdentityKind,
) -> Result<(), SemanticValidationError> {
    if set.insert(id.clone()) {
        Ok(())
    } else {
        Err(SemanticValidationError::DuplicateId {
            kind,
            id: id.as_str().into(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SetOperands;
    use crate::ir_validation::{validate_claim, validate_existentials, variable_scope};
    use krs_ir::ClaimModality;
    use krs_ir::{CellContentFrame, CellPost, FixedCellClause};

    fn node(key: &str) -> NodeOrigin {
        krs_ir::testing::origin_in(
            key,
            krs_ir::testing::package("ORG-EXAMPLE-CLAIM", "claim"),
            "src/lib.rs",
            krs_ir::testing::digest_with("a".repeat(64)),
            0,
            1,
        )
    }

    fn sid(value: &str) -> SemanticId {
        SemanticId::new(value).expect("valid semantic ID")
    }

    fn claim_id() -> StableItemId {
        StableItemId::new(
            krs_ir::testing::package("ORG-EXAMPLE-CLAIM", "claim"),
            ["claim"],
            "reachability",
            ItemKind::Claim,
            "",
        )
        .expect("valid claim ID")
    }

    fn int_variable(key: &str, id: &str) -> SemanticTerm {
        SemanticTerm::variable(
            node(key),
            SemanticSortRef::Builtin(BuiltinSort::Int),
            sid(id),
        )
    }

    fn int_token(key: &str) -> SemanticTerm {
        SemanticTerm::token(node(key), SemanticSortRef::Builtin(BuiltinSort::Int), "0")
            .expect("valid token")
    }

    fn int_equals(key: &str, left: SemanticTerm, right: SemanticTerm) -> SemanticTerm {
        SemanticTerm::application(
            node(key),
            SemanticSortRef::Builtin(BuiltinSort::Bool),
            ApplicationRef::Builtin(BuiltinOperation::IntEqual),
            vec![left, right],
        )
    }

    fn claim_rule(before: SemanticTerm, after: SemanticTerm) -> SemanticRule {
        let body = FixedConfigurationRewrite::new(
            node("rewrite"),
            sid("configuration"),
            vec![FixedCellClause::new(
                node("clause"),
                sid("cell"),
                before,
                CellPost::Replace { term: after },
                CellContentFrame::Exact,
            )],
            Vec::new(),
        )
        .expect("valid configuration rewrite");
        let binder = SemanticScopedBinder::new(
            node("binder"),
            node("binder-name"),
            sid("exists"),
            node("binder-sort"),
            SemanticSortRef::Builtin(BuiltinSort::Int),
        );
        SemanticRule {
            origin: node("rule"),
            id: claim_id(),
            label: Some(
                SemanticRuleLabel::new(node("label"), "reachability").expect("valid label"),
            ),
            requires: None,
            priority: None,
            simplification: None,
            nondet_group: None,
            anywhere: None,
            existentials: vec![binder],
            ensures: None,
            fresh: Vec::new(),
            restriction: None,
            unbound_variables: None,
            function_context: None,
            claim: Some(SemanticClaim::new(
                node("modality"),
                ClaimModality::AllPaths,
                None,
                Vec::new(),
            )),
            variables: vec![SemanticVariable::new(
                sid("exists"),
                SemanticSortRef::Builtin(BuiltinSort::Int),
            )],
            content: crate::ir_level::RuleContent::Configuration {
                kind: krs_ir::ConfigurationSentenceKind::Claim,
                body,
            },
            evaluation: None,
        }
    }

    #[test]
    fn configuration_rule_round_trip_retains_refined_sentence_kind() {
        for expected in [
            krs_ir::ConfigurationSentenceKind::Transition,
            krs_ir::ConfigurationSentenceKind::Equation,
            krs_ir::ConfigurationSentenceKind::Claim,
        ] {
            let mut rule = claim_rule(int_token("before"), int_token("after"));
            let crate::ir_level::RuleContent::Configuration { kind, .. } = &mut rule.content else {
                panic!("fixture requires a configuration body")
            };
            *kind = expected;
            let json = serde_json::to_value(&rule).unwrap();
            assert_eq!(json["kind"], serde_json::to_value(expected).unwrap());
            assert!(json["body"].get("kind").is_none());
            let decoded: SemanticRule = serde_json::from_value(json).unwrap();
            assert_eq!(decoded, rule);
            assert!(matches!(
                decoded.relational_body(),
                crate::RuleBodyRef::Configuration { kind, .. } if kind == expected
            ));
        }
    }

    #[test]
    fn configuration_rule_boundary_rejects_alias_and_simplification() {
        let rule = claim_rule(int_token("before"), int_token("after"));
        let crate::RuleBodyRef::Configuration { body, .. } = rule.relational_body() else {
            panic!("claim fixture requires a configuration body")
        };
        for (kind, expected) in [
            (
                SentenceKind::Alias,
                SemanticValidationError::InvalidAliasRoot(Box::new(rule.id().clone())),
            ),
            (
                SentenceKind::Simplification,
                SemanticValidationError::InvalidSimplificationRoot(Box::new(rule.id().clone())),
            ),
        ] {
            assert_eq!(
                SemanticRule::new_configuration(
                    rule.origin().clone(),
                    rule.id().clone(),
                    kind,
                    vec![],
                    body.clone(),
                )
                .unwrap_err(),
                expected
            );
            let mut json = serde_json::to_value(&rule).unwrap();
            json["kind"] = serde_json::to_value(kind).unwrap();
            assert!(
                serde_json::from_value::<SemanticRule>(json)
                    .unwrap_err()
                    .to_string()
                    .contains(&expected.to_string())
            );
        }
    }

    fn validate_claim_only(rule: &SemanticRule) -> Result<(), SemanticValidationError> {
        let scope = variable_scope::<SemanticLevel>(&rule.variables, &BTreeMap::new())?;
        validate_claim::<SemanticLevel>(
            rule,
            rule.claim.as_ref().expect("claim metadata"),
            &scope,
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )?;
        validate_existentials::<SemanticLevel>(
            rule,
            &scope,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            &mut BTreeSet::new(),
        )
    }

    #[test]
    fn semantic_claim_rejects_existential_on_left() {
        let rule = claim_rule(int_variable("before", "exists"), int_token("after"));
        assert_eq!(
            validate_claim_only(&rule),
            Err(SemanticValidationError::ExistentialScopeViolation(sid(
                "exists"
            )))
        );
    }

    #[test]
    fn semantic_claim_requires_each_existential_on_right_or_ensures() {
        let rule = claim_rule(int_token("before"), int_token("after"));
        assert_eq!(
            validate_claim_only(&rule),
            Err(SemanticValidationError::UnusedExistential(sid("exists")))
        );
    }

    #[test]
    fn semantic_claim_rejects_existential_in_requires() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        rule.requires = Some(
            SemanticRuleCondition::new(
                node("requires"),
                int_equals(
                    "requires-eq",
                    int_variable("requires-var", "exists"),
                    int_token("requires-zero"),
                ),
            )
            .into(),
        );
        assert_eq!(
            validate_claim_only(&rule),
            Err(SemanticValidationError::ExistentialScopeViolation(sid(
                "exists"
            )))
        );
    }

    #[test]
    fn semantic_claim_rejects_unbound_claim_binder() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        rule.existentials[0].id = sid("missing");
        assert_eq!(
            validate_claim_only(&rule),
            Err(SemanticValidationError::InvalidClaimBinder(sid("missing")))
        );
    }

    #[test]
    fn semantic_one_path_circular_claim_is_well_formed() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        let claim = rule.claim.as_mut().expect("claim metadata");
        claim.modality = ClaimModality::OnePath;
        claim.circularity_origin = Some(node("circularity"));
        assert_eq!(validate_claim_only(&rule), Ok(()));
    }

    #[test]
    fn semantic_claim_rejects_non_bool_ensures() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        rule.ensures = Some(SemanticRuleCondition::new(node("ensures"), int_token("post")).into());
        assert_eq!(
            validate_claim_only(&rule),
            Err(SemanticValidationError::RuleConditionSortMismatch)
        );
    }

    #[test]
    fn semantic_claim_metadata_is_exclusive_to_claim_sentences() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        if let crate::ir_level::RuleContent::Configuration { kind, .. } = &mut rule.content {
            *kind = krs_ir::ConfigurationSentenceKind::Transition;
        }
        assert!(matches!(
            validate_rule::<SemanticLevel>(
                &rule,
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &mut BTreeSet::new(),
            ),
            Err(SemanticValidationError::InvalidClaimMetadata(_))
        ));

        let mut rule = claim_rule(
            int_token("missing-before"),
            int_variable("missing-after", "exists"),
        );
        rule.claim = None;
        assert!(matches!(
            validate_rule::<SemanticLevel>(
                &rule,
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &mut BTreeSet::new(),
            ),
            Err(SemanticValidationError::InvalidClaimMetadata(_))
        ));
    }

    #[test]
    fn semantic_claim_requires_explicit_label() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        rule.label = None;
        assert!(matches!(
            validate_rule::<SemanticLevel>(
                &rule,
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &mut BTreeSet::new(),
            ),
            Err(SemanticValidationError::ClaimLabelRequired(_))
        ));
    }

    #[test]
    fn semantic_claim_requires_configuration_body() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        rule.content = crate::ir_level::RuleContent::Term {
            kind: SentenceKind::Claim,
            body: SemanticTerm::rewrite(
                node("term-rewrite"),
                SemanticSortRef::Builtin(BuiltinSort::Int),
                int_token("term-before"),
                int_variable("term-after", "exists"),
            )
            .expect("valid rewrite")
            .try_into()
            .unwrap(),
        };
        assert!(matches!(
            validate_rule::<SemanticLevel>(
                &rule,
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &mut BTreeSet::new(),
            ),
            Err(SemanticValidationError::ClaimBodyNotConfiguration(_))
        ));
    }

    #[test]
    fn semantic_claim_rejects_equation_or_simplification_metadata() {
        let mut rule = claim_rule(int_token("before"), int_variable("after", "exists"));
        rule.simplification = Some(SemanticSimplification::new(node("simplification"), None));
        assert!(matches!(
            validate_rule::<SemanticLevel>(
                &rule,
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &mut BTreeSet::new(),
            ),
            Err(SemanticValidationError::InvalidClaimMetadata(_))
        ));
    }

    /// A simplification is rooted at a collection's function, which stands unevaluated as a
    /// declared function's application does, and never at the unit, element or concatenation
    /// that build the collection, a value.
    #[test]
    fn a_simplification_is_rooted_at_a_collection_function_and_not_at_its_constructors() {
        let int = || SemanticSortRef::Builtin(BuiltinSort::Int);
        let item = |key: &str| {
            SemanticTerm::set(
                node(key),
                SemanticSortRef::set(),
                SetOperands::Item {
                    element: int_token(&format!("{key}-element")),
                },
            )
        };
        let simplification = |from: SemanticTerm, to: SemanticTerm| {
            let sort = from.sort().clone();
            let mut rule = claim_rule(int_token("before"), int_token("after"));
            rule.claim = None;
            rule.label = None;
            rule.existentials = Vec::new();
            rule.variables = Vec::new();
            rule.simplification = Some(SemanticSimplification::new(node("simplification"), None));
            rule.content = crate::ir_level::RuleContent::Term {
                kind: SentenceKind::Simplification,
                body: SemanticTerm::rewrite(node("simplify"), sort, from, to)
                    .expect("valid rewrite")
                    .try_into()
                    .unwrap(),
            };
            validate_rule::<SemanticLevel>(
                &rule,
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &mut BTreeSet::new(),
            )
        };
        let size = SemanticTerm::set(
            node("size"),
            int(),
            SetOperands::Size { set: item("sized") },
        );
        assert_eq!(simplification(size, int_token("one")), Ok(()));
        let empty = SemanticTerm::set(node("empty"), SemanticSortRef::set(), SetOperands::Empty);
        assert!(matches!(
            simplification(item("singleton"), empty),
            Err(SemanticValidationError::InvalidSimplificationRoot(_))
        ));
    }
}
