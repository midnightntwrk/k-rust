use std::collections::{BTreeMap, BTreeSet};

use krs_ir::{
    BuiltinSort, Descriptor, DescriptorDeclaration, DescriptorIndex, DescriptorPayload,
    DescriptorProduction, DescriptorProductionItem, DescriptorSortRef, GrammarDescriptor,
    ProductionFieldId, StableItemId,
};
use krs_ir_levels::{SemanticSortRef, SemanticTerm};

use super::error::DescriptorLoweringError;

#[derive(Clone, Debug)]
pub(super) struct ProductionSignature {
    pub(super) result_sort: SemanticSortRef,
    pub(super) fields: Vec<(ProductionFieldId, SemanticSortRef)>,
    /// Whether this is a `#[k::token]` production, whose result sort is a token sort.
    pub(super) token: bool,
    /// Whether this production was declared inside a `#[k::spec_module]` rather than
    /// a definition module.
    pub(super) in_spec_module: bool,
    /// Sort parameters of a parametric production, in declaration order
    /// (KF-027); empty for every other production.
    pub(super) parameters: Vec<krs_ir_levels::SortParameterId>,
    /// Whether the production is a function, whose applications denote
    /// equation results rather than values of their own.
    pub(super) function: bool,
    /// The empty constructor of the cons list whose cons constructor this
    /// production is (F6): the cons of a `#[k::syntax_list]` sort or of a
    /// `#[k::cons_list]` enum. Bracket list notation at the production's
    /// result sort denotes the two.
    pub(super) cons_list_empty: Option<StableItemId>,
    /// The subjects of the `anywhere` rules rooted at this production, each of which rewrites
    /// an application of it wherever it occurs ([`super::function_patterns::anywhere`]).
    pub(super) anywhere: Vec<super::function_patterns::anywhere::AnywhereSubject>,
}

pub(super) fn semantic_sort_ref(sort: &DescriptorSortRef) -> SemanticSortRef {
    match sort {
        DescriptorSortRef::Declared(id) => SemanticSortRef::Declared(id.clone()),
        DescriptorSortRef::Builtin(sort) => SemanticSortRef::Builtin(*sort),
        DescriptorSortRef::Cell(id) => SemanticSortRef::Cell(id.clone()),
        DescriptorSortRef::LeafCell(cell) => SemanticSortRef::LeafCell(
            super::origin::semantic_cell_id(cell)
                .expect("a cell's owner and Rust field name a valid cell id"),
        ),
        DescriptorSortRef::CellCollection(cell) => SemanticSortRef::CellCollection(
            super::origin::semantic_cell_id(cell)
                .expect("a cell's owner and Rust field name a valid cell id"),
        ),
        DescriptorSortRef::Parameter(name) => {
            SemanticSortRef::Parameter(krs_ir_levels::SortParameterId::new(name.clone()))
        }
    }
}

pub(super) fn build_semantic_sort_parents(
    descriptors: &[&Descriptor],
) -> BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>> {
    let mut parents = BTreeMap::<SemanticSortRef, BTreeSet<SemanticSortRef>>::new();
    for descriptor in descriptors {
        match descriptor.payload() {
            DescriptorPayload::Sort(sort) => {
                parents
                    .entry(SemanticSortRef::Declared(descriptor.id().clone()))
                    .or_default()
                    .extend(
                        sort.parents
                            .iter()
                            .map(|parent| SemanticSortRef::Declared(parent.sort.clone())),
                    );
            }
            DescriptorPayload::Grammar(grammar) => {
                if let GrammarDescriptor::Subsort {
                    subsort, supersort, ..
                } = grammar.as_ref()
                {
                    parents
                        .entry(semantic_sort_ref(&subsort.sort))
                        .or_default()
                        .insert(semantic_sort_ref(&supersort.sort));
                }
            }
            DescriptorPayload::Constructor(_)
            | DescriptorPayload::StructuredRule(_)
            | DescriptorPayload::FixedConfiguration(_)
            | DescriptorPayload::Cell(_)
            | DescriptorPayload::ConfigurationRule(_)
            | DescriptorPayload::HeadRule(_)
            | DescriptorPayload::ContextAlias(_)
            | DescriptorPayload::Constant(_) => {}
        }
    }
    // K makes every sort but `K` a `KItem`, whether or not a declaration
    // says so: each declared sort, each builtin sort, and each generated cell
    // sort, so a whole-group binder (`FrameCell`, KF-016) and a term of any
    // sort may stand wherever a `KItem` is expected. Without these edges a
    // binder's meet with a `KItem` occurrence is narrower than in the emitted
    // K, and the rule applies to fewer terms than the author wrote. A `KItem`
    // is a `K`, the sequence of that one item, so a term of any sort is also a
    // value of a place of sort `K`; lowering writes it there as that sequence
    // ([`super::infer::StructuredTermBuilder::at_place`]).
    let k_item = descriptors
        .iter()
        .map(|descriptor| descriptor.id())
        .find(|id| {
            id.item_kind() == krs_ir::ItemKind::Sort
                && id.item_name() == "KItem"
                && id.package().k_namespace() == "KRS-FRAMEWORK"
                && id.package().cargo_name() == "krs"
                && id.package().cargo_source() == "framework"
        });
    if let Some(k_item) = k_item {
        let k_item = SemanticSortRef::Declared(k_item.clone());
        let sorts = descriptors
            .iter()
            .filter_map(|descriptor| match descriptor.payload() {
                DescriptorPayload::Sort(_) => {
                    Some(SemanticSortRef::Declared(descriptor.id().clone()))
                }
                DescriptorPayload::Cell(_) => Some(SemanticSortRef::Cell(descriptor.id().clone())),
                _ => None,
            })
            .chain(BuiltinSort::ALL.into_iter().map(SemanticSortRef::Builtin))
            .chain(parents.keys().cloned())
            .chain(parents.values().flatten().cloned())
            .collect::<BTreeSet<_>>();
        for sort in sorts {
            if sort == k_item
                || matches!(
                    sort,
                    SemanticSortRef::Builtin(BuiltinSort::KSequence)
                        | SemanticSortRef::Parameter(_)
                )
            {
                continue;
            }
            parents.entry(sort).or_default().insert(k_item.clone());
        }
        parents
            .entry(k_item)
            .or_default()
            .insert(SemanticSortRef::k_sequence());
    }
    parents
}

pub(super) fn semantic_is_subsort(
    candidate: &SemanticSortRef,
    expected: &SemanticSortRef,
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> bool {
    if candidate == expected {
        return true;
    }
    let mut pending = vec![candidate.clone()];
    let mut visited = BTreeSet::new();
    while let Some(sort) = pending.pop() {
        if !visited.insert(sort.clone()) {
            continue;
        }
        for parent in parents.get(&sort).into_iter().flatten() {
            if parent == expected {
                return true;
            }
            pending.push(parent.clone());
        }
    }
    false
}

pub(super) fn build_production_catalog(
    descriptors: &[&Descriptor],
) -> Result<BTreeMap<StableItemId, ProductionSignature>, DescriptorLoweringError> {
    let mut spec_paths = BTreeMap::<&krs_ir::PackageId, Vec<&[String]>>::new();
    for descriptor in descriptors {
        if let DescriptorPayload::Grammar(grammar) = descriptor.payload()
            && matches!(grammar.as_ref(), GrammarDescriptor::SpecModule { .. })
        {
            spec_paths
                .entry(descriptor.id().package())
                .or_default()
                .push(descriptor.id().module_path());
        }
    }
    let mut catalog = BTreeMap::new();
    for descriptor in descriptors {
        let DescriptorPayload::Grammar(grammar) = descriptor.payload() else {
            continue;
        };
        let in_spec_module = spec_paths
            .get(descriptor.id().package())
            .is_some_and(|paths| {
                paths
                    .iter()
                    .any(|path| descriptor.id().module_path().starts_with(path))
            });
        let productions: Vec<&DescriptorProduction> = match grammar.as_ref() {
            GrammarDescriptor::Production(production) => vec![production],
            GrammarDescriptor::Tokens { productions } => productions.iter().collect(),
            _ => continue,
        };
        for production in productions {
            let id = super::grammar::production_owner_id(descriptor, production)?;
            let fields = production
                .items
                .iter()
                .filter_map(|item| match item {
                    DescriptorProductionItem::NonTerminal { field, sort, .. } => {
                        Some((field.clone(), semantic_sort_ref(&sort.sort)))
                    }
                    DescriptorProductionItem::Terminal { .. }
                    | DescriptorProductionItem::RegexTerminal { .. } => None,
                })
                .collect();
            if catalog
                .insert(
                    id.clone(),
                    ProductionSignature {
                        result_sort: semantic_sort_ref(&production.result_sort.sort),
                        fields,
                        token: matches!(
                            production.owner,
                            krs_ir::DescriptorProductionOwner::TokenSort { .. }
                        ),
                        in_spec_module,
                        parameters: production
                            .parameters
                            .iter()
                            .map(|parameter| match &parameter.sort {
                                DescriptorSortRef::Parameter(name) => {
                                    krs_ir_levels::SortParameterId::new(name.clone())
                                }
                                other => krs_ir_levels::SortParameterId::new(format!("{other:?}")),
                            })
                            .collect(),
                        function: production.attributes.iter().any(|attribute| {
                            matches!(
                                attribute,
                                krs_ir::DescriptorProductionAttribute::Function { .. }
                            )
                        }),
                        cons_list_empty: production.attributes.iter().find_map(|attribute| {
                            match attribute {
                                krs_ir::DescriptorProductionAttribute::ListCons {
                                    terminator: empty,
                                    ..
                                }
                                | krs_ir::DescriptorProductionAttribute::ConsList {
                                    empty, ..
                                } => match &empty.application {
                                    krs_ir::DescriptorApplicationRef::Declared(id) => {
                                        Some(id.clone())
                                    }
                                    _ => None,
                                },
                                _ => None,
                            }
                        }),
                        anywhere: Vec::new(),
                    },
                )
                .is_some()
            {
                return Err(DescriptorLoweringError::unsupported_shape(
                    "production catalog",
                    format!("more than one grammar descriptor owns {id}"),
                )
                .within(descriptor.id(), None));
            }
        }
    }
    if let Some(descriptor) = descriptors.iter().find(|descriptor| {
        matches!(descriptor.payload(), DescriptorPayload::Constructor(_))
            && !catalog.contains_key(descriptor.id())
    }) {
        return Err(DescriptorLoweringError::unsupported_shape(
            "constructor",
            format!("no grammar descriptor owns constructor {}", descriptor.id()),
        )
        .within(descriptor.id(), None));
    }
    super::function_patterns::anywhere::collect(descriptors, &mut catalog);
    Ok(catalog)
}

pub(super) struct DeclarationCatalog<'a> {
    pub(super) descriptors: &'a DescriptorIndex<'a>,
    pub(super) metadata: &'a BTreeMap<StableItemId, DescriptorDeclaration>,
    /// What each readable rule's elaboration records beside its descriptor.
    pub(super) readable: &'a super::elaborate::ReadableRules,
}

/// The item sort of a `[..]` sequence: its items' one most-specific common sort.
///
/// An item of sort `K` (`io::write`, `io::putc`, `io::log` in a rule result, a binder of sort
/// `K` in a pattern) is a sequence that K's `~>` splices into the sequence: the sequence's items
/// then have sort `K`, and every other item injects into `KItem`. Where a matched computation
/// may hold such a part is judged where the pattern's parts are known
/// (`StateRuleTerms::judge_sequences`).
/// Every sort but `K` is a `KItem`, so items of unrelated sorts, such as an
/// `Int` value followed by a frame, have the common sort `KItem`; only when
/// they have no one most-specific common sort at all (a definition without
/// `KItem`) do the sequence's items have sort `K` there too.
pub(super) fn common_sequence_item_sort(
    items: &[SemanticTerm],
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> SemanticSortRef {
    if items.is_empty()
        || items
            .iter()
            .any(|item| *item.sort() == SemanticSortRef::k_sequence())
    {
        return SemanticSortRef::k_sequence();
    }
    let mut common = semantic_sort_closure(items[0].sort(), parents);
    for item in &items[1..] {
        let candidates = semantic_sort_closure(item.sort(), parents);
        common.retain(|candidate| candidates.contains(candidate));
    }
    let most_specific = common
        .iter()
        .filter(|candidate| {
            !common
                .iter()
                .any(|other| other != *candidate && semantic_is_subsort(other, candidate, parents))
        })
        .cloned()
        .collect::<Vec<_>>();
    match most_specific.as_slice() {
        [item_sort] => item_sort.clone(),
        _ => SemanticSortRef::k_sequence(),
    }
}

pub(super) fn semantic_sort_closure(
    start: &SemanticSortRef,
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> BTreeSet<SemanticSortRef> {
    let mut pending = vec![start.clone()];
    let mut closure = BTreeSet::new();
    while let Some(sort) = pending.pop() {
        if !closure.insert(sort.clone()) {
            continue;
        }
        if let Some(direct) = parents.get(&sort) {
            pending.extend(direct.iter().cloned());
        }
    }
    closure
}
