//! Shared shape validation with level-specific identity and context checks.

use crate::MapOperands;
use crate::ir_level::{
    IrClaim, IrCondition, IrLevel, IrMlKind, IrMlPredicate, IrPredicateRewrite, IrRulePriority,
    IrSimplification, IrSortRef, IrTerm, IrTermKind, IrVariable, RuleBodyRef,
};
use krs_ir::{
    ApplicationRef, BuiltinOperation, BuiltinSort, CellClauseKind, CellCollectionType,
    CellContentFrame, CellMultiplicity, CellPost, CellSortArgument, ClausePart,
    CollectionOperandSort, CollectionOperationSpec, CollectionResultSort, ConfigurationClause,
    FixedCell, FixedCellClause, FixedCellContent, FixedConfiguration, FixedConfigurationRewrite,
    FixedInitializerCell, FixedInitializerContent, FormatFragment, GeneratedOperation,
    GrammarProductionItem, GrammarProductionItemKind, HookOperation, HookSignature,
    HookSortConstraint, InstanceClause, InstanceOrdering, InstancesClause, ListOperation,
    MapOperation, OperationSort, OptionalCellClause, PartPost, PrecedenceRelation, Presence,
    ProductionAttribute, ProductionFieldId, ProductionGroupId, SemanticId, SentenceKind,
    SetOperation, SourceMapKey,
};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

mod levels;
#[cfg(test)]
mod tests;

/// A failed validation of a whole IR level: the error, the item whose sentence failed, and
/// where.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValidationFailure<E> {
    /// The validator's error.
    pub error: E,
    /// The item whose sentence failed; `None` when the whole level, a module, or a sentence that
    /// is no item's failed.
    pub item: Option<krs_ir::StableItemId>,
    /// The innermost node enclosing the failure that the author's text locates, if any.
    pub at: Option<krs_ir::NodeOrigin>,
}

impl<E> From<E> for Box<ValidationFailure<E>> {
    fn from(error: E) -> Self {
        Box::new(ValidationFailure {
            error,
            item: None,
            at: None,
        })
    }
}

/// Runs the checks of one sentence, and a failure names the sentence's item.
pub(crate) fn in_item<E>(
    item: Option<&krs_ir::StableItemId>,
    check: impl FnOnce() -> Result<(), E>,
) -> Result<(), Box<ValidationFailure<E>>> {
    check().map_err(|error| {
        Box::new(ValidationFailure {
            error,
            item: item.cloned(),
            at: None,
        })
    })
}

/// Runs a whole-level validation, and a failure keeps the innermost node a term walk failed in
/// that the author's text locates.
pub(crate) fn located<E>(
    validate: impl FnOnce() -> Result<(), Box<ValidationFailure<E>>>,
) -> Result<(), Box<ValidationFailure<E>>> {
    let (validated, enclosing) = crate::failure_site::record(validate);
    validated.map_err(|mut failure| {
        failure.at = enclosing
            .into_iter()
            .find(|origin| origin.origin().exact_authored_range().is_some());
        failure
    })
}

pub(crate) type Declarations<L> = BTreeMap<<L as IrLevel>::Declaration, <L as Validation>::Kind>;
/// A production's result sort, sort parameters (KF-027), and argument sorts.
pub(crate) type Signature<L> = (
    <L as IrLevel>::Sort,
    Vec<crate::SortParameterId>,
    Vec<<L as IrLevel>::Sort>,
);
pub(crate) type Signatures<L> = BTreeMap<<L as IrLevel>::Declaration, Signature<L>>;
pub(crate) type SortParents<L> = BTreeMap<<L as IrLevel>::Sort, Vec<<L as IrLevel>::Sort>>;
pub(crate) type Configuration<L> =
    FixedConfiguration<<L as IrLevel>::Sort, <L as IrLevel>::Cell, IrTerm<L>>;

pub(crate) struct RuleView<'a, L: Validation> {
    pub kind: SentenceKind,
    pub id: L::RuleId,
    pub variables: &'a [IrVariable<L>],
    pub body: RuleBodyRef<'a, L>,
    pub requires: Option<&'a IrCondition<L>>,
    pub priority: Option<&'a IrRulePriority>,
    pub simplification: Option<&'a IrSimplification>,
    pub claim: Option<&'a IrClaim<L>>,
    pub existentials: &'a [crate::IrScopedBinder<L>],
    pub ensures: Option<&'a IrCondition<L>>,
    pub fresh: &'a [crate::IrScopedBinder<L>],
    pub restriction: Option<&'a crate::IrMatchRestriction>,
    pub unbound_variables: Option<&'a crate::IrUnboundVariables>,
    pub function_context: Option<&'a crate::IrFunctionContext<L>>,
    pub anywhere: bool,
    pub evaluation: Option<&'a crate::IrEvaluationStep<L>>,
}

#[derive(Clone, Copy)]
pub(crate) enum DeclarationRole {
    Sort,
    Production,
}

/// Level-specific identities, errors, and checks whose presence differs between levels.
pub(crate) trait Validation: IrLevel {
    type Kind: Copy + Eq;
    type Rule;
    type RuleId: Clone;
    type Module;
    /// Semantic modules carry a precedence collection; Definition modules select precedence sentences in sentence order.
    fn precedences(module: &Self::Module) -> impl Iterator<Item = &PrecedenceRelation>;
    /// Semantic cells share semantic IDs; Definition cells share symbol and emitted-name namespaces.
    type Registration<'a>;
    /// Registers a cell before its provenance, preserving identity-before-name error ordering.
    fn register_cell(
        registration: &mut Self::Registration<'_>,
        cell: &FixedCell<Self::Sort, Self::Cell>,
    ) -> Result<(), Self::Error>;
    /// Projects the different rule containers without changing either serialized shape.
    fn rule_view(rule: &Self::Rule) -> RuleView<'_, Self>;
    /// Semantic claims require an optional authored label; Definition labels are mandatory in the shape.
    fn claim_label(rule: &Self::Rule) -> Result<(), Self::Error>;
    /// Semantic labels carry a source node checked before scope; Definition labels carry no node.
    fn rule_label_origin(
        rule: &Self::Rule,
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), Self::Error>;
    /// Extracts an authored item or generated symbol from a sort reference.
    fn declared_sort(sort: &Self::Sort) -> Option<&Self::Declaration>;
    /// Whether `sort` is admissible as the target of a `GeneratedOperation::TokenToString`
    /// or `GeneratedOperation::TokenFromString` at this IR level: `Id` or a declared sort at
    /// Semantic IR, and `Id` alone at Definition IR (where user token sorts have lowered to
    /// synthesized `TokenHook` productions).
    fn valid_generated_token_sort(sort: &Self::Sort) -> bool;
    /// The generated sort of a nested cell: `Cell(declaration)` in Semantic
    /// IR (absent when the cell records no declaration), `Cell(symbol)` in
    /// Definition IR.
    fn group_sort(cell: &FixedCell<Self::Sort, Self::Cell>) -> Option<Self::Sort>;
    /// Extracts the cell named by a group-cell sort (`IrSortRef::Cell`).
    fn cell_sort(sort: &Self::Sort) -> Option<&Self::Declaration>;
    /// Extracts the cell named by a sort keyed by a cell's identity (`IrSortRef::LeafCell`,
    /// `IrSortRef::CellCollection`), which is checked as a cell reference: a registered fixed
    /// cell of the level.
    fn cell_identity_sort(sort: &Self::Sort) -> Option<&Self::Cell>;
    /// Checks the cell named by a group-cell sort (`IrSortRef::Cell`): a
    /// nominal `#[k::cell]` declaration in Semantic IR, a fixed-cell symbol in
    /// Definition IR.
    fn require_cell_sort(
        declarations: &Declarations<Self>,
        id: &Self::Declaration,
    ) -> Result<(), Self::Error>;
    /// Selects the semantic item kind or emitted symbol kind for the same role.
    fn required_kind(role: DeclarationRole) -> Self::Kind;
    /// Missing references report dangling items in Semantic IR and dangling symbols in Definition IR.
    fn missing_declaration(id: &Self::Declaration) -> Self::Error;
    /// Wrong roles retain the level's public error and identity representation.
    fn wrong_kind(id: &Self::Declaration, expected: Self::Kind, actual: Self::Kind) -> Self::Error;
    /// Semantic applications report dangling productions; Definition applications report dangling symbols.
    fn application_signature(
        declarations: &Declarations<Self>,
        signatures: &Signatures<Self>,
        id: &Self::Declaration,
    ) -> Result<Signature<Self>, Self::Error>;

    /// The parameter name of a sort-parameter reference, which may occur only
    /// in a parametric production's signature (KF-027).
    fn parameter_name(sort: &Self::Sort) -> Option<&crate::SortParameterId>;
    /// Definition cell references must retain their check before content validation.
    /// Semantic references must be checked in the final reference pass after existing theory checks succeed.
    const CHECK_CELL_REFERENCES_DURING_TERM_VALIDATION: bool;
    /// Cell references must name a registered fixed cell at the current level.
    fn require_cell(
        declarations: &Declarations<Self>,
        cell_ids: &BTreeSet<Self::Cell>,
        cell: &Self::Cell,
    ) -> Result<(), Self::Error>;
    /// Maps shared failures to the level-specific public variants, including Semantic boxed identities.
    fn error(error: ValidationError<Self>) -> Self::Error;
}

pub(crate) enum ValidationError<L: Validation> {
    AliasCondition,
    ApplicationSignature(L::Declaration),
    BuiltinApplicationSignature(BuiltinOperation),
    GeneratedApplicationSignature,
    ParameterSortInTerm,
    CellFrameBindingMismatch(SemanticId),
    CellContentSortMismatch,
    CellFrameSortMismatch,
    ContextAliasFrameSortMismatch,
    ContextAliasFrameBindingMismatch(SemanticId),
    ContextAliasVariableClosure,
    ClaimBodyNotConfiguration(L::RuleId),
    ConfigurationRuleTargetMismatch(L::RuleId),
    ConfigurationRuleWithoutFixedConfiguration(L::RuleId),
    DanglingVariable(SemanticId),
    DuplicateProductionAttribute(krs_ir::ProductionAttributeFamily),
    DuplicateSourceMapKey(SourceMapKey),
    DuplicateVariable(SemanticId),
    EmptyProduction(L::Declaration),
    EmptyText(krs_ir::IrField),
    ExistentialScopeViolation(SemanticId),
    InitializerLeafSortMismatch,
    InputDefaultSortMismatch,
    CellArgumentArity,
    ProductionArgumentField(L::Declaration),
    InitializerTreeMismatch,
    InvalidAliasProduction,
    InvalidAliasRoot(L::RuleId),
    InvalidBracketProduction,
    InvalidCellFraming,
    InvalidClaimBinder(SemanticId),
    InvalidClaimMetadata(L::RuleId),
    InvalidEquationRoot(L::RuleId),
    InvalidFormat,
    InvalidSmtMetadata,
    InvalidColors,
    InternalWithProgram,
    PreferAndAvoid,
    AliasWithDesugar,
    PreferOnParseOnlyProduction,
    InvalidOverloadProduction,
    InvalidListProduction,
    InvalidFunctionProduction,
    InvalidHookSignature(HookOperation),
    /// A project hook's function (`hook = my_hooks::f`) does not take the production's argument
    /// sorts or give its result sort; `mismatch` says where.
    InvalidProjectHookSignature {
        hook: String,
        mismatch: String,
    },
    /// A production declared `total` names a project hook whose function is partial.
    PartialProjectHookOnTotalFunction(String),
    /// A hook (`hook` is `NAMESPACE.name`) reads or builds terms of `requirement`, and `sort`,
    /// the sort the production uses for them, is not the declared sort of the requirement's name
    /// with exactly one constructor of its fields: it has `matching_constructors` of them.
    InvalidHookConstructorRequirement {
        hook: String,
        sort: String,
        requirement: Box<krs_ir::HookConstructorRequirement>,
        matching_constructors: usize,
    },
    InvalidRulePriority(L::RuleId),
    InvalidSimplificationMetadata(L::RuleId),
    InvalidSimplificationRoot(L::RuleId),
    InvalidStrictnessField,
    InvalidTokenProduction,
    ListOperationSignature(ListOperation),
    MapOperationSignature(MapOperation),
    PrecedenceCycle(ProductionGroupId),
    RegexWithoutToken,
    RewriteSortMismatch,
    /// `alias @ pattern` outside a pre-pattern.
    InvalidPatternAs,
    /// `alias @ pattern` at a sort its alias or pattern does not have.
    PatternAsSortMismatch,
    /// `A | B` outside a pre-pattern, or with alternatives binding different variables.
    InvalidPatternOr,
    /// Map items joined with a rest outside a pre-pattern or a local pattern, or with a rest
    /// that is no `Map`.
    InvalidMapRest,
    /// `A | B` at a sort an alternative does not inject into.
    PatternOrSortMismatch,
    /// `k::matches!` outside a post-term or condition, at a sort other than
    /// Bool, or with local binders that are not exactly its pattern's named
    /// variables or that occur outside it.
    InvalidMatches,
    /// `let` (#let) outside a post-term or condition, at a sort other than
    /// its body's, or with local binders that are not exactly its pattern's
    /// named variables or that occur outside its pattern and body.
    InvalidLet,
    /// A misplaced or malformed matching-logic predicate (KF-039).
    InvalidMlPredicate,
    /// A local rewrite (KF-011) outside a single-body clause's subject,
    /// nested in another rewrite, or a single-body clause without one.
    InvalidLocalRewrite,
    RuleConditionSortMismatch,
    SequenceItemSortMismatch,
    SequenceSortMismatch,
    SetOperationSignature(SetOperation),
    SubsortCycle(L::Sort),
    UnusedExistential(SemanticId),
    InvalidRuleExistentials(L::RuleId),
    InvalidRuleFresh(L::RuleId),
    InvalidMatchRestriction(L::RuleId),
    InvalidUnboundVariables(L::RuleId),
    InvalidFunctionContext(L::RuleId),
    InvalidEvaluationStep(L::RuleId),
    FreshScopeViolation(SemanticId),
    VariableClosure,
    VariableSortMismatch(SemanticId),
}

pub(crate) fn require_sort<L: Validation>(
    declarations: &Declarations<L>,
    sort: &L::Sort,
) -> Result<(), L::Error> {
    if let Some(id) = L::declared_sort(sort) {
        require_kind::<L>(declarations, id, L::required_kind(DeclarationRole::Sort))?;
    }
    if let Some(id) = L::cell_sort(sort) {
        L::require_cell_sort(declarations, id)?;
    }
    Ok(())
}

/// Every element type of a leaf cell, a configuration variable, or a
/// production's field or result names a declared sort, and each
/// collection sort carries the number of element types it takes: two for a
/// `Map`, one for a `List` or `Set`, none for a bare collection or any other
/// sort.
fn require_cell_arguments<L: Validation>(
    declarations: &Declarations<L>,
    sort: &L::Sort,
    arguments: &[CellSortArgument<L::Sort>],
) -> Result<(), L::Error> {
    let collection = |builtin| *sort == L::builtin_sort(builtin);
    let expected = match () {
        () if collection(BuiltinSort::Map) => 2,
        () if collection(BuiltinSort::List) || collection(BuiltinSort::Set) => 1,
        () => 0,
    };
    if !arguments.is_empty() && arguments.len() != expected {
        return Err(L::error(ValidationError::CellArgumentArity));
    }
    for argument in arguments {
        require_sort::<L>(declarations, &argument.sort)?;
        require_cell_arguments::<L>(declarations, &argument.sort, &argument.arguments)?;
    }
    Ok(())
}

/// The element types a production declares fit their positions: the result's
/// fit the result sort and each typed field's fit that field's sort, as a
/// cell's fit its content sort ([`require_cell_arguments`]). Each typed field
/// is a nonterminal field of the production and has at least one element
/// type, so an untyped position has one form, no entry.
pub(crate) fn require_production_arguments<L: Validation>(
    declarations: &Declarations<L>,
    id: &L::Declaration,
    result_sort: &L::Sort,
    items: &[GrammarProductionItem<L::Sort>],
    field_arguments: &BTreeMap<ProductionFieldId, Vec<CellSortArgument<L::Sort>>>,
    result_arguments: &[CellSortArgument<L::Sort>],
) -> Result<(), L::Error> {
    require_cell_arguments::<L>(declarations, result_sort, result_arguments)?;
    for (field, arguments) in field_arguments {
        let sort = items.iter().find_map(|item| match item.kind() {
            GrammarProductionItemKind::NonTerminal { field: name, sort } if name == field => {
                Some(sort)
            }
            _ => None,
        });
        let Some(sort) = sort.filter(|_| !arguments.is_empty()) else {
            return Err(L::error(ValidationError::ProductionArgumentField(
                id.clone(),
            )));
        };
        require_cell_arguments::<L>(declarations, sort, arguments)?;
    }
    Ok(())
}

pub(crate) fn insert_node<L: Validation>(
    set: &mut BTreeSet<SourceMapKey>,
    key: &SourceMapKey,
) -> Result<(), L::Error> {
    if set.insert(key.clone()) {
        Ok(())
    } else {
        Err(L::error(ValidationError::DuplicateSourceMapKey(
            key.clone(),
        )))
    }
}

pub(crate) fn variable_scope<L: Validation>(
    variables: &[IrVariable<L>],
    declarations: &Declarations<L>,
) -> Result<BTreeMap<SemanticId, L::Sort>, L::Error> {
    let mut scope = BTreeMap::new();
    for variable in variables {
        require_sort::<L>(declarations, variable.sort())?;
        if scope
            .insert(variable.id().clone(), variable.sort().clone())
            .is_some()
        {
            return Err(L::error(ValidationError::DuplicateVariable(
                variable.id().clone(),
            )));
        }
    }
    Ok(scope)
}

pub(crate) fn validate_fixed_configuration<L: Validation>(
    configuration: &FixedConfiguration<L::Sort, L::Cell, IrTerm<L>>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let mut scope = BTreeMap::new();
    let mut external_names = BTreeSet::new();
    let mut main_count = 0_usize;
    for variable in configuration.variables() {
        require_sort::<L>(declarations, variable.sort())?;
        require_cell_arguments::<L>(declarations, variable.sort(), variable.arguments())?;
        if scope
            .insert(variable.id().clone(), variable.sort().clone())
            .is_some()
        {
            return Err(L::error(ValidationError::DuplicateVariable(
                variable.id().clone(),
            )));
        }
        if !external_names.insert(variable.external_name()) {
            return Err(L::error(ValidationError::EmptyText(
                krs_ir::IrField::DuplicateExternalConfigurationVariable,
            )));
        }
        main_count += usize::from(variable.is_main());
    }
    if main_count > 1 {
        return Err(L::error(ValidationError::EmptyText(
            krs_ir::IrField::MultipleMainConfigurationVariables,
        )));
    }
    // An initializer's terms are built as a result is, and a `let` block or a `k::matches!` in
    // one binds its pattern's names and wildcards locally: no sentence lists them, so each takes
    // the sort its pattern gives it.
    let mut locals = BTreeMap::new();
    initializer_local_binders::<L>(configuration.initializer(), &scope, &mut locals)?;
    let mut terms_scope = scope.clone();
    terms_scope.extend(locals.iter().map(|(id, sort)| (id.clone(), sort.clone())));
    validate_initializer_forest::<L>(
        configuration.cells(),
        configuration.initializer(),
        &terms_scope,
        declarations,
        signatures,
        sort_parents,
        cell_ids,
        nodes,
    )?;
    // An input's default is its value when a run binds none: a closed term, which reads no
    // variable, of the variable's sort or a subsort, as an initializer leaf is of its cell's.
    for variable in configuration.variables() {
        let Some(default) = variable.default() else {
            continue;
        };
        validate_term::<L>(
            default,
            &BTreeMap::new(),
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
        if !is_subsort::<L>(default.sort(), variable.sort(), sort_parents) {
            crate::failure_site::report(default.origin());
            return Err(L::error(ValidationError::InputDefaultSortMismatch));
        }
    }
    let mut used = BTreeSet::new();
    collect_initializer_variables::<L>(configuration.initializer(), &mut used);
    used.retain(|variable| !locals.contains_key(variable));
    if used != scope.keys().cloned().collect() {
        return Err(L::error(ValidationError::VariableClosure));
    }
    Ok(())
}

/// Adds the local binders of `initializer`'s terms to `locals`: every variable of a `let` or
/// `k::matches!` pattern, at the sort its occurrence there has. A local binder that is also a
/// configuration variable, that two patterns bind, or whose occurrences in its pattern have two
/// sorts, is refused.
fn initializer_local_binders<L: Validation>(
    initializer: &[FixedInitializerCell<L::Cell, IrTerm<L>>],
    variables: &BTreeMap<SemanticId, L::Sort>,
    locals: &mut BTreeMap<SemanticId, L::Sort>,
) -> Result<(), L::Error> {
    fn pattern_variables<L: Validation>(
        term: &IrTerm<L>,
        bound: &BTreeMap<SemanticId, L::Sort>,
        pattern: &mut BTreeMap<SemanticId, L::Sort>,
    ) -> Result<(), L::Error> {
        if let IrTermKind::Variable { variable } = term.kind() {
            if bound.contains_key(variable) {
                return Err(L::error(ValidationError::DuplicateVariable(
                    variable.clone(),
                )));
            }
            match pattern.get(variable) {
                Some(sort) if sort != term.sort() => {
                    return Err(L::error(ValidationError::VariableSortMismatch(
                        variable.clone(),
                    )));
                }
                Some(_) => {}
                None => {
                    pattern.insert(variable.clone(), term.sort().clone());
                }
            }
        }
        for child in term.children() {
            pattern_variables::<L>(child, bound, pattern)?;
        }
        Ok(())
    }
    fn term_binders<L: Validation>(
        term: &IrTerm<L>,
        variables: &BTreeMap<SemanticId, L::Sort>,
        locals: &mut BTreeMap<SemanticId, L::Sort>,
    ) -> Result<(), L::Error> {
        if let IrTermKind::Matches { pattern, .. } | IrTermKind::Let { pattern, .. } = term.kind() {
            let mut bound = variables.clone();
            bound.extend(locals.iter().map(|(id, sort)| (id.clone(), sort.clone())));
            let mut own = BTreeMap::new();
            pattern_variables::<L>(pattern, &bound, &mut own)?;
            locals.extend(own);
        }
        for child in term.children() {
            term_binders::<L>(child, variables, locals)?;
        }
        Ok(())
    }
    for cell in initializer {
        match cell.content() {
            FixedInitializerContent::Term { term } => term_binders::<L>(term, variables, locals)?,
            FixedInitializerContent::Children { children } => {
                initializer_local_binders::<L>(children, variables, locals)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn collect_initializer_variables<L: Validation>(
    initializer: &[FixedInitializerCell<L::Cell, IrTerm<L>>],
    used: &mut BTreeSet<SemanticId>,
) {
    for cell in initializer {
        match cell.content() {
            FixedInitializerContent::Term { term } => collect_term_variables::<L>(term, used),
            FixedInitializerContent::Children { children } => {
                collect_initializer_variables::<L>(children, used);
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Validation carries the cell registry alongside declaration, sort, scope, and provenance contexts."
)]
pub(crate) fn validate_initializer_forest<L: Validation>(
    cells: &[FixedCell<L::Sort, L::Cell>],
    initializer: &[FixedInitializerCell<L::Cell, IrTerm<L>>],
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    if cells.len() != initializer.len() {
        return Err(L::error(ValidationError::InitializerTreeMismatch));
    }
    for (cell, initialized) in cells.iter().zip(initializer) {
        if cell.id() != initialized.cell() {
            return Err(L::error(ValidationError::InitializerTreeMismatch));
        }
        match (cell.content(), initialized.content()) {
            (
                FixedCellContent::Term { sort, arguments },
                FixedInitializerContent::Term { term },
            ) => {
                require_sort::<L>(declarations, sort)?;
                require_cell_arguments::<L>(declarations, sort, arguments)?;
                validate_term::<L>(
                    term,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
                // Unlike a rule clause's content, an initializer leaf
                // declares its cell: the emitted configuration states the
                // cell's sort, by a cast where the term's own sort is a
                // strict subsort of it
                // (`k_surface::initial_value_needs_cell_sort`), so the term
                // has the cell's sort or a subsort.
                if !is_subsort::<L>(term.sort(), sort, sort_parents) {
                    crate::failure_site::report(term.origin());
                    return Err(L::error(ValidationError::InitializerLeafSortMismatch));
                }
            }
            (
                FixedCellContent::Children { children },
                FixedInitializerContent::Children {
                    children: initialized_children,
                },
            ) => validate_initializer_forest::<L>(
                children,
                initialized_children,
                scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?,
            _ => return Err(L::error(ValidationError::InitializerTreeMismatch)),
        }
    }
    Ok(())
}

fn configuration_leaf_sorts<L: Validation>(
    configuration: &Configuration<L>,
) -> Result<BTreeMap<L::Cell, L::Sort>, L::Error> {
    fn leaves<L: Validation>(
        cells: &[FixedCell<L::Sort, L::Cell>],
        output: &mut BTreeMap<L::Cell, L::Sort>,
    ) -> Result<(), L::Error> {
        for cell in cells {
            match cell.content() {
                FixedCellContent::Term { sort, .. } => {
                    if output.insert(cell.id().clone(), sort.clone()).is_some() {
                        return Err(L::error(ValidationError::InvalidCellFraming));
                    }
                }
                FixedCellContent::Children { children } => leaves::<L>(children, output)?,
            }
        }
        Ok(())
    }
    let mut leaf_sorts = BTreeMap::new();
    leaves::<L>(configuration.cells(), &mut leaf_sorts)?;
    Ok(leaf_sorts)
}

/// Completes the judging graph with K's `S <: KItem` for every sort `S` but
/// `K`: each declared sort in `declared`, each builtin sort other than `K`,
/// each sort the graph already names, and the generated sort of every cell of
/// the configuration, nested (group) or leaf, and of every collection cell's instances. In the emitted K every sort but `K` is
/// a `KItem`, whether or not a subsort sentence states it, so a term of any
/// of them may stand wherever a `KItem` is expected, as the compiler's
/// inference catalog also allows. Sort parameters are not sorts and get no
/// edge.
pub(crate) fn insert_k_item_parents<D, L>(
    configuration: Option<&Configuration<L>>,
    k_item: Option<IrSortRef<D, L::Cell>>,
    declared: impl IntoIterator<Item = D>,
    parents: &mut SortParents<L>,
) where
    D: Clone + Ord,
    L: Validation<Sort = IrSortRef<D, <L as IrLevel>::Cell>>,
{
    let Some(k_item) = k_item else {
        return;
    };
    let mut sorts = declared
        .into_iter()
        .map(IrSortRef::Declared)
        .chain(BuiltinSort::ALL.into_iter().map(IrSortRef::Builtin))
        .chain(parents.keys().cloned())
        .chain(parents.values().flatten().cloned())
        .collect::<BTreeSet<_>>();
    if let Some(configuration) = configuration {
        sorts.extend(
            configuration_groups::<L>(configuration)
                .into_values()
                .filter_map(|(sort, _)| sort),
        );
        for (id, cell) in configuration_cell_index::<L>(configuration) {
            if matches!(cell.content(), FixedCellContent::Term { .. }) {
                sorts.insert(IrSortRef::LeafCell(id.clone()));
            }
            if cell.multiplicity() == Some(krs_ir::CellMultiplicity::Star) {
                sorts.insert(IrSortRef::CellCollection(id));
            }
        }
    }
    for sort in sorts {
        if sort == k_item
            || matches!(
                sort,
                IrSortRef::Builtin(BuiltinSort::KSequence) | IrSortRef::Parameter(_)
            )
        {
            continue;
        }
        let entry = parents.entry(sort).or_default();
        if !entry.contains(&k_item) {
            entry.push(k_item.clone());
        }
    }
}

/// Nested (group) cells with their generated cell sort, when the level can
/// name it, and every leaf below them.
type GroupCells<L> =
    BTreeMap<<L as IrLevel>::Cell, (Option<<L as IrLevel>::Sort>, BTreeSet<<L as IrLevel>::Cell>)>;

fn configuration_groups<L: Validation>(configuration: &Configuration<L>) -> GroupCells<L> {
    fn leaves<L: Validation>(cell: &FixedCell<L::Sort, L::Cell>, output: &mut BTreeSet<L::Cell>) {
        match cell.content() {
            FixedCellContent::Term { .. } => {
                output.insert(cell.id().clone());
            }
            FixedCellContent::Children { children } => {
                for child in children {
                    leaves::<L>(child, output);
                }
            }
        }
    }
    fn groups<L: Validation>(cells: &[FixedCell<L::Sort, L::Cell>], output: &mut GroupCells<L>) {
        for cell in cells {
            if let FixedCellContent::Children { children } = cell.content() {
                let mut below = BTreeSet::new();
                leaves::<L>(cell, &mut below);
                output.insert(cell.id().clone(), (L::group_sort(cell), below));
                groups::<L>(children, output);
            }
        }
    }
    let mut output = BTreeMap::new();
    groups::<L>(configuration.cells(), &mut output);
    output
}

/// Every cell of the configuration by identity.
fn configuration_cell_index<L: Validation>(
    configuration: &Configuration<L>,
) -> BTreeMap<L::Cell, &FixedCell<L::Sort, L::Cell>> {
    fn index<'a, L: Validation>(
        cells: &'a [FixedCell<L::Sort, L::Cell>],
        output: &mut BTreeMap<L::Cell, &'a FixedCell<L::Sort, L::Cell>>,
    ) {
        for cell in cells {
            output.insert(cell.id().clone(), cell);
            if let FixedCellContent::Children { children } = cell.content() {
                index::<L>(children, output);
            }
        }
    }
    let mut output = BTreeMap::new();
    index::<L>(configuration.cells(), &mut output);
    output
}

/// The context one configuration-rewrite clause is checked in.
struct RewriteContext<'a, L: Validation> {
    leaf_sorts: BTreeMap<L::Cell, L::Sort>,
    groups: GroupCells<L>,
    cells: BTreeMap<L::Cell, &'a FixedCell<L::Sort, L::Cell>>,
    scope: &'a BTreeMap<SemanticId, L::Sort>,
    declarations: &'a Declarations<L>,
    signatures: &'a Signatures<L>,
    sort_parents: &'a SortParents<L>,
    cell_ids: &'a BTreeSet<L::Cell>,
}

impl<L: Validation> RewriteContext<'_, L> {
    /// The leaves a clause over `cell` of `kind` covers.
    fn covered(&self, cell: &L::Cell, kind: CellClauseKind) -> Result<Vec<L::Cell>, L::Error> {
        match kind {
            CellClauseKind::Content => self
                .leaf_sorts
                .contains_key(cell)
                .then(|| vec![cell.clone()]),
            CellClauseKind::Whole => self
                .groups
                .get(cell)
                .map(|(_, leaves)| leaves.iter().cloned().collect()),
        }
        .ok_or(L::error(ValidationError::InvalidCellFraming))
    }

    /// The sort of a clause's terms over `cell` of `kind`.
    fn sort(&self, cell: &L::Cell, kind: CellClauseKind) -> Result<&L::Sort, L::Error> {
        match kind {
            CellClauseKind::Content => self.leaf_sorts.get(cell),
            CellClauseKind::Whole => self.groups.get(cell).and_then(|(sort, _)| sort.as_ref()),
        }
        .ok_or(L::error(ValidationError::InvalidCellFraming))
    }

    fn term(
        &self,
        term: &IrTerm<L>,
        sort: &L::Sort,
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), L::Error> {
        validate_term::<L>(
            term,
            self.scope,
            self.declarations,
            self.signatures,
            self.sort_parents,
            self.cell_ids,
            nodes,
        )?;
        // A leaf cell holds any term of its sort or a subsort, as an
        // argument position does; the configuration fixes the cell's sort.
        if !is_subsort::<L>(term.sort(), sort, self.sort_parents) {
            return Err(L::error(ValidationError::CellContentSortMismatch));
        }
        Ok(())
    }

    /// Checks one exactly-once clause (also a kept instance's child).
    fn fixed(
        &self,
        clause: &FixedCellClause<L::Cell, IrTerm<L>>,
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), L::Error> {
        let sort = self.sort(clause.cell(), clause.kind())?;
        if clause.kind() == CellClauseKind::Whole && clause.frame() != &CellContentFrame::Exact {
            return Err(L::error(ValidationError::InvalidCellFraming));
        }
        // A moved remainder leaves the cell: its post-state is the cell's whole new content.
        if matches!(clause.frame(), CellContentFrame::MovedMapRemainder { .. })
            && !matches!(clause.after(), CellPost::Replace { .. })
        {
            return Err(L::error(ValidationError::InvalidCellFraming));
        }
        insert_node::<L>(nodes, clause.origin().key())?;
        self.term(clause.before(), sort, nodes)?;
        if let CellPost::Replace { term } = clause.after() {
            self.term(term, sort, nodes)?;
        }
        // A single-body clause (KF-011) rewrites below its root; every other
        // clause states its pre-pattern and post-state without local rewrites.
        let local_rewrites_hold = match clause.after() {
            CellPost::Local => {
                clause.before().contains_rewrite()
                    && !matches!(clause.before().kind(), IrTermKind::Rewrite { .. })
                    && local_rewrites_valid(clause.before(), false)
            }
            CellPost::Preserve => !clause.before().contains_rewrite(),
            CellPost::Replace { term } => {
                !clause.before().contains_rewrite() && !term.contains_rewrite()
            }
        };
        if !local_rewrites_hold {
            return Err(L::error(ValidationError::InvalidLocalRewrite));
        }
        validate_cell_frame::<L>(clause.frame(), sort, self.scope, nodes)
    }

    /// Checks an optional (`?`) cell's clause (KF-023): the cell is optional,
    /// a present state has the cell's sort, and the clause reads, updates,
    /// creates an absent cell, or deletes a present one.
    fn optional(
        &self,
        clause: &OptionalCellClause<L::Cell, IrTerm<L>>,
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), L::Error> {
        let cell = self
            .cells
            .get(clause.cell())
            .ok_or(L::error(ValidationError::InvalidCellFraming))?;
        let leaf = matches!(cell.content(), FixedCellContent::Term { .. });
        if cell.multiplicity() != Some(CellMultiplicity::Optional)
            || leaf != (clause.kind() == CellClauseKind::Content)
        {
            return Err(L::error(ValidationError::InvalidCellFraming));
        }
        let sort = self.sort(clause.cell(), clause.kind())?;
        insert_node::<L>(nodes, clause.origin().key())?;
        match (clause.before(), clause.after()) {
            (Presence::Present { term }, after) => {
                self.term(term, sort, nodes)?;
                if term.contains_rewrite() {
                    return Err(L::error(ValidationError::InvalidLocalRewrite));
                }
                if let Some(Presence::Present { term }) = after {
                    self.term(term, sort, nodes)?;
                    if term.contains_rewrite() {
                        return Err(L::error(ValidationError::InvalidLocalRewrite));
                    }
                } else if matches!(clause.frame(), CellContentFrame::MovedMapRemainder { .. }) {
                    // A moved remainder needs the present cell's new content.
                    return Err(L::error(ValidationError::InvalidCellFraming));
                }
                validate_cell_frame::<L>(clause.frame(), sort, self.scope, nodes)
            }
            (Presence::Absent, Some(Presence::Present { term })) => {
                if clause.frame() != &CellContentFrame::Exact {
                    return Err(L::error(ValidationError::InvalidCellFraming));
                }
                self.term(term, sort, nodes)
            }
            (Presence::Absent, None | Some(Presence::Absent)) => {
                Err(L::error(ValidationError::InvalidCellFraming))
            }
        }
    }

    /// Checks a collection (`*`) cell's clause (KF-023): the cell is a
    /// collection, each instance's children are its direct children named
    /// once, and only a List collection has back instances.
    fn instances(
        &self,
        clause: &InstancesClause<L::Cell, IrTerm<L>>,
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), L::Error> {
        let invalid = || L::error(ValidationError::InvalidCellFraming);
        let cell = self.cells.get(clause.cell()).ok_or_else(invalid)?;
        let FixedCellContent::Children { children } = cell.content() else {
            return Err(invalid());
        };
        let list = cell.collection_type() == Some(CellCollectionType::List);
        if cell.multiplicity() != Some(CellMultiplicity::Star)
            || list != (clause.ordering() == InstanceOrdering::List)
            || (!list && !clause.back().is_empty())
        {
            return Err(invalid());
        }
        let child_ids = children
            .iter()
            .map(|child| child.id().clone())
            .collect::<BTreeSet<_>>();
        insert_node::<L>(nodes, clause.origin().key())?;
        for instance in clause.instances() {
            insert_node::<L>(nodes, instance.origin().key())?;
            let mut named = BTreeSet::new();
            let mut name = |cell: &L::Cell| {
                if child_ids.contains(cell) && named.insert(cell.clone()) {
                    Ok(())
                } else {
                    Err(invalid())
                }
            };
            match instance {
                InstanceClause::Kept { children, .. } => {
                    for child in children {
                        name(child.cell())?;
                        if matches!(child.after(), CellPost::Local) {
                            return Err(L::error(ValidationError::InvalidLocalRewrite));
                        }
                        self.fixed(child, nodes)?;
                    }
                }
                InstanceClause::Removed { children, .. }
                | InstanceClause::Created { children, .. } => {
                    let created = matches!(instance, InstanceClause::Created { .. });
                    for child in children {
                        name(child.cell())?;
                        let sort = self.sort(child.cell(), child.kind())?;
                        insert_node::<L>(nodes, child.origin().key())?;
                        self.term(child.term(), sort, nodes)?;
                        if child.term().contains_rewrite()
                            || (created && child.frame() != &CellContentFrame::Exact)
                            || matches!(child.frame(), CellContentFrame::MovedMapRemainder { .. })
                        {
                            return Err(invalid());
                        }
                        validate_cell_frame::<L>(child.frame(), sort, self.scope, nodes)?;
                    }
                }
            }
        }
        Ok(())
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Validation carries the cell registry alongside declaration, sort, scope, and provenance contexts."
)]
pub(crate) fn validate_configuration_rewrite<L: Validation>(
    rewrite: &FixedConfigurationRewrite<L::Cell, IrTerm<L>>,
    configuration: &FixedConfiguration<L::Sort, L::Cell, IrTerm<L>>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let context = RewriteContext::<L> {
        leaf_sorts: configuration_leaf_sorts::<L>(configuration)?,
        groups: configuration_groups::<L>(configuration),
        cells: configuration_cell_index::<L>(configuration),
        scope,
        declarations,
        signatures,
        sort_parents,
        cell_ids,
    };
    let omitted = rewrite
        .omitted_siblings()
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>();
    // Each clause covers its leaf, or every leaf below its whole group cell
    // (KF-016), optional group, or collection (KF-023); covered and omitted
    // leaves partition the configuration.
    let mut covered = BTreeSet::new();
    let mut disjoint = omitted.len() == rewrite.omitted_siblings().len();
    for clause in rewrite.clauses() {
        let leaves = match clause {
            ConfigurationClause::Fixed(clause) => context.covered(clause.cell(), clause.kind())?,
            ConfigurationClause::Optional(clause) => {
                context.covered(clause.cell(), clause.kind())?
            }
            ConfigurationClause::Instances(clause) => {
                context.covered(clause.cell(), CellClauseKind::Whole)?
            }
        };
        for leaf in leaves {
            disjoint &= !omitted.contains(&leaf) && covered.insert(leaf);
        }
    }
    if !disjoint
        || covered.union(&omitted).cloned().collect::<BTreeSet<_>>()
            != context.leaf_sorts.keys().cloned().collect()
    {
        return Err(L::error(ValidationError::InvalidCellFraming));
    }
    insert_node::<L>(nodes, rewrite.origin().key())?;
    for clause in rewrite.clauses() {
        match clause {
            ConfigurationClause::Fixed(clause) => context.fixed(clause, nodes)?,
            ConfigurationClause::Optional(clause) => context.optional(clause, nodes)?,
            ConfigurationClause::Instances(clause) => context.instances(clause, nodes)?,
        }
    }
    Ok(())
}

/// Both levels must validate alias names, scopes, cell references, terms, and provenance with the same contracts.
pub(crate) fn validate_context_alias<L: Validation>(
    alias: &crate::IrContextAlias<L>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    if alias.name().trim().is_empty()
        || !alias
            .variables()
            .iter()
            .any(|variable| variable.id() == alias.here())
    {
        return Err(L::error(ValidationError::EmptyText(
            krs_ir::IrField::ContextAliasNameHere,
        )));
    }
    let scope = variable_scope::<L>(alias.variables(), declarations)?;
    for cell in alias.body().cells() {
        L::require_cell(declarations, cell_ids, cell.cell())?;
        insert_node::<L>(nodes, cell.origin().key())?;
        validate_term::<L>(
            cell.pattern(),
            &scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
        if let Some(origin) = cell.frame().origin() {
            insert_node::<L>(nodes, origin.key())?;
        }
    }
    if let Some(result) = alias.result() {
        require_sort::<L>(declarations, result.sort())?;
        insert_node::<L>(nodes, result.origin().key())?;
    }
    Ok(())
}

/// Frame and closure checks must run after existing theory checks so existing errors retain precedence.
/// HERE must retain its authored term sort; named K/Map frame bindings must count as uses.
/// Lowering erases configuration-remainder bindings from the alias scope.
pub(crate) fn validate_context_alias_frames<L: Validation>(
    alias: &crate::IrContextAlias<L>,
    configuration: Option<&Configuration<L>>,
    declarations: &Declarations<L>,
) -> Result<(), L::Error> {
    let scope = variable_scope::<L>(alias.variables(), declarations)?;
    let leaf_sorts = configuration
        .map(configuration_leaf_sorts::<L>)
        .transpose()?
        .unwrap_or_default();
    let mut used = BTreeSet::new();
    for cell in alias.body().cells() {
        collect_term_variables::<L>(cell.pattern(), &mut used);
        let (binding, required_sort) = match cell.frame() {
            CellContentFrame::Exact => continue,
            CellContentFrame::KSequenceTail { binding, .. } => {
                (binding.as_ref(), L::builtin_sort(BuiltinSort::KSequence))
            }
            CellContentFrame::MapRemainder { binding, .. } => {
                (binding.as_ref(), L::builtin_sort(BuiltinSort::Map))
            }
            CellContentFrame::ListRemainder { .. } => (None, L::builtin_sort(BuiltinSort::List)),
            // A pattern has no post-state the remainder could be moved to.
            CellContentFrame::MovedMapRemainder { .. } => {
                return Err(L::error(ValidationError::InvalidCellFraming));
            }
        };
        if leaf_sorts.get(cell.cell()) != Some(&required_sort) {
            return Err(L::error(ValidationError::ContextAliasFrameSortMismatch));
        }
        if let Some(binding) = binding {
            if scope.get(binding) != Some(&required_sort) {
                return Err(L::error(ValidationError::ContextAliasFrameBindingMismatch(
                    binding.clone(),
                )));
            }
            used.insert(binding.clone());
        }
    }
    if used != scope.keys().cloned().collect() {
        return Err(L::error(ValidationError::ContextAliasVariableClosure));
    }
    Ok(())
}

pub(crate) fn validate_cell_frame<L: Validation>(
    frame: &CellContentFrame,
    sort: &L::Sort,
    scope: &BTreeMap<SemanticId, L::Sort>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let (origin, binding, required_sort) = match frame {
        CellContentFrame::Exact => return Ok(()),
        CellContentFrame::KSequenceTail { origin, binding } => (
            origin,
            binding.as_ref(),
            L::builtin_sort(BuiltinSort::KSequence),
        ),
        CellContentFrame::MapRemainder { origin, binding } => {
            (origin, binding.as_ref(), L::builtin_sort(BuiltinSort::Map))
        }
        CellContentFrame::ListRemainder { origin } => {
            (origin, None, L::builtin_sort(BuiltinSort::List))
        }
        CellContentFrame::MovedMapRemainder { origin, binding } => {
            (origin, Some(binding), L::builtin_sort(BuiltinSort::Map))
        }
    };
    insert_node::<L>(nodes, origin.key())?;
    if sort != &required_sort {
        return Err(L::error(ValidationError::CellFrameSortMismatch));
    }
    if let Some(binding) = binding
        && scope.get(binding) != Some(&required_sort)
    {
        return Err(L::error(ValidationError::CellFrameBindingMismatch(
            binding.clone(),
        )));
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "The ordered rule checks must preserve the first reported failure."
)]
pub(crate) fn validate_rule<L: Validation>(
    sentence: &L::Rule,
    configuration: Option<&FixedConfiguration<L::Sort, L::Cell, IrTerm<L>>>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    functional_productions: &BTreeSet<L::Declaration>,
    alias_productions: &BTreeSet<L::Declaration>,
    desugar_productions: &BTreeSet<L::Declaration>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let rule = L::rule_view(sentence);
    let claim = match (rule.kind, rule.claim) {
        (SentenceKind::Claim, Some(claim)) => Some(claim),
        (SentenceKind::Claim, None) | (_, Some(_)) => {
            return Err(L::error(ValidationError::InvalidClaimMetadata(
                rule.id.clone(),
            )));
        }
        (_, None) => None,
    };
    if rule.kind == SentenceKind::Claim {
        if rule.priority.is_some() || rule.simplification.is_some() {
            return Err(L::error(ValidationError::InvalidClaimMetadata(
                rule.id.clone(),
            )));
        }
        L::claim_label(sentence)?;
        if !matches!(rule.body, RuleBodyRef::Configuration { .. }) {
            return Err(L::error(ValidationError::ClaimBodyNotConfiguration(
                rule.id.clone(),
            )));
        }
    }
    L::rule_label_origin(sentence, nodes)?;
    if rule.kind == SentenceKind::Context
        && (rule.evaluation.is_none()
            || matches!(rule.body, RuleBodyRef::Term(body) if body.local_term().is_none()))
    {
        return Err(L::error(ValidationError::InvalidEvaluationStep(
            rule.id.clone(),
        )));
    }
    let scope = variable_scope::<L>(rule.variables, declarations)?;
    match rule.body {
        RuleBodyRef::Term(body) => {
            require_sort::<L>(declarations, body.sort())?;
            if let Some(local) = body.local_term() {
                // A single-body rule (KF-011): one transition whose
                // rewrites sit below the root, validated once as authored.
                // A context (KF-021) is its pattern, with at most one
                // rewrite, of its hole.
                if !matches!(rule.kind, SentenceKind::Transition | SentenceKind::Context)
                    || matches!(local.kind(), IrTermKind::Rewrite { .. })
                    || !local_rewrites_valid(local, false)
                {
                    return Err(L::error(ValidationError::InvalidLocalRewrite));
                }
                validate_term::<L>(
                    local,
                    &scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            } else {
                insert_node::<L>(nodes, body.origin().key())?;
                validate_term::<L>(
                    body.from(),
                    &scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
                validate_term::<L>(
                    body.to(),
                    &scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
            if !is_subsort::<L>(body.from().sort(), body.sort(), sort_parents)
                || !is_subsort::<L>(body.to().sort(), body.sort(), sort_parents)
            {
                return Err(L::error(ValidationError::RewriteSortMismatch));
            }
            let from = body.from();
            if rule.kind == SentenceKind::Equation {
                let IrTermKind::Application {
                    application: ApplicationRef::Declared(production),
                    ..
                } = from.kind()
                else {
                    return Err(L::error(ValidationError::InvalidEquationRoot(
                        rule.id.clone(),
                    )));
                };
                if !functional_productions.contains(production) {
                    return Err(L::error(ValidationError::InvalidEquationRoot(
                        rule.id.clone(),
                    )));
                }
            }
            if matches!(rule.kind, SentenceKind::Alias | SentenceKind::Desugar) {
                let IrTermKind::Application {
                    application: ApplicationRef::Declared(production),
                    ..
                } = from.kind()
                else {
                    return Err(L::error(ValidationError::InvalidAliasRoot(rule.id.clone())));
                };
                let heads = if rule.kind == SentenceKind::Alias {
                    alias_productions
                } else {
                    desugar_productions
                };
                if !heads.contains(production) {
                    return Err(L::error(ValidationError::InvalidAliasRoot(rule.id.clone())));
                }
            }
            if rule.kind == SentenceKind::Simplification {
                match from.kind() {
                    IrTermKind::Application {
                        application: ApplicationRef::Declared(production),
                        ..
                    } if functional_productions.contains(production) => {}
                    IrTermKind::Application {
                        application: ApplicationRef::Builtin(operation),
                        ..
                    } if operation.is_functional() => {}
                    IrTermKind::Application {
                        application:
                            ApplicationRef::Generated(
                                GeneratedOperation::TokenToString(_)
                                | GeneratedOperation::TokenFromString(_),
                            ),
                        ..
                    } => {}
                    // A collection's function (a lookup, an update, a size, a union) stands
                    // unevaluated as a declared function's application does; its unit, element
                    // and concatenation build the collection, a value, which no simplification
                    // rewrites.
                    IrTermKind::Map(operands) if !operands.operation().builds_collection() => {}
                    IrTermKind::List(operands) if !operands.operation().builds_collection() => {}
                    IrTermKind::Set(operands) if !operands.operation().builds_collection() => {}
                    _ => {
                        return Err(L::error(ValidationError::InvalidSimplificationRoot(
                            rule.id.clone(),
                        )));
                    }
                }
            }
        }
        RuleBodyRef::Predicate(body) => {
            validate_predicate_rewrite::<L>(
                &rule,
                body,
                &scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?;
        }
        RuleBodyRef::Configuration { body, .. } => {
            let configuration = configuration.ok_or_else(|| {
                L::error(ValidationError::ConfigurationRuleWithoutFixedConfiguration(
                    rule.id.clone(),
                ))
            })?;
            if body.configuration() != configuration.id() {
                return Err(L::error(ValidationError::ConfigurationRuleTargetMismatch(
                    rule.id.clone(),
                )));
            }
            validate_configuration_rewrite::<L>(
                body,
                configuration,
                &scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?;
        }
    }
    if rule.kind == SentenceKind::Simplification {
        let Some(simplification) = rule.simplification else {
            return Err(L::error(ValidationError::InvalidSimplificationMetadata(
                rule.id.clone(),
            )));
        };
        insert_node::<L>(nodes, simplification.origin().key())?;
        if let Some(priority) = simplification.priority() {
            insert_node::<L>(nodes, priority.origin().key())?;
        }
    } else if rule.simplification.is_some() {
        return Err(L::error(ValidationError::InvalidSimplificationMetadata(
            rule.id.clone(),
        )));
    }
    if let Some(restriction) = rule.restriction {
        validate_restriction::<L>(&rule, restriction, nodes)?;
    }
    if let Some(unbound) = rule.unbound_variables {
        validate_unbound_variables::<L>(&rule, unbound, nodes)?;
    }
    if let Some(step) = rule.evaluation {
        validate_evaluation_step::<L>(&rule, step, &scope, declarations, nodes)?;
    }
    if let Some(context) = rule.function_context {
        validate_function_context::<L>(
            &rule,
            context,
            configuration,
            &scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
    }
    if let Some(priority) = rule.priority {
        // An `owise` priority has the one value `owise` ranks at.
        if !matches!(rule.kind, SentenceKind::Equation | SentenceKind::Transition)
            || (priority.owise && priority.value != krs_ir::DescriptorRulePriority::OWISE)
        {
            return Err(L::error(ValidationError::InvalidRulePriority(
                rule.id.clone(),
            )));
        }
        insert_node::<L>(nodes, priority.origin().key())?;
    }
    if let Some(condition) = rule.requires {
        if matches!(rule.kind, SentenceKind::Alias | SentenceKind::Desugar) {
            return Err(L::error(ValidationError::AliasCondition));
        }
        // A predicate condition is a claim's or a simplification's (KF-039).
        if matches!(condition, IrCondition::Predicate(_))
            && !matches!(
                rule.kind,
                SentenceKind::Claim | SentenceKind::Simplification
            )
        {
            return Err(L::error(ValidationError::InvalidMlPredicate));
        }
        validate_condition::<L>(
            condition,
            &scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
    }
    if let Some(claim) = claim {
        validate_claim::<L>(sentence, claim, &scope, declarations, nodes)?;
    }
    reject_pattern_as_outside_patterns::<L>(&rule)?;
    validate_existentials::<L>(
        sentence,
        &scope,
        declarations,
        signatures,
        sort_parents,
        cell_ids,
        nodes,
    )?;
    let mut used = BTreeSet::new();
    match rule.body {
        RuleBodyRef::Term(body) => {
            collect_term_variables::<L>(body.from(), &mut used);
            collect_term_variables::<L>(body.to(), &mut used);
        }
        RuleBodyRef::Predicate(body) => {
            collect_predicate_variables::<L>(body.lhs(), &mut used);
            collect_predicate_variables::<L>(body.rhs(), &mut used);
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                for term in part.terms() {
                    collect_term_variables::<L>(term, &mut used);
                }
                if let Some(binding) = part.frame().and_then(CellContentFrame::binding) {
                    used.insert(binding.clone());
                }
            }
        }
    }
    if let Some(condition) = rule.requires {
        collect_condition_variables::<L>(condition, &mut used);
    }
    if let Some(ensures) = rule.ensures {
        collect_condition_variables::<L>(ensures, &mut used);
    }
    if let Some(context) = rule.function_context {
        for cell in context.cells().cells() {
            collect_term_variables::<L>(cell.pattern(), &mut used);
            if let Some(binding) = cell.frame().binding() {
                used.insert(binding.clone());
            }
        }
    }
    if used != scope.keys().cloned().collect() {
        return Err(L::error(ValidationError::VariableClosure));
    }
    Ok(())
}

/// Checks an equation's function context (KF-025): only on a term-shaped
/// equation, over the fixed configuration, its cells declared, its terms
/// valid pre-patterns, and its frames typed like a context alias's.
#[expect(
    clippy::too_many_arguments,
    reason = "The context is validated against the same tables as the rule body."
)]
fn validate_function_context<L: Validation>(
    rule: &RuleView<'_, L>,
    context: &crate::IrFunctionContext<L>,
    configuration: Option<&FixedConfiguration<L::Sort, L::Cell, IrTerm<L>>>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let invalid = || L::error(ValidationError::InvalidFunctionContext(rule.id.clone()));
    if rule.kind != SentenceKind::Equation || !matches!(rule.body, RuleBodyRef::Term(_)) {
        return Err(invalid());
    }
    let configuration = configuration.ok_or_else(invalid)?;
    if context.cells().configuration() != configuration.id() {
        return Err(invalid());
    }
    let leaf_sorts = configuration_leaf_sorts::<L>(configuration)?;
    insert_node::<L>(nodes, context.origin().key())?;
    insert_node::<L>(nodes, context.cells().origin().key())?;
    for cell in context.cells().cells() {
        L::require_cell(declarations, cell_ids, cell.cell())?;
        insert_node::<L>(nodes, cell.origin().key())?;
        validate_term::<L>(
            cell.pattern(),
            scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
        let (origin, binding, required_sort) = match cell.frame() {
            CellContentFrame::Exact => continue,
            CellContentFrame::KSequenceTail { origin, binding } => (
                origin,
                binding.as_ref(),
                L::builtin_sort(BuiltinSort::KSequence),
            ),
            CellContentFrame::MapRemainder { origin, binding } => {
                (origin, binding.as_ref(), L::builtin_sort(BuiltinSort::Map))
            }
            CellContentFrame::ListRemainder { origin } => {
                (origin, None, L::builtin_sort(BuiltinSort::List))
            }
            // A function context only reads its cells.
            CellContentFrame::MovedMapRemainder { .. } => {
                return Err(L::error(ValidationError::InvalidCellFraming));
            }
        };
        insert_node::<L>(nodes, origin.key())?;
        if leaf_sorts.get(cell.cell()) != Some(&required_sort) {
            return Err(L::error(ValidationError::CellFrameSortMismatch));
        }
        if let Some(binding) = binding
            && scope.get(binding) != Some(&required_sort)
        {
            return Err(L::error(ValidationError::CellFrameBindingMismatch(
                binding.clone(),
            )));
        }
    }
    Ok(())
}

pub(crate) fn validate_claim<L: Validation>(
    sentence: &L::Rule,
    claim: &IrClaim<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let rule = L::rule_view(sentence);
    insert_node::<L>(nodes, claim.modality_origin().key())?;
    if let Some(origin) = claim.circularity_origin() {
        insert_node::<L>(nodes, origin.key())?;
    }
    if let Some(origin) = claim.trusted_origin() {
        insert_node::<L>(nodes, origin.key())?;
    }
    if !matches!(rule.body, RuleBodyRef::Configuration { .. }) {
        return Err(L::error(ValidationError::ClaimBodyNotConfiguration(
            rule.id.clone(),
        )));
    }
    let mut binder_ids = BTreeSet::new();
    for binder in claim.universals().iter().chain(rule.existentials) {
        if !binder_ids.insert(binder.id().clone()) || scope.get(binder.id()) != Some(binder.sort())
        {
            return Err(L::error(ValidationError::InvalidClaimBinder(
                binder.id().clone(),
            )));
        }
    }
    for binder in claim.universals() {
        require_sort::<L>(declarations, binder.sort())?;
        insert_node::<L>(nodes, binder.origin().key())?;
        insert_node::<L>(nodes, binder.name_origin().key())?;
        insert_node::<L>(nodes, binder.sort_origin().key())?;
    }
    Ok(())
}

/// Checks the `concrete`, `symbolic`, and `smt_lemma` keys (KF-043): only on a
/// term-shaped equation or simplification, with at least one key, each listed
/// binder a variable of the left-hand side, listed once per key.
fn validate_restriction<L: Validation>(
    rule: &RuleView<'_, L>,
    restriction: &crate::IrMatchRestriction,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let invalid = || L::error(ValidationError::InvalidMatchRestriction(rule.id.clone()));
    let RuleBodyRef::Term(body) = rule.body else {
        return Err(invalid());
    };
    if !matches!(
        rule.kind,
        SentenceKind::Equation | SentenceKind::Simplification
    ) || restriction.is_empty()
    {
        return Err(invalid());
    }
    let mut left = BTreeSet::new();
    collect_term_variables::<L>(body.from(), &mut left);
    for key in restriction
        .concrete()
        .into_iter()
        .chain(restriction.symbolic())
    {
        let mut listed = BTreeSet::new();
        for variable in key.variables() {
            if !left.contains(variable.id()) || !listed.insert(variable.id()) {
                return Err(invalid());
            }
        }
    }
    for origin in restriction.origins() {
        insert_node::<L>(nodes, origin.key())?;
    }
    Ok(())
}

/// Checks `unbound_variables` (KF-046): only on a term-shaped desugar clause,
/// with at least one entry, each named entry a distinct variable of the
/// right-hand side that the left-hand side does not bind, and `_` at most once.
fn validate_unbound_variables<L: Validation>(
    rule: &RuleView<'_, L>,
    unbound: &crate::IrUnboundVariables,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let invalid = || L::error(ValidationError::InvalidUnboundVariables(rule.id.clone()));
    let RuleBodyRef::Term(body) = rule.body else {
        return Err(invalid());
    };
    if rule.kind != SentenceKind::Desugar || unbound.variables().is_empty() {
        return Err(invalid());
    }
    let mut left = BTreeSet::new();
    collect_term_variables::<L>(body.from(), &mut left);
    let mut right = BTreeSet::new();
    collect_term_variables::<L>(body.to(), &mut right);
    let mut listed = BTreeSet::new();
    let mut wildcard = false;
    for variable in unbound.variables() {
        match variable.id() {
            None if !wildcard => wildcard = true,
            Some(id) if !left.contains(id) && right.contains(id) && listed.insert(id) => {}
            _ => return Err(invalid()),
        }
    }
    for origin in unbound.origins() {
        insert_node::<L>(nodes, origin.key())?;
    }
    Ok(())
}

/// Checks the `heat` or `cool` key of a transition (KF-014): the rule has no
/// priority, anywhere marker, or fresh binders, and its hole is a declared
/// variable of the left-hand side.
fn validate_evaluation_step<L: Validation>(
    rule: &RuleView<'_, L>,
    step: &crate::IrEvaluationStep<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let invalid = || L::error(ValidationError::InvalidEvaluationStep(rule.id.clone()));
    // A context's step (KF-021) belongs to a context, a heat or cool key to
    // a transition.
    let kind_matches = if step.kind() == krs_ir::EvaluationKind::Context {
        rule.kind == SentenceKind::Context
    } else {
        rule.kind == SentenceKind::Transition
    };
    if !kind_matches
        || rule.priority.is_some()
        || rule.anywhere
        || !rule.fresh.is_empty()
        || !scope.contains_key(step.hole())
    {
        return Err(invalid());
    }
    let mut left = BTreeSet::new();
    match rule.body {
        RuleBodyRef::Term(body) => collect_term_variables::<L>(body.from(), &mut left),
        RuleBodyRef::Configuration { body, .. } => {
            for term in body.parts().iter().filter_map(ClausePart::pre_term) {
                collect_term_variables::<L>(term, &mut left);
            }
        }
        // A predicate simplification (KF-039) is never a transition.
        RuleBodyRef::Predicate(_) => return Err(invalid()),
    }
    if !left.contains(step.hole()) {
        return Err(invalid());
    }
    insert_node::<L>(nodes, step.origin().key())?;
    insert_node::<L>(nodes, step.hole_origin().key())?;
    if let Some(result) = step.result() {
        require_sort::<L>(declarations, result.sort())?;
        insert_node::<L>(nodes, result.origin().key())?;
    }
    Ok(())
}

/// Checks the result-scoped existential and fresh binders and the `ensures`
/// condition of a transition or claim (fresh binders: transitions only): each binder is declared once with its scope sort, never
/// occurs in the left-hand side or `requires`, and occurs in the right-hand side
/// or `ensures`.
pub(crate) fn validate_existentials<L: Validation>(
    sentence: &L::Rule,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let rule = L::rule_view(sentence);
    if rule.existentials.is_empty() && rule.ensures.is_none() && rule.fresh.is_empty() {
        return Ok(());
    }
    if (!rule.existentials.is_empty() || rule.ensures.is_some())
        && !matches!(rule.kind, SentenceKind::Transition | SentenceKind::Claim)
    {
        return Err(L::error(ValidationError::InvalidRuleExistentials(
            rule.id.clone(),
        )));
    }
    if !rule.fresh.is_empty() && (rule.kind != SentenceKind::Transition || rule.anywhere) {
        return Err(L::error(ValidationError::InvalidRuleFresh(rule.id.clone())));
    }
    let mut binder_ids = BTreeSet::new();
    for binder in rule.existentials.iter().chain(rule.fresh) {
        if !binder_ids.insert(binder.id().clone()) || scope.get(binder.id()) != Some(binder.sort())
        {
            return Err(L::error(ValidationError::InvalidClaimBinder(
                binder.id().clone(),
            )));
        }
        require_sort::<L>(declarations, binder.sort())?;
        insert_node::<L>(nodes, binder.origin().key())?;
        insert_node::<L>(nodes, binder.name_origin().key())?;
        insert_node::<L>(nodes, binder.sort_origin().key())?;
    }

    let mut left_uses = BTreeSet::new();
    let mut right_uses = BTreeSet::new();
    match rule.body {
        RuleBodyRef::Term(body) => {
            collect_term_variables::<L>(body.from(), &mut left_uses);
            collect_term_variables::<L>(body.to(), &mut right_uses);
        }
        RuleBodyRef::Predicate(body) => {
            collect_predicate_variables::<L>(body.lhs(), &mut left_uses);
            collect_predicate_variables::<L>(body.rhs(), &mut right_uses);
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                // A single-body clause (KF-011) is read through its images: its
                // rewrites' right sides write the after-state.
                if let ClausePart::Matched {
                    before,
                    after: PartPost::Local,
                    ..
                } = part
                {
                    collect_term_variables::<L>(&before.pre_pattern(), &mut left_uses);
                    collect_term_variables::<L>(&before.post_term(), &mut right_uses);
                } else {
                    if let Some(term) = part.pre_term() {
                        collect_term_variables::<L>(term, &mut left_uses);
                    }
                    if let Some(term) = part.post_term() {
                        collect_term_variables::<L>(term, &mut right_uses);
                    }
                }
                if let Some(binding) = part.frame().and_then(CellContentFrame::binding) {
                    left_uses.insert(binding.clone());
                }
            }
        }
    }
    if let Some(requires) = rule.requires {
        collect_condition_variables::<L>(requires, &mut left_uses);
    }
    if let Some(ensures) = rule.ensures {
        // A predicate postcondition is a claim's (KF-039).
        if matches!(ensures, IrCondition::Predicate(_)) && rule.kind != SentenceKind::Claim {
            return Err(L::error(ValidationError::InvalidMlPredicate));
        }
        validate_condition::<L>(
            ensures,
            scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
        collect_condition_variables::<L>(ensures, &mut right_uses);
    }
    for binder in rule.existentials {
        if left_uses.contains(binder.id()) {
            return Err(L::error(ValidationError::ExistentialScopeViolation(
                binder.id().clone(),
            )));
        }
        if !right_uses.contains(binder.id()) {
            return Err(L::error(ValidationError::UnusedExistential(
                binder.id().clone(),
            )));
        }
    }
    for binder in rule.fresh {
        if left_uses.contains(binder.id()) || !right_uses.contains(binder.id()) {
            return Err(L::error(ValidationError::FreshScopeViolation(
                binder.id().clone(),
            )));
        }
    }
    Ok(())
}

/// Semantic cell membership must be checked after existing term and sentence checks succeed.
pub(crate) fn validate_term_cell_references<L: Validation>(
    term: &IrTerm<L>,
    declarations: &Declarations<L>,
    cell_ids: &BTreeSet<L::Cell>,
) -> Result<(), L::Error> {
    if let Some(cell) = L::cell_identity_sort(term.sort()) {
        L::require_cell(declarations, cell_ids, cell)?;
    }
    let children = match term.kind() {
        IrTermKind::Cell { cell, children } => {
            L::require_cell(declarations, cell_ids, cell)?;
            children
        }
        IrTermKind::Application { arguments, .. } => arguments,
        IrTermKind::KSequence { items, .. } => items,
        IrTermKind::Map(operands) => {
            for operand in operands.operands() {
                validate_term_cell_references::<L>(operand, declarations, cell_ids)?;
            }
            return Ok(());
        }
        IrTermKind::List(operands) => {
            for operand in operands.operands() {
                validate_term_cell_references::<L>(operand, declarations, cell_ids)?;
            }
            return Ok(());
        }
        IrTermKind::Set(operands) => {
            for operand in operands.operands() {
                validate_term_cell_references::<L>(operand, declarations, cell_ids)?;
            }
            return Ok(());
        }
        IrTermKind::Rewrite { from, to } => {
            validate_term_cell_references::<L>(from, declarations, cell_ids)?;
            return validate_term_cell_references::<L>(to, declarations, cell_ids);
        }
        IrTermKind::As { pattern, .. } => {
            return validate_term_cell_references::<L>(pattern, declarations, cell_ids);
        }
        IrTermKind::Or { alternatives } => {
            for alternative in alternatives {
                validate_term_cell_references::<L>(alternative, declarations, cell_ids)?;
            }
            return Ok(());
        }
        IrTermKind::Matches {
            subject, pattern, ..
        } => {
            validate_term_cell_references::<L>(subject, declarations, cell_ids)?;
            return validate_term_cell_references::<L>(pattern, declarations, cell_ids);
        }
        IrTermKind::Let {
            pattern,
            value,
            body,
            ..
        } => {
            validate_term_cell_references::<L>(pattern, declarations, cell_ids)?;
            validate_term_cell_references::<L>(value, declarations, cell_ids)?;
            return validate_term_cell_references::<L>(body, declarations, cell_ids);
        }
        IrTermKind::Variable { .. } | IrTermKind::Token { .. } => return Ok(()),
    };
    for child in children {
        validate_term_cell_references::<L>(child, declarations, cell_ids)?;
    }
    Ok(())
}

pub(crate) fn validate_initializer_cell_references<L: Validation>(
    initializer: &[FixedInitializerCell<L::Cell, IrTerm<L>>],
    declarations: &Declarations<L>,
    cell_ids: &BTreeSet<L::Cell>,
) -> Result<(), L::Error> {
    for cell in initializer {
        match cell.content() {
            FixedInitializerContent::Term { term } => {
                validate_term_cell_references::<L>(term, declarations, cell_ids)?;
            }
            FixedInitializerContent::Children { children } => {
                validate_initializer_cell_references::<L>(children, declarations, cell_ids)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_rule_cell_references<L: Validation>(
    sentence: &L::Rule,
    declarations: &Declarations<L>,
    cell_ids: &BTreeSet<L::Cell>,
) -> Result<(), L::Error> {
    let rule = L::rule_view(sentence);
    match rule.body {
        RuleBodyRef::Term(body) => {
            validate_term_cell_references::<L>(body.from(), declarations, cell_ids)?;
            validate_term_cell_references::<L>(body.to(), declarations, cell_ids)?;
        }
        RuleBodyRef::Predicate(body) => {
            for term in body.lhs().terms().into_iter().chain(body.rhs().terms()) {
                validate_term_cell_references::<L>(term, declarations, cell_ids)?;
            }
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                for term in part.terms() {
                    validate_term_cell_references::<L>(term, declarations, cell_ids)?;
                }
            }
        }
    }
    for condition in rule.requires.into_iter().chain(rule.ensures) {
        for term in condition.terms() {
            validate_term_cell_references::<L>(term, declarations, cell_ids)?;
        }
    }
    Ok(())
}

pub(crate) fn collect_term_variables<L: Validation>(
    term: &IrTerm<L>,
    used: &mut BTreeSet<SemanticId>,
) {
    match term.kind() {
        IrTermKind::Variable { variable } => {
            used.insert(variable.clone());
        }
        IrTermKind::Application { arguments, .. } => {
            for argument in arguments {
                collect_term_variables::<L>(argument, used);
            }
        }
        IrTermKind::Map(operands) => {
            for operand in operands.operands() {
                collect_term_variables::<L>(operand, used);
            }
        }
        IrTermKind::List(operands) => {
            for operand in operands.operands() {
                collect_term_variables::<L>(operand, used);
            }
        }
        IrTermKind::Set(operands) => {
            for operand in operands.operands() {
                collect_term_variables::<L>(operand, used);
            }
        }
        IrTermKind::KSequence { items, .. } => {
            for item in items {
                collect_term_variables::<L>(item, used);
            }
        }
        IrTermKind::Rewrite { from, to } => {
            collect_term_variables::<L>(from, used);
            collect_term_variables::<L>(to, used);
        }
        IrTermKind::As { alias, pattern } => {
            used.insert(alias.clone());
            collect_term_variables::<L>(pattern, used);
        }
        IrTermKind::Or { alternatives } => {
            for alternative in alternatives {
                collect_term_variables::<L>(alternative, used);
            }
        }
        IrTermKind::Matches {
            subject, pattern, ..
        } => {
            collect_term_variables::<L>(subject, used);
            collect_term_variables::<L>(pattern, used);
        }
        IrTermKind::Let {
            pattern,
            value,
            body,
            ..
        } => {
            collect_term_variables::<L>(pattern, used);
            collect_term_variables::<L>(value, used);
            collect_term_variables::<L>(body, used);
        }
        IrTermKind::Cell { children, .. } => {
            for child in children {
                collect_term_variables::<L>(child, used);
            }
        }
        IrTermKind::Token { .. } => {}
    }
}

/// Whether a collection term's result and operand sorts satisfy its catalog row.
/// Operand sorts repeat per entry, which only `MapOperation::Item` has more than one of.
fn collection_signature_holds<'a, L: Validation + 'a>(
    result: &L::Sort,
    spec: &CollectionOperationSpec,
    operands: impl Iterator<Item = &'a IrTerm<L>>,
) -> bool {
    let result_holds = match spec.result_sort {
        CollectionResultSort::Builtin(sort) => *result == L::builtin_sort(sort),
        CollectionResultSort::Projected => true,
    };
    result_holds
        && operands
            .zip(spec.operand_sorts.iter().cycle())
            .all(|(operand, sort)| match sort {
                CollectionOperandSort::Builtin(sort) => *operand.sort() == L::builtin_sort(*sort),
                CollectionOperandSort::Element => true,
            })
}

/// Validates `term` and its subterms; a failure lists the terms that enclose it
/// ([`crate::failure_site`]).
pub(crate) fn validate_term<L: Validation>(
    term: &IrTerm<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    let mark = crate::failure_site::enter();
    let result = validate_term_node(
        term,
        scope,
        declarations,
        signatures,
        sort_parents,
        cell_ids,
        nodes,
    );
    crate::failure_site::leave(mark, result.is_err(), term.origin());
    result
}

#[expect(
    clippy::too_many_lines,
    reason = "The closed shape checks must preserve the first reported failure."
)]
fn validate_term_node<L: Validation>(
    term: &IrTerm<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    insert_node::<L>(nodes, term.origin().key())?;
    require_sort::<L>(declarations, term.sort())?;
    if L::CHECK_CELL_REFERENCES_DURING_TERM_VALIDATION
        && let Some(cell) = L::cell_identity_sort(term.sort())
    {
        L::require_cell(declarations, cell_ids, cell)?;
    }
    if L::parameter_name(term.sort()).is_some() {
        return Err(L::error(ValidationError::ParameterSortInTerm));
    }
    match term.kind() {
        IrTermKind::Variable { variable } => match scope.get(variable) {
            None => {
                return Err(L::error(ValidationError::DanglingVariable(
                    variable.clone(),
                )));
            }
            Some(sort) if sort != term.sort() => {
                return Err(L::error(ValidationError::VariableSortMismatch(
                    variable.clone(),
                )));
            }
            Some(_) => {}
        },
        IrTermKind::Application {
            application,
            arguments,
            instance,
            head_instance_fixed,
        } => {
            let holds = match application {
                ApplicationRef::Declared(production) => {
                    let (result_sort, parameters, argument_sorts) =
                        L::application_signature(declarations, signatures, production)?;
                    // A parametric application carries one resolved sort per
                    // parameter, and its signature is read at that instance
                    // (KF-027); no other application has an instance.
                    let instantiate = |sort: &L::Sort| {
                        L::parameter_name(sort)
                            .and_then(|name| parameters.iter().position(|p| p == name))
                            .and_then(|index| instance.get(index))
                            .unwrap_or(sort)
                            .clone()
                    };
                    let result_sort = instantiate(&result_sort);
                    let argument_sorts = argument_sorts.iter().map(instantiate).collect::<Vec<_>>();
                    instance.len() == parameters.len()
                        && (!*head_instance_fixed || !parameters.is_empty())
                        && instance
                            .iter()
                            .all(|sort| L::parameter_name(sort).is_none())
                        && argument_sorts
                            .iter()
                            .all(|sort| L::parameter_name(sort).is_none())
                        && *term.sort() == result_sort
                        && arguments.len() == argument_sorts.len()
                        && arguments
                            .iter()
                            .zip(&argument_sorts)
                            .all(|(argument, sort)| {
                                is_subsort::<L>(argument.sort(), sort, sort_parents)
                            })
                }
                ApplicationRef::Builtin(operation) => {
                    instance.is_empty()
                        && !*head_instance_fixed
                        && builtin_application_holds::<L>(
                            *operation,
                            term.sort(),
                            arguments,
                            sort_parents,
                        )
                }
                ApplicationRef::Generated(operation) => {
                    require_sort::<L>(declarations, operation.sort())?;
                    instance.is_empty()
                        && !*head_instance_fixed
                        && arguments.len() == 1
                        && match operation {
                            GeneratedOperation::SortPredicate(_) => {
                                *term.sort() == L::builtin_sort(BuiltinSort::Bool)
                            }
                            GeneratedOperation::SortProjection(sort) => term.sort() == sort,
                            GeneratedOperation::TokenToString(sort) => {
                                L::valid_generated_token_sort(sort)
                                    && *term.sort() == L::builtin_sort(BuiltinSort::String)
                                    && arguments[0].sort() == sort
                                    && !has_strict_subsort(sort, sort_parents)
                            }
                            GeneratedOperation::TokenFromString(sort) => {
                                L::valid_generated_token_sort(sort)
                                    && term.sort() == sort
                                    && *arguments[0].sort() == L::builtin_sort(BuiltinSort::String)
                            }
                        }
                }
            };
            if !holds {
                return match application {
                    ApplicationRef::Declared(production) => Err(L::error(
                        ValidationError::ApplicationSignature(production.clone()),
                    )),
                    ApplicationRef::Builtin(operation) => Err(L::error(
                        ValidationError::BuiltinApplicationSignature(*operation),
                    )),
                    ApplicationRef::Generated(_) => {
                        Err(L::error(ValidationError::GeneratedApplicationSignature))
                    }
                };
            }
            for argument in arguments {
                validate_term::<L>(
                    argument,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::Token { value } => {
            if value.is_empty() {
                return Err(L::error(ValidationError::EmptyText(
                    krs_ir::IrField::TokenValue,
                )));
            }
        }
        IrTermKind::KSequence { item_sort, items } => {
            require_sort::<L>(declarations, item_sort)?;
            if *term.sort() != L::builtin_sort(BuiltinSort::KSequence) {
                return Err(L::error(ValidationError::SequenceSortMismatch));
            }
            for item in items {
                validate_term::<L>(
                    item,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
                // K's `~>` takes `K` operands, so every item fits a sequence whose items are
                // `K`: a K-sorted item splices into it and any other item injects into `KItem`.
                if *item_sort != L::builtin_sort(BuiltinSort::KSequence)
                    && !is_subsort::<L>(item.sort(), item_sort, sort_parents)
                {
                    return Err(L::error(ValidationError::SequenceItemSortMismatch));
                }
            }
        }
        IrTermKind::Map(operands) => {
            if !collection_signature_holds::<L>(
                term.sort(),
                operands.operation().spec(),
                operands.operands(),
            ) {
                return Err(L::error(ValidationError::MapOperationSignature(
                    operands.operation(),
                )));
            }
            if let MapOperands::ItemsWithRest { rest, .. } = &**operands
                && *rest.sort() != L::builtin_sort(BuiltinSort::Map)
            {
                return Err(L::error(ValidationError::InvalidMapRest));
            }
            for operand in operands.operands() {
                validate_term::<L>(
                    operand,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::List(operands) => {
            if !collection_signature_holds::<L>(
                term.sort(),
                operands.operation().spec(),
                operands.operands(),
            ) {
                return Err(L::error(ValidationError::ListOperationSignature(
                    operands.operation(),
                )));
            }
            for operand in operands.operands() {
                validate_term::<L>(
                    operand,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::Set(operands) => {
            if !collection_signature_holds::<L>(
                term.sort(),
                operands.operation().spec(),
                operands.operands(),
            ) {
                return Err(L::error(ValidationError::SetOperationSignature(
                    operands.operation(),
                )));
            }
            for operand in operands.operands() {
                validate_term::<L>(
                    operand,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::Cell { cell, children } => {
            if L::CHECK_CELL_REFERENCES_DURING_TERM_VALIDATION {
                L::require_cell(declarations, cell_ids, cell)?;
            }
            if children.is_empty() {
                return Err(L::error(ValidationError::InvalidCellFraming));
            }
            for child in children {
                validate_term::<L>(
                    child,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::Rewrite { from, to } => {
            validate_term::<L>(
                from,
                scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?;
            validate_term::<L>(
                to,
                scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?;
            // A K-sequence item that rewrites to `.K` keeps its own sort
            // (KF-011); the item is removed. Where `.K` stands elsewhere
            // ([`local_rewrites_valid`]) the rewrite has its sort.
            let removes_item = matches!(to.kind(), IrTermKind::KSequence { items, .. } if items.is_empty())
                && from.sort() == term.sort();
            if !is_subsort::<L>(from.sort(), term.sort(), sort_parents)
                || (!removes_item && !is_subsort::<L>(to.sort(), term.sort(), sort_parents))
            {
                return Err(L::error(ValidationError::RewriteSortMismatch));
            }
        }
        IrTermKind::As { alias, pattern } => {
            if scope.get(alias) != Some(term.sort())
                || !is_subsort::<L>(pattern.sort(), term.sort(), sort_parents)
            {
                return Err(L::error(ValidationError::PatternAsSortMismatch));
            }
            validate_term::<L>(
                pattern,
                scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?;
        }
        // What the alternatives bind is a fact of the match they belong to,
        // checked with it ([`validate_alternative_bindings`]).
        IrTermKind::Or { alternatives } => {
            for alternative in alternatives {
                if !is_subsort::<L>(alternative.sort(), term.sort(), sort_parents) {
                    return Err(L::error(ValidationError::PatternOrSortMismatch));
                }
                validate_term::<L>(
                    alternative,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::Matches {
            subject,
            pattern,
            binds,
        } => {
            // The pattern's named variables are exactly its local binders,
            // each listed once; wildcards are generated variables.
            let mut named = BTreeSet::new();
            collect_term_variables::<L>(pattern, &mut named);
            named.retain(|variable| variable.kind() != krs_ir::SemanticIdKind::Wildcard);
            let listed = binds.iter().cloned().collect::<BTreeSet<_>>();
            if *term.sort() != L::builtin_sort(BuiltinSort::Bool)
                || listed.len() != binds.len()
                || listed != named
                || contains_matches(pattern)
            {
                return Err(L::error(ValidationError::InvalidMatches));
            }
            // The pattern is a match of its own.
            validate_alternative_bindings::<L>(&[pattern])?;
            for term in [subject, pattern] {
                validate_term::<L>(
                    term,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
        IrTermKind::Let {
            pattern,
            value,
            body,
            binds,
        } => {
            // The pattern's named variables are exactly its local binders,
            // each listed once; wildcards are generated variables. A `let`
            // pattern neither aliases nor has alternatives (K's #let).
            let mut named = BTreeSet::new();
            collect_term_variables::<L>(pattern, &mut named);
            named.retain(|variable| variable.kind() != krs_ir::SemanticIdKind::Wildcard);
            let listed = binds.iter().cloned().collect::<BTreeSet<_>>();
            if term.sort() != body.sort()
                || listed.len() != binds.len()
                || listed != named
                || contains_matches(pattern)
                || contains_let(pattern)
                || contains_pattern_as(pattern)
                || contains_pattern_or(pattern)
            {
                return Err(L::error(ValidationError::InvalidLet));
            }
            for term in [pattern, value, body] {
                validate_term::<L>(
                    term,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
        }
    }
    Ok(())
}

/// Whether `term` contains a `let` block (KF-032), which is admitted only in
/// post-terms and conditions.
pub(crate) fn contains_let<L: IrLevel>(term: &IrTerm<L>) -> bool {
    match term.kind() {
        IrTermKind::Let { .. } => true,
        IrTermKind::Matches {
            subject, pattern, ..
        } => contains_let(subject) || contains_let(pattern),
        IrTermKind::As { pattern, .. } => contains_let(pattern),
        IrTermKind::Or { alternatives } => alternatives.iter().any(contains_let),
        IrTermKind::Variable { .. } | IrTermKind::Token { .. } => false,
        IrTermKind::Application { arguments, .. } => arguments.iter().any(contains_let),
        IrTermKind::KSequence { items, .. } => items.iter().any(contains_let),
        IrTermKind::Cell { children, .. } => children.iter().any(contains_let),
        IrTermKind::Map(operands) => operands.operands().any(contains_let),
        IrTermKind::List(operands) => operands.operands().any(contains_let),
        IrTermKind::Set(operands) => operands.operands().any(contains_let),
        IrTermKind::Rewrite { from, to } => contains_let(from) || contains_let(to),
    }
}

/// Whether `term` contains `k::matches!` (KF-031), which is admitted only in
/// post-terms and conditions.
pub(crate) fn contains_matches<L: IrLevel>(term: &IrTerm<L>) -> bool {
    match term.kind() {
        IrTermKind::Matches { .. } => true,
        IrTermKind::As { pattern, .. } => contains_matches(pattern),
        IrTermKind::Or { alternatives } => alternatives.iter().any(contains_matches),
        IrTermKind::Variable { .. } | IrTermKind::Token { .. } => false,
        IrTermKind::Application { arguments, .. } => arguments.iter().any(contains_matches),
        IrTermKind::KSequence { items, .. } => items.iter().any(contains_matches),
        IrTermKind::Cell { children, .. } => children.iter().any(contains_matches),
        IrTermKind::Map(operands) => operands.operands().any(contains_matches),
        IrTermKind::List(operands) => operands.operands().any(contains_matches),
        IrTermKind::Set(operands) => operands.operands().any(contains_matches),
        IrTermKind::Rewrite { from, to } => contains_matches(from) || contains_matches(to),
        IrTermKind::Let {
            pattern,
            value,
            body,
            ..
        } => contains_matches(pattern) || contains_matches(value) || contains_matches(body),
    }
}

/// Collects the binder of every `#Exists` in `predicate` and the local
/// binders of its terms into `binds`, and every variable its terms use
/// outside an `#Exists` that binds it into `outside` (KF-039).
fn collect_exists_binders<L: IrLevel>(
    predicate: &IrMlPredicate<L>,
    binds: &mut Vec<SemanticId>,
    outside: &mut BTreeSet<SemanticId>,
) {
    match predicate.kind() {
        IrMlKind::Top | IrMlKind::Bottom => {}
        IrMlKind::Not { operand } => collect_exists_binders(operand, binds, outside),
        IrMlKind::And { left, right }
        | IrMlKind::Or { left, right }
        | IrMlKind::Implies { left, right } => {
            collect_exists_binders(left, binds, outside);
            collect_exists_binders(right, binds, outside);
        }
        IrMlKind::Equals { left, right, .. } => {
            collect_local_binders(left, binds, outside);
            collect_local_binders(right, binds, outside);
        }
        IrMlKind::Ceil { term, .. } => collect_local_binders(term, binds, outside),
        IrMlKind::Exists { binder, body } => {
            binds.push(binder.id().clone());
            let mut inside = BTreeSet::new();
            collect_exists_binders(body, binds, &mut inside);
            outside.extend(
                inside
                    .into_iter()
                    .filter(|variable| variable != binder.id()),
            );
        }
    }
}

/// The terms of a rule's predicates (KF-039): its predicate rewrite's and
/// its predicate conditions'.
fn predicate_terms<'a, L: Validation>(rule: &RuleView<'a, L>) -> Vec<&'a IrTerm<L>> {
    let mut terms = match rule.body {
        RuleBodyRef::Predicate(body) => {
            let mut terms = body.lhs().terms();
            terms.extend(body.rhs().terms());
            terms
        }
        RuleBodyRef::Term(_) | RuleBodyRef::Configuration { .. } => Vec::new(),
    };
    for predicate in rule
        .requires
        .into_iter()
        .chain(rule.ensures)
        .filter_map(IrCondition::as_predicate)
    {
        terms.extend(predicate.terms());
    }
    terms
}

/// Collects every variable of `condition`: its terms' variables and its
/// `#Exists` binders (KF-039).
pub(crate) fn collect_condition_variables<L: Validation>(
    condition: &IrCondition<L>,
    used: &mut BTreeSet<SemanticId>,
) {
    match condition {
        IrCondition::Bool(condition) => collect_term_variables::<L>(condition.term(), used),
        IrCondition::Predicate(predicate) => collect_predicate_variables::<L>(predicate, used),
    }
}

/// Collects every variable of `predicate`: its terms' variables and its
/// `#Exists` binders (KF-039).
pub(crate) fn collect_predicate_variables<L: Validation>(
    predicate: &IrMlPredicate<L>,
    used: &mut BTreeSet<SemanticId>,
) {
    for term in predicate.terms() {
        collect_term_variables::<L>(term, used);
    }
    for binder in predicate.binders() {
        used.insert(binder.id().clone());
    }
}

/// Validates one condition (KF-039): a Bool term of sort Bool, or a
/// matching-logic predicate.
fn validate_condition<L: Validation>(
    condition: &IrCondition<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    match condition {
        IrCondition::Bool(condition) => {
            insert_node::<L>(nodes, condition.origin().key())?;
            validate_term::<L>(
                condition.term(),
                scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )?;
            if condition.term().sort() != &L::builtin_sort(BuiltinSort::Bool) {
                return Err(L::error(ValidationError::RuleConditionSortMismatch));
            }
            Ok(())
        }
        IrCondition::Predicate(predicate) => validate_predicate::<L>(
            predicate,
            scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        ),
    }
}

/// Validates a predicate simplification's body (KF-039): a simplification
/// whose left side is rooted at `#Equals` or `#Ceil`.
#[expect(
    clippy::too_many_arguments,
    reason = "The rewrite is validated against the same tables as any rule body."
)]
fn validate_predicate_rewrite<L: Validation>(
    rule: &RuleView<'_, L>,
    body: &IrPredicateRewrite<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    if rule.kind != SentenceKind::Simplification
        || !matches!(
            body.lhs().kind(),
            IrMlKind::Equals { .. } | IrMlKind::Ceil { .. }
        )
    {
        return Err(L::error(ValidationError::InvalidMlPredicate));
    }
    insert_node::<L>(nodes, body.origin().key())?;
    for predicate in [body.lhs(), body.rhs()] {
        validate_predicate::<L>(
            predicate,
            scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
    }
    Ok(())
}

/// Validates one matching-logic predicate (KF-039): every node's origin,
/// every operand at its node's operand sort, and every `#Exists` binder a
/// sentence variable of its declared sort.
fn validate_predicate<L: Validation>(
    predicate: &IrMlPredicate<L>,
    scope: &BTreeMap<SemanticId, L::Sort>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    insert_node::<L>(nodes, predicate.origin().key())?;
    let operand = |term: &IrTerm<L>,
                   operand_sort: &L::Sort,
                   nodes: &mut BTreeSet<SourceMapKey>|
     -> Result<(), L::Error> {
        validate_term::<L>(
            term,
            scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        )?;
        if !is_subsort::<L>(term.sort(), operand_sort, sort_parents) {
            return Err(L::error(ValidationError::InvalidMlPredicate));
        }
        Ok(())
    };
    match predicate.kind() {
        IrMlKind::Top | IrMlKind::Bottom => Ok(()),
        IrMlKind::Not { operand: inner } => validate_predicate::<L>(
            inner,
            scope,
            declarations,
            signatures,
            sort_parents,
            cell_ids,
            nodes,
        ),
        IrMlKind::And { left, right }
        | IrMlKind::Or { left, right }
        | IrMlKind::Implies { left, right } => {
            for inner in [left, right] {
                validate_predicate::<L>(
                    inner,
                    scope,
                    declarations,
                    signatures,
                    sort_parents,
                    cell_ids,
                    nodes,
                )?;
            }
            Ok(())
        }
        IrMlKind::Equals {
            operand_sort,
            left,
            right,
        } => {
            require_sort::<L>(declarations, operand_sort)?;
            operand(left, operand_sort, nodes)?;
            operand(right, operand_sort, nodes)
        }
        IrMlKind::Ceil { operand_sort, term } => {
            require_sort::<L>(declarations, operand_sort)?;
            operand(term, operand_sort, nodes)
        }
        IrMlKind::Exists { binder, body } => {
            if scope.get(binder.id()) != Some(binder.sort()) {
                return Err(L::error(ValidationError::InvalidClaimBinder(
                    binder.id().clone(),
                )));
            }
            require_sort::<L>(declarations, binder.sort())?;
            insert_node::<L>(nodes, binder.origin().key())?;
            insert_node::<L>(nodes, binder.name_origin().key())?;
            insert_node::<L>(nodes, binder.sort_origin().key())?;
            validate_predicate::<L>(
                body,
                scope,
                declarations,
                signatures,
                sort_parents,
                cell_ids,
                nodes,
            )
        }
    }
}

/// Collects the local binders of every `k::matches!` in `term` into `binds`
/// and every variable used outside a `k::matches!` pattern into `outside`.
fn collect_local_binders<L: IrLevel>(
    term: &IrTerm<L>,
    binds: &mut Vec<SemanticId>,
    outside: &mut BTreeSet<SemanticId>,
) {
    let mut each = |terms: &mut dyn Iterator<Item = &IrTerm<L>>| {
        for child in terms {
            collect_local_binders(child, binds, outside);
        }
    };
    match term.kind() {
        IrTermKind::Matches {
            subject,
            binds: local,
            ..
        } => {
            binds.extend(local.iter().cloned());
            collect_local_binders(subject, binds, outside);
        }
        IrTermKind::Variable { variable } => {
            outside.insert(variable.clone());
        }
        IrTermKind::Token { .. } => {}
        IrTermKind::As { alias, pattern } => {
            outside.insert(alias.clone());
            collect_local_binders(pattern, binds, outside);
        }
        IrTermKind::Or { alternatives } => each(&mut alternatives.iter()),
        IrTermKind::Application { arguments, .. } => each(&mut arguments.iter()),
        IrTermKind::KSequence { items, .. } => each(&mut items.iter()),
        IrTermKind::Cell { children, .. } => each(&mut children.iter()),
        IrTermKind::Map(operands) => each(&mut operands.operands()),
        IrTermKind::List(operands) => each(&mut operands.operands()),
        IrTermKind::Set(operands) => each(&mut operands.operands()),
        IrTermKind::Rewrite { from, to } => each(&mut [&**from, &**to].into_iter()),
        // The value is outside the pattern's scope; the let's own binders
        // occur only in its pattern and body.
        IrTermKind::Let {
            pattern,
            value,
            body,
            binds: local,
        } => {
            binds.extend(local.iter().cloned());
            collect_local_binders(value, binds, outside);
            let mut inside = BTreeSet::new();
            collect_local_binders(pattern, binds, &mut inside);
            collect_local_binders(body, binds, &mut inside);
            outside.extend(
                inside
                    .into_iter()
                    .filter(|variable| !local.contains(variable)),
            );
        }
    }
}

/// The first of `terms` in which `find` finds a node.
fn first_of<'t, L: IrLevel>(
    terms: impl IntoIterator<Item = &'t IrTerm<L>>,
    find: fn(&'t IrTerm<L>) -> Option<&'t IrTerm<L>>,
) -> Option<&'t IrTerm<L>> {
    terms.into_iter().find_map(find)
}

/// The first `alias @ pattern` of `term` in preorder, outside `k::matches!` patterns, where it is
/// admitted (KF-031); `alias @ pattern` is admitted only in pre-patterns (KF-029).
pub(crate) fn find_pattern_as<L: IrLevel>(term: &IrTerm<L>) -> Option<&IrTerm<L>> {
    match term.kind() {
        IrTermKind::As { .. } => Some(term),
        // A `k::matches!` pattern may alias (KF-031).
        IrTermKind::Matches { subject, .. } => find_pattern_as(subject),
        IrTermKind::Or { alternatives } => first_of(alternatives.iter(), find_pattern_as),
        IrTermKind::Variable { .. } | IrTermKind::Token { .. } => None,
        IrTermKind::Application { arguments, .. } => first_of(arguments.iter(), find_pattern_as),
        IrTermKind::KSequence { items, .. } => first_of(items.iter(), find_pattern_as),
        IrTermKind::Cell { children, .. } => first_of(children.iter(), find_pattern_as),
        IrTermKind::Map(operands) => first_of(operands.operands(), find_pattern_as),
        IrTermKind::List(operands) => first_of(operands.operands(), find_pattern_as),
        IrTermKind::Set(operands) => first_of(operands.operands(), find_pattern_as),
        IrTermKind::Rewrite { from, to } => find_pattern_as(from).or_else(|| find_pattern_as(to)),
        IrTermKind::Let {
            pattern,
            value,
            body,
            ..
        } => first_of([&**pattern, &**value, &**body], find_pattern_as),
    }
}

/// Whether `term` contains `alias @ pattern` outside `k::matches!` patterns.
pub(crate) fn contains_pattern_as<L: IrLevel>(term: &IrTerm<L>) -> bool {
    find_pattern_as(term).is_some()
}

/// The first `A | B` of `term` in preorder, outside `k::matches!` patterns, where it is admitted
/// (KF-031); `A | B` is admitted only in pre-patterns (KF-030).
pub(crate) fn find_pattern_or<L: IrLevel>(term: &IrTerm<L>) -> Option<&IrTerm<L>> {
    match term.kind() {
        IrTermKind::Or { .. } => Some(term),
        // A `k::matches!` pattern may have alternatives (KF-031).
        IrTermKind::Matches { subject, .. } => find_pattern_or(subject),
        IrTermKind::As { pattern, .. } => find_pattern_or(pattern),
        IrTermKind::Variable { .. } | IrTermKind::Token { .. } => None,
        IrTermKind::Application { arguments, .. } => first_of(arguments.iter(), find_pattern_or),
        IrTermKind::KSequence { items, .. } => first_of(items.iter(), find_pattern_or),
        IrTermKind::Cell { children, .. } => first_of(children.iter(), find_pattern_or),
        IrTermKind::Map(operands) => first_of(operands.operands(), find_pattern_or),
        IrTermKind::List(operands) => first_of(operands.operands(), find_pattern_or),
        IrTermKind::Set(operands) => first_of(operands.operands(), find_pattern_or),
        IrTermKind::Rewrite { from, to } => find_pattern_or(from).or_else(|| find_pattern_or(to)),
        IrTermKind::Let {
            pattern,
            value,
            body,
            ..
        } => first_of([&**pattern, &**value, &**body], find_pattern_or),
    }
}

/// Whether `term` contains `A | B` outside `k::matches!` patterns.
pub(crate) fn contains_pattern_or<L: IrLevel>(term: &IrTerm<L>) -> bool {
    find_pattern_or(term).is_some()
}

/// The first map whose items are joined with a rest (`(K |-> V) REST`) of `term` in preorder,
/// outside `k::matches!` and `let` patterns, where it is admitted as it is in a pre-pattern: the
/// rest is the map without the items' keys, which only a match finds, and juxtaposing maps is
/// defined only on disjoint ones, so no term a sentence builds holds it.
pub(crate) fn find_map_rest<L: IrLevel>(term: &IrTerm<L>) -> Option<&IrTerm<L>> {
    match term.kind() {
        IrTermKind::Map(operands) if matches!(**operands, MapOperands::ItemsWithRest { .. }) => {
            Some(term)
        }
        IrTermKind::Matches { subject, .. } => find_map_rest(subject),
        IrTermKind::Let { value, body, .. } => first_of([&**value, &**body], find_map_rest),
        IrTermKind::As { pattern, .. } => find_map_rest(pattern),
        IrTermKind::Or { alternatives } => first_of(alternatives.iter(), find_map_rest),
        IrTermKind::Variable { .. } | IrTermKind::Token { .. } => None,
        IrTermKind::Application { arguments, .. } => first_of(arguments.iter(), find_map_rest),
        IrTermKind::KSequence { items, .. } => first_of(items.iter(), find_map_rest),
        IrTermKind::Cell { children, .. } => first_of(children.iter(), find_map_rest),
        IrTermKind::Map(operands) => first_of(operands.operands(), find_map_rest),
        IrTermKind::List(operands) => first_of(operands.operands(), find_map_rest),
        IrTermKind::Set(operands) => first_of(operands.operands(), find_map_rest),
        IrTermKind::Rewrite { from, to } => find_map_rest(from).or_else(|| find_map_rest(to)),
    }
}

/// Whether the local rewrites of a single-body term are well placed
/// (KF-011): none inside another rewrite, and a right side `.K` (an empty K
/// sequence) only where K is admissible: on a whole K-sequence item, which it
/// removes, or where the rewrite has the sort of `.K` itself.
fn local_rewrites_valid<L: Validation>(term: &IrTerm<L>, item: bool) -> bool {
    match term.kind() {
        IrTermKind::Rewrite { from, to } => {
            let empty =
                matches!(to.kind(), IrTermKind::KSequence { items, .. } if items.is_empty());
            (!empty || item || to.sort() == term.sort())
                && !from.contains_rewrite()
                && !to.contains_rewrite()
        }
        IrTermKind::KSequence { items, .. } => {
            items.iter().all(|child| local_rewrites_valid(child, true))
        }
        _ => term
            .children()
            .into_iter()
            .all(|child| local_rewrites_valid(child, false)),
    }
}

/// Whether a two-sided rule body holds a local rewrite (KF-011), which only
/// a single-body clause may: a term rewrite's sides, or a predicate
/// rewrite's object terms.
fn body_contains_rewrite<L: Validation>(body: RuleBodyRef<'_, L>) -> bool {
    match body {
        RuleBodyRef::Term(body) => body.from().contains_rewrite() || body.to().contains_rewrite(),
        RuleBodyRef::Predicate(body) => body
            .lhs()
            .terms()
            .into_iter()
            .chain(body.rhs().terms())
            .any(IrTerm::contains_rewrite),
        RuleBodyRef::Configuration { .. } => false,
    }
}

/// Rejects `alias @ pattern` and `A | B` in a rule's post-terms and
/// conditions (outside `k::matches!` patterns), `k::matches!` in its
/// pre-patterns, and a `k::matches!` local binder that is listed twice or
/// occurs outside its pattern (BIND-1).
#[expect(
    clippy::too_many_lines,
    reason = "One walk visits every term position of every rule body shape, optional and collection clauses included."
)]
fn reject_pattern_as_outside_patterns<L: Validation>(
    rule: &RuleView<'_, L>,
) -> Result<(), L::Error> {
    let mut pre = Vec::new();
    let mut post = Vec::new();
    // A single-body clause (KF-011) is read through its images.
    let mut images = Vec::new();
    match rule.body {
        RuleBodyRef::Term(body) => {
            pre.push(body.from());
            post.push(body.to());
        }
        RuleBodyRef::Predicate(body) => {
            pre.extend(body.lhs().terms());
            post.extend(body.rhs().terms());
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                match part {
                    ClausePart::Matched {
                        before,
                        after: PartPost::Local,
                        ..
                    } => {
                        images.push((before.pre_pattern(), before.post_term()));
                    }
                    ClausePart::Matched {
                        before,
                        after: PartPost::Preserve | PartPost::Removed,
                        ..
                    } => pre.push(before),
                    ClausePart::Matched {
                        before,
                        after: PartPost::Replace(term),
                        ..
                    } => {
                        pre.push(before);
                        post.push(term);
                    }
                    ClausePart::Written { term, .. } => post.push(term),
                }
            }
        }
    }
    for (left, right) in &images {
        pre.push(left);
        post.push(right);
    }
    let conditions = rule
        .requires
        .into_iter()
        .chain(rule.ensures)
        .flat_map(IrCondition::terms)
        .collect::<Vec<_>>();
    if body_contains_rewrite(rule.body) || conditions.iter().any(|term| term.contains_rewrite()) {
        return Err(L::error(ValidationError::InvalidLocalRewrite));
    }
    post.extend(conditions);
    validate_alternative_bindings::<L>(&pre)?;
    if let Some(alias) = post.iter().copied().find_map(find_pattern_as) {
        crate::failure_site::report(alias.origin());
        return Err(L::error(ValidationError::InvalidPatternAs));
    }
    if let Some(alternatives) = post.iter().copied().find_map(find_pattern_or) {
        crate::failure_site::report(alternatives.origin());
        return Err(L::error(ValidationError::InvalidPatternOr));
    }
    if let Some(map) = post.iter().copied().find_map(find_map_rest) {
        crate::failure_site::report(map.origin());
        return Err(L::error(ValidationError::InvalidMapRest));
    }
    if pre.iter().copied().any(contains_matches) {
        return Err(L::error(ValidationError::InvalidMatches));
    }
    if pre.iter().copied().any(contains_let) {
        return Err(L::error(ValidationError::InvalidLet));
    }
    let mut binds = Vec::new();
    let mut outside = BTreeSet::new();
    // A predicate's terms are collected with its `#Exists` binders below.
    let predicate_terms = predicate_terms(rule);
    for term in pre.into_iter().chain(post) {
        if !predicate_terms
            .iter()
            .any(|candidate| std::ptr::eq(*candidate, term))
        {
            collect_local_binders(term, &mut binds, &mut outside);
        }
    }
    // An `#Exists` binder (KF-039) is a local binder of its body.
    let predicates = match rule.body {
        RuleBodyRef::Predicate(body) => vec![body.lhs(), body.rhs()],
        RuleBodyRef::Term(_) | RuleBodyRef::Configuration { .. } => Vec::new(),
    };
    let conditions = rule
        .requires
        .into_iter()
        .chain(rule.ensures)
        .filter_map(IrCondition::as_predicate);
    for predicate in predicates.into_iter().chain(conditions) {
        collect_exists_binders(predicate, &mut binds, &mut outside);
    }
    if let RuleBodyRef::Configuration { body, .. } = rule.body {
        for part in body.parts() {
            if let Some(binding) = part.frame().and_then(CellContentFrame::binding) {
                outside.insert(binding.clone());
            }
        }
    }
    let distinct = binds.iter().collect::<BTreeSet<_>>();
    if distinct.len() != binds.len() || distinct.iter().any(|bind| outside.contains(*bind)) {
        return Err(L::error(ValidationError::InvalidMatches));
    }
    Ok(())
}

/// Checks that the alternatives of each `A | B` of one match (a rule's
/// pre-patterns together, or one `k::matches!` pattern) bind the same fresh
/// named variables. The match is one pattern, and a variable it binds
/// outside the or-pattern, at a position every match through the
/// or-pattern passes, is one value in every alternative, which none binds:
/// nonlinear matching. Wildcards are distinct generated variables per
/// occurrence and bind nothing another alternative reads.
fn validate_alternative_bindings<L: Validation>(scope: &[&IrTerm<L>]) -> Result<(), L::Error> {
    let mut ors = Vec::new();
    for term in scope {
        match_or_patterns(term, &mut ors);
    }
    for or in ors {
        let IrTermKind::Or { alternatives } = or.kind() else {
            continue;
        };
        let mut outside = BTreeSet::new();
        for term in scope {
            surely_bound(*term, or, &mut outside);
        }
        let mut expected = None;
        for alternative in alternatives {
            let mut bound = BTreeSet::new();
            collect_term_variables::<L>(alternative, &mut bound);
            bound.retain(|variable| {
                matches!(
                    variable.kind(),
                    krs_ir::SemanticIdKind::Named | krs_ir::SemanticIdKind::Local { .. }
                ) && !outside.contains(variable)
            });
            match &expected {
                None => expected = Some(bound),
                Some(expected) if *expected != bound => {
                    crate::failure_site::report(or.origin());
                    return Err(L::error(ValidationError::InvalidPatternOr));
                }
                Some(_) => {}
            }
        }
    }
    Ok(())
}

/// The `A | B` nodes of one match, in preorder, those of a `k::matches!` or
/// `let` pattern, another match, left out.
fn match_or_patterns<'t, L: IrLevel>(term: &'t IrTerm<L>, output: &mut Vec<&'t IrTerm<L>>) {
    let below = match term.kind() {
        IrTermKind::Matches { subject, .. } => vec![&**subject],
        IrTermKind::Let { value, body, .. } => vec![&**value, &**body],
        IrTermKind::Or { .. } => {
            output.push(term);
            term.children()
        }
        _ => term.children(),
    };
    for child in below {
        match_or_patterns(child, output);
    }
}

/// Adds the variables every match of `term` binds outside `target`: at a
/// position no `A | B` encloses, in the alternative that holds `target`, or
/// in every alternative of another `A | B`. A test, a `let` block and a
/// rewrite's right side bind none.
fn surely_bound<L: IrLevel>(
    term: &IrTerm<L>,
    target: &IrTerm<L>,
    output: &mut BTreeSet<SemanticId>,
) {
    if std::ptr::eq(term, target) {
        return;
    }
    match term.kind() {
        IrTermKind::Variable { variable } => {
            output.insert(variable.clone());
        }
        IrTermKind::As { alias, pattern } => {
            output.insert(alias.clone());
            surely_bound(pattern, target, output);
        }
        IrTermKind::Or { alternatives } => {
            if let Some(holding) = alternatives
                .iter()
                .find(|alternative| holds(alternative, target))
            {
                surely_bound(holding, target, output);
                return;
            }
            let mut every: Option<BTreeSet<SemanticId>> = None;
            for alternative in alternatives {
                let mut bound = BTreeSet::new();
                surely_bound(alternative, target, &mut bound);
                every = Some(match every {
                    None => bound,
                    Some(every) => every.intersection(&bound).cloned().collect(),
                });
            }
            output.extend(every.unwrap_or_default());
        }
        IrTermKind::Rewrite { from, .. } => surely_bound(from, target, output),
        IrTermKind::Matches { .. } | IrTermKind::Let { .. } => {}
        _ => {
            for child in term.children() {
                surely_bound(child, target, output);
            }
        }
    }
}

/// Whether `target` is `term` or below it.
fn holds<L: IrLevel>(term: &IrTerm<L>, target: &IrTerm<L>) -> bool {
    std::ptr::eq(term, target)
        || term
            .children()
            .into_iter()
            .any(|child| holds(child, target))
}

/// Checks a syntactic-list cons production: `[head, separator, tail]` with
/// the separator item present exactly when the separator is nonempty, and
/// the tail of the list's own sort (KF-020).
fn valid_list_cons<L: Validation>(
    result_sort: &L::Sort,
    items: &[GrammarProductionItem<L::Sort>],
    separator: &str,
) -> bool {
    let tail_is_list = |item: &GrammarProductionItem<L::Sort>| matches!(item.kind(), GrammarProductionItemKind::NonTerminal { sort, .. } if sort == result_sort);
    let is_head = |item: &GrammarProductionItem<L::Sort>| {
        matches!(item.kind(), GrammarProductionItemKind::NonTerminal { .. })
    };
    match items {
        [head, tail] => separator.is_empty() && is_head(head) && tail_is_list(tail),
        [head, terminal, tail] => {
            !separator.is_empty()
                && is_head(head)
                && matches!(terminal.kind(), GrammarProductionItemKind::Terminal { text } if text == separator)
                && tail_is_list(tail)
        }
        _ => false,
    }
}

/// Validates a production's parameters and records its signature.
pub(crate) fn insert_production_signature<L: Validation>(
    signatures: &mut Signatures<L>,
    id: L::Declaration,
    signature: Signature<L>,
) -> Result<(), L::Error> {
    validate_production_parameters::<L>(&id, &signature)?;
    signatures.insert(id, signature);
    Ok(())
}

/// Checks a production's sort parameters (KF-027): distinct, each the sort
/// of some argument, and the only parameters its result and arguments name.
pub(crate) fn validate_production_parameters<L: Validation>(
    id: &L::Declaration,
    (result_sort, parameters, argument_sorts): &Signature<L>,
) -> Result<(), L::Error> {
    let declared =
        |sort: &L::Sort| L::parameter_name(sort).is_none_or(|name| parameters.contains(name));
    let distinct = parameters
        .iter()
        .enumerate()
        .all(|(index, name)| !parameters[..index].contains(name));
    let used = parameters.iter().all(|name| {
        argument_sorts
            .iter()
            .any(|sort| L::parameter_name(sort) == Some(name))
    });
    if distinct && used && declared(result_sort) && argument_sorts.iter().all(declared) {
        Ok(())
    } else {
        Err(L::error(ValidationError::ApplicationSignature(id.clone())))
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "The closed shape checks must preserve the first reported failure."
)]
pub(crate) fn validate_production_shape<L: Validation>(
    id: &L::Declaration,
    result_sort: &L::Sort,
    items: &[GrammarProductionItem<L::Sort>],
    attributes: &[ProductionAttribute<L::Sort, L::Declaration>],
) -> Result<(), L::Error> {
    if items.is_empty() {
        return Err(L::error(ValidationError::EmptyProduction(id.clone())));
    }
    let fields = items
        .iter()
        .filter_map(|item| match item.kind() {
            GrammarProductionItemKind::NonTerminal { field, .. } => Some(field.clone()),
            GrammarProductionItemKind::Terminal { .. }
            | GrammarProductionItemKind::RegexTerminal { .. } => None,
        })
        .collect::<Vec<_>>();
    if has_duplicate_fields(&fields) {
        return Err(L::error(ValidationError::InvalidStrictnessField));
    }
    let regexes = items
        .iter()
        .filter(|item| matches!(item.kind(), GrammarProductionItemKind::RegexTerminal { .. }))
        .count();
    let mut token = false;
    let mut function = false;
    let mut total = false;
    let mut hook = None;
    let mut alias = false;
    let mut desugar = false;
    let mut group = false;
    let mut bracket = false;
    let mut avoid = false;
    let mut format = false;
    let mut strictness = false;
    let mut internal = false;
    let mut program = false;
    let mut colors = None;
    let mut prefer = false;
    let mut overload = false;
    let mut private = false;
    let mut memo = false;
    let mut fresh_generator = false;
    let mut smt = false;
    let mut list = false;
    let mut raw_hook = false;
    let mut token_hook = None;
    let mut project_hook = None;
    let mut underspecified = false;
    let mut skipped_operand = false;
    let mut assumed = false;
    let mut end = None;
    for attribute in attributes {
        let already = match attribute {
            ProductionAttribute::Documentation { .. } => continue,
            ProductionAttribute::Function { .. } => std::mem::replace(&mut function, true),
            ProductionAttribute::Total { .. } => std::mem::replace(&mut total, true),
            ProductionAttribute::Hook { operation, .. } => {
                hook.replace(*operation).is_some()
                    || token_hook.is_some()
                    || raw_hook
                    || project_hook.is_some()
            }
            ProductionAttribute::TokenHook { operation, .. } => {
                token_hook.replace(*operation).is_some()
                    || hook.is_some()
                    || raw_hook
                    || project_hook.is_some()
            }
            ProductionAttribute::RawHook { .. } => {
                std::mem::replace(&mut raw_hook, true)
                    || hook.is_some()
                    || token_hook.is_some()
                    || project_hook.is_some()
            }
            ProductionAttribute::ProjectHook {
                namespace,
                name,
                signature,
                ..
            } => {
                project_hook
                    .replace((namespace.as_str(), name.as_str(), signature))
                    .is_some()
                    || hook.is_some()
                    || token_hook.is_some()
                    || raw_hook
            }
            ProductionAttribute::Alias { .. } => std::mem::replace(&mut alias, true),
            ProductionAttribute::Desugar { .. } => std::mem::replace(&mut desugar, true),
            ProductionAttribute::Token { .. } => std::mem::replace(&mut token, true),
            ProductionAttribute::Group { .. } => std::mem::replace(&mut group, true),
            ProductionAttribute::Bracket { .. } => std::mem::replace(&mut bracket, true),
            ProductionAttribute::Avoid { .. } => std::mem::replace(&mut avoid, true),
            ProductionAttribute::Format { .. } => std::mem::replace(&mut format, true),
            ProductionAttribute::Strictness { .. } => std::mem::replace(&mut strictness, true),
            ProductionAttribute::Internal { .. } => std::mem::replace(&mut internal, true),
            ProductionAttribute::Program { .. } => std::mem::replace(&mut program, true),
            ProductionAttribute::Color { value, .. } => {
                colors.replace(vec![value.as_str()]).is_some()
            }
            ProductionAttribute::Colors { values, .. } => colors
                .replace(values.iter().map(String::as_str).collect())
                .is_some(),
            ProductionAttribute::Prefer { .. } => std::mem::replace(&mut prefer, true),
            ProductionAttribute::Overload { .. } => std::mem::replace(&mut overload, true),
            ProductionAttribute::Private { .. } => std::mem::replace(&mut private, true),
            ProductionAttribute::Memo { .. } => std::mem::replace(&mut memo, true),
            ProductionAttribute::FreshGenerator { .. } => {
                std::mem::replace(&mut fresh_generator, true)
            }
            ProductionAttribute::Smtlib { .. } | ProductionAttribute::SmtHook { .. } => {
                std::mem::replace(&mut smt, true)
            }
            ProductionAttribute::ListCons { .. } | ProductionAttribute::ListTerminator { .. } => {
                std::mem::replace(&mut list, true)
            }
            ProductionAttribute::Underspecified { .. } => {
                std::mem::replace(&mut underspecified, true)
            }
            ProductionAttribute::SkippedOperand { .. } => {
                std::mem::replace(&mut skipped_operand, true)
            }
            ProductionAttribute::Assumed { .. } => std::mem::replace(&mut assumed, true),
            ProductionAttribute::End { role, .. } => end.replace(*role).is_some(),
        };
        if already {
            let name = attribute
                .unique_family()
                .expect("repeatable documentation was skipped above");
            return Err(L::error(ValidationError::DuplicateProductionAttribute(
                name,
            )));
        }
        match attribute {
            ProductionAttribute::Strictness {
                fields: selected, ..
            } => {
                if selected.is_empty()
                    || has_duplicate_fields(&selected.iter().map(|field| field.field().clone()).collect::<Vec<_>>())
                    || selected.iter().any(|field| !fields.contains(field.field()))
                {
                    return Err(L::error(ValidationError::InvalidStrictnessField));
                }
            }
            ProductionAttribute::Format { fragments, .. } => {
                if fragments.is_empty()
                    || fragments.iter().any(|fragment| {
                        matches!(fragment, FormatFragment::Item(position) if *position == 0 || usize::from(*position) > items.len())
                    })
                {
                    return Err(L::error(ValidationError::InvalidFormat));
                }
            }
            ProductionAttribute::Documentation { .. }
            | ProductionAttribute::Function { .. }
            | ProductionAttribute::Total { .. }
            | ProductionAttribute::Hook { .. }
            | ProductionAttribute::TokenHook { .. }
            | ProductionAttribute::Alias { .. }
            | ProductionAttribute::Token { .. }
            | ProductionAttribute::Group { .. }
            | ProductionAttribute::Bracket { .. }
            | ProductionAttribute::Avoid { .. }
            | ProductionAttribute::Internal { .. }
            | ProductionAttribute::Program { .. }
            | ProductionAttribute::Color { .. }
            | ProductionAttribute::Colors { .. }
            | ProductionAttribute::Prefer { .. }
            | ProductionAttribute::Overload { .. }
            | ProductionAttribute::Private { .. }
            | ProductionAttribute::Memo { .. }
            | ProductionAttribute::FreshGenerator { .. }
            | ProductionAttribute::RawHook { .. }
            | ProductionAttribute::ProjectHook { .. }
            | ProductionAttribute::Desugar { .. } => {}
            ProductionAttribute::Underspecified { reason, .. }
            | ProductionAttribute::Assumed { reason, .. }
            | ProductionAttribute::SkippedOperand { reason, .. } => {
                if reason.trim().is_empty() {
                    return Err(L::error(ValidationError::InvalidFunctionProduction));
                }
            }
            ProductionAttribute::End { item, .. } => {
                if item.trim().is_empty() {
                    return Err(L::error(ValidationError::InvalidFunctionProduction));
                }
            }
            ProductionAttribute::Smtlib { symbol, .. } => {
                if !krs_ir::is_smtlib_simple_symbol(symbol) {
                    return Err(L::error(ValidationError::InvalidSmtMetadata));
                }
            }
            ProductionAttribute::SmtHook { template, .. } => {
                let valid = !template.is_empty()
                    && template.iter().all(|fragment| match fragment {
                        krs_ir::SmtFragment::Text(text) => !text.is_empty(),
                        krs_ir::SmtFragment::Field(field) => fields.contains(field),
                    });
                if !valid {
                    return Err(L::error(ValidationError::InvalidSmtMetadata));
                }
            }
            ProductionAttribute::ListCons { separator, .. } => {
                if !valid_list_cons::<L>(result_sort, items, separator) {
                    return Err(L::error(ValidationError::InvalidListProduction));
                }
            }
            ProductionAttribute::ListTerminator { .. } => {
                let valid = matches!(
                    items,
                    [item] if matches!(
                        item.kind(),
                        GrammarProductionItemKind::Terminal { text } if text.starts_with('.') && text.len() > 1
                    )
                );
                if !valid {
                    return Err(L::error(ValidationError::InvalidListProduction));
                }
            }
        }
    }
    // A syntactic list is K constructor syntax: its two productions carry
    // no function, token, bracket, alias, or desugar metadata.
    if list
        && (function
            || token
            || bracket
            || alias
            || desugar
            || hook.is_some()
            || project_hook.is_some())
    {
        return Err(L::error(ValidationError::InvalidListProduction));
    }
    if alias && desugar {
        return Err(L::error(ValidationError::AliasWithDesugar));
    }
    // A static rewrite expands a constructor before anything runs; a
    // function is evaluated by rules.
    if (alias || desugar) && function {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    if internal && program {
        return Err(L::error(ValidationError::InternalWithProgram));
    }
    // K lets `prefer` win silently over `avoid`; a production takes one.
    if prefer && avoid {
        return Err(L::error(ValidationError::PreferAndAvoid));
    }
    // Token and bracket productions never compete in a parse forest as
    // constructors, so a preference on them has no meaning.
    if prefer && (token || bracket) {
        return Err(L::error(ValidationError::PreferOnParseOnlyProduction));
    }
    // An overload family relates constructors; functions, tokens, and
    // brackets are not members.
    if overload && (function || token || bracket) {
        return Err(L::error(ValidationError::InvalidOverloadProduction));
    }
    validate_production_colors::<L>(items, attributes, colors.as_deref())?;
    // K's freshGenerator is a function; analysis requires it to be total (KF-022).
    // K's smtlib and smt-hook give a function's SMT translation (KF-044).
    if (total || memo || fresh_generator || smt) && !function {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    // The coverage lint's opt-out states a gap in a total function's equations.
    if underspecified && !(function && total) {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    // `assumed` takes a total function's totality on the author's word.
    if assumed && !(function && total) {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    // `skipped_operand` silences a lint at a function's equations.
    if skipped_operand && !function {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    // A declared end's functions are functions of the configuration, which no backend hook
    // computes; the one that says whether the end holds has a value at every state.
    if let Some(role) = end
        && (!function
            || hook.is_some()
            || token_hook.is_some()
            || raw_hook
            || project_hook.is_some()
            || (role == krs_ir::EndRole::Holds) != total)
    {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    // A catalog, token, or quoted hook names a total operation of the backend. A project hook's function
    // may be partial (`-> Option<T>`), so it requires a function only; its totality is checked
    // against the function's below.
    if (hook.is_some() || token_hook.is_some() || raw_hook) && !(function && total) {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    if let Some(operation) = token_hook {
        let argument_sorts = items
            .iter()
            .filter_map(|item| match item.kind() {
                GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                GrammarProductionItemKind::Terminal { .. }
                | GrammarProductionItemKind::RegexTerminal { .. } => None,
            })
            .collect::<Vec<_>>();
        let valid_signature = match operation {
            krs_ir::TokenOperation::ToString => {
                result_sort == &L::builtin_sort(BuiltinSort::String)
                    && matches!(argument_sorts.as_slice(), [arg] if L::declared_sort(arg).is_some())
            }
            krs_ir::TokenOperation::FromString => {
                L::declared_sort(result_sort).is_some()
                    && matches!(argument_sorts.as_slice(), [arg] if *arg == &L::builtin_sort(BuiltinSort::String))
            }
        };
        if !valid_signature {
            return Err(L::error(ValidationError::InvalidFunctionProduction));
        }
    }
    if project_hook.is_some() && !function {
        return Err(L::error(ValidationError::InvalidFunctionProduction));
    }
    if let Some((namespace, name, signature)) = project_hook {
        let argument_sorts = items
            .iter()
            .filter_map(|item| match item.kind() {
                GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                GrammarProductionItemKind::Terminal { .. }
                | GrammarProductionItemKind::RegexTerminal { .. } => None,
            })
            .collect::<Vec<_>>();
        let hook = || format!("{namespace}.{name}");
        if let Some(mismatch) =
            project_hook_signature_mismatch::<L>(result_sort, &argument_sorts, signature)
        {
            return Err(L::error(ValidationError::InvalidProjectHookSignature {
                hook: hook(),
                mismatch,
            }));
        }
        // A total function has a value on every argument: a function that may have none
        // (`-> Option<T>`) cannot compute it. A partial production takes either.
        if total && signature.definedness == krs_ir::HookDefinedness::Partial {
            return Err(L::error(
                ValidationError::PartialProjectHookOnTotalFunction(hook()),
            ));
        }
    }
    if let Some(operation) = hook {
        let argument_sorts = items
            .iter()
            .filter_map(|item| match item.kind() {
                GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                GrammarProductionItemKind::Terminal { .. }
                | GrammarProductionItemKind::RegexTerminal { .. } => None,
            })
            .collect::<Vec<_>>();
        let valid_signature = match operation.spec().signature {
            HookSignature::Builtin {
                result_sort: expected_result,
                argument_sorts: expected_arguments,
                ..
            } => {
                result_sort == &L::builtin_sort(expected_result)
                    && argument_sorts.len() == expected_arguments.len()
                    && argument_sorts
                        .iter()
                        .zip(expected_arguments)
                        .all(|(actual, expected)| *actual == &L::builtin_sort(*expected))
            }
            HookSignature::DeclaredPoint {
                result_sort: expected_result,
                argument_sorts: expected_arguments,
                ..
            } => {
                let matches = |actual: &L::Sort, expected: HookSortConstraint| match expected {
                    HookSortConstraint::Builtin(sort) => actual == &L::builtin_sort(sort),
                    HookSortConstraint::Declared => L::declared_sort(actual).is_some(),
                    HookSortConstraint::Result => actual == result_sort,
                };
                matches(result_sort, expected_result)
                    && argument_sorts.len() == expected_arguments.len()
                    && argument_sorts
                        .iter()
                        .zip(expected_arguments)
                        .all(|(actual, expected)| matches(actual, *expected))
            }
        };
        if !valid_signature {
            return Err(L::error(ValidationError::InvalidHookSignature(operation)));
        }
    }
    if alias && function {
        return Err(L::error(ValidationError::InvalidAliasProduction));
    }
    // A token production is one regex or one terminal (`syntax S ::= "main"
    // [token]`); `prec` orders regexes only, as a terminal already outranks
    // every regex.
    if token
        && !matches!(
            items,
            [item] if matches!(item.kind(), GrammarProductionItemKind::RegexTerminal { .. })
                || (matches!(item.kind(), GrammarProductionItemKind::Terminal { .. })
                    && !attributes.iter().any(|attribute| matches!(
                        attribute,
                        ProductionAttribute::Token { lexical_precedence: Some(_), .. }
                    )))
        )
    {
        return Err(L::error(ValidationError::InvalidTokenProduction));
    }
    if regexes != 0 && !token {
        return Err(L::error(ValidationError::RegexWithoutToken));
    }
    if bracket && fields.len() != 1 {
        return Err(L::error(ValidationError::InvalidBracketProduction));
    }
    Ok(())
}

/// Where a project hook's function does not fit its production: the function's parameters
/// against the production's argument sorts, in order, and its result against the production's
/// result sort; `None` when it fits.
///
/// - A K `List` carries no element sort, so a `List` parameter or result fits any production
///   `List`: the element kinds are the module's to check on each argument.
/// - A constructor term of a requirement fits a sort the definition declares, as a catalog
///   hook's point does ([`HookSortConstraint::Declared`]). That the sort is the requirement's,
///   with one constructor of its fields, is the generic constructor-requirement check
///   ([`validate_hook_constructor_requirements`]), which needs the whole definition.
/// - A kind naming a requirement the signature does not state, at any depth, fits nothing: the
///   generic check could not see it.
fn project_hook_signature_mismatch<L: Validation>(
    result_sort: &L::Sort,
    argument_sorts: &[&L::Sort],
    signature: &krs_ir::HookFunctionSignature,
) -> Option<String> {
    use krs_ir::HookKind;
    fn dangling(kind: &HookKind, count: usize) -> Option<usize> {
        match kind {
            HookKind::Sort(_) => None,
            HookKind::Constructor(index) => (*index >= count).then_some(*index),
            HookKind::List(element) => dangling(element, count),
        }
    }
    if let Some(index) = signature
        .parameters
        .iter()
        .chain(std::iter::once(&signature.result))
        .find_map(|kind| dangling(kind, signature.requirements.len()))
    {
        return Some(format!(
            "it names constructor requirement {index}, which its signature does not state"
        ));
    }
    let fits = |actual: &L::Sort, kind: &HookKind| match kind {
        HookKind::Sort(sort) => actual == &L::builtin_sort(sort.builtin_sort()),
        HookKind::List(_) => actual == &L::builtin_sort(BuiltinSort::List),
        HookKind::Constructor(_) => L::declared_sort(actual).is_some(),
    };
    // Every index is stated (checked above).
    let describe = |kind: &HookKind| match kind {
        HookKind::Sort(sort) => format!("`{}`", sort.builtin_sort().k_name()),
        HookKind::List(_) => "`List`".to_owned(),
        HookKind::Constructor(index) => format!(
            "a `{}` constructor term",
            signature.requirements[*index].sort
        ),
    };
    let differs = |kind: &HookKind| match kind {
        HookKind::Constructor(_) => "is not a sort the definition declares",
        HookKind::Sort(_) | HookKind::List(_) => "has another sort",
    };
    if argument_sorts.len() != signature.parameters.len() {
        let count = |n: usize, noun: &str| format!("{n} {noun}{}", if n == 1 { "" } else { "s" });
        return Some(format!(
            "its function takes {}, and the production has {}",
            count(signature.parameters.len(), "argument"),
            count(argument_sorts.len(), "argument field"),
        ));
    }
    for (position, (actual, kind)) in argument_sorts.iter().zip(&signature.parameters).enumerate() {
        if !fits(actual, kind) {
            return Some(format!(
                "argument {} of its function is {}, and the production's argument {} {}",
                position + 1,
                describe(kind),
                position + 1,
                differs(kind),
            ));
        }
    }
    (!fits(result_sort, &signature.result)).then(|| {
        format!(
            "its function gives {}, and the production's result {}",
            describe(&signature.result),
            differs(&signature.result),
        )
    })
}

/// Checks K's colour metadata (`color`, `colors`, `%c`, `%r`).
///
/// A colour must be nonempty and must not contain `,` or `)`, which would end
/// the K attribute value. A `colors` list has one entry per printed terminal
/// plus one per `%c` (K's `CheckAtt` rule). `%c` and `%r` require a colour,
/// which is stricter than K: without one they have no effect.
fn validate_production_colors<L: Validation>(
    items: &[GrammarProductionItem<L::Sort>],
    attributes: &[ProductionAttribute<L::Sort, L::Declaration>],
    colors: Option<&[&str]>,
) -> Result<(), L::Error> {
    let color_controls = attributes
        .iter()
        .filter_map(|attribute| match attribute {
            ProductionAttribute::Format { fragments, .. } => Some(fragments),
            _ => None,
        })
        .flatten()
        .filter(|fragment| {
            matches!(
                fragment,
                FormatFragment::ColorNext | FormatFragment::ColorReset
            )
        })
        .collect::<Vec<_>>();
    let Some(colors) = colors else {
        return if color_controls.is_empty() {
            Ok(())
        } else {
            Err(L::error(ValidationError::InvalidColors))
        };
    };
    if colors
        .iter()
        .any(|color| color.is_empty() || color.contains([',', ')']))
    {
        return Err(L::error(ValidationError::InvalidColors));
    }
    let is_list = attributes
        .iter()
        .any(|attribute| matches!(attribute, ProductionAttribute::Colors { .. }));
    if is_list {
        let terminals = items
            .iter()
            .filter(|item| !matches!(item.kind(), GrammarProductionItemKind::NonTerminal { .. }))
            .count();
        let color_next = color_controls
            .iter()
            .filter(|fragment| matches!(fragment, FormatFragment::ColorNext))
            .count();
        if colors.len() != terminals + color_next {
            return Err(L::error(ValidationError::InvalidColors));
        }
    }
    Ok(())
}

fn has_duplicate_fields(fields: &[ProductionFieldId]) -> bool {
    let mut unique = BTreeSet::new();
    fields.iter().any(|field| !unique.insert(field))
}

/// Whether a builtin application's sorts fit its catalog signature.
///
/// A `K` argument admits any sort. Every `Parameter` position shares one
/// instance: the application's sort when the result is `Parameter`, so each
/// `Parameter` argument must be a subsort of it.
pub(crate) fn builtin_application_holds<L: Validation>(
    operation: BuiltinOperation,
    sort: &L::Sort,
    arguments: &[IrTerm<L>],
    sort_parents: &SortParents<L>,
) -> bool {
    let instance = match operation.result_sort() {
        OperationSort::Builtin(result) => {
            if *sort != L::builtin_sort(result) {
                return false;
            }
            None
        }
        OperationSort::Parameter => Some(sort),
        OperationSort::K => None,
    };
    arguments.len() == operation.argument_sorts().len()
        && arguments
            .iter()
            .zip(operation.argument_sorts())
            .all(|(argument, expected)| match expected {
                OperationSort::Builtin(expected) => {
                    is_subsort::<L>(argument.sort(), &L::builtin_sort(*expected), sort_parents)
                }
                OperationSort::K => true,
                OperationSort::Parameter => instance.is_none_or(|instance| {
                    is_subsort::<L>(argument.sort(), instance, sort_parents)
                }),
            })
}

pub(crate) fn validate_precedence_order<L: Validation>(
    modules: &[L::Module],
) -> Result<(), L::Error> {
    let mut edges: BTreeMap<ProductionGroupId, BTreeSet<ProductionGroupId>> = BTreeMap::new();
    for relation in modules.iter().flat_map(L::precedences) {
        for higher in relation.higher() {
            for lower in relation.lower() {
                edges
                    .entry(higher.clone())
                    .or_default()
                    .insert(lower.clone());
            }
        }
    }
    for start in edges.keys() {
        let mut pending = edges
            .get(start)
            .into_iter()
            .flatten()
            .cloned()
            .collect::<Vec<_>>();
        let mut visited = BTreeSet::new();
        while let Some(group) = pending.pop() {
            if &group == start {
                return Err(L::error(ValidationError::PrecedenceCycle(start.clone())));
            }
            if visited.insert(group.clone()) {
                pending.extend(edges.get(&group).into_iter().flatten().cloned());
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_subsort_order<L: Validation>(
    edges: &BTreeMap<L::Sort, Vec<L::Sort>>,
) -> Result<(), L::Error> {
    for start in edges.keys() {
        let mut pending = edges
            .get(start)
            .into_iter()
            .flatten()
            .cloned()
            .collect::<Vec<_>>();
        let mut visited = BTreeSet::new();
        while let Some(sort) = pending.pop() {
            if &sort == start {
                return Err(L::error(ValidationError::SubsortCycle(start.clone())));
            }
            if visited.insert(sort.clone()) {
                pending.extend(edges.get(&sort).into_iter().flatten().cloned());
            }
        }
    }
    Ok(())
}

pub(crate) fn is_subsort<L: Validation>(
    candidate: &L::Sort,
    expected: &L::Sort,
    parents: &BTreeMap<L::Sort, Vec<L::Sort>>,
) -> bool {
    let mut pending = vec![candidate];
    let mut visited = BTreeSet::new();
    while let Some(sort) = pending.pop() {
        if sort == expected {
            return true;
        }
        if visited.insert(sort) {
            pending.extend(parents.get(sort).into_iter().flatten());
        }
    }
    false
}

/// Checks an intrinsic declaration role before it enters a level's graph.
pub(crate) fn expect_kind<L: Validation>(
    id: &L::Declaration,
    actual: L::Kind,
    expected: L::Kind,
) -> Result<(), L::Error> {
    if actual == expected {
        Ok(())
    } else {
        Err(L::wrong_kind(id, expected, actual))
    }
}

/// Checks a referenced role without changing either level's missing-reference error.
pub(crate) fn require_kind<L: Validation>(
    declarations: &Declarations<L>,
    id: &L::Declaration,
    expected: L::Kind,
) -> Result<(), L::Error> {
    match declarations.get(id) {
        None => Err(L::missing_declaration(id)),
        Some(actual) => expect_kind::<L>(id, *actual, expected),
    }
}

pub(crate) fn collect_configuration_nodes<L: Validation>(
    configuration: &Configuration<L>,
    registration: &mut L::Registration<'_>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    fn cells<L: Validation>(
        values: &[FixedCell<L::Sort, L::Cell>],
        registration: &mut L::Registration<'_>,
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), L::Error> {
        for cell in values {
            L::register_cell(registration, cell)?;
            insert_node::<L>(nodes, cell.origin().key())?;
            for attribute in cell.attributes() {
                insert_node::<L>(nodes, attribute.origin().key())?;
            }
            if let FixedCellContent::Children { children } = cell.content() {
                cells::<L>(children, registration, nodes)?;
            }
        }
        Ok(())
    }
    fn initializer<L: Validation>(
        values: &[FixedInitializerCell<L::Cell, IrTerm<L>>],
        nodes: &mut BTreeSet<SourceMapKey>,
    ) -> Result<(), L::Error> {
        for cell in values {
            insert_node::<L>(nodes, cell.origin().key())?;
            if let FixedInitializerContent::Children { children } = cell.content() {
                initializer::<L>(children, nodes)?;
            }
        }
        Ok(())
    }
    if let Some(origin) = configuration.root().origin() {
        insert_node::<L>(nodes, origin.key())?;
    }
    for variable in configuration.variables() {
        insert_node::<L>(nodes, variable.origin().key())?;
    }
    cells::<L>(configuration.cells(), registration, nodes)?;
    initializer::<L>(configuration.initializer(), nodes)
}

pub(crate) struct ProductionView<'a, L: Validation> {
    pub result_sort: &'a L::Sort,
    pub items: &'a [GrammarProductionItem<L::Sort>],
    pub attributes: &'a [ProductionAttribute<L::Sort, L::Declaration>],
}

/// Where a production states the sort of one of its hook's constructor requirements.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RequirementSortSource {
    /// The hook gives a term of the requirement's constructor: the production's result sort.
    Result,
    /// The hook takes a term of the requirement's constructor as its parameter at this
    /// position: the production's argument sort there.
    Argument(usize),
    /// The hook reads or builds the requirement's terms inside a `List`, or names the
    /// requirement nowhere: the production states no sort for those terms, so their sort is the
    /// declared sort of the requirement's name.
    Named,
}

/// The places a production states the sort of the requirement at `index` of `signature`, in
/// the order they are checked: the result, then each parameter that is that constructor term,
/// then the named sort when a `List` carries the terms or nothing does.
pub(crate) fn requirement_sort_sources(
    signature: &krs_ir::HookFunctionSignature,
    index: usize,
) -> Vec<RequirementSortSource> {
    use krs_ir::HookKind;
    fn nested(kind: &HookKind, index: usize) -> bool {
        match kind {
            HookKind::List(element) => {
                matches!(**element, HookKind::Constructor(i) if i == index)
                    || nested(element, index)
            }
            HookKind::Sort(_) | HookKind::Constructor(_) => false,
        }
    }
    let direct = |kind: &HookKind| matches!(kind, HookKind::Constructor(i) if *i == index);
    let mut sources = Vec::new();
    if direct(&signature.result) {
        sources.push(RequirementSortSource::Result);
    }
    sources.extend(
        signature
            .parameters
            .iter()
            .enumerate()
            .filter(|(_, kind)| direct(kind))
            .map(|(position, _)| RequirementSortSource::Argument(position)),
    );
    if sources.is_empty()
        || nested(&signature.result, index)
        || signature.parameters.iter().any(|kind| nested(kind, index))
    {
        sources.push(RequirementSortSource::Named);
    }
    sources
}

/// A hook that reads or builds terms of a constructor requirement (a sort name and the builtin
/// sorts of the constructor's fields) needs the sort the production uses for those terms to be
/// the declared sort of that name, with exactly one constructor of those fields: that is the
/// constructor its terms are decoded by and built with.
/// Semantic sort names must use the explicit symbol's final component, or the authored item name,
/// as in Definition lowering.
///
/// The requirements are the hook function's own, since it is the function that decodes and builds
/// those terms, and the host resolves each requirement by its sort name and fields when it loads
/// the definition:
/// - a catalog hook's are those of the entry the catalog names ([`krs_ir::HookEntrySpec`]);
/// - a project hook's (`hook = my_hooks::f`) are those of its function's signature, which its
///   `#[k::hook_fn]` declaration states and the IR carries in the `ProjectHook` attribute, the
///   signature the package's hook module is built from.
///
/// The production states only the sorts it uses, which are checked against the requirement.
pub(crate) fn validate_hook_constructor_requirements<'a, L: Validation>(
    sorts: &BTreeMap<&'a L::Declaration, &'a str>,
    productions: impl Iterator<Item = ProductionView<'a, L>>,
) -> Result<(), L::Error>
where
    L::Sort: 'a,
    L::Declaration: 'a,
{
    let productions = productions.collect::<Vec<_>>();
    for production in &productions {
        let Some((hook, signature)) =
            production
                .attributes
                .iter()
                .find_map(|attribute| match attribute {
                    ProductionAttribute::Hook { operation, .. } => Some((
                        operation.to_string(),
                        Cow::Owned(operation.spec().entry.signature()),
                    )),
                    ProductionAttribute::ProjectHook {
                        namespace,
                        name,
                        signature,
                        ..
                    } => Some((format!("{namespace}.{name}"), Cow::Borrowed(signature))),
                    _ => None,
                })
        else {
            continue;
        };
        let arguments = production
            .items
            .iter()
            .filter_map(|item| match item.kind() {
                GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                _ => None,
            })
            .collect::<Vec<_>>();
        for (index, requirement) in signature.requirements.iter().enumerate() {
            let mut checked = Vec::new();
            for source in requirement_sort_sources(&signature, index) {
                let used_sort = match source {
                    RequirementSortSource::Result => Some(production.result_sort),
                    RequirementSortSource::Argument(position) => arguments.get(position).copied(),
                    RequirementSortSource::Named => None,
                };
                let sort = requirement_sort::<L>(sorts, requirement, used_sort);
                if checked.contains(&sort) {
                    continue;
                }
                checked.push(sort);
                if let Some((sort_name, matching_constructors)) =
                    constructor_requirement_failure::<L>(sorts, &productions, requirement, sort)
                {
                    return Err(L::error(
                        ValidationError::InvalidHookConstructorRequirement {
                            hook,
                            sort: sort_name,
                            requirement: Box::new(requirement.clone()),
                            matching_constructors,
                        },
                    ));
                }
            }
        }
    }
    Ok(())
}

/// The declared sort a production uses for a requirement's terms: the sort it states (`None` when
/// that is not a declared sort), or, where it states none, the declared sort of the requirement's
/// name.
fn requirement_sort<'a, L: Validation>(
    sorts: &BTreeMap<&'a L::Declaration, &'a str>,
    requirement: &krs_ir::HookConstructorRequirement,
    used_sort: Option<&'a L::Sort>,
) -> Option<&'a L::Declaration> {
    match used_sort {
        Some(used_sort) => L::declared_sort(used_sort),
        None => sorts
            .iter()
            .find(|(_, name)| **name == requirement.sort)
            .map(|(id, _)| *id),
    }
}

/// Whether `sort` meets `requirement`: `None` when it is the declared sort of the requirement's
/// name with exactly one constructor of the requirement's fields; otherwise the sort's name (the
/// requirement's when the sort is not a declared one) and the number of such constructors.
fn constructor_requirement_failure<'a, L: Validation>(
    sorts: &BTreeMap<&'a L::Declaration, &'a str>,
    productions: &[ProductionView<'a, L>],
    requirement: &krs_ir::HookConstructorRequirement,
    sort: Option<&'a L::Declaration>,
) -> Option<(String, usize)> {
    let fields = requirement
        .fields
        .iter()
        .map(|field| L::builtin_sort(field.builtin_sort()))
        .collect::<Vec<_>>();
    let sort_name = sort
        .and_then(|id| sorts.get(id).copied())
        .unwrap_or(requirement.sort.as_str());
    // A constructor is a production of the sort that is no function, alias, token or bracket,
    // whose argument sorts are the fields in order.
    let matching_constructors = productions
        .iter()
        .filter(|production| {
            L::declared_sort(production.result_sort).is_some_and(|id| Some(id) == sort)
                && !production.attributes.iter().any(|attribute| {
                    matches!(
                        attribute,
                        ProductionAttribute::Function { .. }
                            | ProductionAttribute::Alias { .. }
                            | ProductionAttribute::Token { .. }
                            | ProductionAttribute::Bracket { .. }
                    )
                })
                && production
                    .items
                    .iter()
                    .filter_map(|item| match item.kind() {
                        GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                        _ => None,
                    })
                    .eq(fields.iter())
        })
        .count();
    (sort_name != requirement.sort || matching_constructors != 1)
        .then(|| (sort_name.to_owned(), matching_constructors))
}

/// Whether `sort` has any strict subsort in `sort_parents`.
fn has_strict_subsort<S: PartialEq>(sort: &S, sort_parents: &BTreeMap<S, Vec<S>>) -> bool {
    sort_parents
        .iter()
        .any(|(sub, parents)| sub != sort && parents.contains(sort))
}

/// Validates that every `ProductionAttribute::TokenHook` production in `DefinitionIr`
/// targets a declared sort with at least one non-spec `ProductionAttribute::Token`
/// production, and that `TokenOperation::ToString` does not target a sort with strict
/// subsorts (where injected subsort values are not direct domain values).
pub(crate) fn validate_token_hook_sorts<'a, L: Validation>(
    productions: impl Iterator<Item = (bool, ProductionView<'a, L>)>,
    sort_parents: &BTreeMap<L::Sort, Vec<L::Sort>>,
) -> Result<(), L::Error>
where
    L::Sort: 'a,
    L::Declaration: 'a,
{
    let productions = productions.collect::<Vec<_>>();
    let token_sorts = productions
        .iter()
        .filter(|(is_spec, production)| {
            !*is_spec
                && production
                    .attributes
                    .iter()
                    .any(|attribute| matches!(attribute, ProductionAttribute::Token { .. }))
        })
        .filter_map(|(_, production)| L::declared_sort(production.result_sort))
        .collect::<BTreeSet<_>>();
    for (_, production) in &productions {
        let Some(operation) = production
            .attributes
            .iter()
            .find_map(|attribute| match attribute {
                ProductionAttribute::TokenHook { operation, .. } => Some(*operation),
                _ => None,
            })
        else {
            continue;
        };
        let target_sort = match operation {
            krs_ir::TokenOperation::ToString => production.items.iter().find_map(|item| match item.kind() {
                GrammarProductionItemKind::NonTerminal { sort, .. } => Some(sort),
                _ => None,
            }),
            krs_ir::TokenOperation::FromString => Some(production.result_sort),
        };
        let valid = target_sort.is_some_and(|sort| {
            L::declared_sort(sort).is_some_and(|id| token_sorts.contains(id))
                && (operation != krs_ir::TokenOperation::ToString
                    || !has_strict_subsort(sort, sort_parents))
        });
        if !valid {
            return Err(L::error(ValidationError::InvalidFunctionProduction));
        }
    }
    Ok(())
}

/// Validates that every `GeneratedOperation::TokenToString` / `TokenFromString`
/// application over a declared sort in `SemanticTheory` targets a declared sort
/// with at least one non-spec `ProductionAttribute::Token` production.
pub(crate) fn validate_semantic_token_operations(
    modules: &[crate::SemanticModule],
) -> Result<(), crate::SemanticValidationError> {
    let token_sorts = modules
        .iter()
        .filter(|module| !module.is_spec())
        .flat_map(|module| module.productions())
        .filter(|production| {
            production
                .attributes()
                .iter()
                .any(|attribute| matches!(attribute, ProductionAttribute::Token { .. }))
        })
        .filter_map(|production| crate::SemanticLevel::declared_sort(production.result_sort()))
        .collect::<BTreeSet<_>>();
    for module in modules {
        for alias in module.context_aliases() {
            for cell in alias.body().cells() {
                check_term_token_sorts(cell.pattern(), &token_sorts)?;
            }
        }
        if let Some(configuration) = module.configuration() {
            for variable in configuration.variables() {
                if let Some(default) = variable.default() {
                    check_term_token_sorts(default, &token_sorts)?;
                }
            }
            check_initializer_token_sorts(configuration.initializer(), &token_sorts)?;
        }
        for rule in module.sentences() {
            check_rule_token_sorts(rule, &token_sorts)?;
        }
    }
    Ok(())
}

fn check_term_token_sorts(
    term: &crate::SemanticTerm,
    token_sorts: &BTreeSet<&krs_ir::StableItemId>,
) -> Result<(), crate::SemanticValidationError> {
    if let IrTermKind::Application {
        application:
            ApplicationRef::Generated(
                GeneratedOperation::TokenToString(sort) | GeneratedOperation::TokenFromString(sort),
            ),
        ..
    } = term.kind()
        && let Some(declared) = crate::SemanticLevel::declared_sort(sort)
        && !token_sorts.contains(declared)
    {
        return Err(crate::SemanticValidationError::GeneratedApplicationSignature);
    }
    for child in term.children() {
        check_term_token_sorts(child, token_sorts)?;
    }
    Ok(())
}

fn check_initializer_token_sorts(
    cells: &[krs_ir::FixedInitializerCell<krs_ir::SemanticId, crate::SemanticTerm>],
    token_sorts: &BTreeSet<&krs_ir::StableItemId>,
) -> Result<(), crate::SemanticValidationError> {
    for cell in cells {
        match cell.content() {
            krs_ir::FixedInitializerContent::Term { term } => {
                check_term_token_sorts(term, token_sorts)?;
            }
            krs_ir::FixedInitializerContent::Children { children } => {
                check_initializer_token_sorts(children, token_sorts)?;
            }
        }
    }
    Ok(())
}

fn check_rule_token_sorts(
    rule: &crate::SemanticRule,
    token_sorts: &BTreeSet<&krs_ir::StableItemId>,
) -> Result<(), crate::SemanticValidationError> {
    match rule.relational_body() {
        RuleBodyRef::Term(body) => {
            check_term_token_sorts(body.from(), token_sorts)?;
            check_term_token_sorts(body.to(), token_sorts)?;
        }
        RuleBodyRef::Predicate(body) => {
            for term in body.lhs().terms().into_iter().chain(body.rhs().terms()) {
                check_term_token_sorts(term, token_sorts)?;
            }
        }
        RuleBodyRef::Configuration { body, .. } => {
            for part in body.parts() {
                match part {
                    ClausePart::Matched {
                        before,
                        after: PartPost::Replace(term),
                        ..
                    } => {
                        check_term_token_sorts(before, token_sorts)?;
                        check_term_token_sorts(term, token_sorts)?;
                    }
                    ClausePart::Matched { before, .. } => {
                        check_term_token_sorts(before, token_sorts)?;
                    }
                    ClausePart::Written { term, .. } => {
                        check_term_token_sorts(term, token_sorts)?;
                    }
                }
            }
        }
    }
    if let Some(context) = rule.function_context() {
        for cell in context.cells().cells() {
            check_term_token_sorts(cell.pattern(), token_sorts)?;
        }
    }
    for condition in rule.requires().into_iter().chain(rule.ensures()) {
        for term in condition.terms() {
            check_term_token_sorts(term, token_sorts)?;
        }
    }
    Ok(())
}
