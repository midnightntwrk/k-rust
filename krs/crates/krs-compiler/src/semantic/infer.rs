use std::collections::{BTreeMap, BTreeSet};

use krs_ir::{
    ApplicationRef, BuiltinOperation, BuiltinSort, CollectionApplication, CollectionOperandSort,
    CollectionResultSort, Descriptor, DescriptorApplicationRef, DescriptorApplicationReference,
    DescriptorIndex, DescriptorPayload, DescriptorTerm, GeneratedOperation, ListNotation,
    ListOperation, OperationSort, ProductionFieldId, ProtocolCellContent, ProvenanceKey,
    SemanticId, SetOperation, SortTestKind, StableItemId, TokenOperation,
};
use krs_ir_levels::{
    ListOperands, MapEntry, MapOperands, SemanticSortRef, SemanticTerm, SemanticVariable,
    SetOperands,
};

use super::catalog::{
    ProductionSignature, semantic_is_subsort, semantic_sort_closure, semantic_sort_ref,
};
use super::cell_states::{RecordOf, record_children};
use super::collection_types::{CollectionTyping, share_a_sort};
use super::denotation::denotation;
use super::error::DescriptorLoweringError;
use super::origin::{semantic_cell_id, semantic_origin};
use super::record_updates::Fill;
use super::rules::head_item_sort;

/// Where a sentence's head stands, which tells what fixes a parametric head's instance (KF-027).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum HeadPlace {
    /// The root of an equation's or a rule fn's subject: only its turbofish fixes the instance.
    Sentence,
    /// An item of a computation sequence, a `KItem`, which fixes an instance at `KItem` as the
    /// turbofish does.
    SequenceItem,
}

/// Why a list cell's unnamed rest reaches term inference: only a configuration rule's list cell
/// roots hold one, and the rule names it for its cell first.
const KEPT_REST_UNNAMED: &str =
    "an unnamed list rest stands only as the rest of a `cells!` list cell's root brackets";

#[expect(
    clippy::struct_excessive_bools,
    reason = "Independent flags of one term's lowering, each read where it applies."
)]
pub(super) struct StructuredTermBuilder<'a> {
    pub(super) descriptor: &'a Descriptor,
    /// Whether the rule was authored readable: its advice names a `where` narrowing, where a
    /// `cells!` rule's names a typed binder. Compiler-internal, never on the wire.
    pub(super) readable: bool,
    pub(super) catalog: &'a BTreeMap<StableItemId, ProductionSignature>,
    pub(super) declarations: &'a DescriptorIndex<'a>,
    pub(super) k_item_sort: SemanticSortRef,
    pub(super) sort_parents: &'a BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
    pub(super) binding_names: &'a BTreeSet<String>,
    pub(super) pattern_key: Option<&'a ProvenanceKey>,
    /// Finalized inferred sorts.
    pub(super) binding_sorts: BTreeMap<String, SemanticSortRef>,
    /// Author-declared and occurrence-derived upper-bound constraints.
    pub(super) binding_constraints: BTreeMap<String, BTreeSet<SemanticSortRef>>,
    /// The key of a variable's first occurrence at each sort it is needed at, which locates a
    /// binder whose occurrences need sorts no term has together.
    pub(super) constraint_sites: BTreeMap<(String, SemanticSortRef), ProvenanceKey>,
    /// The provenance key of each variable's first occurrence in the
    /// subject, where a diagnostic about its sort points.
    pub(super) subject_keys: BTreeMap<String, ProvenanceKey>,
    /// Binders whose sort the author fixed: the typed binders of a
    /// term-shaped rule fn (KF-009), and every sentence's `#[k::exists]` and
    /// `#[k::fresh]` binders. The declared sort, which every occurrence must
    /// accept, and the key of the sort the author wrote.
    pub(super) declared_binders: BTreeMap<String, (SemanticSortRef, ProvenanceKey)>,
    /// The configuration variables of an initializer and their declared
    /// sorts. A configuration variable binds nothing: it stands for the value
    /// given at startup, a term of its declared sort, so each occurrence is
    /// admitted as any term of that sort is, and never narrowed.
    pub(super) configuration_variables: BTreeMap<String, SemanticSortRef>,
    pub(super) wildcard_offset: usize,
    /// Generated variables of the sentence: wildcards, then (KF-031) the
    /// local binders of `k::matches!` patterns.
    pub(super) wildcards: Vec<SemanticVariable>,
    /// Whether wildcards may occur outside the subject: the result of a
    /// desugar clause that lists `_` in `unbound_variables` (KF-046).
    pub(super) result_wildcards: bool,
    /// Scopes of `k::matches!` local binders (BIND-1).
    pub(super) locals: LocalBinders,
    /// Whether a map's key a pattern looks up is being inferred or lowered
    /// ([`Self::infer_key`]): a sort test there computes the value looked
    /// up, so it and its operand are built.
    pub(super) in_key: bool,
    /// While a Set collection's instance a pattern looks up is lowered, the
    /// guards that equate each construct it computes with a fresh variable
    /// written in its place ([`super::set_instances`]).
    pub(super) instance_guards: Option<super::set_instances::InstanceGuards>,
    /// Whether the next term lowered is the head of an equation or rule,
    /// whose parametric instance its turbofish fixes (KF-027).
    pub(super) head_pending: bool,
    /// Where that head stands (NT-30-2).
    pub(super) head_place: HeadPlace,
    /// The builtin domain chosen for each operator (`a + b`).
    pub(super) operators: super::operators::OperatorInference,
    /// The sentence's record updates `Ctor { f: e, ..t }` (F5).
    pub(super) record_updates: super::record_updates::RecordUpdateState,
    /// The element types of the sentence's typed collections.
    pub(super) collections: CollectionUse<'a>,
}

/// The element types a builder infers against ([`CollectionTyping`]), and
/// the binders it reads from a typed collection, which are checked once
/// their sorts are resolved.
pub(super) struct CollectionUse<'a> {
    typing: &'a CollectionTyping,
    reads: Vec<(String, ProvenanceKey)>,
}

impl<'a> CollectionUse<'a> {
    pub(super) const fn new(typing: &'a CollectionTyping) -> Self {
        Self {
            typing,
            reads: Vec::new(),
        }
    }

    /// No typed collection: a sentence with no typed position.
    pub(super) fn none() -> Self {
        Self::new(CollectionTyping::empty())
    }

    /// The sort an element is inferred at, when `term` stands at an element
    /// position: its typed collection's element sort, or `KItem` in a
    /// collection whose element types nothing declares.
    pub(super) fn element_sort(&self, term: &DescriptorTerm) -> Option<SemanticSortRef> {
        self.typing.element_sort(term)
    }

    /// The sort of an element of a collection whose element types nothing
    /// declares ([`CollectionTyping::untyped_element`]).
    pub(super) fn untyped_element(&self) -> Option<&'a SemanticSortRef> {
        self.typing.untyped_element()
    }

    /// The element sort a projecting read returns, by its application key.
    pub(super) fn projection(
        &self,
        key: &ProvenanceKey,
    ) -> Option<&'a super::collection_types::ElementSite> {
        self.typing.projection(key)
    }
}

/// The local binders of a sentence's `k::matches!` patterns (BIND-1, KF-031).
#[derive(Default)]
pub(super) struct LocalBinders {
    /// The names of the pattern being inferred, if any.
    inferring: Option<BTreeSet<String>>,
    /// The inferred sort of each local binder, per `k::matches!` key.
    sorts: BTreeMap<ProvenanceKey, BTreeMap<String, SemanticSortRef>>,
    /// The identity and sort of each local binder of the pattern being
    /// lowered, if any.
    scope: Option<BTreeMap<String, (SemanticId, SemanticSortRef)>>,
    /// The sort of each local binder of a `let` pattern (KF-032), per `let`
    /// key; `None` is the value's sort (`let x = v`), known once lowered.
    let_sorts: BTreeMap<ProvenanceKey, BTreeMap<String, Option<SemanticSortRef>>>,
    /// The names bound by the enclosing `let` statements while inferring,
    /// innermost last, each with its sort when it is known: an ascribed
    /// sort, a destructured name's, or the sort its value is known to have.
    let_names: Vec<BTreeMap<String, Option<SemanticSortRef>>>,
    /// The identity and sort of each name bound by the enclosing `let`
    /// statements while lowering, innermost last.
    let_scopes: Vec<BTreeMap<String, (SemanticId, SemanticSortRef)>>,
    /// The names, by their scope in [`Self::let_names`], that the enclosing
    /// `let` statements bind whole with no ascription, each with the key of
    /// the `let` whose value it names: a local names its value, which stands
    /// where the local is used ([`StructuredTermBuilder::infer_let_value`]),
    /// and a name bound to another such name names that one's value.
    positioned: BTreeMap<(usize, String), ProvenanceKey>,
    /// The sorts the uses of each such value's names stand at, by its `let`
    /// key.
    positioned_uses: BTreeMap<ProvenanceKey, BTreeSet<SemanticSortRef>>,
    /// The `let` keys of such values that have no sort of their own
    /// ([`StructuredTermBuilder::sorted_by_position`]): list brackets.
    unsorted: BTreeSet<ProvenanceKey>,
    /// The sort each such value is inferred and lowered at, by its `let` key:
    /// the one its uses meet at, or the ascription of brackets.
    value_sorts: BTreeMap<ProvenanceKey, SemanticSortRef>,
}

/// Whether a record may leave fields out, and why: a pattern's omitted
/// fields are unconstrained, and an update's are its base's (F5).
#[derive(Clone, Copy)]
pub(super) struct Partial<'a> {
    pub(super) subject: bool,
    pub(super) update: Option<&'a DescriptorTerm>,
    /// Whether the record is a pattern ending in `..`, which may name no
    /// field at all, `Ctor { .. }`.
    pub(super) open: bool,
}

impl<'a> Partial<'a> {
    pub(super) const fn new(subject: bool, update: Option<&'a DescriptorTerm>, open: bool) -> Self {
        Self {
            subject,
            update,
            open,
        }
    }

    /// The record's arguments in field order, a field it leaves out `None`.
    fn ordered<'b>(
        self,
        arguments: &'b krs_ir::Arguments<krs_ir::DescriptorStage>,
        fields: &[(ProductionFieldId, SemanticSortRef)],
    ) -> Result<Vec<Option<&'b DescriptorTerm>>, String> {
        order_record_arguments(
            arguments,
            fields,
            self.subject || self.update.is_some(),
            self.update.is_some() || (self.subject && self.open),
        )
    }
}

/// The record a term lowers: in a pattern the alias it is the record of,
/// if that alias is a record update's base, and in a result its update's
/// base (F5).
#[derive(Default)]
pub(super) struct RecordContext<'a> {
    pub(super) alias: Option<String>,
    pub(super) update: Option<&'a DescriptorTerm>,
    pub(super) subject: bool,
    /// Whether the record is a pattern ending in `..` ([`Partial::open`]).
    pub(super) open: bool,
    /// The record's own key, which anchors the wildcards of the fields an open pattern leaves
    /// out where the sentence has no pattern key: a `cells!` entry's group record.
    pub(super) key: Option<&'a ProvenanceKey>,
}

impl RecordContext<'_> {
    /// The record's arguments in field order, a field it leaves out `None`.
    fn ordered<'a>(
        &self,
        arguments: &'a krs_ir::Arguments<krs_ir::DescriptorStage>,
        fields: &[(ProductionFieldId, SemanticSortRef)],
    ) -> Result<Vec<Option<&'a DescriptorTerm>>, String> {
        order_record_arguments(
            arguments,
            fields,
            self.subject || self.update.is_some(),
            self.update.is_some() || (self.subject && self.open),
        )
    }
}

impl StructuredTermBuilder<'_> {
    /// Infers the sorts of `term`'s binders against `expected_sort`
    /// ([`Self::infer_term`]), locating an invalid-term error at the
    /// innermost term with an authored range.
    pub(super) fn infer(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        self.infer_term(term, expected_sort, subject)
            .map_err(|error| self.locate(error, term))
    }

    /// Checks that `term`, of sort `actual`, is admissible at the expected
    /// sort ([`Self::admit`]).
    fn admit_term(
        &self,
        term: &DescriptorTerm,
        actual: &SemanticSortRef,
        expected: Option<&SemanticSortRef>,
        detail: impl FnOnce(&SemanticSortRef) -> String,
    ) -> Result<(), DescriptorLoweringError> {
        self.admit(
            Self::term_key(term),
            || super::collection_types::spelling(term),
            actual,
            expected,
            detail,
        )
    }

    /// Checks that a term of sort `actual` at `key` is admissible at the
    /// expected sort. Every admissibility test of inference goes through
    /// here, so the error names why the term is rejected: at a typed element
    /// position whose element sort `actual` is not below, the declared
    /// element type (`collection-element-sort`, naming `what` and the
    /// position), and anywhere else the two sorts (`invalid-term`, `detail`
    /// of the expected sort).
    pub(super) fn admit(
        &self,
        key: &ProvenanceKey,
        what: impl FnOnce() -> String,
        actual: &SemanticSortRef,
        expected: Option<&SemanticSortRef>,
        detail: impl FnOnce(&SemanticSortRef) -> String,
    ) -> Result<(), DescriptorLoweringError> {
        let Some(expected) = expected else {
            return Ok(());
        };
        if semantic_is_subsort(actual, expected, self.sort_parents) {
            return Ok(());
        }
        Err(self.inadmissible(key, what, actual, detail(expected)))
    }

    /// The error for a term of sort `actual` at `key` that is not
    /// admissible where it stands ([`Self::admit`]).
    fn inadmissible(
        &self,
        key: &ProvenanceKey,
        what: impl FnOnce() -> String,
        actual: &SemanticSortRef,
        detail: String,
    ) -> DescriptorLoweringError {
        if let Some(site) = self.collections.typing.element_at(key)
            && !semantic_is_subsort(actual, &site.sort, self.sort_parents)
        {
            return super::collection_types::element_mismatch(
                self.descriptor,
                site,
                &what(),
                &super::overload::sort_name(actual),
                key,
            );
        }
        self.invalid_term(detail)
    }

    /// [`Self::infer`] for the key of a map a pattern looks up, matched at
    /// its root as a pattern is.
    pub(super) fn infer_key(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
    ) -> Result<(), DescriptorLoweringError> {
        let enclosing = std::mem::replace(&mut self.in_key, true);
        let inferred = self.infer(term, expected_sort, true);
        self.in_key = enclosing;
        inferred
    }

    /// [`Self::lower`] for the key of a map a pattern looks up. In a sentence
    /// whose pattern meets evaluated terms and gathers guards, the key's sort
    /// projections, and the collection reads KRS projects below `KItem`, are
    /// guarded ([`super::set_instances`]).
    pub(super) fn lower_key(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let enclosing = std::mem::replace(&mut self.in_key, true);
        let lowered = if self.in_guarded_key() {
            self.lower_key_root(term, expected_sort, true)
        } else {
            self.lower(term, expected_sort, true)
        };
        self.in_key = enclosing;
        lowered
    }

    /// Whether the term being lowered stands in a looked-up key whose
    /// projections are guarded: a key of a pattern over evaluated terms,
    /// which the native frontends read with no projection on its left side,
    /// in a sentence that gathers guards.
    fn in_guarded_key(&self) -> bool {
        self.in_key
            && self.instance_guards.is_some()
            && super::function_patterns::matches_evaluated_sentence(self.descriptor.payload())
    }

    /// Whether no construct that computes encloses the term being lowered in
    /// a guarded key, where it is matched.
    fn key_matched(&self) -> bool {
        self.instance_guards
            .as_ref()
            .is_some_and(super::set_instances::InstanceGuards::matched)
    }

    /// Enters (`true`) or leaves the operands of a construct that computes in
    /// a guarded key.
    fn key_computes(&mut self, entering: bool) {
        if let Some(guards) = self.instance_guards.as_mut() {
            guards.compute(entering);
        }
    }

    /// The root of a guarded key, which a map holds as a `KItem`: a
    /// projection `k::project!(S, t)` there is the key `t` with the guard
    /// `isS(t)`, and a read KRS projects below `KItem` is the read itself
    /// with the guard that it has the sort.
    fn lower_key_root(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let active = self
            .instance_guards
            .as_ref()
            .is_some_and(super::set_instances::InstanceGuards::active);
        match term {
            DescriptorTerm::SortTest {
                key,
                kind: SortTestKind::Projection,
                sort,
                operand,
            } if !active => {
                let lowered = (|| {
                    self.sort_test_result(key, SortTestKind::Projection, sort, false)?;
                    let operand_sort = self.sort_test_operand_sort(operand, false);
                    let operand = self.lower_key_root(operand, operand_sort.as_ref(), false)?;
                    self.require_sort(key.clone(), semantic_sort_ref(&sort.sort), &operand)?;
                    Ok(operand)
                })();
                lowered.map_err(|error| self.locate(error, term))
            }
            DescriptorTerm::Application { .. } if !active => {
                self.lower_key_application(term, expected_sort, subject, true)
            }
            _ => self.lower(term, expected_sort, subject),
        }
    }

    /// An application in a guarded key. A collection read KRS projects to a
    /// sort `S` below `KItem` (a typed collection's, or one at a typed
    /// position) is a projection on a left side as `k::project!` is, and is
    /// guarded as one: at the key's `root` it is the read at `KItem`, the
    /// sort K's read has, with the guard `isS(read)`, and no projection is
    /// evaluated; at a matched position below it, a fresh variable of sort `S`
    /// equated with the read; below a construct that computes, the projected
    /// read with the guard `isS(read)`.
    ///
    /// A function's application at a matched position is the key's value,
    /// looked up, except in two cases, where it is a fresh name `K` of its sort
    /// and the guard `K ==K value` selects the entry whose key is that value
    /// (a map holds a key once, so the selection is the lookup):
    ///
    /// - a projection, or a projected read, below it was guarded: matching
    ///   evaluates a looked-up key before the sentence's condition, so the
    ///   projection would be evaluated before the guard that it is defined,
    ///   and a backend may abort on a projection that does not apply. As a
    ///   fresh name the value is computed in the condition only, after the
    ///   projection's guard, which `andThenBool` evaluates first (the guards
    ///   are conjoined in the order they are made, the operands' before the
    ///   application's own); the selection is the price of that order;
    /// - the key is an equation's function context's, whose cells the
    ///   equation matches as written ([`Self::key_matched_as_written`]).
    fn lower_key_application(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
        root: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let DescriptorTerm::Application { reference, .. } = term else {
            unreachable!("only an application is lowered as one");
        };
        let matched = self.key_matched();
        let computes = self.computes(term);
        let guards_before = self.key_guards();
        if computes {
            self.key_computes(true);
        }
        let lowered = self.lower_term(term, expected_sort, subject);
        if computes {
            self.key_computes(false);
        }
        let lowered = lowered.map_err(|error| self.locate(error, term))?;
        // A guard made while the operands were lowered guards a projection
        // below this application.
        let guarded_below = self.key_guards() > guards_before;
        let key = reference.key.clone();
        let lowered = match self.narrowing_read(&lowered) {
            None => lowered,
            Some(read) => {
                let sort = lowered.sort().clone();
                let guarded = if root {
                    self.require_sort(key.clone(), sort, &read).map(|()| read)
                } else if matched {
                    return self
                        .guard_equal(key, sort, read)
                        .map_err(|error| self.locate(error, term));
                } else {
                    self.require_sort(key.clone(), sort, &read)
                        .map(|()| lowered)
                };
                guarded.map_err(|error| self.locate(error, term))?
            }
        };
        if computes
            && matched
            && (guarded_below || self.key_matched_as_written() || self.holds_partial(&lowered))
        {
            let sort = lowered.sort().clone();
            return self
                .guard_equal(key, sort, lowered)
                .map_err(|error| self.locate(error, term));
        }
        Ok(lowered)
    }

    /// Whether `term` evaluates a construct that has a value only on part of its domain (a
    /// lookup, a list read, a projection: [`krs_ir_levels::definedness`]). Matching evaluates a
    /// looked-up key before the sentence's condition, where nothing can test that the construct
    /// has a value first, so a key that computes one is a fresh name the condition equates with
    /// its value, and the condition tests the construct before it (NT-37).
    fn holds_partial(&self, term: &SemanticTerm) -> bool {
        let sorts = krs_ir_levels::definedness::Sorts::new(
            self.k_item_sort.clone(),
            self.sort_parents.iter().flat_map(|(subsort, parents)| {
                parents
                    .iter()
                    .map(move |parent| (subsort.clone(), parent.clone()))
            }),
        );
        krs_ir_levels::definedness::holds_partial(term, true, &sorts)
    }

    /// The number of guards the sentence's keys and instances have made.
    fn key_guards(&self) -> usize {
        self.instance_guards
            .as_ref()
            .map_or(0, super::set_instances::InstanceGuards::len)
    }

    /// Whether the key being lowered is one an equation's function context
    /// looks up (finding NT-18-2). The context's cells are part of the
    /// equation's left side, which the equation matches against the
    /// configuration as written: an application there would match only a
    /// configuration that holds it unevaluated, never the value it computes.
    /// So a key that computes is a fresh name the equation's condition
    /// equates with the key's value.
    fn key_matched_as_written(&self) -> bool {
        matches!(
            self.descriptor.payload(),
            DescriptorPayload::StructuredRule(rule)
                if rule.sentence_kind == krs_ir::SentenceKind::Equation
        )
    }

    /// A projection `k::project!(S, t)` below a guarded key's root: at a
    /// matched position, where the key's sort `S` is needed, a fresh variable
    /// `V` of sort `S` with the guard `V ==K t`, which holds exactly when `t`
    /// is that `S` and holds no projection; below a construct that computes,
    /// the projection, with the guard `isS(t)`, and the outermost application
    /// above it a fresh name its guard equates with the application's value
    /// ([`Self::lower_key_application`]), so the projection is evaluated only
    /// once `isS(t)` held.
    fn lower_key_projection(
        &mut self,
        key: &ProvenanceKey,
        sort: &krs_ir::DescriptorSortReference,
        operand: &DescriptorTerm,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let result = self.sort_test_result(key, SortTestKind::Projection, sort, false)?;
        let target = semantic_sort_ref(&sort.sort);
        let operand_sort = self.sort_test_operand_sort(operand, false);
        let matched = self.key_matched();
        // The operand is computed: the guard or the projection reads its value.
        self.key_computes(true);
        let lowered = self.lower(operand, operand_sort.as_ref(), false);
        self.key_computes(false);
        let operand = lowered?;
        if matched {
            return self.guard_equal(key.clone(), result, operand);
        }
        self.require_sort(key.clone(), target.clone(), &operand)?;
        Ok(SemanticTerm::application(
            semantic_origin(self.descriptor, key.clone(), "term-sort-test")?,
            result,
            ApplicationRef::Generated(GeneratedOperation::SortProjection(target)),
            vec![operand],
        ))
    }

    /// The read `lowered` is at `KItem`, the sort K's read returns, when KRS
    /// projects it to a sort below (a read of a typed collection, or at a
    /// typed position), which is a projection on a left side as `k::project!`
    /// is.
    fn narrowing_read(&self, lowered: &SemanticTerm) -> Option<SemanticTerm> {
        use krs_ir_levels::SemanticTermKind as Kind;
        if *lowered.sort() == self.k_item_sort {
            return None;
        }
        let origin = lowered.origin().clone();
        let sort = self.k_item_sort.clone();
        match lowered.kind() {
            Kind::Map(operands) if operands.operation().spec().is_projected() => {
                Some(SemanticTerm::typed_map(origin, sort, (**operands).clone()))
            }
            Kind::List(operands) if operands.operation().spec().is_projected() => {
                Some(SemanticTerm::list(origin, sort, (**operands).clone()))
            }
            Kind::Set(operands) if operands.operation().spec().is_projected() => {
                Some(SemanticTerm::set(origin, sort, (**operands).clone()))
            }
            _ => None,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Exhaustive inference over the closed descriptor term sum."
    )]
    fn infer_term(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        match term {
            // A name an enclosing `let` binds is local (KF-032): its sort is
            // checked when it is lowered. A name of a value with no sort of its
            // own gives it the sort it stands at ([`Self::use_positioned`]).
            DescriptorTerm::Variable { name, .. }
                if !self.is_inferring_local(name) && self.is_let_local(name) =>
            {
                if let Some(expected) = expected_sort {
                    self.use_positioned(name, expected);
                }
            }
            DescriptorTerm::Variable { key, name, .. } => {
                if !self.binding_names.contains(name) && !self.is_inferring_local(name) {
                    return Err(self.invalid_term(format!("unbound variable {name:?}")));
                }
                if subject {
                    self.subject_keys
                        .entry(name.clone())
                        .or_insert_with(|| key.clone());
                }
                if let Some(sort) = self.configuration_variables.get(name) {
                    let sort_parents = self.sort_parents;
                    self.admit_term(term, sort, expected_sort, |expected| {
                        // The read is the start value at its declared sort; a narrower sort is
                        // the projection's, which has a value where the start value has it.
                        let wanted = super::overload::sort_name(expected);
                        let narrow = if semantic_is_subsort(expected, sort, sort_parents) {
                            format!(", or narrow the read with `k::project!({wanted}, {name})`")
                        } else {
                            String::new()
                        };
                        format!(
                            "configuration variable `{name}` of sort {sort} is not admissible at sort {expected}: it stands for the value given at start, a term of its declared sort; declare the parameter at that sort (`{name}: {wanted}`){narrow}"
                        )
                    })?;
                }
                if let Some(expected) = expected_sort {
                    self.check_declared_binder(term, name, expected)?;
                    self.binding_constraints
                        .entry(name.clone())
                        .or_default()
                        .insert(expected.clone());
                    self.constraint_sites
                        .entry((name.clone(), expected.clone()))
                        .or_insert_with(|| key.clone());
                }
            }
            // A readable instance child's result brackets end their spine in the rest the
            // subject's same child matched, which the elaboration names after the binders' sorts
            // are inferred: it is the rest of the list the spine's levels build, of the sort they
            // expect, and constrains no binder. The configuration rule names each list cell's
            // unnamed rest before its terms are inferred; the transport refuses one anywhere else.
            DescriptorTerm::KeptRest { .. } if self.readable && expected_sort.is_some() => {}
            DescriptorTerm::KeptRest { .. } => {
                return Err(self.invalid_term(KEPT_REST_UNNAMED));
            }
            DescriptorTerm::MapEntries { key, entries, rest } => {
                return self.infer_map_pattern(
                    key,
                    entries,
                    rest.as_deref(),
                    expected_sort,
                    subject,
                );
            }
            DescriptorTerm::Wildcard { key } => {
                if !subject && !self.result_wildcards {
                    return Err(self.refused_position(key, "`_`"));
                }
                if expected_sort.is_none() {
                    return Err(self.invalid_term("wildcard has no expected production-field sort"));
                }
            }
            DescriptorTerm::Literal { literal, .. } => {
                let (sort, spelling) = match literal {
                    krs_ir::DescriptorLiteral::Int(value) => (BuiltinSort::Int, value.clone()),
                    krs_ir::DescriptorLiteral::Bool(value) => {
                        (BuiltinSort::Bool, value.to_string())
                    }
                    krs_ir::DescriptorLiteral::String(value) => {
                        (BuiltinSort::String, format!("{value:?}"))
                    }
                    krs_ir::DescriptorLiteral::Float(token) => (BuiltinSort::Float, token.clone()),
                };
                let sort = SemanticSortRef::Builtin(sort);
                self.admit_term(term, &sort, expected_sort, |expected| {
                    format!(
                        "literal `{spelling}` of sort {sort} is not admissible at sort {expected}"
                    )
                })?;
            }
            DescriptorTerm::Application {
                reference,
                arguments,
                instance,
                update,
                open,
                ..
            } => self.infer_application(
                reference,
                arguments,
                instance,
                expected_sort,
                Partial::new(subject, update.as_deref(), *open),
            )?,
            DescriptorTerm::BuiltinToken { sort, value, .. } => {
                let sort = SemanticSortRef::Builtin(*sort);
                self.admit_term(term, &sort, expected_sort, |expected| {
                    format!(
                        "builtin token `{value}` of sort {sort} is not admissible at sort {expected}"
                    )
                })?;
            }
            DescriptorTerm::Anonymous { key, sort, .. } => {
                if !subject {
                    return Err(self.refused_position(key, "`k::anonymous!`"));
                }
                let sort = semantic_sort_ref(&sort.sort);
                self.admit_term(term, &sort, expected_sort, |expected| {
                    format!(
                        "`k::anonymous!` occurrence of sort {sort} is not admissible at sort {expected}"
                    )
                })?;
            }
            DescriptorTerm::Lexeme { key, sort, text } => {
                let sort = self.lexeme_sort(key, sort, text)?;
                self.admit_term(term, &sort, expected_sort, |expected| {
                    format!(
                        "`k::lexeme!` token {text:?} has sort {sort}, which is not admissible at sort {expected}"
                    )
                })?;
            }
            DescriptorTerm::OrBool { arguments, .. } => {
                if arguments.len() < 2 {
                    return Err(self.invalid_term("or_bool requires at least two operands"));
                }
                let bool_sort = SemanticSortRef::Builtin(BuiltinSort::Bool);
                self.admit_term(term, &bool_sort, expected_sort, |expected| {
                    format!("`k::or_bool!` of sort Bool is not admissible at sort {expected}")
                })?;
                for argument in arguments {
                    self.infer(argument, Some(&bool_sort), subject)?;
                }
            }
            DescriptorTerm::Cell {
                key,
                declaration,
                fields,
                open,
                update,
                ..
            } => {
                let k_item = self.k_item_sort.clone();
                let whole_group = expected_sort.is_some_and(|expected| {
                    *expected == SemanticSortRef::Cell(declaration.clone())
                });
                // At a group cell's own position a record of another struct is the record's
                // mistake ([`super::cell_states::foreign_group_term`]), as it is told where the
                // record is read as the cell's entry, before it is a term of another sort.
                if let Some(SemanticSortRef::Cell(group)) = expected_sort
                    && !whole_group
                    && let Ok(identity) = self.cell_identity_for_declaration(group)
                    && let Ok(cell) =
                        super::references::require_cell_field(identity, self.declarations)
                    && let Some(refusal) =
                        super::cell_states::foreign_group_term(self.descriptor, cell, term)
                {
                    return Err(refusal);
                }
                if let Some(expected) = expected_sort
                    && !whole_group
                    && !semantic_is_subsort(&k_item, expected, self.sort_parents)
                {
                    return Err(self.invalid_term(
                        "complete cell term is not admissible at the expected sort",
                    ));
                }
                // A `..` pattern leaves children unconstrained, and an update
                // takes them from its base (F5). A built term's `..` names no
                // value for a child it leaves out: no group was matched there
                // to keep it from (a `?` group a result creates with `Some(..)`).
                let partial = (*open && subject) || update.is_some();
                self.infer_cell_fields(key, declaration, fields, subject, partial)?;
            }
            DescriptorTerm::SortTest {
                key,
                kind,
                sort,
                operand,
            } => {
                let subject = subject && !self.in_key;
                let result = self.sort_test_result(key, *kind, sort, subject)?;
                self.admit_term(term, &result, expected_sort, |expected| {
                    format!(
                        "{} has sort {result}, which is not admissible at sort {expected}",
                        sort_test_macro(*kind)
                    )
                })?;
                let operand_sort = self.sort_test_operand_sort(operand, subject);
                self.infer(operand, operand_sort.as_ref(), subject)?;
            }
            DescriptorTerm::As {
                key, name, pattern, ..
            } => {
                if !subject {
                    return Err(self.refused_position(key, "`name @ pattern`"));
                }
                if !self.binding_names.contains(name) && !self.is_inferring_local(name) {
                    return Err(self.invalid_term(format!("unbound variable {name:?}")));
                }
                if let Some(expected) = expected_sort {
                    self.check_declared_binder(term, name, expected)?;
                    self.binding_constraints
                        .entry(name.clone())
                        .or_default()
                        .insert(expected.clone());
                }
                // The alias names the term the pattern matched, so it is
                // bounded by the pattern's own sort as well as the position's.
                // A declared alias has its declared sort, which the pattern's
                // injects into, as every occurrence of a declared binder does
                // (KF-009): the declaration, not the pattern, is its sort.
                if !self.declared_binders.contains_key(name)
                    && let Some(sort) = self.pattern_head_sort(pattern)
                {
                    self.binding_constraints
                        .entry(name.clone())
                        .or_default()
                        .insert(sort);
                }
                self.infer(pattern, expected_sort, subject)?;
            }
            DescriptorTerm::Or { key, alternatives } => {
                self.infer_pattern_or(key, alternatives, expected_sort, subject)?;
            }
            DescriptorTerm::Matches {
                key,
                subject: tested,
                pattern,
            } => self.infer_matches(key, tested, pattern, expected_sort, subject)?,
            DescriptorTerm::Let {
                key,
                pattern,
                sort,
                value,
                body,
            } => self.infer_let(
                key,
                pattern,
                sort.as_ref(),
                value,
                body,
                expected_sort,
                subject,
            )?,
            // A closure is only the operand of `ml::exists`, which
            // `infer_predicate` reads (KF-039).
            DescriptorTerm::Closure { key, .. } => {
                return Err(self.invalid_ml(
                    key,
                    "closures introduce quantified binders only inside ml::exists".to_owned(),
                ));
            }
            DescriptorTerm::Rewrite {
                key,
                to_key,
                from,
                to,
                ..
            } => {
                if !subject {
                    return Err(self.refused_position(key, "`k::rewrite!`"));
                }
                // Both images are inferred: the left side binds like the
                // subject, the right side uses its bindings (KF-011).
                let (from_sort, to_sort) =
                    self.rewrite_side_sorts(expected_sort, from, to.as_deref());
                self.infer(from, from_sort.as_ref(), true)?;
                if let Some(to) = to {
                    self.infer(to, to_sort.as_ref(), false)?;
                } else {
                    // `()` is `.K`, a term of sort K, so it stands where K is admissible: at a
                    // place of sort K, or as a whole K-sequence item, which the rewrite removes
                    // ([`Self::lower_k_item`]). A place whose sort inference does not know yet is
                    // judged where the rewrite is lowered ([`Self::lower_rewrite`]).
                    self.admit(
                        to_key,
                        || "()".to_owned(),
                        &SemanticSortRef::k_sequence(),
                        to_sort.as_ref(),
                        |expected| {
                            format!("`()` (.K) of sort K is not admissible at sort {expected}")
                        },
                    )
                    .map_err(|error| {
                        error.within(self.descriptor.id(), self.authored_range(to_key).as_deref())
                    })?;
                }
            }
        }
        Ok(())
    }

    /// Whether an enclosing `let` or `ml::exists` binds `name`, while
    /// inferring or lowering.
    pub(super) fn is_let_local_name(&self, name: &str) -> bool {
        self.is_let_local(name) || self.let_local(name).is_some()
    }

    /// Enters the scope of local binder names while inferring: a `let`
    /// body's, or an `ml::exists` closure's (KF-039).
    pub(super) fn push_let_names(&mut self, names: BTreeSet<String>) {
        self.locals
            .let_names
            .push(names.into_iter().map(|name| (name, None)).collect());
    }

    /// The sort a name the innermost enclosing `let` that binds it is known
    /// to give it while inferring, if any.
    pub(super) fn let_local_sort(&self, name: &str) -> Option<SemanticSortRef> {
        self.locals
            .let_names
            .iter()
            .rev()
            .find_map(|names| names.get(name))
            .cloned()
            .flatten()
    }

    /// Leaves the innermost scope [`Self::push_let_names`] entered.
    pub(super) fn pop_let_names(&mut self) {
        self.locals.let_names.pop();
    }

    /// Enters the scope of local binders while lowering.
    pub(super) fn push_let_scope(
        &mut self,
        scope: BTreeMap<String, (SemanticId, SemanticSortRef)>,
    ) {
        self.locals.let_scopes.push(scope);
    }

    /// Leaves the innermost scope [`Self::push_let_scope`] entered.
    pub(super) fn pop_let_scope(&mut self) {
        self.locals.let_scopes.pop();
    }

    /// The sorts the sides of a `k::rewrite!` are inferred at (KF-011): the
    /// position's when it has one; otherwise each side has its own sort, and
    /// a bare `_` on the left takes the sort the right side states, as in
    /// `name -> k::rewrite!(_ => value)`.
    fn rewrite_side_sorts(
        &self,
        expected_sort: Option<&SemanticSortRef>,
        from: &DescriptorTerm,
        to: Option<&DescriptorTerm>,
    ) -> (Option<SemanticSortRef>, Option<SemanticSortRef>) {
        if let Some(expected) = expected_sort {
            return (Some(expected.clone()), Some(expected.clone()));
        }
        let from_sort = matches!(from, DescriptorTerm::Wildcard { .. })
            .then(|| to.and_then(|to| self.stated_sort(to)))
            .flatten();
        (from_sort, None)
    }

    /// The sort a term states without inference: a binder's declared or
    /// already-resolved sort, a declared constructor's result, or a literal's.
    fn stated_sort(&self, term: &DescriptorTerm) -> Option<SemanticSortRef> {
        match term {
            DescriptorTerm::Variable { name, .. } => self
                .declared_binders
                .get(name)
                .map(|(sort, _)| sort.clone())
                .or_else(|| self.binding_sorts.get(name).cloned())
                .or_else(|| {
                    self.binding_constraints
                        .get(name)
                        .filter(|sorts| sorts.len() == 1)
                        .and_then(|sorts| sorts.first().cloned())
                }),
            DescriptorTerm::Literal { literal, .. } => {
                Some(SemanticSortRef::Builtin(match literal {
                    krs_ir::DescriptorLiteral::Int(_) => BuiltinSort::Int,
                    krs_ir::DescriptorLiteral::Bool(_) => BuiltinSort::Bool,
                    krs_ir::DescriptorLiteral::String(_) => BuiltinSort::String,
                    krs_ir::DescriptorLiteral::Float(_) => BuiltinSort::Float,
                }))
            }
            _ => self.pattern_head_sort(term),
        }
    }

    /// Lowers `k::rewrite!(from => to)` (KF-011) at the join of its sides'
    /// sorts. At a whole K-sequence `item` the left side is that one item, typed by the item's
    /// place ([`head_item_sort`]), never by the right side; `()` on the right is `.K`, which
    /// there removes the item and keeps the item's sort, and anywhere else stands only where K
    /// is admissible.
    fn lower_rewrite(
        &mut self,
        key: &ProvenanceKey,
        to_key: &ProvenanceKey,
        from: &DescriptorTerm,
        to: Option<&DescriptorTerm>,
        expected_sort: Option<&SemanticSortRef>,
        item: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let (from_sort, to_sort) = if item {
            let k_item = self.k_item_sort.clone();
            (head_item_sort(from, expected_sort, &k_item).cloned(), None)
        } else {
            self.rewrite_side_sorts(expected_sort, from, to)
        };
        let from = self.lower(from, from_sort.as_ref(), true)?;
        let (sort, to) = match to {
            Some(to) => {
                let to = self.lower(to, to_sort.as_ref(), false)?;
                let sort = match expected_sort.filter(|_| !item) {
                    Some(expected) => expected.clone(),
                    None => self.join_sort(from.sort(), to.sort()).ok_or_else(|| {
                        self.invalid_local_rewrite(
                            key,
                            format!(
                                "the sides of `k::rewrite!` have sorts `{}` and `{}`, which share no sort",
                                super::overload::sort_name(from.sort()),
                                super::overload::sort_name(to.sort())
                            ),
                        )
                    })?,
                };
                // At the join `K`, a side of a sort below it is its one-item sequence.
                (sort.clone(), Self::at_place(to, Some(&sort)))
            }
            // A whole K-sequence item keeps the removed item's sort. Anywhere else the rewrite
            // has its place's sort, or, where the place states none (a parametric field whose
            // instance its arguments solve), the sort it takes from its left side; `.K` must be
            // a value of that sort.
            None => (
                if item {
                    from.sort().clone()
                } else {
                    let sort = expected_sort.unwrap_or(from.sort()).clone();
                    self.admit(
                        to_key,
                        || "()".to_owned(),
                        &SemanticSortRef::k_sequence(),
                        Some(&sort),
                        |expected| {
                            format!("`()` (.K) of sort K is not admissible at sort {expected}")
                        },
                    )
                    .map_err(|error| {
                        error.within(self.descriptor.id(), self.authored_range(to_key).as_deref())
                    })?;
                    sort
                },
                SemanticTerm::k_sequence(
                    semantic_origin(self.descriptor, to_key.clone(), "rule-local-rewrite-dot-k")?,
                    SemanticSortRef::k_sequence(),
                    Vec::new(),
                ),
            ),
        };
        let from = Self::at_place(from, Some(&sort));
        Ok(SemanticTerm::rewrite(
            semantic_origin(self.descriptor, key.clone(), "rule-local-rewrite")?,
            sort,
            from,
            to,
        )?)
    }

    /// The least sort both `left` and `right` inject into, if there is one.
    pub(super) fn join_sort(
        &self,
        left: &SemanticSortRef,
        right: &SemanticSortRef,
    ) -> Option<SemanticSortRef> {
        let mut common = semantic_sort_closure(left, self.sort_parents);
        let right = semantic_sort_closure(right, self.sort_parents);
        common.retain(|sort| right.contains(sort));
        let least = common
            .iter()
            .filter(|candidate| {
                !common.iter().any(|other| {
                    other != *candidate && semantic_is_subsort(other, candidate, self.sort_parents)
                })
            })
            .cloned()
            .collect::<Vec<_>>();
        match least.as_slice() {
            [sort] => Some(sort.clone()),
            _ => None,
        }
    }

    fn invalid_local_rewrite(
        &self,
        key: &ProvenanceKey,
        reason: String,
    ) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidLocalRewrite {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    /// Whether an enclosing `let` statement binds `name` (KF-032).
    fn is_let_local(&self, name: &str) -> bool {
        self.locals
            .let_names
            .iter()
            .any(|names| names.contains_key(name))
    }

    /// Infers one `let pattern = value;` statement and the rest of its block
    /// (K's `#let`, KF-032), a term at its body's sort outside every
    /// pattern. The pattern's names are local binders (BIND-1) scoped over
    /// the pattern and the body; the value is outside their scope. A bare
    /// `let x = v` (or `let _ = v`) takes the ascribed sort or the value's;
    /// a constructor pattern's names take their sorts from the pattern.
    #[expect(
        clippy::too_many_arguments,
        reason = "One `let` statement has five parts besides the builder state."
    )]
    fn infer_let(
        &mut self,
        key: &ProvenanceKey,
        pattern: &DescriptorTerm,
        sort: Option<&krs_ir::DescriptorSortReference>,
        value: &DescriptorTerm,
        body: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        if self.locals.inferring.is_some() || self.locals.scope.is_some() {
            return Err(self.refused_position(key, "a `let` block"));
        }
        if self.local_function_in_pattern(subject) {
            return Err(self.local_function_matched(key, false));
        }
        super::function_patterns::check_local_pattern(
            self.descriptor,
            pattern,
            self.catalog,
            self.sort_parents,
        )?;
        let ascribed = sort.map(|sort| semantic_sort_ref(&sort.sort));
        let mut occurrences = Vec::new();
        pattern_names(pattern, &mut occurrences);
        let names = occurrences
            .iter()
            .map(|(name, _)| name.clone())
            .collect::<BTreeSet<_>>();
        let mut sorts = BTreeMap::new();
        if is_bare_let_pattern(pattern) {
            for name in &names {
                sorts.insert(name.clone(), ascribed.clone());
            }
        } else {
            // Brackets are the list the value is, as far as it is known before the pattern.
            let expected = ascribed.clone().or_else(|| {
                names_its_list_by_position(pattern)
                    .then(|| self.operand_sort(value))
                    .flatten()
            });
            let outer = std::mem::take(&mut self.binding_constraints);
            self.locals.inferring = Some(names.clone());
            let inferred = self.infer(pattern, expected.as_ref(), true);
            self.locals.inferring = None;
            let constraints = std::mem::replace(&mut self.binding_constraints, outer);
            inferred?;
            for name in &names {
                let candidates = constraints
                    .get(name)
                    .map(|constraints| {
                        most_specific_common_descendants(constraints, self.sort_parents)
                    })
                    .unwrap_or_default();
                let [sort] = candidates.as_slice() else {
                    return Err(self.invalid_let(
                        key,
                        format!("`{name}` in this `let` pattern has no single sort its occurrences share"),
                    ));
                };
                sorts.insert(name.clone(), Some(sort.clone()));
            }
        }
        let registered = self.infer_let_value(key, pattern, ascribed.as_ref(), value)?;
        let deferred = registered.as_ref().is_some_and(|(_, root)| root == key);
        // A name the pattern binds whole has its value's sort, as far as it
        // is known before the body (a later pass knows more), so that an
        // operator or a method whose operand it is chooses as its value
        // would; a destructured name has the sort its pattern gives it.
        let known = names
            .iter()
            .map(|name| {
                let sort = match sorts.get(name) {
                    Some(Some(sort)) => Some(sort.clone()),
                    _ => self.operand_sort(value),
                };
                (name.clone(), sort)
            })
            .collect();
        self.locals.let_sorts.insert(key.clone(), sorts);
        self.locals.let_names.push(known);
        let scope = self.locals.let_names.len() - 1;
        if let Some((name, root)) = &registered {
            self.locals
                .positioned
                .insert((scope, name.clone()), root.clone());
        }
        let inferred = self.infer(body, expected_sort, false);
        if let Some((name, _)) = &registered {
            self.locals.positioned.remove(&(scope, name.clone()));
        }
        self.locals.let_names.pop();
        inferred?;
        if deferred && let Some((name, _)) = &registered {
            self.infer_positioned_value(key, name, value)?;
        }
        Ok(())
    }

    /// Infers a `let` statement's value, unless its local's uses decide where it is read: a local
    /// names its value, so the value means at each use what it means written there. A name the
    /// pattern binds whole with no ascription defers the value to
    /// [`Self::infer_positioned_value`], once the body has given its uses' sorts. The name such a
    /// value is bound to, with its root: the `let` whose value it names, its own (`key`), or the
    /// one a local it is bound to names (a chain `let c = b`, or a block whose result is `b`).
    ///
    /// An ascription `let y: S = v` is a sort test of the value, which keeps its own sort and
    /// gives the name `S`, so the uses do not reach the value; only a value with no sort of its
    /// own (list brackets, [`Self::sorted_by_position`]) is read at `S`, the one reading under
    /// which the test can hold. A destructuring pattern reads parts of the value, the sorts its
    /// pattern gives them, and no name names the whole value: the value has its own sort.
    fn infer_let_value(
        &mut self,
        key: &ProvenanceKey,
        pattern: &DescriptorTerm,
        ascribed: Option<&SemanticSortRef>,
        value: &DescriptorTerm,
    ) -> Result<Option<(String, ProvenanceKey)>, DescriptorLoweringError> {
        let DescriptorTerm::Variable { name, .. } = pattern else {
            self.infer(value, None, false)?;
            return Ok(None);
        };
        if let Some(ascribed) = ascribed {
            let read_at = (self.sorted_by_position(value)
                || Self::ascribed_token_from_string(value))
            .then_some(ascribed);
            if let Some(sort) = read_at {
                self.locals.value_sorts.insert(key.clone(), sort.clone());
            }
            self.infer(value, read_at, false)?;
            return Ok(None);
        }
        let denoted = denotation(value);
        let named = match denoted.term {
            DescriptorTerm::Variable { name, .. } if !denoted.binds(name) => {
                self.positioned_let(name)
            }
            _ => None,
        };
        if named.is_some() {
            self.infer(value, None, false)?;
        } else if self.sorted_by_position(value) {
            self.locals.unsorted.insert(key.clone());
        }
        Ok(Some((name.clone(), named.unwrap_or_else(|| key.clone()))))
    }

    /// Whether `value` denotes an unannotated `token::from_string(..)` whose target token sort
    /// comes from an explicit `let x: T = ...` type ascription without routing un-ascribed
    /// `let` bindings into list-bracket diagnostics.
    fn ascribed_token_from_string(value: &DescriptorTerm) -> bool {
        let denoted = denotation(value);
        matches!(
            denoted.term,
            DescriptorTerm::Application {
                reference,
                instance,
                ..
            } if matches!(
                reference.application,
                DescriptorApplicationRef::Token(TokenOperation::FromString)
            ) && instance.is_empty()
        )
    }

    /// Whether `value` has no sort of its own, so that the position it is read at decides what
    /// it denotes: what it denotes where it is used ([`denotation`]) is list brackets, which
    /// denote the list their position's sort is (a cons list's constructors or the builtin
    /// `List`'s items), or a local bound outside the value to such a value. A name one of the
    /// value's own statements binds to a part, or with an ascription, has the sort that
    /// statement gives it.
    fn sorted_by_position(&self, value: &DescriptorTerm) -> bool {
        let denoted = denotation(value);
        match denoted.term {
            DescriptorTerm::Application { reference, .. } => {
                matches!(
                    reference.application,
                    DescriptorApplicationRef::ListNotation(_)
                )
            }
            DescriptorTerm::Variable { name, .. } => {
                !denoted.binds(name)
                    && self
                        .positioned_let(name)
                        .is_some_and(|root| self.locals.unsorted.contains(&root))
            }
            _ => false,
        }
    }

    /// The key of the `let` whose value the local `name` names, when the innermost enclosing
    /// `let` that binds `name` binds it whole with no ascription.
    fn positioned_let(&self, name: &str) -> Option<ProvenanceKey> {
        let (scope, _) = (self.locals.let_names.iter().enumerate().rev())
            .find(|(_, names)| names.contains_key(name))?;
        self.locals
            .positioned
            .get(&(scope, name.to_owned()))
            .cloned()
    }

    /// Records that a use of the local `name` stands at `expected`, when it names a value its
    /// uses decide the reading of: that value stands there too.
    fn use_positioned(&mut self, name: &str, expected: &SemanticSortRef) {
        if let Some(root) = self.positioned_let(name) {
            self.locals
                .positioned_uses
                .entry(root)
                .or_default()
                .insert(expected.clone());
        }
    }

    /// Infers the value of `let name = value;` (the `let` at `key`) where its local's uses stand,
    /// once the body has been inferred: a local names its value, so the value stands at every
    /// use, and is read at the one sort those uses share, as a name written at several
    /// positions has the sort they share (a `KItem` field beside a `Bool` condition: `Bool`).
    /// Its mistakes are then its own, met inside it, as they are written at the use.
    ///
    /// - A value whose sort is known before it is inferred, and below every use's, is read at
    ///   that sort, as it was written: at each use it already is what it is written there.
    /// - With no use where a sort is declared, the value is read at its own sort.
    /// - Where the uses share no one sort, the value is read at each in turn, so that the
    ///   mistake it makes at one of them is reported as the value written there reports it (a
    ///   binder the value reads gets each sort, as a binder written at each use does); a value
    ///   that fits each alone keeps its own sort, and the use it does not fit refuses the local.
    ///
    /// # Errors
    ///
    /// The value's own refusal at the sort it is read at. List brackets have no sort of their
    /// own, so with no use at a sort, or uses that share none, they name no list
    /// ([`DescriptorLoweringError::InvalidListNotation`]).
    fn infer_positioned_value(
        &mut self,
        key: &ProvenanceKey,
        name: &str,
        value: &DescriptorTerm,
    ) -> Result<(), DescriptorLoweringError> {
        let uses = self.locals.positioned_uses.remove(key).unwrap_or_default();
        let brackets = self.locals.unsorted.remove(key);
        // A value whose sort is known and below every use's already stands at each as it is:
        // reading it there adds nothing (a binder keeps its sort, a typed read its element's).
        let fits = !brackets
            && self.operand_sort(value).is_some_and(|own| {
                uses.iter()
                    .all(|used| semantic_is_subsort(&own, used, self.sort_parents))
            });
        if fits {
            return self.infer(value, None, false);
        }
        if uses.is_empty() {
            if brackets {
                return Err(self.brackets_without_sort(name, value, &uses));
            }
            return self.infer(value, None, false);
        }
        let meets = most_specific_common_descendants(&uses, self.sort_parents);
        if let [sort] = meets.as_slice() {
            self.locals.value_sorts.insert(key.clone(), sort.clone());
            return self.infer(value, Some(sort), false);
        }
        if brackets {
            return Err(self.brackets_without_sort(name, value, &uses));
        }
        for sort in &uses {
            self.infer(value, Some(sort), false)?;
        }
        Ok(())
    }

    /// The refusal of list brackets a local names whose uses give them no one sort: none stands
    /// where a sort is declared, or they share none.
    fn brackets_without_sort(
        &self,
        name: &str,
        value: &DescriptorTerm,
        uses: &BTreeSet<SemanticSortRef>,
    ) -> DescriptorLoweringError {
        if uses.is_empty() {
            return self.invalid_list_notation(
                Self::term_key(value),
                format!(
                    "`{name}` is bound to list brackets, which denote the list of the sort they are read at, but no use of `{name}` stands where a sort is declared, so they name no list; use `{name}` where a constructor field, a cell, a function parameter, or a result declares the builtin `List` or a cons-list sort, or ascribe it (`let {name}: List = ..`)"
                ),
            );
        }
        let sorts = uses
            .iter()
            .map(|sort| format!("`{}`", super::overload::sort_name(sort)))
            .collect::<Vec<_>>()
            .join(" and at ");
        self.invalid_list_notation(
            Self::term_key(value),
            format!(
                "`{name}` is bound to list brackets, which denote the list of the sort they are read at, and `{name}` is used at {sorts}, which share no one sort, so the brackets name no one list; bind a list for each position"
            ),
        )
    }

    /// Lowers one `let` statement with fresh identities for the pattern's
    /// local binders, which join the sentence's variables, so a name that
    /// shadows an outer binder is a distinct variable.
    fn lower_let(
        &mut self,
        key: &ProvenanceKey,
        pattern: &DescriptorTerm,
        sort: Option<&krs_ir::DescriptorSortReference>,
        value: &DescriptorTerm,
        body: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        // A value with no sort of its own is read at the sort inference gave it.
        let read_at = self.locals.value_sorts.get(key).cloned();
        let value = self.lower(value, read_at.as_ref(), false)?;
        let ascribed = sort.map(|sort| semantic_sort_ref(&sort.sort));
        let sorts = self.locals.let_sorts.get(key).cloned().unwrap_or_default();
        let mut occurrences = Vec::new();
        pattern_names(pattern, &mut occurrences);
        let mut scope = BTreeMap::new();
        let mut binds = Vec::new();
        for (name, _) in occurrences {
            if scope.contains_key(&name) {
                continue;
            }
            let sort = sorts
                .get(&name)
                .cloned()
                .flatten()
                .unwrap_or_else(|| value.sort().clone());
            let id = SemanticId::local(&name, self.wildcard_offset + self.wildcards.len())?;
            self.wildcards
                .push(SemanticVariable::new(id.clone(), sort.clone()));
            binds.push(id.clone());
            scope.insert(name, (id, sort));
        }
        let pattern_sort = ascribed.or_else(|| {
            (is_bare_let_pattern(pattern) || names_its_list_by_position(pattern))
                .then(|| value.sort().clone())
        });
        self.locals.scope = Some(scope.clone());
        let lowered = self.lower(pattern, pattern_sort.as_ref(), true);
        self.locals.scope = None;
        let lowered = lowered?;
        let meets = most_specific_common_descendants(
            &BTreeSet::from([value.sort().clone(), lowered.sort().clone()]),
            self.sort_parents,
        );
        if meets.is_empty() {
            return Err(self.invalid_let(
                key,
                format!(
                    "the pattern has sort `{}` and the value has sort `{}`, which share no subsort, so this `let` is always undefined",
                    super::overload::sort_name(lowered.sort()),
                    super::overload::sort_name(value.sort())
                ),
            ));
        }
        if self.in_guarded_key() && !irrefutable(&lowered, value.sort(), self.sort_parents) {
            if let Some(name) = self.block_local_read(&value) {
                return Err(self.invalid_let(
                    key,
                    format!(
                        "this `let` statement's pattern may not match its value, and in a key the pattern computes the sentence applies only where it matches, which its condition must test; the value reads `{name}`, which an earlier statement of the block binds, and the condition reads only the sentence's names: match the value in the block's first statement, or bind the value to a name (`let y = ..`), whose statement always matches"
                    ),
                ));
            }
            self.require_match(key.clone(), &lowered, &value)?;
        }
        self.locals.let_scopes.push(scope);
        let body = self.lower(body, expected_sort, false);
        self.locals.let_scopes.pop();
        let body = body?;
        Ok(SemanticTerm::let_binding(
            semantic_origin(self.descriptor, key.clone(), "term-let")?,
            body.sort().clone(),
            lowered,
            value,
            body,
            binds,
        ))
    }

    /// The first name `term` reads that an enclosing `let` statement binds: a guard of a key
    /// stands in the sentence's condition, where no such name is bound.
    pub(super) fn block_local_read(&self, term: &SemanticTerm) -> Option<String> {
        let mut read = Vec::new();
        super::local_functions::free_names(term, &mut read);
        read.iter().find_map(|id| {
            self.locals.let_scopes.iter().rev().find_map(|scope| {
                scope
                    .iter()
                    .find(|(_, (local, _))| local == id)
                    .map(|(name, _)| name.clone())
            })
        })
    }

    /// The identity and sort of `name` if an enclosing `let` binds it.
    fn let_local(&self, name: &str) -> Option<(SemanticId, SemanticSortRef)> {
        self.locals
            .let_scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).cloned())
    }

    fn invalid_let(&self, key: &ProvenanceKey, reason: String) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidLet {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    pub(super) fn is_inferring_local(&self, name: &str) -> bool {
        self.locals
            .inferring
            .as_ref()
            .is_some_and(|names| names.contains(name))
    }

    /// Infers `k::matches!(subject, pattern)` (K's `:=K`, KF-031): a Bool
    /// outside every pattern. The pattern's names are local binders
    /// (BIND-1): none may be a rule binder, which K would silently shadow,
    /// and each must be read twice (a name read once is `_`). Their sorts
    /// are inferred from the pattern alone.
    fn infer_matches(
        &mut self,
        key: &ProvenanceKey,
        tested: &DescriptorTerm,
        pattern: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        if self.locals.inferring.is_some() || self.locals.scope.is_some() {
            return Err(self.refused_position(key, "`k::matches!`"));
        }
        if self.local_function_in_pattern(subject) {
            return Err(self.local_function_matched(key, true));
        }
        let bool_sort = SemanticSortRef::Builtin(BuiltinSort::Bool);
        if let Some(expected) = expected_sort
            && !semantic_is_subsort(&bool_sort, expected, self.sort_parents)
        {
            return Err(self.invalid_term(format!(
                "`k::matches!` has sort Bool, which is not admissible at sort {expected}"
            )));
        }
        self.infer(tested, None, false)?;
        let mut occurrences = Vec::new();
        pattern_names(pattern, &mut occurrences);
        let mut counts = BTreeMap::<&str, usize>::new();
        for (name, _) in &occurrences {
            *counts.entry(name.as_str()).or_default() += 1;
        }
        for (name, occurrence) in &occurrences {
            if self.binding_names.contains(name)
                || self.declared_binders.contains_key(name)
                || self.is_let_local(name)
                || self.let_local(name).is_some()
            {
                return Err(self.invalid_matches(
                    occurrence,
                    format!(
                        "`{name}` in k::matches! binds a new variable; it does not compare with the `{name}` the sentence or the initializer already names. Use int::eq/bool::eq, or write `_`"
                    ),
                ));
            }
        }
        for (name, occurrence) in &occurrences {
            if counts.get(name.as_str()) == Some(&1) {
                return Err(
                    self.invalid_matches(occurrence, format!("`{name}` is never read; write `_`"))
                );
            }
        }
        super::function_patterns::check_local_pattern(
            self.descriptor,
            pattern,
            self.catalog,
            self.sort_parents,
        )?;
        let names = counts
            .keys()
            .map(|name| (*name).to_owned())
            .collect::<BTreeSet<_>>();
        // Brackets are the list the tested term is, as far as it is known before the pattern.
        let expected = names_its_list_by_position(pattern)
            .then(|| self.operand_sort(tested))
            .flatten();
        let outer = std::mem::take(&mut self.binding_constraints);
        self.locals.inferring = Some(names.clone());
        // A whole pattern `_` binds nothing and constrains no sort: it matches the tested term
        // at the term's own sort, which lowering reads.
        let inferred = if matches!(pattern, DescriptorTerm::Wildcard { .. }) {
            Ok(())
        } else {
            self.infer(pattern, expected.as_ref(), true)
        };
        self.locals.inferring = None;
        let constraints = std::mem::replace(&mut self.binding_constraints, outer);
        inferred?;
        let mut sorts = BTreeMap::new();
        for name in names {
            let candidates = constraints
                .get(&name)
                .map(|constraints| most_specific_common_descendants(constraints, self.sort_parents))
                .unwrap_or_default();
            let [sort] = candidates.as_slice() else {
                return Err(self.invalid_matches(
                    key,
                    format!("`{name}` in k::matches! has no single sort its occurrences share"),
                ));
            };
            sorts.insert(name, sort.clone());
        }
        self.locals.sorts.insert(key.clone(), sorts);
        Ok(())
    }

    /// Lowers `k::matches!(subject, pattern)` with fresh identities for the
    /// pattern's local binders, which join the sentence's variables.
    fn lower_matches(
        &mut self,
        key: &ProvenanceKey,
        tested: &DescriptorTerm,
        pattern: &DescriptorTerm,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let tested = self.lower(tested, None, false)?;
        let sorts = self.locals.sorts.get(key).cloned().unwrap_or_default();
        let mut occurrences = Vec::new();
        pattern_names(pattern, &mut occurrences);
        let mut scope = BTreeMap::new();
        let mut binds = Vec::new();
        for (name, _) in occurrences {
            if scope.contains_key(&name) {
                continue;
            }
            let sort = sorts.get(&name).cloned().ok_or_else(|| {
                self.invalid_term(format!("local binder {name:?} has no inferred sort"))
            })?;
            let id = SemanticId::local(&name, self.wildcard_offset + self.wildcards.len())?;
            self.wildcards
                .push(SemanticVariable::new(id.clone(), sort.clone()));
            binds.push(id.clone());
            scope.insert(name, (id, sort));
        }
        self.locals.scope = Some(scope);
        // A whole pattern `_` matches the tested term whatever it is, at the term's sort, and
        // brackets are the list the tested term is.
        let any = (matches!(pattern, DescriptorTerm::Wildcard { .. })
            || names_its_list_by_position(pattern))
        .then(|| tested.sort().clone());
        let lowered = self.lower(pattern, any.as_ref(), true);
        self.locals.scope = None;
        let lowered = lowered?;
        let meets = most_specific_common_descendants(
            &BTreeSet::from([tested.sort().clone(), lowered.sort().clone()]),
            self.sort_parents,
        );
        if meets.is_empty() {
            return Err(self.invalid_matches(
                key,
                format!(
                    "the pattern has sort `{}` and the subject has sort `{}`, which share no subsort, so this test is always false",
                    super::overload::sort_name(lowered.sort()),
                    super::overload::sort_name(tested.sort())
                ),
            ));
        }
        Ok(SemanticTerm::matches(
            semantic_origin(self.descriptor, key.clone(), "term-matches")?,
            SemanticSortRef::Builtin(BuiltinSort::Bool),
            tested,
            lowered,
            binds,
        ))
    }

    fn invalid_matches(&self, key: &ProvenanceKey, reason: String) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidMatches {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    /// Infers `A | B | ..` (K's `#Or`, KF-030): every alternative sits at
    /// the or-pattern's position, and a name every alternative binds must
    /// have the same sort in each of them.
    fn infer_pattern_or(
        &mut self,
        key: &ProvenanceKey,
        alternatives: &krs_ir::AtLeastTwo<DescriptorTerm>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        if !subject {
            return Err(self.refused_position(key, "`A | B`"));
        }
        let outer = std::mem::take(&mut self.binding_constraints);
        let mut per_alternative = Vec::with_capacity(alternatives.len());
        for alternative in alternatives {
            let inferred = self.infer(alternative, expected_sort, subject);
            per_alternative.push(std::mem::take(&mut self.binding_constraints));
            if let Err(error) = inferred {
                self.binding_constraints = outer;
                return Err(error);
            }
        }
        self.binding_constraints = outer;
        for constraints in &per_alternative {
            for (name, sorts) in constraints {
                self.binding_constraints
                    .entry(name.clone())
                    .or_default()
                    .extend(sorts.iter().cloned());
            }
        }
        let (first, rest) = per_alternative
            .split_first()
            .expect("an or-pattern has at least two alternatives");
        for other in rest {
            for (name, sorts) in first {
                let Some(other_sorts) = other.get(name) else {
                    continue;
                };
                let here = most_specific_common_descendants(sorts, self.sort_parents);
                let there = most_specific_common_descendants(other_sorts, self.sort_parents);
                if here != there {
                    let show = |sorts: &[SemanticSortRef]| {
                        sorts
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(" or ")
                    };
                    return Err(self.invalid_pattern_or(
                        key,
                        format!(
                            "`{name}` has sort {} in one alternative and sort {} in another; every alternative must bind it at one sort",
                            show(&here),
                            show(&there)
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Lowers `A | B | ..` at the least common sort of its alternatives.
    fn lower_pattern_or(
        &mut self,
        key: &ProvenanceKey,
        alternatives: &krs_ir::AtLeastTwo<DescriptorTerm>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        if !subject {
            return Err(self.refused_position(key, "`A | B`"));
        }
        let lowered = alternatives
            .try_map_ref(|alternative| self.lower(alternative, expected_sort, subject))?;
        let sorts = lowered
            .iter()
            .map(|alternative| semantic_sort_closure(alternative.sort(), self.sort_parents))
            .collect::<Vec<_>>();
        let mut common = sorts[0].clone();
        for closure in &sorts[1..] {
            common.retain(|candidate| closure.contains(candidate));
        }
        let least = common
            .iter()
            .filter(|candidate| {
                !common.iter().any(|other| {
                    other != *candidate && semantic_is_subsort(other, candidate, self.sort_parents)
                })
            })
            .cloned()
            .collect::<Vec<_>>();
        let [sort] = least.as_slice() else {
            return Err(self.invalid_pattern_or(
                key,
                format!(
                    "the alternatives (of sorts {}) have no single least common sort",
                    lowered
                        .iter()
                        .map(|alternative| alternative.sort().to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        };
        // At the join `K`, an alternative of a sort below it is its one-item sequence.
        let lowered = lowered.try_map(|alternative| {
            Ok::<_, DescriptorLoweringError>(Self::at_place(alternative, Some(sort)))
        })?;
        Ok(SemanticTerm::pattern_or(
            semantic_origin(self.descriptor, key.clone(), "term-pattern-or")?,
            sort.clone(),
            lowered,
        ))
    }

    /// The result sort of a declared constructor at the root of an aliased
    /// pattern, which bounds the alias's sort.
    fn pattern_head_sort(&self, pattern: &DescriptorTerm) -> Option<SemanticSortRef> {
        match pattern {
            DescriptorTerm::Application {
                reference:
                    DescriptorApplicationReference {
                        application: DescriptorApplicationRef::Declared(id),
                        ..
                    },
                ..
            } => self
                .catalog
                .get(id)
                .map(|signature| signature.result_sort.clone())
                // A parametric production's result is its instance's sort, which inference
                // decides from the application itself.
                .filter(|sort| !matches!(sort, SemanticSortRef::Parameter(_))),
            // A group pattern matches the whole nested cell (KF-016).
            DescriptorTerm::Cell { declaration, .. } => {
                Some(SemanticSortRef::Cell(declaration.clone()))
            }
            DescriptorTerm::As { pattern, .. } => self.pattern_head_sort(pattern),
            DescriptorTerm::MapEntries { .. } => Some(SemanticSortRef::map()),
            _ => None,
        }
    }

    fn invalid_pattern_or(&self, key: &ProvenanceKey, reason: String) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidPatternOr {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    fn invalid_pattern_as(&self, key: &ProvenanceKey, reason: String) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidPatternAs {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "One dispatch over every application head kind."
    )]
    pub(super) fn infer_application(
        &mut self,
        reference: &DescriptorApplicationReference,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        partial: Partial<'_>,
    ) -> Result<(), DescriptorLoweringError> {
        let subject = partial.subject;
        if partial.open && !subject {
            return Err(DescriptorLoweringError::OpenRecordOutsidePattern {
                item: Box::new(self.descriptor.id().clone()),
                reason: krs_syntax::positions::Class::OpenRecordOutsidePattern
                    .summary()
                    .to_owned(),
                range: self.authored_range(&reference.key),
            });
        }
        self.reject_misplaced_turbofish(reference, instance)?;
        if let DescriptorApplicationRef::Declared(id) = &reference.application
            && let Some(signature) = self.catalog.get(id)
            && !signature.parameters.is_empty()
        {
            let signature = signature.clone();
            return self.infer_parametric(
                reference,
                &signature,
                arguments,
                instance,
                expected_sort,
                partial,
            );
        }
        let signature = match &reference.application {
            DescriptorApplicationRef::Declared(id) => {
                self.catalog.get(id).cloned().ok_or_else(|| {
                    self.invalid_term(format!(
                        "declared application {id} has no grammar production"
                    ))
                })?
            }
            DescriptorApplicationRef::Builtin(operation) if operation.is_sort_generic() => {
                return self.infer_generic_builtin(
                    reference,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                );
            }
            DescriptorApplicationRef::Builtin(operation) => {
                builtin_production_signature(*operation)
                    .ok_or_else(|| self.sort_generic_builtin(*operation))?
            }
            DescriptorApplicationRef::Map(operation) => {
                self.infer_collection_operation(
                    &reference.key,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                )?;
                return Ok(());
            }
            DescriptorApplicationRef::List(operation) => {
                self.infer_collection_operation(
                    &reference.key,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                )?;
                return Ok(());
            }
            DescriptorApplicationRef::Set(operation) => {
                if self.looks_up_element(*operation, subject) {
                    let enclosing = std::mem::replace(&mut self.in_key, true);
                    let inferred = self.infer_collection_operation(
                        &reference.key,
                        *operation,
                        arguments,
                        expected_sort,
                        subject,
                    );
                    self.in_key = enclosing;
                    return inferred;
                }
                self.infer_collection_operation(
                    &reference.key,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                )?;
                return Ok(());
            }
            DescriptorApplicationRef::Ml(connective) => {
                return Err(self.ml_in_object_term(&reference.key, *connective));
            }
            DescriptorApplicationRef::Operator(operator) => {
                return self.infer_operator(
                    reference,
                    *operator,
                    arguments,
                    expected_sort,
                    subject,
                );
            }
            DescriptorApplicationRef::ListNotation(
                ListNotation::Cons | ListNotation::Snoc | ListNotation::Join,
            ) => {
                return self.infer_list_spine(reference, arguments, expected_sort, subject);
            }
            DescriptorApplicationRef::ListNotation(notation) => {
                let reference = self.list_constructor(reference, *notation, expected_sort)?;
                return self.infer_application(
                    &reference,
                    arguments,
                    instance,
                    expected_sort,
                    partial,
                );
            }
            DescriptorApplicationRef::CollectionMethod(method) => {
                return self.infer_collection_method(
                    reference,
                    *method,
                    arguments,
                    expected_sort,
                    subject,
                );
            }
            DescriptorApplicationRef::Token(operation) => {
                return self.infer_token_operation(
                    reference,
                    *operation,
                    arguments,
                    instance,
                    expected_sort,
                    subject,
                );
            }
        };
        self.admit(
            &reference.key,
            || super::collection_types::application_spelling(&reference.application),
            &signature.result_sort,
            expected_sort,
            |expected| {
                format!(
                    "application result sort {} is not admissible at sort {expected}",
                    signature.result_sort
                )
            },
        )?;
        let ordered = partial
            .ordered(arguments, &signature.fields)
            .map_err(|detail| self.invalid_term(detail))?;
        for (argument, (_, sort)) in ordered.into_iter().zip(&signature.fields) {
            if let Some(argument) = argument {
                self.infer(argument, Some(sort), subject)?;
            }
        }
        Ok(())
    }

    /// The sort each argument of a sort-generic builtin is inferred and lowered
    /// at: its builtin sort, nothing for `K`, and for `Parameter` the sort
    /// expected of a `Parameter` result, an upper bound of the instance.
    fn generic_argument_sorts(
        &self,
        operation: BuiltinOperation,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        expected_sort: Option<&SemanticSortRef>,
    ) -> Result<Vec<Option<SemanticSortRef>>, DescriptorLoweringError> {
        let spec = operation.spec();
        if arguments.len() != spec.argument_sorts.len() || arguments.is_named() {
            return Err(self.invalid_term(format!(
                "the {operation} operation expects {} positional arguments",
                spec.argument_sorts.len()
            )));
        }
        let parameter_bound = match spec.result_sort {
            OperationSort::Parameter => expected_sort.cloned(),
            OperationSort::Builtin(_) | OperationSort::K => None,
        };
        Ok(spec
            .argument_sorts
            .iter()
            .map(|sort| match sort {
                OperationSort::Builtin(sort) => Some(SemanticSortRef::Builtin(*sort)),
                OperationSort::K => None,
                OperationSort::Parameter => parameter_bound.clone(),
            })
            .collect())
    }

    fn infer_generic_builtin(
        &mut self,
        reference: &DescriptorApplicationReference,
        operation: BuiltinOperation,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        if let OperationSort::Builtin(result) = operation.result_sort() {
            let result = SemanticSortRef::Builtin(result);
            self.admit(
                &reference.key,
                || super::collection_types::application_spelling(&reference.application),
                &result,
                expected_sort,
                |expected| {
                    format!("application result sort {result} is not admissible at sort {expected}")
                },
            )?;
        }
        let sorts = self.generic_argument_sorts(operation, arguments, expected_sort)?;
        for (argument, sort) in arguments.iter().zip(&sorts) {
            if let krs_ir::TermArgumentRef::Positional { value } = argument {
                self.infer(value, sort.as_ref(), subject)?;
            }
        }
        Ok(())
    }

    fn lower_generic_builtin(
        &mut self,
        reference: &DescriptorApplicationReference,
        operation: BuiltinOperation,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let sorts = self.generic_argument_sorts(operation, arguments, expected_sort)?;
        let mut lowered = Vec::with_capacity(sorts.len());
        for (argument, sort) in arguments.iter().zip(&sorts) {
            if let krs_ir::TermArgumentRef::Positional { value } = argument {
                lowered.push(self.lower(value, sort.as_ref(), subject)?);
            }
        }
        let result_sort = match operation.result_sort() {
            OperationSort::Builtin(sort) => SemanticSortRef::Builtin(sort),
            OperationSort::Parameter => {
                let branches = lowered
                    .iter()
                    .zip(operation.argument_sorts())
                    .filter(|(_, sort)| **sort == OperationSort::Parameter)
                    .map(|(argument, _)| argument.sort().clone())
                    .collect::<Vec<_>>();
                least_instance(&branches, expected_sort, self.sort_parents)
                    .map_err(|error| self.invalid_term(error.message(operation, &branches)))?
            }
            // K's `K` sort: the computation the operation evaluates to (`.K`).
            OperationSort::K => SemanticSortRef::Builtin(BuiltinSort::KSequence),
        };
        Ok(SemanticTerm::application(
            semantic_origin(self.descriptor, reference.key.clone(), "term-application")?,
            result_sort,
            ApplicationRef::Builtin(operation),
            lowered,
        ))
    }

    fn infer_collection_operation<O: CollectionApplication>(
        &mut self,
        key: &ProvenanceKey,
        operation: O,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        let operands = collection_positional_operands(operation, arguments)
            .map_err(|detail| self.invalid_term(detail))?;
        let result_sort = self.collection_result_sort(key, operation, expected_sort)?;
        self.admit(
            key,
            || {
                let marker = operation.facade_marker();
                format!("{}::{}(..)", marker.module, marker.name)
            },
            &result_sort,
            expected_sort,
            |expected| {
                format!(
                    "{} operation result sort {result_sort} is not admissible at sort {expected}",
                    O::SORT.k_name()
                )
            },
        )?;
        // A read of a typed collection at a position whose sort its
        // elements never have can never succeed.
        if let (Some(expected), Some(site)) =
            (expected_sort, self.collections.typing.projection(key))
            && !share_a_sort(&site.sort, expected, self.sort_parents)
        {
            let marker = operation.facade_marker();
            return Err(super::collection_types::disjoint_read(
                self.descriptor,
                site,
                &format!("`{}::{}(..)`", marker.module, marker.name),
                expected,
                key,
            ));
        }
        for (operand, sort) in operands.into_iter().zip(operation.spec().operand_sorts) {
            let expected = self.collection_operand_expected(operand, *sort);
            self.infer(operand, expected.as_ref(), subject)?;
        }
        Ok(())
    }

    /// The sort an element is lowered at: its typed collection's element
    /// sort, or `KItem` in a collection whose element types nothing declares.
    pub(super) fn collection_element_sort(&self, term: &DescriptorTerm) -> Option<SemanticSortRef> {
        self.collections.element_sort(term)
    }

    /// The sort an operand is inferred at: its row's builtin sort, or for an
    /// element its collection's element sort, `KItem` when nothing declares
    /// it. A probe into a typed collection must share a sort with its
    /// elements.
    pub(super) fn collection_operand_expected(
        &mut self,
        operand: &DescriptorTerm,
        sort: CollectionOperandSort,
    ) -> Option<SemanticSortRef> {
        if let Some(sort) = collection_operand_sort(sort) {
            return Some(sort);
        }
        let typing = self.collections.typing;
        if typing.read(operand).is_some() {
            // A binder probe is checked once its sort is resolved; any other
            // probe once it is lowered, at its final sort.
            if let DescriptorTerm::Variable { name, key, .. } = operand
                && !self.is_let_local_name(name)
            {
                self.collections.reads.push((name.clone(), key.clone()));
            }
            return None;
        }
        typing.element_sort(operand)
    }

    /// Whether `operation`, at a pattern's matched position (`subject`), is a set's element
    /// `set::item(e)` a pattern over evaluated terms looks the set up by: its element is read as
    /// a map's key is (decision D2), computed from names the pattern binds elsewhere and looked
    /// up, or a selection among the set's elements ([`super::function_patterns`] judges which).
    fn looks_up_element(&self, operation: SetOperation, subject: bool) -> bool {
        operation == SetOperation::Item
            && subject
            && !self.in_key
            && super::function_patterns::matches_evaluated_sentence(self.descriptor.payload())
    }

    /// Whether a map pattern's keys, at a pattern's matched position (`subject`), are what a
    /// pattern over evaluated terms looks the map up by: computed from names the pattern binds
    /// elsewhere and looked up, or a selection among the map's keys, as a cell map's keys are
    /// ([`super::function_patterns`] judges which).
    fn looks_up_keys(&self, subject: bool) -> bool {
        subject
            && !self.in_key
            && super::function_patterns::matches_evaluated_sentence(self.descriptor.payload())
    }

    /// Infers a map pattern `map![k -> v, rest @ ..]`: a `Map`, whose keys and values are the
    /// elements of the map its position carries, and whose rest is that map without them.
    fn infer_map_pattern(
        &mut self,
        key: &ProvenanceKey,
        entries: &[krs_ir::DescriptorMapTermEntry],
        rest: Option<&DescriptorTerm>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        let sort = SemanticSortRef::map();
        self.admit(
            key,
            || "map![..]".to_owned(),
            &sort,
            expected_sort,
            |expected| {
                format!("a map pattern is a Map, which is not admissible at sort {expected}")
            },
        )?;
        let looked_up = self.looks_up_keys(subject);
        for entry in entries {
            let expected =
                self.collection_operand_expected(&entry.key, CollectionOperandSort::Element);
            if looked_up {
                self.infer_key(&entry.key, expected.as_ref())?;
            } else {
                self.infer(&entry.key, expected.as_ref(), subject)?;
            }
            let expected =
                self.collection_operand_expected(&entry.value, CollectionOperandSort::Element);
            self.infer(&entry.value, expected.as_ref(), subject)?;
        }
        if let Some(rest) = rest {
            self.infer(rest, Some(&sort), subject)?;
        }
        Ok(())
    }

    /// Lowers a map pattern: its items, each key looked up where a pattern over evaluated terms
    /// matches ([`Self::looks_up_keys`]), joined with its rest, or the items alone.
    fn lower_map_pattern(
        &mut self,
        key: &ProvenanceKey,
        entries: &[krs_ir::DescriptorMapTermEntry],
        rest: Option<&DescriptorTerm>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let looked_up = self.looks_up_keys(subject);
        let mut items = Vec::with_capacity(entries.len());
        for entry in entries {
            let expected = self.collections.typing.element_sort(&entry.key);
            let lowered_key = if looked_up {
                self.lower_key(&entry.key, expected.as_ref())?
            } else {
                self.lower(&entry.key, expected.as_ref(), subject)?
            };
            let expected = self.collections.typing.element_sort(&entry.value);
            let value = self.lower(&entry.value, expected.as_ref(), subject)?;
            items.push(MapEntry {
                key: lowered_key,
                value,
            });
        }
        let Ok(MapOperands::Items(items)) = MapOperands::items(items) else {
            return Err(self.invalid_term("a map pattern names no entry"));
        };
        let operands = match rest {
            None => MapOperands::Items(items),
            Some(rest) => MapOperands::ItemsWithRest {
                items,
                rest: self.lower(rest, Some(&SemanticSortRef::map()), subject)?,
            },
        };
        Ok(SemanticTerm::map(
            semantic_origin(self.descriptor, key.clone(), "term-map-pattern")?,
            operands,
        ))
    }

    /// Lowers a collection application's operands, in wire order, with its result sort; each as
    /// a looked-up key when `looked_up` ([`Self::looks_up_element`]).
    fn lower_collection_operands<O: CollectionApplication>(
        &mut self,
        key: &ProvenanceKey,
        operation: O,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
        looked_up: bool,
    ) -> Result<(SemanticSortRef, Vec<SemanticTerm>), DescriptorLoweringError> {
        let operands = collection_positional_operands(operation, arguments)
            .map_err(|detail| self.invalid_term(detail))?;
        let result_sort = self.collection_result_sort(key, operation, expected_sort)?;
        let typing = self.collections.typing;
        let lowered = operands
            .into_iter()
            .zip(operation.spec().operand_sorts)
            .map(|(operand, sort)| {
                let read = typing.read(operand);
                let expected = collection_operand_sort(*sort).or_else(|| {
                    read.is_none()
                        .then(|| typing.element_sort(operand))
                        .flatten()
                });
                let lowered = if looked_up {
                    self.lower_key(operand, expected.as_ref())?
                } else {
                    self.lower(operand, expected.as_ref(), subject)?
                };
                // A probe that is not a sentence binder must share a sort
                // with the elements it looks for, or it is never found.
                if let Some(read) = read
                    && !matches!(operand, DescriptorTerm::Variable { name, .. } if !self.is_let_local_name(name))
                    && !share_a_sort(lowered.sort(), &read.sort, self.sort_parents)
                {
                    return Err(super::collection_types::disjoint_read(
                        self.descriptor,
                        read,
                        &format!(
                            "`{}` of sort {}",
                            super::collection_types::spelling(operand),
                            super::overload::sort_name(lowered.sort())
                        ),
                        lowered.sort(),
                        Self::term_key(operand),
                    ));
                }
                Ok(lowered)
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok((result_sort, lowered))
    }

    /// The result sort of a collection application: its row's, or for a
    /// projecting read the sort its position expects, and with no position
    /// the element sort of the typed collection it reads, or `KItem`, the
    /// sort of K's lookup, for a collection whose element types nothing
    /// declares.
    fn collection_result_sort<O: CollectionApplication>(
        &self,
        key: &ProvenanceKey,
        operation: O,
        expected_sort: Option<&SemanticSortRef>,
    ) -> Result<SemanticSortRef, DescriptorLoweringError> {
        match operation.spec().result_sort {
            CollectionResultSort::Builtin(sort) => Ok(SemanticSortRef::Builtin(sort)),
            CollectionResultSort::Projected => expected_sort
                .cloned()
                .or_else(|| {
                    self.collections
                        .typing
                        .projection(key)
                        .map(|site| site.sort.clone())
                })
                .or_else(|| self.collections.untyped_element().cloned())
                .ok_or_else(|| {
                    let marker = operation.facade_marker();
                    self.invalid_term(format!(
                        "{}::{} requires an expected result sort",
                        marker.module, marker.name
                    ))
                }),
        }
    }

    /// Infers the replacement of a `for Sort` table's `where update cell =
    /// map::update(cell, k, v)`: the update operation of the cell's
    /// collection sort applied to the matched cell, inferred as any term
    /// written into the cell, its key and value at the cell's element sorts.
    pub(super) fn infer_collection_update(
        &mut self,
        update: &DescriptorTerm,
        base_binding: &str,
        cell_sort: &SemanticSortRef,
    ) -> Result<(), DescriptorLoweringError> {
        let DescriptorTerm::Application {
            head_class,
            reference,
            arguments,
            ..
        } = update
        else {
            return Err(self.invalid_term("updated-cell replacement is not an application"));
        };
        if *head_class != krs_ir::DescriptorApplicationHeadClass::Applied {
            return Err(self.invalid_term("updated-cell replacement head is not applied"));
        }
        let ordered = match (&reference.application, cell_sort) {
            (
                DescriptorApplicationRef::Map(krs_ir::TermMapOperation::Update),
                SemanticSortRef::Builtin(BuiltinSort::Map),
            ) => UpdateArguments::new(krs_ir::TermMapOperation::Update, arguments)
                .map_err(|detail| self.invalid_term(detail))?,
            (
                DescriptorApplicationRef::List(ListOperation::Update),
                SemanticSortRef::Builtin(BuiltinSort::List),
            ) => UpdateArguments::new(ListOperation::Update, arguments)
                .map_err(|detail| self.invalid_term(detail))?,
            _ => {
                return Err(self.invalid_term(
                    "updated-cell replacement does not resolve to the registered update operation for its collection sort",
                ));
            }
        };
        let DescriptorTerm::Variable { name, .. } = ordered.base else {
            return Err(
                self.invalid_term("updated-cell base is not the matched whole-collection binding")
            );
        };
        if name != base_binding {
            return Err(self.invalid_term(format!(
                "updated-cell base {name:?} does not match {base_binding:?}"
            )));
        }
        self.infer(update, Some(cell_sort), false)
    }

    /// A binder that is needed at two sorts no term has together: located at an occurrence
    /// other than its first in the subject, the one written later, with a label at the first.
    fn conflicting_occurrences(
        &self,
        name: &str,
        constraints: &BTreeSet<SemanticSortRef>,
    ) -> Option<DescriptorLoweringError> {
        let first = self.subject_keys.get(name)?;
        let site =
            |sort: &SemanticSortRef| self.constraint_sites.get(&(name.to_owned(), sort.clone()));
        let first_sort = constraints.iter().find(|sort| site(sort) == Some(first))?;
        let (later_sort, later) = constraints
            .iter()
            .filter(|sort| *sort != first_sort)
            .find_map(|sort| Some((sort, site(sort)?)))?;
        let (first_name, later_name) = (
            super::overload::sort_name(first_sort),
            super::overload::sort_name(later_sort),
        );
        Some(DescriptorLoweringError::IncompatibleBinder {
            item: Box::new(self.descriptor.id().clone()),
            reason: format!(
                "binder `{name}` is bound at `{first_name}`, but an occurrence needs `{later_name}`"
            ),
            range: self.authored_range(later),
            occurrence: self
                .authored_range(first)
                .map(|range| (range, first_name.clone())),
            help: Some(format!(
                "no term is both a `{first_name}` and a `{later_name}`"
            )),
        })
    }

    pub(super) fn resolve_binding_sorts(&mut self) -> Result<(), DescriptorLoweringError> {
        for name in self.binding_names {
            if self.binding_sorts.contains_key(name) {
                continue;
            }
            let constraints = self.binding_constraints.get(name).ok_or_else(|| {
                self.invalid_term(format!("variable {name:?} has no expected sort"))
            })?;
            let candidates = most_specific_common_descendants(constraints, self.sort_parents);
            let occurrence_sorts = constraints
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            let inferred = match candidates.as_slice() {
                [sort] => sort.clone(),
                // A hidden binder is a template's value: its subject
                // occurrence is the template, and its other occurrences,
                // the guard and the fields, are `Int` arguments.
                [] if krs_syntax::is_hidden_binder(name) => {
                    let int = SemanticSortRef::Builtin(BuiltinSort::Int);
                    let position = constraints
                        .iter()
                        .filter(|sort| **sort != int)
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Err(DescriptorLoweringError::BitTemplateSort {
                        item: Box::new(self.descriptor.id().clone()),
                        reason: format!(
                            "a `k::bits!` template matches an `Int`, but it stands where a term of sort {position} is expected, and no `Int` is one; a template belongs in an argument of sort `Int` or of a sort above it"
                        ),
                        range: self
                            .subject_keys
                            .get(name)
                            .and_then(|key| self.authored_range(key)),
                    });
                }
                [] => {
                    // A binder stored in a typed collection names the
                    // element position among its occurrences.
                    if let Some((key, site)) = self
                        .collections
                        .typing
                        .element_sites_of(name)
                        .into_iter()
                        .find(|(_, site)| constraints.contains(&site.sort))
                    {
                        let others = constraints
                            .iter()
                            .filter(|sort| **sort != site.sort)
                            .cloned()
                            .collect::<BTreeSet<_>>();
                        let others =
                            match most_specific_common_descendants(&others, self.sort_parents)
                                .as_slice()
                            {
                                [sort] if !others.is_empty() => Some(sort.clone()),
                                _ => None,
                            };
                        return Err(super::collection_types::binder_conflict(
                            self.descriptor,
                            name,
                            key,
                            site,
                            others.as_ref(),
                            &occurrence_sorts,
                        ));
                    }
                    return Err(self.conflicting_occurrences(name, constraints).unwrap_or_else(
                        || {
                            self.invalid_term(format!(
                                "variable {name:?} has no declared common descendant for occurrence sorts [{occurrence_sorts}]"
                            ))
                        },
                    ));
                }
                _ => {
                    return Err(self.invalid_term(format!(
                        "variable {name:?} has ambiguous most-specific common descendants [{}] for occurrence sorts [{occurrence_sorts}]",
                        candidates.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
                    )));
                }
            };
            self.binding_sorts.insert(name.clone(), inferred);
        }
        self.check_collection_reads()
    }

    /// Checks each binder read as a key or element of a typed collection
    /// against the collection's elements, now that its sort is resolved.
    fn check_collection_reads(&mut self) -> Result<(), DescriptorLoweringError> {
        for (name, key) in std::mem::take(&mut self.collections.reads) {
            let Some(sort) = self.binding_sorts.get(&name) else {
                continue;
            };
            let Some(site) = self.collections.typing.reads_at(&key) else {
                continue;
            };
            if !share_a_sort(sort, &site.sort, self.sort_parents) {
                return Err(super::collection_types::disjoint_read(
                    self.descriptor,
                    site,
                    &format!("`{name}` of sort {}", super::overload::sort_name(sort)),
                    sort,
                    &key,
                ));
            }
        }
        Ok(())
    }

    /// Lowers `term` at `expected_sort` ([`Self::lower_term`]), locating an
    /// invalid-term error at the innermost term with an authored range.
    pub(super) fn lower(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        if self
            .instance_guards
            .as_ref()
            .is_some_and(super::set_instances::InstanceGuards::active)
            && self.computes(term)
        {
            return self
                .guarded(term, expected_sort, subject)
                .map_err(|error| self.locate(error, term));
        }
        // An application in a guarded key may hold a projection KRS writes.
        if matches!(term, DescriptorTerm::Application { .. }) && self.in_guarded_key() {
            return self.lower_key_application(term, expected_sort, subject, false);
        }
        if matches!(
            term,
            DescriptorTerm::Let { .. } | DescriptorTerm::Matches { .. }
        ) && self.in_guarded_key()
        {
            return self.lower_key_local_function(term, expected_sort, subject);
        }
        self.lower_term(term, expected_sort, subject)
            .map_err(|error| self.locate(error, term))
    }

    /// A `let` block or `k::matches!` in a guarded key: the value of a function of the names it
    /// reads, which the key looks up as it looks up a function's application
    /// ([`Self::lower_key_application`]). KRS lifts the construct into that function once the
    /// sentence is lowered ([`super::local_functions`]). Below it every position is computed,
    /// and what has no value everywhere is guarded as below an application: a projection, or a
    /// read KRS projects, with `isS(t)` ([`Self::lower_key_projection`]), and a `let`
    /// statement whose pattern may not match with the test that it does
    /// ([`Self::lower_let`]). Each guard is stated in the sentence's condition, over the names
    /// the sentence binds, so the rule applies exactly where the construct has a value, as it
    /// would with the construct's body written in its place; a guard that would read a name the
    /// block binds is refused at its construct. A construct that made a guard is a fresh name
    /// `K` with the guard `K ==K value` after them, so its value is computed in the condition
    /// only once they held, and the key is not lifted; so is every construct of an equation's
    /// function context, which is matched as written.
    fn lower_key_local_function(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let (DescriptorTerm::Let { key, .. } | DescriptorTerm::Matches { key, .. }) = term else {
            unreachable!("only a `let` block or `k::matches!` is lowered as one");
        };
        let matched = self.key_matched();
        let guards_before = self.key_guards();
        self.key_computes(true);
        let lowered = self.lower_term(term, expected_sort, subject);
        self.key_computes(false);
        let lowered = lowered.map_err(|error| self.locate(error, term))?;
        let guarded_below = self.key_guards() > guards_before;
        if matched && (guarded_below || self.key_matched_as_written()) {
            let sort = lowered.sort().clone();
            return self
                .guard_equal(key.clone(), sort, lowered)
                .map_err(|error| self.locate(error, term));
        }
        Ok(lowered)
    }

    /// [`Self::lower_term`], locating an invalid-term error at `term` as [`Self::lower`] does.
    pub(super) fn lower_term_located(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        self.lower_term(term, expected_sort, subject)
            .map_err(|error| self.locate(error, term))
    }

    /// [`Self::infer`] for a whole K-sequence item ([`Self::lower_k_item`]): the left side of
    /// `k::rewrite!(item => to)` there is the one item the rewrite replaces, so it stands at the
    /// item's own place, typed as a lone item is ([`head_item_sort`]: `_` is any one item, a
    /// `KItem`), and the right side never types it: it states its own sort, and the rewrite
    /// has the join of the two. A `()` right side removes the item.
    pub(super) fn infer_k_item(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        match term {
            DescriptorTerm::Rewrite { from, to, .. } if subject => {
                let k_item = self.k_item_sort.clone();
                let item = head_item_sort(from, expected_sort, &k_item).cloned();
                self.infer(from, item.as_ref(), true)?;
                match to {
                    Some(to) => self.infer(to, None, false),
                    None => Ok(()),
                }
            }
            _ => self.infer(term, expected_sort, subject),
        }
    }

    /// [`Self::lower`] for a whole K-sequence item: the left side of `k::rewrite!(item => to)`
    /// there is typed as a lone item is ([`Self::infer_k_item`]), and `k::rewrite!(item => ())`
    /// removes the item, the one place a `()` (.K) right side needs no sort of K's (KF-011). The
    /// caller, which reads the sequence, says that `term` is one of its items.
    pub(super) fn lower_k_item(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        match term {
            DescriptorTerm::Rewrite {
                key,
                to_key,
                from,
                to,
                ..
            } if subject => {
                self.head_pending = false;
                self.lower_rewrite(key, to_key, from, to.as_deref(), expected_sort, true)
                    .map_err(|error| self.locate(error, term))
            }
            _ => self.lower(term, expected_sort, subject),
        }
    }

    /// Lowers `term` as a value of its place, of sort `expected_sort` ([`Self::at_place`]).
    fn lower_term(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let lowered = self.lower_construct(term, expected_sort, subject)?;
        Ok(Self::at_place(lowered, expected_sort))
    }

    /// `term` as a value of a place of sort `expected`. A `KItem` is a `K`, the sequence of that
    /// one item, so a term of a sort below `K` that inference admits at a place of sort `K` (a
    /// field, an argument, a typed element) is that sequence there: `keep(make(X))` holds the
    /// one-item computation `make(X)`. Every other term is its own value.
    pub(super) fn at_place(term: SemanticTerm, expected: Option<&SemanticSortRef>) -> SemanticTerm {
        let k = SemanticSortRef::k_sequence();
        if expected != Some(&k) || *term.sort() == k {
            return term;
        }
        let origin = super::origin::rendered_copy(term.origin(), "~k-item");
        let item_sort = term.sort().clone();
        SemanticTerm::k_sequence(origin, item_sort, vec![term])
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Exhaustive lowering over the closed descriptor term sum."
    )]
    fn lower_construct(
        &mut self,
        term: &DescriptorTerm,
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        // Only the root of a sentence's subject is its head (KF-027).
        if !matches!(term, DescriptorTerm::Application { .. }) {
            self.head_pending = false;
        }
        match term {
            DescriptorTerm::Variable { key, name, .. }
                if self
                    .locals
                    .scope
                    .as_ref()
                    .is_some_and(|scope| scope.contains_key(name)) =>
            {
                let (id, sort) = self.locals.scope.as_ref().expect("checked above")[name].clone();
                Ok(SemanticTerm::variable(
                    semantic_origin(self.descriptor, key.clone(), "term-local-binder")?,
                    sort,
                    id,
                ))
            }
            DescriptorTerm::Variable { key, name, .. } if self.let_local(name).is_some() => {
                let (id, sort) = self.let_local(name).expect("checked above");
                if let Some(expected) = expected_sort
                    && !semantic_is_subsort(&sort, expected, self.sort_parents)
                {
                    return Err(self.invalid_let(
                        key,
                        format!(
                            "`{name}` is bound by a `let` or `ml::exists` at sort `{}`, which is not admissible at sort `{}`",
                            super::overload::sort_name(&sort),
                            super::overload::sort_name(expected)
                        ),
                    ));
                }
                Ok(SemanticTerm::variable(
                    semantic_origin(self.descriptor, key.clone(), "term-local-binder")?,
                    sort,
                    id,
                ))
            }
            DescriptorTerm::Variable { key, name, .. } => {
                if !self.binding_names.contains(name) {
                    return Err(self.invalid_term(format!("unbound variable {name:?}")));
                }
                // A whole use of an alias over a group record is the group
                // rebuilt from its children's binders (N7).
                if self.record_updates.updates.reconstructed(name).is_some() {
                    return self.rebuild_group(name, key);
                }
                let sort = self.binding_sorts.get(name).cloned().ok_or_else(|| {
                    self.invalid_term(format!("variable {name:?} has no inferred sort"))
                })?;
                debug_assert!(expected_sort.is_none_or(|expected| semantic_is_subsort(
                    &sort,
                    expected,
                    self.sort_parents
                )));
                Ok(SemanticTerm::variable(
                    semantic_origin(self.descriptor, key.clone(), "term-variable")?,
                    sort,
                    SemanticId::new(name.clone())?,
                ))
            }
            DescriptorTerm::KeptRest { .. } => Err(self.invalid_term(KEPT_REST_UNNAMED)),
            DescriptorTerm::MapEntries { key, entries, rest } => {
                self.lower_map_pattern(key, entries, rest.as_deref(), subject)
            }
            DescriptorTerm::Wildcard { key } => {
                if !subject && !self.result_wildcards {
                    return Err(self.refused_position(key, "`_`"));
                }
                let sort = expected_sort.cloned().ok_or_else(|| {
                    self.invalid_term("wildcard has no expected production-field sort")
                })?;
                let ordinal = self.wildcard_offset + self.wildcards.len();
                let id = SemanticId::wildcard(ordinal);
                self.wildcards
                    .push(SemanticVariable::new(id.clone(), sort.clone()));
                Ok(SemanticTerm::variable(
                    semantic_origin(self.descriptor, key.clone(), "term-wildcard")?,
                    sort,
                    id,
                ))
            }
            DescriptorTerm::Literal { key, literal } => {
                let (sort, value) = match literal {
                    krs_ir::DescriptorLiteral::Int(value) => {
                        (SemanticSortRef::Builtin(BuiltinSort::Int), value.clone())
                    }
                    krs_ir::DescriptorLiteral::Bool(value) => (
                        SemanticSortRef::Builtin(BuiltinSort::Bool),
                        value.to_string(),
                    ),
                    krs_ir::DescriptorLiteral::String(value) => (
                        SemanticSortRef::Builtin(BuiltinSort::String),
                        krs_ir::string_token::encode(value).map_err(|error| {
                            self.invalid_term(format!("string literal: {error}"))
                        })?,
                    ),
                    krs_ir::DescriptorLiteral::Float(token) => {
                        krs_ir::float_token::validate(token).map_err(|error| {
                            self.invalid_term(format!("float literal `{token}`: {error}"))
                        })?;
                        (SemanticSortRef::Builtin(BuiltinSort::Float), token.clone())
                    }
                };
                Ok(SemanticTerm::token(
                    semantic_origin(self.descriptor, key.clone(), "term-literal")?,
                    sort,
                    value,
                )?)
            }
            DescriptorTerm::Application {
                reference,
                arguments,
                instance,
                update: Some(base),
                ..
            } if self.record_updates.by_value => {
                self.head_pending = false;
                self.lower_update_of_value(reference, arguments, instance, expected_sort, base)
            }
            DescriptorTerm::Application {
                reference,
                arguments,
                instance,
                update,
                open,
                ..
            } => {
                let head = std::mem::take(&mut self.head_pending);
                let record = RecordContext {
                    alias: self.record_updates.alias.take(),
                    update: update.as_deref(),
                    subject,
                    open: *open,
                    key: None,
                };
                self.lower_application(reference, arguments, instance, expected_sort, &record, head)
            }
            DescriptorTerm::BuiltinToken { key, sort, value } => SemanticTerm::token(
                semantic_origin(self.descriptor, key.clone(), "claim-builtin-token")?,
                SemanticSortRef::Builtin(*sort),
                value.clone(),
            )
            .map_err(Into::into),
            DescriptorTerm::Lexeme { key, sort, text } => {
                let sort = self.lexeme_sort(key, sort, text)?;
                SemanticTerm::token(
                    semantic_origin(self.descriptor, key.clone(), "term-lexeme")?,
                    sort,
                    text.clone(),
                )
                .map_err(Into::into)
            }
            DescriptorTerm::Anonymous {
                key,
                sort,
                spelling_key: _,
                spelling,
            } => {
                if !subject {
                    return Err(self.refused_position(key, "`k::anonymous!`"));
                }
                let sort = semantic_sort_ref(&sort.sort);
                let ordinal = self.wildcard_offset + self.wildcards.len();
                let id = SemanticId::anonymous(spelling, ordinal)?;
                self.wildcards
                    .push(SemanticVariable::new(id.clone(), sort.clone()));
                Ok(SemanticTerm::variable(
                    semantic_origin(self.descriptor, key.clone(), "claim-anonymous")?,
                    sort,
                    id,
                ))
            }
            DescriptorTerm::OrBool { key, arguments } => {
                self.lower_or_bool(key, arguments, subject)
            }
            DescriptorTerm::Cell {
                key,
                path_key: _,
                declaration,
                fields,
                open,
                update,
            } => {
                let record = RecordContext {
                    alias: self.record_updates.alias.take(),
                    update: update.as_deref(),
                    subject,
                    open: *open,
                    key: Some(key),
                };
                self.lower_cell_term(key, declaration, fields, *open, &record)
            }
            // A projection below the root of a guarded key
            // ([`super::set_instances`]).
            DescriptorTerm::SortTest {
                key,
                kind: SortTestKind::Projection,
                sort,
                operand,
            } if self.in_guarded_key() => self.lower_key_projection(key, sort, operand),
            // A sort test computes its Bool, as a function's application does: at a matched
            // position of a key an equation's function context looks up, whose cells the
            // equation matches as written, it is a fresh name the condition equates with the
            // test's value ([`Self::key_matched_as_written`]).
            DescriptorTerm::SortTest {
                kind: SortTestKind::Predicate,
                ..
            } if self.in_guarded_key() && self.key_matched() && self.key_matched_as_written() => {
                self.guarded(term, expected_sort, subject)
            }
            DescriptorTerm::SortTest {
                key,
                kind,
                sort,
                operand,
            } => {
                let subject = subject && !self.in_key;
                let result = self.sort_test_result(key, *kind, sort, subject)?;
                let target = semantic_sort_ref(&sort.sort);
                let operand_sort = self.sort_test_operand_sort(operand, subject);
                let operand = self.lower(operand, operand_sort.as_ref(), subject)?;
                let operation = match kind {
                    SortTestKind::Predicate => GeneratedOperation::SortPredicate(target),
                    SortTestKind::Projection => GeneratedOperation::SortProjection(target),
                };
                Ok(SemanticTerm::application(
                    semantic_origin(self.descriptor, key.clone(), "term-sort-test")?,
                    result,
                    ApplicationRef::Generated(operation),
                    vec![operand],
                ))
            }
            DescriptorTerm::As {
                key, name, pattern, ..
            } => {
                if !subject {
                    return Err(self.refused_position(key, "`name @ pattern`"));
                }
                let local = self
                    .locals
                    .scope
                    .as_ref()
                    .and_then(|scope| scope.get(name))
                    .cloned();
                let (id, sort) = match local {
                    Some(local) => local,
                    None => (
                        SemanticId::new(name.clone())?,
                        self.binding_sorts.get(name).cloned().ok_or_else(|| {
                            self.invalid_term(format!("variable {name:?} has no inferred sort"))
                        })?,
                    ),
                };
                // The alias of a record update's base binds the fields its
                // updates leave out (F5); one used only as a base is no
                // `#as`.
                if self.record_updates.updates.is_base(name) {
                    self.record_updates.alias = Some(name.clone());
                }
                let pattern = self.lower(pattern, Some(&sort), subject)?;
                if self.record_updates.updates.is_dropped(name) {
                    return Ok(pattern);
                }
                if !semantic_is_subsort(pattern.sort(), &sort, self.sort_parents) {
                    return Err(self.invalid_pattern_as(
                        key,
                        format!(
                            "alias `{name}` has sort {sort}, but its pattern has sort {}; an alias must name a term of its own sort",
                            pattern.sort()
                        ),
                    ));
                }
                Ok(SemanticTerm::pattern_as(
                    semantic_origin(self.descriptor, key.clone(), "term-pattern-as")?,
                    sort,
                    id,
                    pattern,
                ))
            }
            DescriptorTerm::Or { key, alternatives } => {
                self.lower_pattern_or(key, alternatives, expected_sort, subject)
            }
            DescriptorTerm::Matches {
                key,
                subject: tested,
                pattern,
            } => self.lower_matches(key, tested, pattern),
            DescriptorTerm::Let {
                key,
                pattern,
                sort,
                value,
                body,
            } => self.lower_let(key, pattern, sort.as_ref(), value, body, expected_sort),
            DescriptorTerm::Closure { key, .. } => Err(self.invalid_ml(
                key,
                "closures introduce quantified binders only inside ml::exists".to_owned(),
            )),
            DescriptorTerm::Rewrite {
                key,
                to_key,
                from,
                to,
                ..
            } => self.lower_rewrite(key, to_key, from, to.as_deref(), expected_sort, false),
        }
    }

    /// The result sort of `k::is!` (Bool) or `k::project!` (its target).
    /// Either is a function call, so it cannot be matched, and K has no
    /// projection into `K`.
    fn sort_test_result(
        &self,
        key: &ProvenanceKey,
        kind: SortTestKind,
        sort: &krs_ir::DescriptorSortReference,
        subject: bool,
    ) -> Result<SemanticSortRef, DescriptorLoweringError> {
        let target = semantic_sort_ref(&sort.sort);
        let name = super::overload::sort_name(&target);
        // A simplification's, a claim's and a static clause's subjects hold
        // applications, which a sort test is.
        let reason = if subject
            && super::function_patterns::matches_evaluated_sentence(self.descriptor.payload())
        {
            Some(match kind {
                SortTestKind::Projection => format!(
                    "`k::project!({name}, ..)` is a projection, which is a function call and cannot be matched; restrict the binder with a typed parameter or `where x: {name}`"
                ),
                SortTestKind::Predicate => format!(
                    "`k::is!({name}, ..)` is a sort predicate, which is a function call and cannot be matched; restrict the binder with a typed parameter or `where x: {name}`"
                ),
            })
        } else if kind == SortTestKind::Projection
            && target == SemanticSortRef::Builtin(BuiltinSort::KSequence)
        {
            Some(
                "`k::project!(K, ..)` projects into `K`, for which K generates no projection; every term already has sort `K`"
                    .to_owned(),
            )
        } else {
            None
        };
        if let Some(reason) = reason {
            return Err(DescriptorLoweringError::InvalidSortTest {
                item: Box::new(self.descriptor.id().clone()),
                reason,
                range: self
                    .descriptor
                    .provenance()
                    .origin_for(key)
                    .and_then(krs_ir::OriginStack::exact_authored_range)
                    .map(Box::new),
            });
        }
        Ok(match kind {
            SortTestKind::Predicate => SemanticSortRef::Builtin(BuiltinSort::Bool),
            SortTestKind::Projection => target,
        })
    }

    /// The sort at which the operand of `k::is!` or `k::project!` is
    /// inferred. Both take an argument of sort `K`, so the operand is
    /// unconstrained, except that a projected collection lookup (`map::get`,
    /// `list::get`) keeps its declared result sort `KItem`: the sort test then
    /// supplies the term's one cast.
    fn sort_test_operand_sort(
        &self,
        operand: &DescriptorTerm,
        subject: bool,
    ) -> Option<SemanticSortRef> {
        // A subject's operand is matched as an item: a binder it alone binds
        // is a `KItem`.
        let matched = subject.then(|| self.k_item_sort.clone());
        let DescriptorTerm::Application { reference, .. } = operand else {
            return matched;
        };
        let projected = match &reference.application {
            DescriptorApplicationRef::Map(operation) => operation.spec().is_projected(),
            DescriptorApplicationRef::List(operation) => operation.spec().is_projected(),
            DescriptorApplicationRef::Set(operation) => operation.spec().is_projected(),
            DescriptorApplicationRef::Declared(_)
            | DescriptorApplicationRef::Builtin(_)
            | DescriptorApplicationRef::Ml(_)
            | DescriptorApplicationRef::Operator(_)
            | DescriptorApplicationRef::ListNotation(_)
            | DescriptorApplicationRef::Token(_) => false,
            // A method is the call of its domain's operation once its
            // receiver chooses the domain.
            DescriptorApplicationRef::CollectionMethod(method) => self
                .operators
                .methods
                .get(&reference.key)
                .and_then(|domain| method.reading(*domain))
                .is_some_and(|reading| reading.spec().is_projected()),
        };
        projected.then(|| self.k_item_sort.clone()).or(matched)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "One arm per kind of the closed application reference sum."
    )]
    pub(super) fn lower_application(
        &mut self,
        reference: &DescriptorApplicationReference,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        record: &RecordContext<'_>,
        head: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let subject = record.subject;
        if let DescriptorApplicationRef::Declared(id) = &reference.application
            && let Some(signature) = self.catalog.get(id)
            && !signature.parameters.is_empty()
        {
            let signature = signature.clone();
            return self.lower_parametric(
                reference,
                id,
                &signature,
                arguments,
                instance,
                expected_sort,
                record,
                head,
            );
        }
        let (application, signature) = match &reference.application {
            DescriptorApplicationRef::Declared(id) => {
                let signature = self.catalog.get(id).cloned().ok_or_else(|| {
                    self.invalid_term(format!(
                        "declared application {id} has no grammar production"
                    ))
                })?;
                (ApplicationRef::Declared(id.clone()), signature)
            }
            DescriptorApplicationRef::Builtin(operation) if operation.is_sort_generic() => {
                return self.lower_generic_builtin(
                    reference,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                );
            }
            DescriptorApplicationRef::Builtin(operation) => (
                ApplicationRef::Builtin(*operation),
                builtin_production_signature(*operation)
                    .ok_or_else(|| self.sort_generic_builtin(*operation))?,
            ),
            DescriptorApplicationRef::Map(operation) => {
                let (result_sort, operands) = self.lower_collection_operands(
                    &reference.key,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                    false,
                )?;
                let operands = MapOperands::from_operands((*operation).into(), operands)
                    .map_err(|error| self.invalid_term(error.to_string()))?;
                return Ok(SemanticTerm::typed_map(
                    semantic_origin(self.descriptor, reference.key.clone(), "term-map-operation")?,
                    result_sort,
                    operands,
                ));
            }
            DescriptorApplicationRef::List(operation) => {
                let (result_sort, operands) = self.lower_collection_operands(
                    &reference.key,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                    false,
                )?;
                let operands = ListOperands::from_operands(*operation, operands)
                    .map_err(|error| self.invalid_term(error.to_string()))?;
                return Ok(SemanticTerm::list(
                    semantic_origin(
                        self.descriptor,
                        reference.key.clone(),
                        "term-list-operation",
                    )?,
                    result_sort,
                    operands,
                ));
            }
            DescriptorApplicationRef::Set(operation) => {
                let (result_sort, operands) = self.lower_collection_operands(
                    &reference.key,
                    *operation,
                    arguments,
                    expected_sort,
                    subject,
                    self.looks_up_element(*operation, subject),
                )?;
                let operands = SetOperands::from_operands(*operation, operands)
                    .map_err(|error| self.invalid_term(error.to_string()))?;
                return Ok(SemanticTerm::set(
                    semantic_origin(self.descriptor, reference.key.clone(), "term-set-operation")?,
                    result_sort,
                    operands,
                ));
            }
            DescriptorApplicationRef::Ml(connective) => {
                return Err(self.ml_in_object_term(&reference.key, *connective));
            }
            DescriptorApplicationRef::Operator(operator) => {
                return self.lower_operator(
                    reference,
                    *operator,
                    arguments,
                    expected_sort,
                    subject,
                    head,
                );
            }
            DescriptorApplicationRef::ListNotation(
                ListNotation::Cons | ListNotation::Snoc | ListNotation::Join,
            ) if !head || super::cons_lists::is_builtin_list(expected_sort) => {
                return self.lower_list_spine(reference, arguments, expected_sort, subject);
            }
            DescriptorApplicationRef::ListNotation(notation) => {
                let reference = self.list_constructor(reference, *notation, expected_sort)?;
                return self.lower_application(
                    &reference,
                    arguments,
                    instance,
                    expected_sort,
                    record,
                    head,
                );
            }
            DescriptorApplicationRef::CollectionMethod(method) => {
                return self.lower_collection_method(
                    reference,
                    *method,
                    arguments,
                    expected_sort,
                    subject,
                    head,
                );
            }
            DescriptorApplicationRef::Token(operation) => {
                return self.lower_token_operation(
                    reference,
                    *operation,
                    arguments,
                    instance,
                    expected_sort,
                    subject,
                );
            }
        };
        let lowered = record
            .ordered(arguments, &signature.fields)
            .map_err(|detail| self.invalid_term(detail))?
            .into_iter()
            .zip(&signature.fields)
            .map(|(argument, (field, sort))| {
                self.lower_record_field(argument, field, Some(sort), record)
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(SemanticTerm::application(
            semantic_origin(self.descriptor, reference.key.clone(), "term-application")?,
            signature.result_sort,
            application,
            lowered,
        ))
    }

    fn lower_or_bool(
        &mut self,
        key: &ProvenanceKey,
        arguments: &krs_ir::AtLeastTwo<DescriptorTerm>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let bool_sort = SemanticSortRef::Builtin(BuiltinSort::Bool);
        let lowered =
            arguments.try_map_ref(|argument| self.lower(argument, Some(&bool_sort), subject))?;
        let (mut value, tail) = lowered.into_head_tail();
        for right in tail {
            value = SemanticTerm::application(
                semantic_origin(self.descriptor, key.clone(), "claim-or-bool")?,
                bool_sort.clone(),
                ApplicationRef::Builtin(BuiltinOperation::BoolOr),
                vec![value, right],
            );
        }
        Ok(value)
    }

    fn cell_declaration(
        &self,
        owner: &StableItemId,
    ) -> Result<&krs_ir::DescriptorCellDeclaration, DescriptorLoweringError> {
        Ok(self.declarations.cell(owner)?)
    }

    fn infer_cell_fields(
        &mut self,
        key: &ProvenanceKey,
        owner: &StableItemId,
        fields: &[krs_ir::DescriptorCellTermField],
        subject: bool,
        partial: bool,
    ) -> Result<(), DescriptorLoweringError> {
        let declaration = self.cell_declaration(owner)?.clone();
        let supplied = fields
            .iter()
            .map(|field| (field.field.clone(), field))
            .collect::<BTreeMap<_, _>>();
        // A field that names no child makes the record no record of its struct, whatever the
        // others say, so it is told before how many children the record names.
        record_children(
            self.descriptor,
            RecordOf::Group,
            owner.item_name(),
            &declaration.fields,
            fields,
            self.declarations,
        )?;
        if supplied.len() != fields.len()
            || (!partial && supplied.len() != declaration.fields.len())
        {
            return Err(self.invalid_term(format!(
                "the cell term for {:?} (a `k::fragment!` or a group record) must name every child field exactly once; a pattern ends in `..` to leave the others unconstrained, and a result takes them from a matched group with `..base`",
                owner.item_name()
            )));
        }
        for declared in &declaration.fields {
            let Some(field) = supplied.get(&ProductionFieldId::new(&declared.rust_field)?) else {
                if partial {
                    continue;
                }
                return Err(self.invalid_term(format!(
                    "fragment! for {:?} is missing child field {:?}",
                    owner.item_name(),
                    declared.rust_field
                )));
            };
            self.check_child_presence(key, declared, field)?;
            match &declared.content {
                // A `?` leaf child that reaches here is one the record's long form fills, which
                // stands for the child's whole place ([`Self::lower_cell_term`]).
                ProtocolCellContent::Leaf { .. }
                    if let Some(place) = self.optional_leaf_place(declared)? =>
                {
                    self.infer(&field.value, Some(&place), subject)?;
                }
                ProtocolCellContent::Leaf { .. }
                    if let Some(sequence) =
                        self.child_sequence(owner, declared, &field.value, subject)? =>
                {
                    if let DescriptorTerm::As { name, .. } = field.value.as_ref() {
                        self.binding_constraints
                            .entry(name.clone())
                            .or_default()
                            .insert(SemanticSortRef::k_sequence());
                    }
                    for item in &sequence.items {
                        let expected = matches!(item.value, DescriptorTerm::Wildcard { .. })
                            .then(|| self.k_item_sort.clone());
                        self.infer_k_item(&item.value, expected.as_ref(), subject)?;
                    }
                }
                ProtocolCellContent::Leaf { sort, .. } => {
                    self.infer(&field.value, Some(&semantic_sort_ref(&sort.sort)), subject)?;
                }
                ProtocolCellContent::Nested {
                    declaration: nested,
                } => {
                    self.infer_group_child(owner, declared, &nested.declaration, field, subject)?;
                }
            }
        }
        Ok(())
    }

    /// Infers a cell term's group child `declared`, of the group `nested`, written as `field`.
    /// A group child is a value of its cell sort: a group record or fragment, a binder, `_`, or
    /// an alias over a group record, which the record updates rebuild where it is used (N7). A
    /// record of another struct is a term of another cell sort than the child's
    /// ([`super::cell_states::foreign_record`]), as at the record's own level.
    fn infer_group_child(
        &mut self,
        owner: &StableItemId,
        declared: &krs_ir::DescriptorCellField,
        nested: &StableItemId,
        field: &krs_ir::DescriptorCellTermField,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        super::cell_alternatives::reject_cell_alternatives(
            self.descriptor,
            &field.value,
            &declared.rust_field,
            nested,
            self.cell_declaration(nested)?,
        )?;
        let record = match field.value.as_ref() {
            DescriptorTerm::Cell { .. } => true,
            DescriptorTerm::As { name, pattern, .. } => {
                if !matches!(pattern.as_ref(), DescriptorTerm::Cell { .. }) {
                    return Err(self.invalid_term(format!(
                        "the alias `{name}` over the group child {:?} must alias a group record",
                        declared.rust_field
                    )));
                }
                if !self.record_updates.updates.is_dropped(name) {
                    return Err(self.invalid_term(format!(
                        "the alias `{name}` over the group child {:?} names one matched cell, so it must be bound once and outside `|`",
                        declared.rust_field
                    )));
                }
                true
            }
            DescriptorTerm::Variable { .. } | DescriptorTerm::Wildcard { .. } => false,
            _ => {
                return Err(self
                    .repeated_child(owner, declared, field)
                    .unwrap_or_else(|| {
                        self.invalid_term(format!(
                            "the group child {:?} is a group record, `k::fragment!`, a binder, or `_`",
                            declared.rust_field
                        ))
                    }));
            }
        };
        if record {
            if let Some(refusal) =
                super::cell_states::foreign_group_term(self.descriptor, declared, &field.value)
            {
                return Err(refusal);
            }
            self.infer(&field.value, Some(&self.k_item_sort.clone()), subject)
        } else {
            let place = self.group_child_place(declared, nested)?;
            self.infer(&field.value, Some(&place), subject)
        }
    }

    /// Refuses a cell term's child `declared` written as `field` when it is a `?` cell: its value
    /// states its presence, at a configuration position and in a value alike
    /// ([`super::cell_states::optional_child_without_presence`]). A child's `Some(..)` or `None`
    /// is refused before lowering (a stated limit), so every such value that reaches here is bare.
    ///
    /// Only a child the author wrote states anything. A child the record's long form adds (an
    /// update's fill from its base, a base alias's hidden binder, `_` for a child its pattern
    /// leaves out) is what the base or the pattern leaves, whatever it holds: it is not judged
    /// here, and the record's other mistakes (the update's own) are told as they would be
    /// without it. Such a child stands at a node of the record's own role (`record`'s), where a
    /// written child stands at its field name.
    fn check_child_presence(
        &self,
        record: &ProvenanceKey,
        declared: &krs_ir::DescriptorCellField,
        field: &krs_ir::DescriptorCellTermField,
    ) -> Result<(), DescriptorLoweringError> {
        if field.key.role() != record.role()
            && super::references::declared_multiplicity(declared, self.declarations)
                == krs_ir::cell_kind::Multiplicity::Optional
        {
            return Err(super::cell_states::optional_child_without_presence(
                self.descriptor,
                declared,
                self.declarations,
                super::collection_types::term_key(&field.value),
            ));
        }
        Ok(())
    }

    /// The generated sort of the cell term's child `declared` when it is a `?` leaf cell: the
    /// values of its place, the cell and its absence. `None` for another child: a plain leaf's
    /// place always holds the cell, which `<pc> _ </pc>` matches exactly, and a group child's
    /// sort is its declaration's.
    fn optional_leaf_place(
        &self,
        declared: &krs_ir::DescriptorCellField,
    ) -> Result<Option<SemanticSortRef>, DescriptorLoweringError> {
        if super::references::declared_multiplicity(declared, self.declarations)
            != krs_ir::cell_kind::Multiplicity::Optional
        {
            return Ok(None);
        }
        Ok(Some(SemanticSortRef::LeafCell(semantic_cell_id(
            &declared.reference.cell,
        )?)))
    }

    /// The sort of what the place of the cell term's group child `declared`, of the group
    /// `nested`, holds: the group's generated cell sort, or for a `*` child the collection of its
    /// instances (`AcctCellMap`), which its place holds whatever the number of instances.
    fn group_child_place(
        &self,
        declared: &krs_ir::DescriptorCellField,
        nested: &StableItemId,
    ) -> Result<SemanticSortRef, DescriptorLoweringError> {
        Ok(
            match super::references::declared_multiplicity(declared, self.declarations) {
                krs_ir::cell_kind::Multiplicity::Many(_) => {
                    SemanticSortRef::CellCollection(semantic_cell_id(&declared.reference.cell)?)
                }
                _ => SemanticSortRef::Cell(nested.clone()),
            },
        )
    }

    /// The refusal of a cell term's group child `declared` that is a `*` cell, written as `field`
    /// holds it, neither a record, a binder nor `_`: its instances would say which cells the
    /// record holds there, which no lowering writes yet. `None` for a child that is none. A `?`
    /// child never reaches here: [`Self::check_child_presence`] refuses it first.
    fn repeated_child(
        &self,
        owner: &StableItemId,
        declared: &krs_ir::DescriptorCellField,
        field: &krs_ir::DescriptorCellTermField,
    ) -> Option<DescriptorLoweringError> {
        matches!(
            super::references::declared_multiplicity(declared, self.declarations),
            krs_ir::cell_kind::Multiplicity::Many(_)
        )
        .then(|| {
            super::cell_states::collection_error(
                self.descriptor,
                krs_diagnostic::codes::analysis::COLLECTION_ENTRY,
                &field.key,
                format!(
                        "the child `{}` of `{}` is a `*` cell, whose instances a group record does not name yet, as {}",
                        declared.rust_field,
                        owner.item_name(),
                        krs_syntax::INSTANCE_CHILD_MULTIPLICITY
                    ),
                )
            })
    }

    /// The K sequence that a cell term's computation child `declared` holds where the term writes
    /// it in brackets, `value`: brackets on a computation cell are its items wherever the cell is
    /// declared (R4), a group's term included, so `Hh { qk: [Go()], .. }` holds the computation
    /// `go` and `[Go(), ..]` in a pattern one whose first item is `go`, `go ~> _`, as the cell's
    /// own entry does. `None` for any other child or value. A named rest there is the limit the
    /// macros state for an instance record's group child: a group's term holds no binder of a
    /// computation's remainder yet (`krs::analysis::collection-entry`).
    fn child_sequence(
        &self,
        owner: &StableItemId,
        declared: &krs_ir::DescriptorCellField,
        value: &DescriptorTerm,
        subject: bool,
    ) -> Result<Option<krs_ir::ProtocolRuleKSequence<DescriptorTerm>>, DescriptorLoweringError>
    {
        // A pattern the record's base alias binds whole (`me @ Th { tg: Tg { gk: [x], .. }, .. }`
        // with `..me`) is `( [x] #as Hidden )`, the brackets under the alias.
        let value = match value {
            DescriptorTerm::As { pattern, .. } => pattern,
            value => value,
        };
        let Some(sequence) = super::group_records::computation_sequence(
            &krs_ir::ProtocolRuleStateTerm::Term(value.clone()),
            declared,
        ) else {
            return Ok(None);
        };
        match &sequence.tail {
            krs_ir::ProtocolRuleFrame::Exact => Ok(Some(sequence)),
            krs_ir::ProtocolRuleFrame::Anonymous { .. } if subject => Ok(Some(sequence)),
            krs_ir::ProtocolRuleFrame::Reuse { key, .. } => {
                Err(super::cell_states::collection_error(
                    self.descriptor,
                    krs_diagnostic::codes::analysis::COLLECTION_ENTRY,
                    key,
                    format!(
                        "not supported yet: the group `{}` written as a term is one term naming every child, and its record writes the child `{}` as a computation's items with a named rest, a remainder, which no term of the group holds yet",
                        owner.item_name(),
                        declared.rust_field
                    ),
                ))
            }
            _ => Ok(None),
        }
    }

    /// The lowered K sequence `lowered` of a computation child written `value`, under the alias the
    /// value names it by, `( items #as Name:K )`, when the value is `name @ [..]` (the hidden
    /// binder a record's base alias gives a child it keeps, [`super::record_updates`]); the
    /// sequence itself otherwise, or where the alias is a base only.
    fn child_sequence_alias(
        &self,
        value: Option<&DescriptorTerm>,
        lowered: SemanticTerm,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let Some(DescriptorTerm::As { key, name, .. }) = value else {
            return Ok(lowered);
        };
        if self.record_updates.updates.is_dropped(name) {
            return Ok(lowered);
        }
        let sort = self
            .binding_sorts
            .get(name)
            .cloned()
            .unwrap_or_else(SemanticSortRef::k_sequence);
        Ok(SemanticTerm::pattern_as(
            semantic_origin(self.descriptor, key.clone(), "term-as")?,
            sort,
            SemanticId::new(name.clone())?,
            lowered,
        ))
    }

    /// Lowers a computation child's K sequence written in brackets inside a cell term
    /// ([`Self::child_sequence`]): its items, each a `KItem`, then, where a pattern's brackets end
    /// in `..`, a wildcard of sort `K` for the rest it leaves unread.
    fn lower_child_sequence(
        &mut self,
        sequence: &krs_ir::ProtocolRuleKSequence<DescriptorTerm>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let mut items = sequence
            .items
            .iter()
            .map(|item| {
                let expected = matches!(item.value, DescriptorTerm::Wildcard { .. })
                    .then(|| self.k_item_sort.clone());
                self.lower_k_item(&item.value, expected.as_ref(), subject)
            })
            .collect::<Result<Vec<_>, _>>()?;
        if let krs_ir::ProtocolRuleFrame::Anonymous { key } = &sequence.tail {
            items.push(self.lower(
                &DescriptorTerm::Wildcard { key: key.clone() },
                Some(&SemanticSortRef::k_sequence()),
                subject,
            )?);
        }
        let item_sort = super::catalog::common_sequence_item_sort(&items, self.sort_parents);
        Ok(SemanticTerm::k_sequence(
            semantic_origin(
                self.descriptor,
                sequence.payload_key.clone(),
                "cell-term-k-sequence",
            )?,
            item_sort,
            items,
        ))
    }

    fn lower_cell_term(
        &mut self,
        key: &ProvenanceKey,
        owner: &StableItemId,
        fields: &[krs_ir::DescriptorCellTermField],
        open: bool,
        record: &RecordContext<'_>,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        // A group record is its group's `<cell> .. </cell>` term wherever it
        // stands, a whole group-cell clause, a group child or a value, so it
        // has the group's generated cell sort (KF-016), which is a `KItem`:
        // a binder of that sort at its place matches every term it matches.
        let sort = SemanticSortRef::Cell(owner.clone());
        let declaration = self.cell_declaration(owner)?.clone();
        let supplied = fields
            .iter()
            .map(|field| (field.field.clone(), field))
            .collect::<BTreeMap<_, _>>();
        let mut children = Vec::with_capacity(declaration.fields.len());
        for declared in &declaration.fields {
            let field_id = ProductionFieldId::new(&declared.rust_field)?;
            let field = supplied.get(&field_id);
            // A child the term leaves out is unconstrained in a `..` pattern
            // and its base's in an update (F5); a complete term names it, and
            // so does a built one ending in `..`, which has no value for it.
            if field.is_none()
                && !(open && record.subject)
                && record.update.is_none()
                && record.alias.is_none()
            {
                return Err(self.invalid_term(format!(
                    "fragment! is missing child field {:?}",
                    declared.rust_field
                )));
            }
            let value = field.map(|field| field.value.as_ref());
            let child = match &declared.content {
                // A `?` leaf child's place holds the cell or its absence, both values of the
                // cell's generated sort, so the child the term leaves out, a base's hidden
                // binder and an update's fill are a variable of that sort at the place, as a
                // group child's are. A `<oo> _ </oo>` there would match the present cell only.
                // Every such child the term holds is one its long form fills: one the author
                // writes is refused first ([`Self::check_child_presence`]).
                ProtocolCellContent::Leaf { .. }
                    if let Some(place) = self.optional_leaf_place(declared)? =>
                {
                    self.lower_record_field(value, &field_id, Some(&place), record)?
                }
                ProtocolCellContent::Leaf { sort, .. } => {
                    let content_sort = semantic_sort_ref(&sort.sort);
                    let sequence = match value {
                        Some(value) => {
                            self.child_sequence(owner, declared, value, record.subject)?
                        }
                        None => None,
                    };
                    let content = match sequence {
                        Some(sequence) => {
                            let lowered = self.lower_child_sequence(&sequence, record.subject)?;
                            self.child_sequence_alias(value, lowered)?
                        }
                        None => {
                            self.lower_record_field(value, &field_id, Some(&content_sort), record)?
                        }
                    };
                    let origin = match field {
                        Some(field) => {
                            semantic_origin(self.descriptor, field.key.clone(), "cell-term-child")?
                        }
                        None => self.generated_record_origin(key, "cell-term-child")?,
                    };
                    SemanticTerm::cell(
                        origin,
                        self.k_item_sort.clone(),
                        semantic_cell_id(&declared.reference.cell)?,
                        vec![content],
                    )
                }
                // A nested group child left out is matched or written whole,
                // by a variable of its generated cell sort; a `*` child, by one of
                // its instances' collection sort.
                ProtocolCellContent::Nested {
                    declaration: nested,
                } => match value {
                    Some(value @ (DescriptorTerm::Cell { .. } | DescriptorTerm::As { .. })) => {
                        // A group child a base's fills rebuild binds its own
                        // children (N7).
                        if let Some(alias) = &record.alias
                            && let Some(Fill::Group(child)) =
                                self.record_updates.updates.fill(alias, &field_id)
                            && matches!(value, DescriptorTerm::Cell { .. })
                        {
                            self.record_updates.alias = Some(child.clone());
                        }
                        self.lower(
                            value,
                            Some(&SemanticSortRef::Cell(nested.declaration.clone())),
                            record.subject,
                        )?
                    }
                    // A binder or `_` is matched or written at the sort of what the
                    // child's place holds, as a child the term leaves out is: the
                    // group's cell sort, or a `*` child's collection sort.
                    value => {
                        let place = self.group_child_place(declared, &nested.declaration)?;
                        self.lower_record_field(value, &field_id, Some(&place), record)?
                    }
                },
            };
            children.push(child);
        }
        let identity = self.cell_identity_for_declaration(owner)?;
        Ok(SemanticTerm::cell(
            semantic_origin(self.descriptor, key.clone(), "cell-term")?,
            sort,
            semantic_cell_id(identity)?,
            children,
        ))
    }

    /// Lowers one field of a record: its authored term, or, for a field the
    /// record leaves out, the binder that fills it (F5) or, in a pattern, a
    /// wildcard. In the record pattern of a base alias, a field an update
    /// takes is matched by its hidden binder, as `( p #as Hidden )` when the
    /// pattern constrains it.
    fn lower_record_field(
        &mut self,
        argument: Option<&DescriptorTerm>,
        field: &ProductionFieldId,
        sort: Option<&SemanticSortRef>,
        record: &RecordContext<'_>,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let fill = |updates: &super::record_updates::RecordUpdates, base: &str| {
            updates.fill(base, field).cloned()
        };
        if let Some(alias) = &record.alias
            && let Some(Fill::Hidden(id)) = fill(&self.record_updates.updates, alias)
        {
            let sort = self.record_field_sort(sort, field)?;
            let key = self
                .record_updates
                .updates
                .alias_key(alias)
                .cloned()
                .expect("a base alias has a key");
            let hidden = self.hidden_record_binder(&id, &sort, &key)?;
            return match argument {
                None | Some(DescriptorTerm::Wildcard { .. }) => Ok(hidden),
                Some(pattern) => {
                    let pattern = self.lower(pattern, Some(&sort), record.subject)?;
                    Ok(SemanticTerm::pattern_as(
                        self.generated_record_origin(&key, "record-update-as")?,
                        sort,
                        id,
                        pattern,
                    ))
                }
            };
        }
        if let Some(argument) = argument {
            return self.lower(argument, sort, record.subject);
        }
        // A field an update takes from a base no pattern matched is the local binder the `let`
        // that destructures the base gives it ([`Self::lower_update_of_value`]).
        if self.record_updates.by_value
            && let Some(base) = record.update
        {
            let key = Self::term_key(base);
            let sort = self.record_field_sort(sort, field)?;
            let id =
                SemanticId::local(field.as_str(), self.wildcard_offset + self.wildcards.len())?;
            self.wildcards
                .push(SemanticVariable::new(id.clone(), sort.clone()));
            self.record_updates.taken.push(id.clone());
            return Ok(SemanticTerm::variable(
                self.generated_record_origin(key, "record-update-field")?,
                sort,
                id,
            ));
        }
        if let Some(DescriptorTerm::Variable { key, name, .. }) = record.update {
            return match fill(&self.record_updates.updates, name) {
                Some(fill) => self.lower_fill(fill, sort, field, key),
                None => Err(self.invalid_record_update(
                    key,
                    format!(
                        "`..{name}` cannot supply the field `{}` here; a record update is notation of readable rules, equations, and claims",
                        field.as_str()
                    ),
                )),
            };
        }
        let sort = sort.cloned().ok_or_else(|| {
            self.invalid_term("a record rest at a parameter position needs a turbofish")
        })?;
        self.lower_record_rest_wildcard(&sort, record.key)
    }

    /// Lowers a record update `Ctor { f: e, ..base }` whose base no pattern matched, an
    /// initializer's configuration variable, a name its `let` binds or a constant's value: the
    /// record `base` with the listed fields replaced. Its other fields are read the only way a
    /// term's fields are, by matching it, so the update is the `let` that destructures the base,
    /// `#let Ctor(_, G) = base #in Ctor(e, G)`: the record where `base` is a `Ctor` record, and no
    /// value otherwise, as the `let` has none. A base that is another constructor's record (a
    /// constant's) has no such value anywhere, so it is refused.
    fn lower_update_of_value(
        &mut self,
        reference: &DescriptorApplicationReference,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        base: &DescriptorTerm,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let key = Self::term_key(base);
        let fields = match &reference.application {
            DescriptorApplicationRef::Declared(id) => self
                .catalog
                .get(id)
                .filter(|signature| signature.parameters.is_empty())
                .map(|signature| signature.fields.clone()),
            _ => None,
        }
        .ok_or_else(|| {
            self.invalid_record_update(
                key,
                "an initializer's record update takes its base's fields by matching the base against the record's constructor, which needs the fields' sorts; a parametric constructor's fields take its instance's sort, so name every field".to_owned(),
            )
        })?;
        let value = self.lower(base, None, false)?;
        let outer = std::mem::take(&mut self.record_updates.taken);
        let record = RecordContext {
            update: Some(base),
            ..RecordContext::default()
        };
        let body = self.lower_application(
            reference,
            arguments,
            instance,
            expected_sort,
            &record,
            false,
        );
        let taken = std::mem::replace(&mut self.record_updates.taken, outer);
        let body = body?;
        // As a `let`'s pattern and value, the record and its base must share a sort, or the base
        // is never such a record and the update never has a value.
        if most_specific_common_descendants(
            &BTreeSet::from([value.sort().clone(), body.sort().clone()]),
            self.sort_parents,
        )
        .is_empty()
        {
            return Err(self.invalid_record_update(
                key,
                format!(
                    "the base has sort `{}` and the record has sort `{}`, which share no subsort, so the base is never a record of the update's constructor and the update never has a value",
                    super::overload::sort_name(value.sort()),
                    super::overload::sort_name(body.sort())
                ),
            ));
        }
        let krs_ir_levels::IrTermKind::Application {
            application,
            arguments: lowered,
            ..
        } = body.kind()
        else {
            return Err(self.invalid_term("a record update lowers to no application"));
        };
        if let krs_ir_levels::IrTermKind::Application {
            application: base_application,
            ..
        } = value.kind()
            && base_application != application
        {
            return Err(self.invalid_record_update(
                key,
                "the base is a record of another constructor, which has none of the update's fields to take: write the record whole".to_owned(),
            ));
        }
        // The pattern reads each taken field into its binder and leaves the listed ones `_`.
        let mut pattern_arguments = Vec::with_capacity(lowered.len());
        for (argument, (_, sort)) in lowered.iter().zip(&fields) {
            let id = match argument.kind() {
                krs_ir_levels::IrTermKind::Variable { variable } if taken.contains(variable) => {
                    variable.clone()
                }
                _ => {
                    let id = SemanticId::wildcard(self.wildcard_offset + self.wildcards.len());
                    self.wildcards
                        .push(SemanticVariable::new(id.clone(), sort.clone()));
                    id
                }
            };
            pattern_arguments.push(SemanticTerm::variable(
                self.generated_record_origin(key, "record-update-binder")?,
                sort.clone(),
                id,
            ));
        }
        let pattern = SemanticTerm::application(
            self.generated_record_origin(key, "record-update-pattern")?,
            body.sort().clone(),
            application.clone(),
            pattern_arguments,
        );
        Ok(SemanticTerm::let_binding(
            self.generated_record_origin(key, "record-update-let")?,
            body.sort().clone(),
            pattern,
            value,
            body,
            taken,
        ))
    }

    /// The term that fills `field`, which an update leaves out, from its
    /// base's fill.
    fn lower_fill(
        &mut self,
        fill: Fill,
        sort: Option<&SemanticSortRef>,
        field: &ProductionFieldId,
        key: &ProvenanceKey,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        match fill {
            Fill::Binder(binder) => {
                let binder_sort = self.binding_sorts.get(&binder).cloned().ok_or_else(|| {
                    self.invalid_term(format!("variable {binder:?} has no inferred sort"))
                })?;
                Ok(SemanticTerm::variable(
                    self.generated_record_origin(key, "record-update-field")?,
                    binder_sort,
                    SemanticId::new(binder)?,
                ))
            }
            Fill::Hidden(id) => {
                let sort = self.record_field_sort(sort, field)?;
                self.hidden_record_binder(&id, &sort, key)
            }
            // A group child is rebuilt as an authored group record is, at
            // its group's cell sort.
            Fill::Group(child) => self.rebuild_group(&child, key),
        }
    }

    /// The cell of the group record `name` (an alias over a group record, or
    /// a group child below a base) rebuilt from its children: each child is
    /// the binder the record's pattern gives it, a hidden binder, or a group
    /// child rebuilt in turn (N7). The rebuilt term matches exactly the cells
    /// the record's pattern matches, so it denotes the matched cell without
    /// a conjunction among a cell's children. Like an authored group record,
    /// it has the group's generated cell sort wherever it stands.
    fn rebuild_group(
        &mut self,
        name: &str,
        key: &ProvenanceKey,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let owner = self
            .record_updates
            .updates
            .group(name)
            .cloned()
            .expect("a rebuilt record is a group record");
        let sort = SemanticSortRef::Cell(owner.clone());
        let declaration = self.cell_declaration(&owner)?.clone();
        let mut children = Vec::with_capacity(declaration.fields.len());
        for declared in &declaration.fields {
            let field = ProductionFieldId::new(&declared.rust_field)?;
            let fill = self
                .record_updates
                .updates
                .fill(name, &field)
                .cloned()
                .expect("a rebuilt record fills every child");
            let child = match &declared.content {
                ProtocolCellContent::Leaf { sort, .. } => {
                    let content =
                        self.lower_fill(fill, Some(&semantic_sort_ref(&sort.sort)), &field, key)?;
                    SemanticTerm::cell(
                        self.generated_record_origin(key, "cell-term-child")?,
                        self.k_item_sort.clone(),
                        semantic_cell_id(&declared.reference.cell)?,
                        vec![content],
                    )
                }
                ProtocolCellContent::Nested {
                    declaration: nested,
                } => self.lower_fill(
                    fill,
                    Some(&SemanticSortRef::Cell(nested.declaration.clone())),
                    &field,
                    key,
                )?,
            };
            children.push(child);
        }
        let identity = self.cell_identity_for_declaration(&owner)?;
        let identity = semantic_cell_id(identity)?;
        Ok(SemanticTerm::cell(
            self.generated_record_origin(key, "record-rebuild")?,
            sort,
            identity,
            children,
        ))
    }

    /// The sort a field left out of a record is filled at: the field's
    /// declared sort, known unless it is a sort parameter no turbofish fixes.
    fn record_field_sort(
        &self,
        sort: Option<&SemanticSortRef>,
        field: &ProductionFieldId,
    ) -> Result<SemanticSortRef, DescriptorLoweringError> {
        sort.cloned().ok_or_else(|| {
            self.invalid_term(format!(
                "the field `{}` of a parametric record takes the sort of its instance; write the field, or fix the instance with a turbofish",
                field.as_str()
            ))
        })
    }

    /// A hidden binder of a record update, declared as a sentence variable at
    /// its first occurrence.
    fn hidden_record_binder(
        &mut self,
        id: &SemanticId,
        sort: &SemanticSortRef,
        key: &ProvenanceKey,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        if self.record_updates.declared.insert(id.clone()) {
            self.wildcards
                .push(SemanticVariable::new(id.clone(), sort.clone()));
        }
        Ok(SemanticTerm::variable(
            self.generated_record_origin(key, "record-update-binder")?,
            sort.clone(),
            id.clone(),
        ))
    }

    /// The origin of one term a record rest or update generates: each has a
    /// role of its own, since several share the authored key.
    fn generated_record_origin(
        &mut self,
        key: &ProvenanceKey,
        role: &str,
    ) -> Result<krs_ir::NodeOrigin, DescriptorLoweringError> {
        let ordinal = self.record_updates.ordinal;
        self.record_updates.ordinal += 1;
        semantic_origin(self.descriptor, key.clone(), &format!("{role}-{ordinal}"))
    }

    pub(super) fn invalid_record_update(
        &self,
        key: &ProvenanceKey,
        reason: String,
    ) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidRecordUpdate {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    fn cell_identity_for_declaration(
        &self,
        owner: &StableItemId,
    ) -> Result<&krs_ir::DescriptorCellIdentity, DescriptorLoweringError> {
        let mut matches = self
            .declarations
            .values()
            .flat_map(|descriptor| {
                let declaration = match descriptor.payload() {
                    DescriptorPayload::Cell(value) => Some(value.as_ref()),
                    DescriptorPayload::FixedConfiguration(value) => Some(&value.declaration),
                    _ => None,
                };
                declaration
                    .into_iter()
                    .flat_map(|declaration| declaration.fields.iter())
            })
            .filter(|field| {
                matches!(
                    &field.content,
                    ProtocolCellContent::Nested { declaration } if &declaration.declaration == owner
                )
            });
        let first = matches.next().ok_or_else(|| {
            self.invalid_term(format!(
                "cell declaration {:?} is not attached to the fixed configuration",
                owner.item_name()
            ))
        })?;
        if matches.next().is_some() {
            return Err(self.invalid_term(format!(
                "cell declaration {:?} is attached more than once",
                owner.item_name()
            )));
        }
        Ok(&first.reference.cell)
    }

    fn lower_record_rest_wildcard(
        &mut self,
        sort: &SemanticSortRef,
        record: Option<&ProvenanceKey>,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let pattern_key = self.pattern_key.or(record).ok_or_else(|| {
            self.invalid_term("partial named patterns are valid only in structured rule subjects")
        })?;
        let ordinal = self.wildcard_offset + self.wildcards.len();
        let id = SemanticId::wildcard(ordinal);
        let role = format!("record-rest-{ordinal}");
        self.wildcards
            .push(SemanticVariable::new(id.clone(), sort.clone()));
        Ok(SemanticTerm::variable(
            semantic_origin(self.descriptor, pattern_key.clone(), &role)?,
            sort.clone(),
            id,
        ))
    }

    fn sort_generic_builtin(&self, operation: BuiltinOperation) -> DescriptorLoweringError {
        self.invalid_term(format!(
            "builtin operation {operation} has a sort-generic signature"
        ))
    }

    /// The sort of a `k::lexeme!` term, which must be a user sort with token
    /// productions; builtin tokens are written as literals or with their own
    /// islands.
    fn lexeme_sort(
        &self,
        key: &ProvenanceKey,
        sort: &krs_ir::DescriptorSortReference,
        text: &str,
    ) -> Result<SemanticSortRef, DescriptorLoweringError> {
        let semantic = semantic_sort_ref(&sort.sort);
        let reason = match &semantic {
            SemanticSortRef::Builtin(builtin) => Some(format!(
                "`k::lexeme!` names the builtin sort `{}`; write a builtin token as a literal, `k::id!(\"$name\")`, or `k::bytes!(b\"..\")`",
                builtin.k_name()
            )),
            SemanticSortRef::Parameter(_) => {
                Some("`k::lexeme!` names a sort parameter, which is not a token sort".to_owned())
            }
            SemanticSortRef::Declared(_)
                if !self
                    .catalog
                    .values()
                    .any(|signature| signature.token && signature.result_sort == semantic) =>
            {
                Some(format!(
                    "`k::lexeme!({}, {text:?})` names `{}`, which is not a token sort; declare its tokens with `#[k::token(..)]` on a `struct {}(String);`",
                    super::overload::sort_name(&semantic),
                    super::overload::sort_name(&semantic),
                    super::overload::sort_name(&semantic),
                ))
            }
            SemanticSortRef::Cell(_)
            | SemanticSortRef::LeafCell(_)
            | SemanticSortRef::CellCollection(_) => Some(format!(
                "`k::lexeme!({}, {text:?})` names a generated cell sort, which is not a token sort",
                super::overload::sort_name(&semantic),
            )),
            SemanticSortRef::Declared(_) => None,
        };
        match reason {
            Some(reason) => Err(DescriptorLoweringError::InvalidTokenSort {
                item: Box::new(self.descriptor.id().clone()),
                reason,
                range: self
                    .descriptor
                    .provenance()
                    .origin_for(key)
                    .and_then(krs_ir::OriginStack::exact_authored_range)
                    .map(Box::new),
            }),
            None => Ok(semantic),
        }
    }

    /// Rejects an occurrence of a typed binder whose position needs a sort
    /// the declared sort is not below (KF-009). A narrower declared sort is
    /// kept, as K keeps `X:S`. At a typed element position the declared
    /// element type is the reason, so the error names it at the occurrence.
    fn check_declared_binder(
        &self,
        occurrence: &DescriptorTerm,
        name: &str,
        expected: &SemanticSortRef,
    ) -> Result<(), DescriptorLoweringError> {
        let Some((declared, key)) = self.declared_binders.get(name) else {
            return Ok(());
        };
        if semantic_is_subsort(declared, expected, self.sort_parents) {
            return Ok(());
        }
        if let Some(site) = self.collections.typing.element(occurrence)
            && !semantic_is_subsort(declared, &site.sort, self.sort_parents)
        {
            return Err(super::collection_types::element_mismatch(
                self.descriptor,
                site,
                name,
                &super::overload::sort_name(declared),
                Self::term_key(occurrence),
            ));
        }
        let declared_name = super::overload::sort_name(declared);
        let expected_name = super::overload::sort_name(expected);
        let range = |key: &ProvenanceKey| {
            self.descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new)
        };
        // A wider declaration states more than the rule tests; an unrelated
        // one names a sort that is not the one tested, and when one sort is
        // the greatest below both, declaring it tests exactly what the
        // position and the declaration both admit.
        let help = if semantic_is_subsort(expected, declared, self.sort_parents) {
            Some(format!(
                "this position admits only `{expected_name}`: declare `{name}` as `{expected_name}` or a sort below it"
            ))
        } else {
            match most_specific_common_descendants(
                &BTreeSet::from([declared.clone(), expected.clone()]),
                self.sort_parents,
            )
            .as_slice()
            {
                [] => Some(format!(
                    "no term is both a `{declared_name}` and a `{expected_name}`"
                )),
                [meet] => Some(format!(
                    "a `{declared_name}` that fits here is a `{}`: declare `{name}` as `{}`",
                    super::overload::sort_name(meet),
                    super::overload::sort_name(meet),
                )),
                _ => None,
            }
        };
        Err(DescriptorLoweringError::IncompatibleBinder {
            item: Box::new(self.descriptor.id().clone()),
            reason: format!(
                "binder `{name}` is declared `{declared_name}`, but an occurrence needs `{expected_name}`"
            ),
            range: range(key),
            occurrence: range(Self::term_key(occurrence)).map(|range| (range, expected_name)),
            help,
        })
    }

    /// A turbofish names an instance on a parametric production (KF-027) or
    /// the target sort of a token conversion (`token::from_string::<T>` /
    /// `token::to_string::<T>`); one on any other builtin or fixed production
    /// is an error.
    fn reject_misplaced_turbofish(
        &self,
        reference: &DescriptorApplicationReference,
        instance: &[krs_ir::DescriptorSortReference],
    ) -> Result<(), DescriptorLoweringError> {
        let Some(first) = instance.first() else {
            return Ok(());
        };
        let parametric = match &reference.application {
            DescriptorApplicationRef::Declared(id) => self
                .catalog
                .get(id)
                .is_some_and(|signature| !signature.parameters.is_empty()),
            DescriptorApplicationRef::Token(_) => true,
            _ => false,
        };
        if parametric {
            return Ok(());
        }
        Err(self.parametric_instance_error(
            &first.key,
            "this application is not a parametric production, so it takes no turbofish; remove it"
                .to_owned(),
        ))
    }

    /// Whether `sort` is an unhooked `[token]` sort: `BuiltinSort::Id` or a
    /// declared user sort with at least one definition-module `#[k::token]`
    /// production (excluding `#[k::spec_module]`-only token productions, which
    /// have no domain values in the compiled definition).
    fn is_unhooked_token_sort(&self, sort: &SemanticSortRef) -> bool {
        match sort {
            SemanticSortRef::Builtin(BuiltinSort::Id) => true,
            SemanticSortRef::Declared(_) => self.catalog.values().any(|signature| {
                signature.token && !signature.in_spec_module && signature.result_sort == *sort
            }),
            _ => false,
        }
    }

    /// Whether any unhooked `[token]` sort is a subsort of `sort` (including
    /// `KItem` / `KResult` supersorts).
    fn has_token_subsort(&self, sort: &SemanticSortRef) -> bool {
        if *sort == self.k_item_sort {
            return true;
        }
        if semantic_is_subsort(
            &SemanticSortRef::Builtin(BuiltinSort::Id),
            sort,
            self.sort_parents,
        ) {
            return true;
        }
        self.catalog.values().any(|signature| {
            signature.token
                && !signature.in_spec_module
                && semantic_is_subsort(&signature.result_sort, sort, self.sort_parents)
        })
    }

    fn invalid_token_conversion_sort(
        &self,
        key: &ProvenanceKey,
        reason: String,
    ) -> DescriptorLoweringError {
        DescriptorLoweringError::InvalidTokenSort {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self
                .descriptor
                .provenance()
                .origin_for(key)
                .and_then(krs_ir::OriginStack::exact_authored_range)
                .map(Box::new),
        }
    }

    /// Whether `sort` has any strict subsort in the definition's sort hierarchy.
    fn has_strict_subsort(&self, sort: &SemanticSortRef) -> bool {
        self.sort_parents
            .iter()
            .any(|(sub, _)| sub != sort && semantic_is_subsort(sub, sort, self.sort_parents))
    }

    /// Validates that `sort` is an unhooked `[token]` sort (`Id` or a user
    /// `#[k::token]` sort), matching `kink-native`'s `natural_token_hook`, and
    /// that `token::to_string` is not applied to a token sort with strict
    /// subsorts (where injected subsort values are not direct domain values).
    fn require_token_sort(
        &self,
        key: &ProvenanceKey,
        sort: &SemanticSortRef,
        operation: TokenOperation,
    ) -> Result<(), DescriptorLoweringError> {
        if self.is_unhooked_token_sort(sort) {
            if operation == TokenOperation::ToString && self.has_strict_subsort(sort) {
                let name = super::overload::sort_name(sort);
                return Err(self.invalid_token_conversion_sort(
                    key,
                    format!(
                        "`token::to_string` is not total on token sort `{name}` because `{name}` has subsorts; injected subsort values are not direct domain values of `{name}`"
                    ),
                ));
            }
            return Ok(());
        }
        let op_name = format!("token::{}", operation.spec().rust_name);
        let reason = match sort {
            SemanticSortRef::Builtin(builtin) => format!(
                "`{op_name}` requires an unhooked `[token]` sort (`Id` or a `#[k::token]` struct), not builtin sort `{}`",
                builtin.k_name()
            ),
            SemanticSortRef::Parameter(parameter) => format!(
                "`{op_name}` requires a concrete unhooked `[token]` sort, not sort parameter `{parameter}`"
            ),
            SemanticSortRef::Declared(_) => {
                let name = super::overload::sort_name(sort);
                format!(
                    "`{op_name}` requires an unhooked `[token]` sort, but `{name}` is not a token sort; declare its tokens with `#[k::token(..)]` on a `struct {name}(String);`"
                )
            }
            SemanticSortRef::Cell(_)
            | SemanticSortRef::LeafCell(_)
            | SemanticSortRef::CellCollection(_) => format!(
                "`{op_name}` requires an unhooked `[token]` sort, not generated cell sort `{}`",
                super::overload::sort_name(sort)
            ),
        };
        Err(self.invalid_token_conversion_sort(key, reason))
    }

    fn token_argument<'a>(
        &self,
        operation: TokenOperation,
        arguments: &'a krs_ir::Arguments<krs_ir::DescriptorStage>,
    ) -> Result<&'a DescriptorTerm, DescriptorLoweringError> {
        if arguments.is_named() || arguments.len() != 1 {
            return Err(self.invalid_term(format!(
                "`token::{}` expects 1 positional argument",
                operation.spec().rust_name
            )));
        }
        let Some(krs_ir::TermArgumentRef::Positional { value }) = arguments.iter().next() else {
            return Err(self.invalid_term(format!(
                "`token::{}` expects 1 positional argument",
                operation.spec().rust_name
            )));
        };
        Ok(value)
    }

    fn token_turbofish(
        &self,
        operation: TokenOperation,
        instance: &[krs_ir::DescriptorSortReference],
    ) -> Result<Option<SemanticSortRef>, DescriptorLoweringError> {
        if instance.is_empty() {
            return Ok(None);
        }
        if instance.len() > 1 {
            return Err(self.parametric_instance_error(
                &instance[1].key,
                format!(
                    "`token::{}` takes at most 1 sort argument, the target token sort, not {}",
                    operation.spec().rust_name,
                    instance.len()
                ),
            ));
        }
        let explicit = &instance[0];
        let sort = semantic_sort_ref(&explicit.sort);
        self.require_token_sort(&explicit.key, &sort, operation)?;
        Ok(Some(sort))
    }

    fn resolve_token_from_string_sort(
        &self,
        reference: &DescriptorApplicationReference,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
    ) -> Result<SemanticSortRef, DescriptorLoweringError> {
        if let Some(explicit) = self.token_turbofish(TokenOperation::FromString, instance)? {
            return Ok(explicit);
        }
        match expected_sort {
            Some(expected) if self.is_unhooked_token_sort(expected) => Ok(expected.clone()),
            Some(expected) if self.has_token_subsort(expected) => {
                Err(self.invalid_token_conversion_sort(
                    &reference.key,
                    format!(
                        "cannot infer a unique token sort for `token::from_string` from expected sort `{}`; specify the target token sort with `token::from_string::<T>(..)`",
                        super::overload::sort_name(expected)
                    ),
                ))
            }
            Some(expected) => {
                self.require_token_sort(&reference.key, expected, TokenOperation::FromString)?;
                unreachable!("non-token sort is rejected above")
            }
            None => Err(self.invalid_token_conversion_sort(
                &reference.key,
                "cannot infer the target token sort for `token::from_string` without an expected token sort; specify it with `token::from_string::<T>(..)`"
                    .to_owned(),
            )),
        }
    }

    fn infer_token_operation(
        &mut self,
        reference: &DescriptorApplicationReference,
        operation: TokenOperation,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<(), DescriptorLoweringError> {
        let argument = self.token_argument(operation, arguments)?;
        match operation {
            TokenOperation::ToString => {
                let explicit = self.token_turbofish(operation, instance)?;
                let string_sort = SemanticSortRef::Builtin(BuiltinSort::String);
                self.admit(
                    &reference.key,
                    || super::collection_types::application_spelling(&reference.application),
                    &string_sort,
                    expected_sort,
                    |expected| {
                        format!(
                            "application result sort {string_sort} is not admissible at sort {expected}"
                        )
                    },
                )?;
                self.infer(argument, explicit.as_ref(), subject)?;
            }
            TokenOperation::FromString => {
                let target =
                    self.resolve_token_from_string_sort(reference, instance, expected_sort)?;
                self.admit(
                    &reference.key,
                    || super::collection_types::application_spelling(&reference.application),
                    &target,
                    expected_sort,
                    |expected| {
                        format!(
                            "application result sort {target} is not admissible at sort {expected}"
                        )
                    },
                )?;
                let string_sort = SemanticSortRef::Builtin(BuiltinSort::String);
                self.infer(argument, Some(&string_sort), subject)?;
            }
        }
        Ok(())
    }

    fn lower_token_operation(
        &mut self,
        reference: &DescriptorApplicationReference,
        operation: TokenOperation,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        subject: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let argument = self.token_argument(operation, arguments)?;
        match operation {
            TokenOperation::ToString => {
                let explicit = self.token_turbofish(operation, instance)?;
                let lowered = self.lower(argument, explicit.as_ref(), subject)?;
                let token_sort = if let Some(sort) = explicit {
                    if *lowered.sort() != sort {
                        return Err(self.invalid_token_conversion_sort(
                            &reference.key,
                            format!(
                                "`token::to_string::<{}>` requires an operand of exact sort `{}`, not `{}`",
                                super::overload::sort_name(&sort),
                                super::overload::sort_name(&sort),
                                super::overload::sort_name(lowered.sort()),
                            ),
                        ));
                    }
                    sort
                } else {
                    let inferred = lowered.sort().clone();
                    self.require_token_sort(&reference.key, &inferred, operation)?;
                    inferred
                };
                Ok(SemanticTerm::application(
                    semantic_origin(self.descriptor, reference.key.clone(), "term-token-to-string")?,
                    SemanticSortRef::Builtin(BuiltinSort::String),
                    ApplicationRef::Generated(GeneratedOperation::TokenToString(token_sort)),
                    vec![lowered],
                ))
            }
            TokenOperation::FromString => {
                let target =
                    self.resolve_token_from_string_sort(reference, instance, expected_sort)?;
                let string_sort = SemanticSortRef::Builtin(BuiltinSort::String);
                let lowered = self.lower(argument, Some(&string_sort), subject)?;
                Ok(SemanticTerm::application(
                    semantic_origin(
                        self.descriptor,
                        reference.key.clone(),
                        "term-token-from-string",
                    )?,
                    target.clone(),
                    ApplicationRef::Generated(GeneratedOperation::TokenFromString(target)),
                    vec![lowered],
                ))
            }
        }
    }

    /// The turbofish of a parametric application as semantic sorts, checked
    /// against the production's parameter count.
    fn turbofish(
        &self,
        reference: &DescriptorApplicationReference,
        signature: &ProductionSignature,
        instance: &[krs_ir::DescriptorSortReference],
    ) -> Result<Option<Vec<SemanticSortRef>>, DescriptorLoweringError> {
        if instance.is_empty() {
            return Ok(None);
        }
        if instance.len() != signature.parameters.len() {
            return Err(self.parametric_instance_error(
                &reference.key,
                format!(
                    "this production has {} sort parameter{} but its turbofish names {} sort{}",
                    signature.parameters.len(),
                    if signature.parameters.len() == 1 {
                        ""
                    } else {
                        "s"
                    },
                    instance.len(),
                    if instance.len() == 1 { "" } else { "s" },
                ),
            ));
        }
        Ok(Some(
            instance
                .iter()
                .map(|sort| semantic_sort_ref(&sort.sort))
                .collect(),
        ))
    }

    /// The sort each field of a parametric application is inferred and
    /// lowered at: its declared sort at the turbofish instance or, without
    /// one, a parameter position bounded by the position's sort when the
    /// result is that parameter (an upper bound of the instance).
    fn parametric_field_sorts(
        signature: &ProductionSignature,
        turbofish: Option<&[SemanticSortRef]>,
        expected_sort: Option<&SemanticSortRef>,
    ) -> Vec<Option<SemanticSortRef>> {
        signature
            .fields
            .iter()
            .map(|(_, sort)| match sort {
                SemanticSortRef::Parameter(name) => {
                    let index = signature
                        .parameters
                        .iter()
                        .position(|parameter| parameter == name);
                    match (index, turbofish) {
                        (Some(index), Some(turbofish)) => turbofish.get(index).cloned(),
                        _ if signature.result_sort == *sort => expected_sort.cloned(),
                        _ => None,
                    }
                }
                sort => Some(sort.clone()),
            })
            .collect()
    }

    fn instantiate(
        signature: &ProductionSignature,
        sort: &SemanticSortRef,
        instance: &[SemanticSortRef],
    ) -> SemanticSortRef {
        match sort {
            SemanticSortRef::Parameter(name) => signature
                .parameters
                .iter()
                .position(|parameter| parameter == name)
                .and_then(|index| instance.get(index))
                .cloned()
                .unwrap_or_else(|| sort.clone()),
            sort => sort.clone(),
        }
    }

    fn infer_parametric(
        &mut self,
        reference: &DescriptorApplicationReference,
        signature: &ProductionSignature,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        partial: Partial<'_>,
    ) -> Result<(), DescriptorLoweringError> {
        let subject = partial.subject;
        let turbofish = self.turbofish(reference, signature, instance)?;
        if let Some(expected) = expected_sort {
            let result = match &turbofish {
                Some(turbofish) => Some(Self::instantiate(
                    signature,
                    &signature.result_sort,
                    turbofish,
                )),
                None if matches!(signature.result_sort, SemanticSortRef::Parameter(_)) => None,
                None => Some(signature.result_sort.clone()),
            };
            if let Some(result) = result
                && !semantic_is_subsort(&result, expected, self.sort_parents)
            {
                return Err(match &turbofish {
                    Some(turbofish) => self.parametric_instance_error(
                        &reference.key,
                        format!(
                            "the turbofish `::<{}>` gives this application the sort {}, which is not admissible where the sort {} is declared or expected",
                            turbofish.iter().map(marker_spelling).collect::<Vec<_>>().join(", "),
                            super::overload::sort_name(&result),
                            super::overload::sort_name(expected),
                        ),
                    ),
                    None => self.inadmissible(
                        &reference.key,
                        || super::collection_types::application_spelling(&reference.application),
                        &result,
                        format!(
                            "application result sort {result} is not admissible at sort {expected}"
                        ),
                    ),
                });
            }
        }
        let sorts = Self::parametric_field_sorts(signature, turbofish.as_deref(), expected_sort);
        let ordered = partial
            .ordered(arguments, &signature.fields)
            .map_err(|detail| self.invalid_term(detail))?;
        for (argument, sort) in ordered.into_iter().zip(&sorts) {
            if let Some(argument) = argument {
                self.infer(argument, sort.as_ref(), subject)?;
            }
        }
        Ok(())
    }

    /// Lowers an application of a parametric production (KF-027) and solves
    /// its instance by k-rust's rule (X9.1): per parameter, the least sort
    /// above the sorts of its argument positions, bounded by the position
    /// when the result is that parameter. A head's turbofish fixes the
    /// instance; elsewhere a turbofish must agree with the solved instance,
    /// because emitted K and k-rust cannot write it.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "One pass lowers, solves, and checks a parametric application."
    )]
    fn lower_parametric(
        &mut self,
        reference: &DescriptorApplicationReference,
        id: &StableItemId,
        signature: &ProductionSignature,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        instance: &[krs_ir::DescriptorSortReference],
        expected_sort: Option<&SemanticSortRef>,
        record: &RecordContext<'_>,
        head: bool,
    ) -> Result<SemanticTerm, DescriptorLoweringError> {
        let turbofish = self.turbofish(reference, signature, instance)?;
        let name = crate::partition::production_display_name(id);
        if head && turbofish.is_none() {
            let example = format!(
                "{name}::<{}>",
                expected_sort.map_or_else(|| "k::builtin::Int".to_owned(), marker_spelling)
            );
            return Err(self.parametric_instance_error(
                &reference.key,
                format!(
                    "an equation or rule head of the parametric production `{name}` needs a turbofish: without one K would instantiate its sort parameter at K and this sentence would never apply; write `{example}`"
                ),
            ));
        }
        let sorts = Self::parametric_field_sorts(signature, turbofish.as_deref(), expected_sort);
        let ordered = record
            .ordered(arguments, &signature.fields)
            .map_err(|detail| self.invalid_term(detail))?;
        let mut lowered = Vec::with_capacity(sorts.len());
        let mut variables = Vec::with_capacity(sorts.len());
        let mut wildcards = Vec::with_capacity(sorts.len());
        for ((argument, sort), (field, _)) in ordered.into_iter().zip(&sorts).zip(&signature.fields)
        {
            // A record rest (`..`) is a wildcard, so it counts as a variable.
            let wildcard =
                argument.is_none_or(|argument| matches!(argument, DescriptorTerm::Wildcard { .. }));
            variables.push(wildcard || matches!(argument, Some(DescriptorTerm::Variable { .. })));
            wildcards.push(wildcard);
            lowered.push(self.lower_record_field(argument, field, sort.as_ref(), record)?);
        }
        let mut solved_instance = Vec::with_capacity(signature.parameters.len());
        // Whether every parameter is the result sort, fixed at `KItem`, and read only at named
        // variables of that sort.
        let mut at_k_item = true;
        for (index, parameter) in signature.parameters.iter().enumerate() {
            let parameter_sort = SemanticSortRef::Parameter(parameter.clone());
            let positions = signature
                .fields
                .iter()
                .zip(&lowered)
                .zip(&variables)
                .filter(|(((_, sort), _), _)| *sort == parameter_sort)
                .map(|((_, argument), variable)| (argument.sort().clone(), *variable))
                .collect::<Vec<_>>();
            let argument_sorts = positions
                .iter()
                .map(|(sort, _)| sort.clone())
                .collect::<Vec<_>>();
            let bound = if signature.result_sort == parameter_sort {
                expected_sort
            } else {
                None
            };
            let solved = least_instance(&argument_sorts, bound, self.sort_parents);
            let Some(turbofish) = &turbofish else {
                let instance = solved.map_err(|error| {
                    self.parametric_instance_error(
                        &reference.key,
                        format!(
                            "K cannot determine the sort parameter `{parameter}` of `{name}` from its arguments ({}) and position: {}; give an argument a narrower sort with a typed binder or `where`",
                            argument_sorts.iter().map(super::overload::sort_name).collect::<Vec<_>>().join(", "),
                            match error {
                                InstanceError::NoCommonSort { .. } => "they have no common sort".to_owned(),
                                InstanceError::Ambiguous(candidates) => format!(
                                    "they have no least common sort (candidates {})",
                                    candidates.iter().map(super::overload::sort_name).collect::<Vec<_>>().join(", ")
                                ),
                            }
                        ),
                    )
                })?;
                solved_instance.push(instance);
                continue;
            };
            let fixed = turbofish[index].clone();
            at_k_item &= signature.result_sort == parameter_sort
                && fixed == self.k_item_sort
                && positions.iter().all(|(sort, _)| *sort == self.k_item_sort)
                && signature
                    .fields
                    .iter()
                    .zip(&wildcards)
                    .all(|((_, sort), wildcard)| *sort != parameter_sort || !*wildcard);
            if head {
                if bound.is_some_and(|bound| *bound != fixed) {
                    return Err(self.parametric_instance_error(
                        &reference.key,
                        format!(
                            "the turbofish `{name}::<{}>` disagrees with the head's declared `k::Term<{}>`; the result of `{name}` is its sort parameter `{parameter}`, so both name the same sort",
                            marker_spelling(&fixed),
                            expected_sort.map_or_else(String::new, marker_spelling),
                        ),
                    ));
                }
                for (sort, variable) in &positions {
                    if !*variable && *sort != fixed {
                        return Err(self.parametric_instance_error(
                            &reference.key,
                            format!(
                                "an argument of sort {} at a position of the sort parameter `{parameter}` of this head is not a variable, so K's strict cast cannot fix its instance `{}`; match it with a variable of sort {} and test it in `requires`",
                                super::overload::sort_name(sort),
                                super::overload::sort_name(&fixed),
                                super::overload::sort_name(&fixed),
                            ),
                        ));
                    }
                }
                if solved.as_ref().ok() != Some(&fixed) {
                    let solved_text = solved.as_ref().map_or_else(
                        |_| "no unique instance".to_owned(),
                        |sort| format!("{parameter} = {}", super::overload::sort_name(sort)),
                    );
                    return Err(DescriptorLoweringError::NativeInstance {
                        item: Box::new(self.descriptor.id().clone()),
                        reason: format!(
                            "label sort parameters cannot be written natively, so k-rust fixes this head's instance from its argument sorts: it would solve {solved_text}, not the turbofish's {parameter} = {}. Give at least one parametric argument a variable of sort {}.",
                            super::overload::sort_name(&fixed),
                            super::overload::sort_name(&fixed),
                        ),
                        range: self.authored_range(&reference.key),
                    });
                }
            } else if solved.as_ref().ok() != Some(&fixed) {
                return Err(self.parametric_instance_error(
                    &reference.key,
                    format!(
                        "K and k-rust solve the sort parameter `{parameter}` of this `{name}` from its arguments and position as {}, not the turbofish's {}; the turbofish of a term that is not an equation or rule head must name the instance K solves",
                        solved.as_ref().map_or_else(
                            |_| "no unique sort".to_owned(),
                            super::overload::sort_name,
                        ),
                        super::overload::sort_name(&fixed),
                    ),
                ));
            }
            solved_instance.push(fixed);
        }
        let result_sort = Self::instantiate(signature, &signature.result_sort, &solved_instance);
        if !signature.function
            && matches!(signature.result_sort, SemanticSortRef::Parameter(_))
            && self.has_domain_values(&result_sort)
        {
            return Err(DescriptorLoweringError::InvalidParametricProduction {
                item: Box::new(self.descriptor.id().clone()),
                reason: format!(
                    "the parametric constructor `{name}` builds a value of its sort parameter, so it cannot be instantiated at {}, whose values its domain or hook fixes",
                    super::overload::sort_name(&result_sort)
                ),
                range: self.authored_range(&reference.key),
            });
        }
        if let Some(expected) = expected_sort
            && !semantic_is_subsort(&result_sort, expected, self.sort_parents)
        {
            return Err(self.invalid_term(format!(
                "application result sort {result_sort} is not admissible at sort {expected}"
            )));
        }
        // A head's instance is fixed by K's strict cast of each variable at a parametric
        // position, since a semantic cast leaves K free to solve the parameter above the
        // variable's sort. An item of a computation sequence whose result sort is its parameter
        // (`S ::= wrap(S)`), fixed at `KItem`, and whose parametric arguments are all named
        // variables of sort `KItem`, has no such freedom: an item is a `KItem`, so the instance
        // is `KItem` from above, and each variable's sort `KItem` bounds it from below; `X:KItem`
        // then denotes what `X::KItem` does (every `KItem`), as the same item of a `cells!` rule
        // writes it (NT-30-2). A production whose result sort is fixed (`Stmt ::= box(S)`) gets
        // no bound from the item, and a wildcard has no sort of its own to bound the instance,
        // so both keep the strict cast.
        let instance_fixed = head && !(self.head_place == HeadPlace::SequenceItem && at_k_item);
        // An argument at a position of a parameter its instance solves at `K` is a value of `K`
        // there ([`Self::at_place`]).
        let lowered = lowered
            .into_iter()
            .zip(&signature.fields)
            .map(|(argument, (_, sort))| {
                let sort = Self::instantiate(signature, sort, &solved_instance);
                Self::at_place(argument, Some(&sort))
            })
            .collect();
        Ok(SemanticTerm::parametric_application(
            semantic_origin(self.descriptor, reference.key.clone(), "term-application")?,
            result_sort,
            ApplicationRef::Declared(id.clone()),
            lowered,
            solved_instance,
            instance_fixed,
        ))
    }

    /// Whether `sort` has domain values or a hook: a builtin sort other than
    /// `K` and `KItem`, or a token sort.
    fn has_domain_values(&self, sort: &SemanticSortRef) -> bool {
        match sort {
            SemanticSortRef::Builtin(builtin) => *builtin != BuiltinSort::KSequence,
            SemanticSortRef::Declared(_) => self
                .catalog
                .values()
                .any(|signature| signature.token && signature.result_sort == *sort),
            SemanticSortRef::Cell(_)
            | SemanticSortRef::LeafCell(_)
            | SemanticSortRef::CellCollection(_)
            | SemanticSortRef::Parameter(_) => false,
        }
    }

    pub(super) fn authored_range(&self, key: &ProvenanceKey) -> Option<Box<krs_ir::SourceRange>> {
        self.descriptor
            .provenance()
            .origin_for(key)
            .and_then(krs_ir::OriginStack::exact_authored_range)
            .map(Box::new)
    }

    fn parametric_instance_error(
        &self,
        key: &ProvenanceKey,
        reason: String,
    ) -> DescriptorLoweringError {
        DescriptorLoweringError::ParametricInstance {
            item: Box::new(self.descriptor.id().clone()),
            reason,
            range: self.authored_range(key),
        }
    }

    /// Whether a term in the subject (`subject`) is matched: a claim's subject is a symbolic state,
    /// which holds the terms its end state may, a computed one among them.
    fn pattern_subject(&self, subject: bool) -> bool {
        subject && !super::function_patterns::is_claim_sentence(self.descriptor.payload())
    }

    /// The refusal of a `let` block or `k::matches!` (`matches`) at `key`, where the sentence's
    /// pattern matches terms as they are ([`Self::local_function_in_pattern`]), and never meets
    /// the application of the function generated for the construct. The expander's position
    /// table leaves to the compiler a cell of a braced collection instance, which is matched in a
    /// Map collection's instance, and a field of an application whose path reads as a set's
    /// element and resolves to a constructor; the reason names both.
    fn local_function_matched(
        &self,
        key: &ProvenanceKey,
        matches: bool,
    ) -> DescriptorLoweringError {
        let what = if matches {
            "`k::matches!` (K's :=K)"
        } else {
            "a `let` block (K's #let)"
        };
        DescriptorLoweringError::LocalFunctionInPattern {
            item: Box::new(self.descriptor.id().clone()),
            reason: format!(
                "{what} is the application of a function generated for it, and no term a pattern meets is an application of it, so a pattern holding one never matches: here it stands where the pattern matches the term it meets, outside every key and set's element the pattern computes, as a constructor's field is matched, and a cell of a Map collection's instance (a Set collection's instance computed from names bound elsewhere is looked up instead)"
            ),
            matches,
            range: self.authored_range(key),
        }
    }

    /// Whether a `let` block or `k::matches!` would stand where the sentence's pattern matches
    /// terms as they are: a pattern's subject outside a key it looks up, which computes its value
    /// from names bound elsewhere, as any term built from them is computed.
    fn local_function_in_pattern(&self, subject: bool) -> bool {
        self.pattern_subject(subject) && !self.in_key
    }

    /// The error of `construct` lowered at a position the position table refuses it at
    /// (`krs_syntax::positions::admits`): the expander's term walker refuses it there, before
    /// rustc runs, so a descriptor that holds it there broke that contract, and no author program
    /// reaches this error.
    fn refused_position(&self, key: &ProvenanceKey, construct: &str) -> DescriptorLoweringError {
        DescriptorLoweringError::UnsupportedShape {
            node: "term position",
            detail: format!("{construct} at a position the expander's position table refuses"),
            range: self.authored_range(key),
            item: Some(Box::new(self.descriptor.id().clone())),
        }
    }

    /// An invalid-term error, which [`Self::infer`] and [`Self::lower`]
    /// locate at the innermost term they were given.
    pub(super) fn invalid_term(&self, detail: impl Into<String>) -> DescriptorLoweringError {
        DescriptorLoweringError::invalid_term(self.descriptor.id(), detail)
    }

    /// `error` located at `term` when it is not located yet: inference and lowering recurse
    /// into terms, so an error takes the innermost term that encloses it.
    fn locate(
        &self,
        error: DescriptorLoweringError,
        term: &DescriptorTerm,
    ) -> DescriptorLoweringError {
        error.within(
            self.descriptor.id(),
            self.authored_range(Self::term_key(term)).as_deref(),
        )
    }
}

/// Whether `pattern`, a lowered `let` pattern, matches every value of sort `value`: a name, or
/// `_`, whose sort `value` is below. Every other pattern is tested: a constructor's pattern
/// matches only that constructor's values, and a test that always holds denotes the same.
fn irrefutable(
    pattern: &SemanticTerm,
    value: &SemanticSortRef,
    sort_parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> bool {
    matches!(
        pattern.kind(),
        krs_ir_levels::SemanticTermKind::Variable { .. }
    ) && semantic_is_subsort(value, pattern.sort(), sort_parents)
}

/// Whether a `let` pattern is one name or `_` (`let x = v`, `let _ = v`),
/// whose sort is the ascription or the value's (KF-032).
const fn is_bare_let_pattern(pattern: &DescriptorTerm) -> bool {
    matches!(
        pattern,
        DescriptorTerm::Variable { .. } | DescriptorTerm::Wildcard { .. }
    )
}

/// Whether a local pattern is list brackets, `[x, ..]`: the one pattern that has no sort of its
/// own, since the brackets denote the list their position is (a cons list's constructors or
/// the builtin `List`'s items). A `let` or `k::matches!` pattern stands where the value it
/// matches is, so that value's sort is the list they denote. Every other pattern's sort is its
/// own, and must only meet the value's.
fn names_its_list_by_position(pattern: &DescriptorTerm) -> bool {
    matches!(
        pattern,
        DescriptorTerm::Application { reference, .. }
            if matches!(reference.application, DescriptorApplicationRef::ListNotation(_))
    )
}

/// Whether a local pattern binds `name`.
pub(super) fn pattern_binds(pattern: &DescriptorTerm, name: &str) -> bool {
    let mut occurrences = Vec::new();
    pattern_names(pattern, &mut occurrences);
    occurrences.iter().any(|(bound, _)| bound == name)
}

/// The authored macro of a sort test, for messages.
/// Every name a `k::matches!` pattern binds, with the provenance key of each
/// occurrence, in preorder: variables and `name @ ..` aliases.
fn pattern_names(term: &DescriptorTerm, output: &mut Vec<(String, ProvenanceKey)>) {
    match term {
        DescriptorTerm::Variable { key, name, .. } => output.push((name.clone(), key.clone())),
        DescriptorTerm::As {
            binding_key,
            name,
            pattern,
            ..
        } => {
            output.push((name.clone(), binding_key.clone()));
            pattern_names(pattern, output);
        }
        DescriptorTerm::Or { alternatives, .. } => {
            for alternative in alternatives {
                pattern_names(alternative, output);
            }
        }
        DescriptorTerm::OrBool { arguments, .. } => {
            for argument in arguments {
                pattern_names(argument, output);
            }
        }
        DescriptorTerm::MapEntries { entries, rest, .. } => {
            for entry in entries {
                pattern_names(&entry.key, output);
                pattern_names(&entry.value, output);
            }
            if let Some(rest) = rest {
                pattern_names(rest, output);
            }
        }
        DescriptorTerm::Application { arguments, .. } => {
            for argument in arguments {
                let (krs_ir::TermArgumentRef::Positional { value }
                | krs_ir::TermArgumentRef::Named { value, .. }) = argument;
                pattern_names(value, output);
            }
        }
        DescriptorTerm::Cell { fields, .. } => {
            for field in fields {
                pattern_names(&field.value, output);
            }
        }
        DescriptorTerm::SortTest { operand, .. } => pattern_names(operand, output),
        DescriptorTerm::Matches { subject, .. } => pattern_names(subject, output),
        DescriptorTerm::Rewrite { from, .. } => pattern_names(from, output),
        DescriptorTerm::Let { .. }
        | DescriptorTerm::Closure { .. }
        | DescriptorTerm::Literal { .. }
        | DescriptorTerm::Wildcard { .. }
        | DescriptorTerm::KeptRest { .. }
        | DescriptorTerm::BuiltinToken { .. }
        | DescriptorTerm::Anonymous { .. }
        | DescriptorTerm::Lexeme { .. } => {}
    }
}

const fn sort_test_macro(kind: SortTestKind) -> &'static str {
    match kind {
        SortTestKind::Predicate => "`k::is!`",
        SortTestKind::Projection => "`k::project!`",
    }
}

/// Why a sort-parametric application has no instance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum InstanceError {
    /// The argument sorts have no common supersort within the bound.
    NoCommonSort { bound: Option<Box<SemanticSortRef>> },
    /// Several common supersorts are minimal, so none is least.
    Ambiguous(Vec<SemanticSortRef>),
}

impl InstanceError {
    fn message(&self, operation: BuiltinOperation, arguments: &[SemanticSortRef]) -> String {
        let spec = operation.spec();
        let sorts = arguments
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(" and ");
        let name = format!("{}::{}", spec.rust_module, spec.rust_name);
        match self {
            Self::NoCommonSort { bound: None } => format!(
                "branches of {name} have sorts {sorts} with no common sort; narrow one with a typed binder or `where`"
            ),
            Self::NoCommonSort { bound: Some(bound) } => format!(
                "branches of {name} have sorts {sorts} with no common sort admissible at sort {bound}; narrow one with a typed binder or `where`"
            ),
            Self::Ambiguous(candidates) => format!(
                "branches of {name} have sorts {sorts} with no least common sort (candidates {}); narrow one with a typed binder or `where`",
                candidates
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

/// The instance of a sort-parametric application, by k-rust's rule (X9.1):
/// the least sort that every argument sort is a subsort of, with the sort
/// expected at the position, when there is one, as an upper bound. A result
/// that is not unique is an error rather than a guess.
pub(super) fn least_instance(
    arguments: &[SemanticSortRef],
    bound: Option<&SemanticSortRef>,
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> Result<SemanticSortRef, InstanceError> {
    let mut common: Option<BTreeSet<SemanticSortRef>> = None;
    for sort in arguments {
        let closure = semantic_sort_closure(sort, parents);
        common = Some(match common {
            None => closure,
            Some(common) => common.intersection(&closure).cloned().collect(),
        });
    }
    let mut common = common.unwrap_or_default();
    if let Some(bound) = bound {
        common.retain(|candidate| semantic_is_subsort(candidate, bound, parents));
    }
    let least = common
        .iter()
        .filter(|candidate| {
            !common
                .iter()
                .any(|other| other != *candidate && semantic_is_subsort(other, candidate, parents))
        })
        .cloned()
        .collect::<Vec<_>>();
    match least.as_slice() {
        [instance] => Ok(instance.clone()),
        [] => Err(InstanceError::NoCommonSort {
            bound: bound.cloned().map(Box::new),
        }),
        _ => Err(InstanceError::Ambiguous(least)),
    }
}

/// The declared binders ([`StructuredTermBuilder::declared_binders`]) of a
/// sentence's `#[k::exists]` and `#[k::fresh]` lists: an existential or fresh
/// value has exactly its declared sort, so an occurrence whose position needs
/// a sort it is not below is an error, never a narrowing.
pub(super) fn declared_existentials<'a>(
    binders: impl IntoIterator<Item = &'a krs_ir::DescriptorClaimBinder>,
) -> BTreeMap<String, (SemanticSortRef, ProvenanceKey)> {
    binders
        .into_iter()
        .map(|binder| {
            (
                binder.name.clone(),
                (
                    semantic_sort_ref(&binder.sort.sort),
                    binder.sort.key.clone(),
                ),
            )
        })
        .collect()
}

pub(super) fn initial_binding_constraints(
    binding_sorts: &BTreeMap<String, SemanticSortRef>,
) -> BTreeMap<String, BTreeSet<SemanticSortRef>> {
    binding_sorts
        .iter()
        .map(|(name, sort)| (name.clone(), BTreeSet::from([sort.clone()])))
        .collect()
}

/// Returns the nearest declared sorts below every occurrence constraint.
///
/// Descendants strictly below another common descendant are redundant: the
/// higher candidate is the greatest lower bound that preserves every value
/// admitted by the occurrence constraints. The stable sort ordering makes an
/// ambiguous result deterministic for diagnostics.
pub(super) fn most_specific_common_descendants(
    constraints: &BTreeSet<SemanticSortRef>,
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> Vec<SemanticSortRef> {
    let universe = parents
        .keys()
        .chain(parents.values().flatten())
        .chain(constraints)
        .cloned()
        .collect::<BTreeSet<_>>();
    let closures = universe
        .into_iter()
        .map(|candidate| {
            let closure = semantic_sort_closure(&candidate, parents);
            (candidate, closure)
        })
        .collect::<BTreeMap<_, _>>();
    let common = closures
        .iter()
        .filter(|(_, closure)| constraints.is_subset(closure))
        .map(|(candidate, _)| candidate.clone())
        .collect::<BTreeSet<_>>();
    common
        .iter()
        .filter(|candidate| {
            !closures[*candidate]
                .iter()
                .any(|ancestor| ancestor != *candidate && common.contains(ancestor))
        })
        .cloned()
        .collect()
}

/// The fixed signature of a builtin operation whose catalog sorts are all builtin sorts.
fn builtin_production_signature(operation: BuiltinOperation) -> Option<ProductionSignature> {
    Some(ProductionSignature {
        result_sort: SemanticSortRef::Builtin(operation.result_sort().builtin()?),
        fields: operation
            .argument_sorts()
            .iter()
            .enumerate()
            .map(|(index, sort)| {
                Some((
                    ProductionFieldId::new(format!("argument_{index}"))
                        .expect("builtin field identity is valid"),
                    SemanticSortRef::Builtin(sort.builtin()?),
                ))
            })
            .collect::<Option<_>>()?,
        token: false,
        in_spec_module: false,
        parameters: Vec::new(),
        cons_list_empty: None,
        anywhere: Vec::new(),
        function: true,
    })
}

struct UpdateArguments<'a> {
    base: &'a DescriptorTerm,
}

impl<'a> UpdateArguments<'a> {
    fn new(
        operation: impl CollectionApplication,
        arguments: &'a krs_ir::Arguments<krs_ir::DescriptorStage>,
    ) -> Result<Self, String> {
        let operands = collection_positional_operands(operation, arguments)?;
        let [base, _, _] = <[&DescriptorTerm; 3]>::try_from(operands).map_err(|operands| {
            format!(
                "the {operation} operation expects 3 positional arguments but received {}",
                operands.len()
            )
        })?;
        Ok(Self { base })
    }
}

/// Checks a collection application's arity against its catalog row and returns
/// its operands in wire order.
fn collection_positional_operands<O: CollectionApplication>(
    operation: O,
    arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
) -> Result<Vec<&DescriptorTerm>, String> {
    let expected = operation.spec().arity();
    if arguments.len() != expected {
        return Err(format!(
            "the {operation} operation expects {expected} positional arguments but received {}",
            arguments.len()
        ));
    }
    arguments
        .iter()
        .map(|argument| match argument {
            krs_ir::TermArgumentRef::Positional { value } => Ok(value),
            krs_ir::TermArgumentRef::Named { .. } => {
                Err("builtin collection operations accept positional arguments only".to_owned())
            }
        })
        .collect()
}

/// The sort an operand is inferred and lowered at, if its row fixes one.
fn collection_operand_sort(sort: CollectionOperandSort) -> Option<SemanticSortRef> {
    match sort {
        CollectionOperandSort::Builtin(sort) => Some(SemanticSortRef::Builtin(sort)),
        CollectionOperandSort::Element => None,
    }
}

/// [`order_structured_arguments`] for a record that may name no field: an
/// update that lists none, `Ctor { ..t }`, takes every field from its base
/// (F5), and a pattern `Ctor { .. }` leaves every field unconstrained, as
/// in Rust. `Ctor()` and `Ctor {}` still name all of them.
fn order_record_arguments<'a>(
    arguments: &'a krs_ir::Arguments<krs_ir::DescriptorStage>,
    fields: &[(ProductionFieldId, SemanticSortRef)],
    allow_missing_named: bool,
    fieldless: bool,
) -> Result<Vec<Option<&'a DescriptorTerm>>, String> {
    if fieldless && arguments.is_empty() {
        return Ok(vec![None; fields.len()]);
    }
    order_structured_arguments(arguments, fields, allow_missing_named)
}

fn order_structured_arguments<'a>(
    arguments: &'a krs_ir::Arguments<krs_ir::DescriptorStage>,
    fields: &[(ProductionFieldId, SemanticSortRef)],
    allow_missing_named: bool,
) -> Result<Vec<Option<&'a DescriptorTerm>>, String> {
    if arguments.len() != fields.len() && (!allow_missing_named || !arguments.is_named()) {
        return Err(format!(
            "application expects {} arguments but received {}",
            fields.len(),
            arguments.len()
        ));
    }
    let arguments = match arguments {
        krs_ir::Arguments::Positional(arguments) => {
            return Ok(arguments.iter().map(|value| Some(value.as_ref())).collect());
        }
        krs_ir::Arguments::Named(arguments) => arguments,
    };
    let mut by_name = arguments
        .iter()
        .map(|argument| (argument.field.clone(), argument.value.as_ref()))
        .collect::<BTreeMap<_, _>>();
    let ordered = fields
        .iter()
        .map(|(field, _)| {
            let value = by_name.remove(field);
            if value.is_none() && !allow_missing_named {
                return Err(format!(
                    "named application lacks field {:?}",
                    field.as_str()
                ));
            }
            Ok(value)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if let Some((field, _)) = by_name.into_iter().next() {
        return Err(format!(
            "named application has unknown field {:?}",
            field.as_str()
        ));
    }
    Ok(ordered)
}

/// The sort marker a turbofish names for `sort`: `k::builtin::Int`, or a user
/// sort's `dyn ExpSort` (KF-027).
fn marker_spelling(sort: &SemanticSortRef) -> String {
    match sort {
        SemanticSortRef::Builtin(builtin) => format!("k::builtin::{}", builtin.marker_name()),
        SemanticSortRef::Declared(id) => format!("dyn {}Sort", id.item_name()),
        SemanticSortRef::Cell(_)
        | SemanticSortRef::LeafCell(_)
        | SemanticSortRef::CellCollection(_)
        | SemanticSortRef::Parameter(_) => super::overload::sort_name(sort),
    }
}

#[cfg(test)]
mod instance_tests {
    use std::collections::{BTreeMap, BTreeSet};

    use krs_ir::{BuiltinSort, ItemKind};
    use krs_ir_levels::SemanticSortRef;

    use super::{InstanceError, least_instance};

    fn declared(name: &str) -> SemanticSortRef {
        SemanticSortRef::Declared(krs_ir::testing::item("sorts", name, ItemKind::Sort))
    }

    /// `Int, Bool < Value < Exp < KItem`, and `Left, Right < Both1, Both2`.
    fn graph() -> BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>> {
        let int = SemanticSortRef::Builtin(BuiltinSort::Int);
        let boolean = SemanticSortRef::Builtin(BuiltinSort::Bool);
        BTreeMap::from([
            (int, BTreeSet::from([declared("Value")])),
            (boolean, BTreeSet::from([declared("Value")])),
            (declared("Value"), BTreeSet::from([declared("Exp")])),
            (declared("Exp"), BTreeSet::from([declared("KItem")])),
            (
                declared("Left"),
                BTreeSet::from([declared("Both1"), declared("Both2")]),
            ),
            (
                declared("Right"),
                BTreeSet::from([declared("Both1"), declared("Both2")]),
            ),
        ])
    }

    #[test]
    fn the_instance_is_the_least_sort_of_the_branches_below_the_position() {
        let parents = graph();
        let int = SemanticSortRef::Builtin(BuiltinSort::Int);
        let boolean = SemanticSortRef::Builtin(BuiltinSort::Bool);
        // Two Int branches at an Exp position: the instance is Int, then injected.
        assert_eq!(
            least_instance(
                &[int.clone(), int.clone()],
                Some(&declared("Exp")),
                &parents
            ),
            Ok(int.clone())
        );
        assert_eq!(
            least_instance(
                &[declared("Exp"), declared("Exp")],
                Some(&declared("Exp")),
                &parents
            ),
            Ok(declared("Exp"))
        );
        assert_eq!(
            least_instance(&[int.clone(), boolean.clone()], None, &parents),
            Ok(declared("Value"))
        );
        assert_eq!(
            least_instance(
                &[int.clone(), declared("Exp")],
                Some(&declared("KItem")),
                &parents
            ),
            Ok(declared("Exp"))
        );
    }

    #[test]
    fn branches_without_a_unique_least_sort_are_rejected() {
        let parents = graph();
        let int = SemanticSortRef::Builtin(BuiltinSort::Int);
        let map = SemanticSortRef::Builtin(BuiltinSort::Map);
        assert_eq!(
            least_instance(&[int.clone(), map], None, &parents),
            Err(InstanceError::NoCommonSort { bound: None })
        );
        // The least common sort Value is above the Int position.
        assert_eq!(
            least_instance(
                &[int.clone(), SemanticSortRef::Builtin(BuiltinSort::Bool)],
                Some(&int),
                &parents
            ),
            Err(InstanceError::NoCommonSort {
                bound: Some(Box::new(int.clone()))
            })
        );
        assert_eq!(
            least_instance(&[declared("Left"), declared("Right")], None, &parents),
            Err(InstanceError::Ambiguous(vec![
                declared("Both1"),
                declared("Both2")
            ]))
        );
    }
}
