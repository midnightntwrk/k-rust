//! ```toml algorithm
//! id = "backend.rewrite.apply"
//! name = "one-rule conditional rewriting"
//! sites = ["apply_rule_with_match", "apply_rule", "apply_rule_phases", "reenter", "dispatch_match", "instantiate"]
//! variable = "r = unmatched remainder pairs; a = right-hand-side alternatives of the rule; f = partial matches returned by one recovery split"
//! counters = ["RewriteRuleAttempts", "RewriteMatchFailures", "SmtQueries"]
//! span = "per call"
//! consumes = [
//!   { type = "k_rust_backend::matching::MatchResult", role = "match result" },
//!   { type = "k_rust_backend::substitution::Substitution", role = "extracted substitution" },
//! ]
//!
//! [[cost]]
//! mode = "direct match"
//! bound = "one matching problem, at most one is_sat query, and at most 1 + 2a decide_condition calls of up to three solver queries each per attempt"
//!
//! [[cost]]
//! mode = "indeterminate recovery"
//! bound = "up to eleven recovery strategies with recursion depth at most |r| + 1 below one renaming-apart re-entry, each split re-entering once for each of its f partial matches"
//! ```
//!
//! One-rule conditional rewriting step (matching, with unification as a fallback): match, recovery
//! ladder, condition simplification, definedness, SAT narrowing, requires, validity, applicability,
//! RHS instantiation, the thirteen phases P1 to P13 of `apply_rule_with_match`. Cost: one matching
//! problem per attempt; on an indeterminate match up to eleven recovery strategies, each
//! re-entering once per split with an empty or strictly shorter remainder (recursion depth <=
//! |remainder| + 1, below the one re-entry with the rule renamed apart from the subject); up to
//! three SMT calls per attempt. An attempt that applies has the conditions it adds scanned once for
//! an application the backend does not compute (`refuse_carried_uncomputed_applications`), and an
//! attempt whose match conditions or `requires` the solver could not decide has those scanned
//! (`undecided_conditions`), visiting only their unevaluated subterms. `Counter::RewriteRuleAttempts`,
//! `Counter::RewriteMatchFailures`, `Counter::SmtQueries`; O(c) attempts per step for the c
//! candidates the step hands over.

// The phase functions return `Phase<T>` (below), whose `Err` is the `RuleAttempt` itself.
#![allow(clippy::result_large_err)]

use std::{
    cell::{Cell, RefCell},
    collections::BTreeSet,
    ops::Range,
    sync::Arc,
};

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    builtin::BuiltinEffect,
    condition::{
        Condition, InstantiatedCondition, MatchSolution, Obligation, ResultConditions,
        RhsDefinedness,
    },
    coverage::{AttemptCause, Decided, GuardHandle},
    definedness::ceil_term,
    definition::BackendDefinition,
    diagnostic::{self, Occurrences, Sequenced},
    fresh::{FreshCounter, fresh_variable},
    ite::SplitSide,
    matching::{
        MatchResult, UndecidedReason, match_rule_in_definition, match_rule_reporting_instance,
    },
    rule::{Predicate, RewriteRule, RuleRhs, rename_apart},
    simplify::{
        BudgetPolicy, ConditionIndeterminacy, ContradictedTotal, RuleCondition,
        SimplificationError, SimplificationOptions, binds_element_variable_to_set_pattern,
        decide_condition, refuse_uncomputed_applications, simplify_in_execution_with_solver,
        simplify_predicates_with_solver, simplify_with_solver,
    },
    smt::{Satisfiability, SmtError, SmtSolver, Validity},
    stop::{Stop, Stoppable},
    substitution::{Substitution, compose, extract_substitution, substitute},
    term::{
        Sorts, Symbol, Term, TermKind, Variable,
        names::{VariableProvenance, split_marker},
    },
    transition::ExecutionIoState,
};

use super::{
    AppliedRule, GeneralUnificationRecovery, IndeterminateReason, NormalizedSuccessor, Pattern,
    RecoveredMatch, StateNames, TrivialApplication, Truth, collection_unification_definedness,
    conjunctively_contains_alpha_equivalent, extend_unique, freshen_unbound_rule_variables,
    predicates::{Refutation, UndecidedCause, solver_refutation},
    predicates_truth, recover_boolean_matches, recover_equality_matches,
    recover_function_equality_match, recover_functional_symbolic_match,
    recover_general_unification, recover_indeterminate_match, recover_ite_matches,
    recover_map_not_in_keys_matches, recover_overload_symbolic_match,
    recover_symbolic_map_key_matches,
    roles::{Applicability, CarriedCondition, DefinedSubcase, Remainder},
    solve_collection_remainders_with_narrowing, substitute_predicates,
};

/// The outcome of one rule attempt. A stop is not an outcome: an attempt that stopped has none,
/// and [`apply_rule`] returns the stop on the outer layer instead.
pub(super) enum RuleAttempt {
    NotApplicable,
    /// The rule unified in at least one sub-case, including results that simplify to bottom.
    Unified {
        groups: Vec<RuleApplicationGroup>,
    },
    Indeterminate(IndeterminateReason),
    /// Simplifying a term or condition of the rule failed, so the attempt could not be decided.
    Simplification(SimplificationError),
}

/// Where a rule attempt asked to report it ([`apply_rule_reporting`]) ended, among the two
/// exits whose `NotApplicable` reads nothing but the left-hand side's match against the subject
/// and the `requires` instantiated by it (`rewrite::refutation_memo`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RefutationSite {
    /// Neither of the exits below (yet).
    Other,
    /// The initial match succeeded directly, without the recovery ladder; the attempt goes on.
    Matched,
    /// The initial match failed (P3).
    Match,
    /// The initial match succeeded directly with no match condition, and the instantiated
    /// `requires` simplified to `False` (P11).
    Requires,
}

impl RuleAttempt {
    /// What the attempt's outcome holds, for the retraction of the reports raised while it was
    /// made (`apply_rule_with_match`, [`diagnostic::retract_dropped_reporting`]).
    ///
    /// A report that an equation was passed over explains why its subject is left unevaluated,
    /// so it is kept only while the outcome holds that subject: the step reads the successor of
    /// each application (its term and the constraints it adds to the path), the remainder its
    /// applicability leaves to lower priorities, and the sub-case and obligation of each
    /// application whose result is bottom. A refuted attempt (`NotApplicable`) holds nothing:
    /// the step derives nothing from it. An undecided attempt and a failed one keep every
    /// report, as no outcome replaced the work they describe.
    fn outcome(&self) -> Option<Occurrences<'_>> {
        match self {
            Self::NotApplicable => Some(Occurrences::of([], [])),
            Self::Unified { groups } => {
                let mut terms = Vec::new();
                let mut predicates = Vec::new();
                for group in groups {
                    for application in &group.applied {
                        terms.push(&application.applied.pattern.term);
                        predicates.extend(&application.applied.pattern.constraints);
                        predicates.push(application.remainder.as_predicate());
                    }
                    for trivial in &group.trivial {
                        predicates.push(&trivial.obligation);
                        predicates.push(trivial.applicability.as_predicate());
                    }
                }
                Some(Occurrences::of(terms, predicates))
            }
            Self::Indeterminate(_) | Self::Simplification(_) => None,
        }
    }
}

/// The applications of one sub-case of a rule attempt: one match (after any split) whose
/// conditions were decided once and whose right-hand-side alternatives were each instantiated.
pub(super) struct RuleApplicationGroup {
    pub(super) applied: Vec<RuleApplication>,
    pub(super) trivial: Vec<TrivialApplication>,
    /// The diagnostics of the attempt's work this sub-case's result depends on: the matching
    /// and recovery that led to it (including the splits above it) and the simplification and
    /// decision of its conditions. Its applications' candidates and the remainder its
    /// applicability is negated into are derived from that work. `None` until the attempt
    /// level that built the group attributes it (`apply_rule_with_match`).
    pub(super) common: Option<Vec<Sequenced>>,
    /// The diagnostics of the own construction of the right-hand-side alternatives refuted to
    /// bottom: no candidate derives from that work, but the `Trivial` leaf of each does.
    pub(super) trivial_work: Vec<Sequenced>,
}

pub(super) struct RuleApplication {
    pub(super) applied: AppliedRule,
    /// The complement of the applicability: the instances of the subject the rule does not
    /// apply to.
    pub(super) remainder: Remainder,
    /// The sub-case of the subject where this application has a defined result: the existential
    /// closure, over the variables the pattern does not have (those the match introduced and
    /// the freshened existentials), of the applicability and the carried result condition.
    /// Equal to the applicability when nothing was carried.
    pub(super) defined: DefinedSubcase,
    /// The carried result condition, when the application's sub-case has instances outside
    /// `defined`: its conjunction is the obligation its `Carried` trivial entry reports.
    pub(super) carried: Option<CarriedCondition>,
    /// Whether the carried result condition may hold an obligation of the right-hand side's own
    /// definedness, beside the `ensures` (`TrivialApplication::right_side_may_be_undefined` of
    /// its `Carried` entry).
    pub(super) right_side_carried: bool,
    /// The diagnostics of this right-hand-side alternative's own construction; its group's
    /// `common` work is not in it.
    pub(super) diagnostics: Vec<Sequenced>,
}

/// The `Refuted` entry of an application whose result is bottom on its whole sub-case
/// `applicability` of `pattern`; `right_side` says whether the right-hand side may be what has
/// no value there (`TrivialApplication::right_side_may_be_undefined`).
#[allow(clippy::too_many_arguments)]
fn trivial_application(
    rule: &RewriteRule,
    pattern: &Pattern,
    applicability: &Applicability,
    obligation: Predicate,
    effects: Vec<BuiltinEffect>,
    contradicted_total: Option<Box<ContradictedTotal>>,
    right_side: bool,
) -> TrivialApplication {
    crate::coverage::note_applied(&rule.attributes.unique_id);
    TrivialApplication {
        rule_id: rule.attributes.unique_id.clone(),
        label: rule.attributes.label.clone(),
        #[cfg(test)]
        kind: super::TrivialKind::Refuted,
        obligation,
        applicability: applicability.clone(),
        remainder: applicability.remainder(),
        right_side_may_be_undefined: right_side,
        undefined: applicability.as_predicate().clone(),
        before: pattern.clone(),
        effects,
        diagnostics: Vec::new(),
        remainder_simplifications: Vec::new(),
        contradicted_total,
        binds_set_variable: crate::definedness::holds_set_variable(&rule.lhs),
        instance_head: None,
    }
}

/// The `Refuted` entry of `application`, whose result the step took as defined on its defined
/// sub-case `D` but whose successor's normalization shows undefined (`obligation`, with
/// `contradicted_total` when an equation of a `total` symbol produced the undefined term): the
/// entry stands for `D`, the rest of the application's applicability being its carried entry's.
/// What the normalization found `\bottom` may be the right-hand side itself, so the entry may
/// be one whose right-hand side has no value.
pub(super) fn undefined_successor_application(
    application: RuleApplication,
    obligation: Predicate,
    contradicted_total: Option<Box<ContradictedTotal>>,
) -> TrivialApplication {
    let applicability = application.defined.undefined_after_all();
    let binds_set_variable = application.applied.identity.binds_set_variable;
    TrivialApplication {
        rule_id: application.applied.unique_id,
        label: application.applied.label,
        #[cfg(test)]
        kind: super::TrivialKind::Refuted,
        obligation,
        undefined: applicability.as_predicate().clone(),
        applicability,
        remainder: application.remainder,
        right_side_may_be_undefined: true,
        before: application.applied.before,
        effects: application.applied.effects,
        diagnostics: Vec::new(),
        remainder_simplifications: application.applied.remainder_simplifications,
        contradicted_total,
        binds_set_variable,
        instance_head: application.applied.instance_head,
    }
}

/// The `Carried` entry of `application`, whose carried result condition `obligation` leaves the
/// instances of its sub-case `applicability` outside `application.defined` without a result.
fn carried_trivial_application(
    rule: &RewriteRule,
    pattern: &Pattern,
    applicability: &Applicability,
    application: &RuleApplication,
    obligation: Predicate,
) -> TrivialApplication {
    crate::coverage::note_applied(&rule.attributes.unique_id);
    let undefined = applicability.outside(&application.defined);
    TrivialApplication {
        rule_id: rule.attributes.unique_id.clone(),
        label: rule.attributes.label.clone(),
        #[cfg(test)]
        kind: super::TrivialKind::Carried,
        obligation,
        undefined: undefined.as_predicate().clone(),
        applicability: undefined,
        remainder: applicability.remainder(),
        right_side_may_be_undefined: application.right_side_carried,
        before: pattern.clone(),
        effects: application.applied.effects.clone(),
        diagnostics: Vec::new(),
        remainder_simplifications: Vec::new(),
        contradicted_total: None,
        binds_set_variable: crate::definedness::holds_set_variable(&rule.lhs),
        instance_head: None,
    }
}

/// Restrict each entry of `trivial` to the instances that no applied candidate of its priority
/// group (`applied`) takes to a defined successor: `undefined` becomes the entry's
/// `applicability` conjoined with `not D_j` for each candidate `j`.
pub(super) fn restrict_to_undefined(
    trivial: &mut [TrivialApplication],
    applied: &[RuleApplication],
) {
    for entry in trivial {
        entry.undefined = conjoin_flat(
            std::iter::once(entry.applicability.as_predicate().clone())
                .chain(applied.iter().map(|sibling| sibling.defined.negation())),
        );
    }
}

/// Further restrict each entry of `trivial` by `defined`, the defined sub-cases of candidates
/// of its priority that took the entry's instances there: `undefined` gains `not D_j` for each.
pub(super) fn exclude_defined<'a>(
    trivial: &mut [TrivialApplication],
    defined: impl IntoIterator<Item = &'a DefinedSubcase>,
) {
    let negations = defined
        .into_iter()
        .map(DefinedSubcase::negation)
        .collect::<Vec<_>>();
    if negations.is_empty() {
        return;
    }
    for entry in trivial {
        entry.undefined =
            conjoin_flat(std::iter::once(entry.undefined.clone()).chain(negations.iter().cloned()));
    }
}

/// `not predicate`, with the double negation and the constants folded.
pub(super) fn negation(predicate: &Predicate) -> Predicate {
    match predicate {
        Predicate::True => Predicate::False,
        Predicate::False => Predicate::True,
        Predicate::Not(inner) => (**inner).clone(),
        predicate => Predicate::Not(Arc::new(predicate.clone())),
    }
}

/// The conjunction of `predicates` with nested conjunctions flattened, `True` and repeated
/// conjuncts dropped, and `False` absorbing, as does a negated conjunction beside all of its
/// conjuncts (up to alpha-equivalence).
pub(super) fn conjoin_flat(predicates: impl IntoIterator<Item = Predicate>) -> Predicate {
    fn flatten(predicate: Predicate, conjuncts: &mut Vec<Predicate>) {
        match predicate {
            Predicate::And(inner) => {
                for predicate in inner.iter().cloned() {
                    flatten(predicate, conjuncts);
                }
            }
            Predicate::True => {}
            predicate => {
                if !conjuncts.contains(&predicate) {
                    conjuncts.push(predicate);
                }
            }
        }
    }
    let mut conjuncts = Vec::new();
    for predicate in predicates {
        flatten(predicate, &mut conjuncts);
    }
    // `not (p1 /\ .. /\ pn)` beside every `pi` is `\bottom`. The comparison is syntactic up to
    // the renaming of bound variables: two alpha-equivalent closures denote the same set, and a
    // free name denotes one variable throughout one conjunction. So the fold never drops a
    // satisfiable conjunction.
    let contradictory = conjuncts.iter().any(|conjunct| match conjunct {
        Predicate::False => true,
        Predicate::Not(inner) => {
            let mut negated = Vec::new();
            flatten((**inner).clone(), &mut negated);
            negated
                .iter()
                .all(|predicate| conjunctively_contains_alpha_equivalent(&conjuncts, predicate))
        }
        _ => false,
    });
    if contradictory {
        return Predicate::False;
    }
    conjunction(&conjuncts)
}

fn conjunction(predicates: &[Predicate]) -> Predicate {
    match predicates {
        [] => Predicate::True,
        [predicate] => predicate.clone(),
        predicates => Predicate::And(predicates.to_vec().into()),
    }
}

pub(super) struct PartialRuleMatch {
    pub(super) substitution: Substitution,
    pub(super) conditions: Vec<Predicate>,
    pub(super) remainder: Vec<(Term, Term)>,
}

pub(super) struct EqualitySplit {
    pub(super) side: SplitSide,
    pub(super) value: bool,
    pub(super) left: Term,
    pub(super) right: Term,
}

pub(super) struct BooleanSplit {
    pub(super) side: SplitSide,
    pub(super) expected: bool,
    pub(super) operands: Vec<Term>,
}

pub(super) struct MapNotInKeysSplit {
    pub(super) side: SplitSide,
    pub(super) symbol: Arc<Symbol>,
    pub(super) sort_arguments: Sorts,
    pub(super) key: Term,
    pub(super) map: Term,
}

/// The reading a step through a rewrite axiom whose left side holds a set variable takes of
/// `rewrite-free-set-variable` (kk:t411-rewrite-free-set-variable): its default
/// `model-condition`, under which a step is an instance of the rule at some valuation, set
/// variables included.
pub(super) fn model_condition() -> crate::open_point::ParameterReading {
    crate::open_point::parameter_reading!(
        crate::open_point::OpenPoint::REWRITE_FREE_SET_VARIABLE,
        crate::open_point::MODEL_CONDITION,
    )
}

/// `lhs` with each occurrence of a set variable replaced by an element variable of its own, of
/// the same sort, named apart from the variables of `lhs` and `subject`.
///
/// Whatever `lhs` matches at some valuation of its set variables, this pattern matches too: an
/// instance of a set-variable occurrence at a set holding the subterm `t` there, read with the
/// occurrence's own element variable at `t`, is an instance of it. So where it fails to match,
/// the rule has no instance at the subject in any model.
fn set_variables_as_elements(lhs: &Term, subject: &Term) -> Term {
    let taken = lhs
        .attributes()
        .variables
        .iter()
        .chain(subject.attributes().variables.iter())
        .map(|variable| variable.name.clone())
        .collect::<BTreeSet<_>>();
    let mut next = 0usize;
    let mut fresh = |sort: crate::term::Sort| loop {
        let name = crate::term::Name::from(format!("VarSetOccurrence{next}"));
        next += 1;
        if !taken.contains(&name) {
            return Term::variable(Variable::new(name, sort));
        }
    };
    fn walk(term: &Term, fresh: &mut impl FnMut(crate::term::Sort) -> Term) -> Term {
        if let TermKind::Variable(variable) = term.kind() {
            return if variable.kind == crate::term::VariableKind::Set {
                fresh(term.sort())
            } else {
                term.clone()
            };
        }
        if !crate::definedness::holds_set_variable(term) {
            return term.clone();
        }
        term.try_map_children::<std::convert::Infallible>(|child| Ok(walk(child, fresh)))
            .unwrap_or_else(|never| match never {})
    }
    walk(lhs, &mut fresh)
}

/// How an attempt of `rule` at `pattern` answers the registry row rewrite-free-set-variable
/// (kk:t411-rewrite-free-set-variable, decided default `model-condition`), where `rule`'s left
/// side holds a set variable; `None` for any other rule, and where the attempt goes on.
///
/// First, whether the rule may have an instance at the subject in some model: where its left
/// side, each set-variable occurrence read as an element variable of its own
/// ([`set_variables_as_elements`]), fails to match, it has none in any, and the attempt is
/// refuted, taking no reading. Otherwise the step rests on the parameter: a run in default mode
/// takes `model-condition` ([`model_condition`], recorded on the run's scope and path) and the
/// attempt goes on, binding each set variable to one element, which gives the diagonal
/// successors every model has; the step adds the successors other models have as an open
/// alternative (`step::with_set_variable_alternative`), and an attempt that finds no diagonal
/// instance names the point (`apply_rule_reporting`). Strict mode, or any route outside a run,
/// stops the attempt there (`open(rewrite-free-set-variable)`).
fn set_variable_answer(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
) -> Option<RuleAttempt> {
    if !crate::definedness::holds_set_variable(&rule.lhs) {
        return None;
    }
    let renamed = rename_apart(
        rule,
        &pattern.term.attributes().variables,
        &pattern.constraints,
    );
    let lhs = renamed
        .as_ref()
        .map_or(&rule.lhs, |(renamed, _)| &renamed.lhs);
    let refuted = matches!(
        crate::matching::match_terms_in_definition(
            crate::matching::MatchMode::Rewrite,
            definition,
            &set_variables_as_elements(lhs, &pattern.term),
            &pattern.term,
        ),
        MatchResult::Failed(_)
    );
    if refuted {
        measure::bump(Counter::RewriteMatchFailures);
        return Some(RuleAttempt::NotApplicable);
    }
    let point = crate::open_point::OpenPoint::REWRITE_FREE_SET_VARIABLE;
    if crate::open_point::takes_readings(point, &[model_condition()]) {
        return None;
    }
    Some(RuleAttempt::Indeterminate(IndeterminateReason::OpenPoint {
        rule_id: rule.attributes.unique_id.clone(),
        points: point.into(),
        at: super::OpenPointAt::Step,
    }))
}

/// How an attempt of `rule` answers the registry rows its `requires` reads
/// ([`crate::rule::RequiresReads`]), asked where what the attempt gives rests on them: where the
/// rule applies by the condition slot's reading (every right-hand-side alternative it builds,
/// `apply_rhs_alternative`), or, for an encoding in a position that is not positive, wherever
/// the matched rule's `requires` is decided (`apply_rule_phases`). `None` where the rule reads
/// none, or where the attempt takes `can-evaluate-to-true` (default mode, which records it on the
/// scope and on the paths of what the attempt then gives, `open_point::takes_readings`); the open
/// point otherwise, at which the attempt stops taking no reading (strict mode, a withholding
/// scope, or no scope).
fn requires_reading_answer(rule: &RewriteRule) -> Option<IndeterminateReason> {
    let points = rule.computed_attributes.requires_reads.readings();
    let &(point, _) = points.first()?;
    let readings: Vec<_> = points.iter().map(|&(_, reading)| reading).collect();
    if crate::open_point::takes_readings(point, &readings) {
        return None;
    }
    Some(IndeterminateReason::OpenPoint {
        rule_id: rule.attributes.unique_id.clone(),
        points: point.into(),
        at: super::OpenPointAt::Step,
    })
}

/// How a step by `rule` answers the readings the axiom rests on
/// ([`crate::rule::RuleAttributes::frontend_readings`]), asked where the rule applies (every
/// right-hand-side alternative it builds, and a `#Bottom` right-hand side): where the reading
/// gives the axiom no instance it applies nowhere, which a failed match or a refuted `requires`
/// already holds, so only an application rests on them. `None` where it rests on none or takes
/// them (default mode, which records them on the scope and on the paths of what the step
/// gives); the open point otherwise, at which the step stops taking no reading (strict mode, a
/// withholding scope, or no scope).
fn axiom_reading_answer(rule: &RewriteRule) -> Option<IndeterminateReason> {
    match rule.attributes.readings_answer()? {
        (_, crate::open_point::Answer::Read) => None,
        (point, crate::open_point::Answer::Open | crate::open_point::Answer::Withhold) => {
            Some(IndeterminateReason::OpenPoint {
                rule_id: rule.attributes.unique_id.clone(),
                points: point.into(),
                at: super::OpenPointAt::Step,
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn apply_rule(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    assume_initial_defined: bool,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
) -> Stoppable<RuleAttempt> {
    apply_rule_reporting(
        definition,
        rule,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        assume_initial_defined,
        io,
        ground_halt,
        None,
    )
}

/// [`apply_rule`], recording in `site` where a `NotApplicable` came from ([`RefutationSite`]):
/// only the attempt's own phases record it, not an attempt it re-enters.
#[allow(clippy::too_many_arguments)]
pub(super) fn apply_rule_reporting(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    assume_initial_defined: bool,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    site: Option<&Cell<RefutationSite>>,
) -> Stoppable<RuleAttempt> {
    if let Some(answer) = set_variable_answer(definition, rule, pattern) {
        return Ok(answer);
    }
    let mark = crate::open_point::stops();
    let attempt = apply_rule_with_match(
        definition,
        rule,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        assume_initial_defined,
        None,
        io,
        ground_halt,
        site,
    )?;
    // An open point the attempt reached is the rule's: the step stops there, naming both. So is
    // one its work stopped at on a route that read the stop as undecided (a definedness fold,
    // a solver's domain, a collection match that refutes nothing there): what the attempt
    // decided may differ between the readings.
    //
    // Except a refutation. Every such route reads the stop as no information about the point
    // (an application left as written, a definedness neither shown nor denied, no refutation),
    // so a refutation the attempt reached all the same rests on the rest of its work and holds
    // in every reading: the rule gives no successor at this subject whichever reading the point
    // has, and the step does not depend on it. Its stops are withdrawn, with what the scope
    // recorded of them.
    //
    // over-stop: an attempt that unifies, or ends undecided, after such a stop stops at the
    // point although its outcome may hold nothing the stopped work computed (a sub-case of a
    // split that stopped beside one that applies). Which parts of an outcome rest on the
    // stopped work is not tracked, so the stop is kept.
    let open = |points| {
        RuleAttempt::Indeterminate(IndeterminateReason::OpenPoint {
            rule_id: rule.attributes.unique_id.clone(),
            points,
            at: super::OpenPointAt::Step,
        })
    };
    Ok(
        match refuse_carried_uncomputed_applications(definition, attempt)? {
            RuleAttempt::Simplification(SimplificationError::OpenPoint { points, .. }) => {
                open(points)
            }
            attempt @ RuleAttempt::Indeterminate(IndeterminateReason::OpenPoint { .. }) => attempt,
            RuleAttempt::NotApplicable => {
                crate::open_point::withdraw_stops(mark);
                // A rule whose left side holds a set variable reached this attempt only where
                // its left side, each set-variable occurrence read as an element variable of
                // its own, matches the subject, and the run took model-condition
                // (`set_variable_answer`). The attempt binds each set variable to one element,
                // the diagonal; finding no diagonal instance (`f(@X, @X)` at `f(c, d)`, or a
                // `requires` that fails there) refutes nothing: under model-condition a model may
                // still have a step there, witnessed by a larger set. The step names the point
                // and gives no successors.
                if crate::definedness::holds_set_variable(&rule.lhs) {
                    open(crate::open_point::OpenPoint::REWRITE_FREE_SET_VARIABLE.into())
                } else {
                    RuleAttempt::NotApplicable
                }
            }
            attempt => match crate::open_point::stopped_since(&mark) {
                Some(points) => open(points),
                None => attempt,
            },
        },
    )
}

/// An attempt whose conditions carry an application whose value the backend does not compute
/// becomes the unsupported-hook failure that names it, so the step halts on its subject instead
/// of branching on a value it did not compute (`simplify::refuse_uncomputed_applications`):
/// the conditions each successor adds to its path (the match conditions, the `requires` the
/// solver did not decide, the right-hand side's carried obligations and `ensures`), and the
/// applicability, whose negation is the priority group's remainder. A condition the solver
/// decided is in none of them. The successor's configuration may carry one; it is checked if
/// the run would end on it (`rewrite::stuck`).
fn refuse_carried_uncomputed_applications(
    definition: &BackendDefinition,
    attempt: RuleAttempt,
) -> Stoppable<RuleAttempt> {
    let RuleAttempt::Unified { groups } = &attempt else {
        return Ok(attempt);
    };
    let conditions = groups.iter().flat_map(|group| {
        group
            .applied
            .iter()
            .flat_map(|application| {
                [
                    application.applied.rule_predicates.as_slice(),
                    std::slice::from_ref(application.remainder.as_predicate()),
                ]
            })
            .chain(
                group
                    .trivial
                    .iter()
                    .map(|trivial| std::slice::from_ref(trivial.remainder.as_predicate())),
            )
    });
    for predicates in conditions {
        if let Err(error) = refuse_uncomputed_applications(definition, None, predicates)? {
            return Ok(RuleAttempt::Simplification(error));
        }
    }
    Ok(attempt)
}

/// How an attempt ends whose `conditions` the solver could not decide (no solver, an unknown, a
/// condition it cannot translate, or its error), the match conditions' satisfiability (P10) or
/// the `requires`' validity (P12): `undecided`, unless the conditions carry an application whose
/// value or definedness the backend does not compute (`simplify::refuse_uncomputed_applications`;
/// a binding's `\ceil` among the match conditions included). Such an application has
/// constructor-like arguments (`uncomputed_refusal` reads no other), so a backend that computed
/// it would have put a value, or `\bottom`, in its place: the step's decision then rests on what
/// this backend left uncomputed, and the attempt is the unsupported-hook failure that names the
/// hook, as the same conditions are where the attempt would carry them
/// ([`refuse_carried_uncomputed_applications`]). A condition over an application of symbolic
/// arguments (`X +Int 1`, a `total` hook of a variable) is the solver's to decide, and stays
/// `undecided`.
///
/// The solver's outcome is true as well, so it is kept beside the refusal, as the
/// `UndecidedPredicate` diagnostic of the conditions, where it is one a
/// [`ConditionIndeterminacy`] names ([`solver_outcome`]).
///
/// A condition that is the opaque `\ceil` of a set whose value rests on the reading
/// `hook-carries` of hook-at-declared-sort, left so where that reading was withheld, makes the
/// step depend on the point: it is asked there
/// ([`crate::definedness::ask_element_value_at_step`]), so that a strict run stops at the step
/// naming the point and the rule instead of ending undecided.
#[cold]
fn undecided_conditions(
    context: RuleContext<'_>,
    conditions: &[Predicate],
    undecided: IndeterminateReason,
) -> PhaseExit {
    crate::definedness::ask_element_value_at_step(
        conditions,
        &context.pattern.term,
        &context.pattern.constraints,
    );
    match refuse_uncomputed_applications(context.definition, None, conditions) {
        Err(stop) => PhaseExit::Stop(stop),
        Ok(Err(error)) => {
            if let Some(reason) = solver_outcome(&undecided) {
                diagnostic::emit(diagnostic::BackendDiagnostic::UndecidedPredicate {
                    predicate: conjunction(conditions),
                    reason,
                });
            }
            PhaseExit::Attempt(RuleAttempt::Simplification(error))
        }
        Ok(Ok(())) => PhaseExit::Attempt(RuleAttempt::Indeterminate(undecided)),
    }
}

/// The solver outcome an undecided condition's `reason` states, as the [`ConditionIndeterminacy`]
/// that names it: no solver (`Requires`, or an unavailable solver), an unknown, or a query the
/// encoding could not pose. `None` for a solver error no indeterminacy names (a fault of the
/// solver, a rejected script, a missing model), which the refusal then carries alone.
fn solver_outcome(reason: &IndeterminateReason) -> Option<ConditionIndeterminacy> {
    match reason {
        IndeterminateReason::Requires { .. }
        | IndeterminateReason::Smt {
            error: SmtError::Unavailable,
            ..
        } => Some(ConditionIndeterminacy::NoSolver),
        IndeterminateReason::Smt {
            error: SmtError::Unknown(reason),
            ..
        } => Some(ConditionIndeterminacy::SmtUnknown(reason.clone())),
        IndeterminateReason::Smt {
            error: SmtError::Translation(error),
            ..
        } => Some(ConditionIndeterminacy::Untranslatable(error.clone())),
        IndeterminateReason::Smt {
            error: SmtError::InconsistentGroundTruth,
            ..
        } => Some(ConditionIndeterminacy::InconsistentPathCondition),
        _ => None,
    }
}

/// What every phase of a rule attempt reads and none of them changes.
#[derive(Clone, Copy)]
struct RuleContext<'a> {
    definition: &'a BackendDefinition,
    rule: &'a RewriteRule,
    pattern: &'a Pattern,
    simplification_options: SimplificationOptions,
    solver: &'a dyn SmtSolver,
    assume_initial_defined: bool,
    io: Option<&'a ExecutionIoState>,
    /// Whether a variable-free configuration is read as one state, so that a rule applying to
    /// it only by narrowing ends the attempt as `Instantiation` ([`Self::one_state`]): true on
    /// the execution and search steps, false on the proof steps and the public step functions.
    ground_halt: bool,
    /// The emission-position ranges of this attempt level's nested units of work (re-entered
    /// sub-attempts and right-hand-side alternatives), which attribute their own diagnostics.
    nested_units: &'a RefCell<Vec<Range<u64>>>,
    /// Where this attempt level records its [`RefutationSite`], when its caller asked for it.
    site: Option<&'a Cell<RefutationSite>>,
    /// The head of the instance this level's initial match took (P1,
    /// `matching::match_rule_reporting_instance`), `None` while its bindings are forced.
    instance: &'a Cell<Option<crate::term::Name>>,
    /// Where this level's match (its initial match, or a pair of its recovery) decomposed two
    /// applications of one production of a ruled overload family whose open variables the rule
    /// reads, whether every family so decomposed is closed under meets
    /// (`matching::OverloadedDecomposition::read_family`); `None` where none did. The attempt
    /// asks the row once it is decided ([`by_overloaded`]).
    overloaded: &'a Cell<Option<crate::open_point::OverloadSteps>>,
}

impl RuleContext<'_> {
    /// Whether the configuration denotes at most one state, so that a left-hand-side variable
    /// the match leaves unbound is not replaced by a minted existential.
    ///
    /// A term with no variable denotes at most one element. Wherever the rule applies to it,
    /// that element fixes every left-hand-side variable, so an existential minted for one adds
    /// no successor the configuration does not determine: it restates a part of the
    /// configuration the match could not decide (an application no equation evaluates, an
    /// operation whose axioms the matcher does not apply) as a fresh unknown, which the
    /// successor carries into the next step. A term concrete after normalization is
    /// variable-free and is one state on every route; any other variable-free term is one state
    /// where `ground_halt` is set. A variable makes the configuration a set of states, and
    /// narrowing it states which of them the rule applies to.
    fn one_state(&self) -> bool {
        self.pattern.term.concrete_after_normalization()
            || (self.ground_halt && self.pattern.term.attributes().variables.is_empty())
    }

    /// Record that this attempt level reached `site`.
    fn reached(&self, site: RefutationSite) {
        if let Some(cell) = self.site {
            cell.set(site);
        }
    }

    /// Record that this level's match took one instance at `head` beyond its initial match (a
    /// collection solution's instance whose open variables the rule reads,
    /// `matching::CollectionSolution::read_instance_head`), unless an instance was recorded
    /// already: the attempt then applies by one instance ([`by_instance`]), as one whose initial
    /// match took it does.
    fn take_instance(&self, head: Option<crate::term::Name>) {
        if let Some(head) = head
            && !self.instance_taken()
        {
            self.instance.set(Some(head));
        }
    }

    /// Record that this level's match decomposed through an overloaded production whose open
    /// variables the rule reads (`read`, the families' meet-closure; [`RuleContext::overloaded`]),
    /// merged as the decompositions are: closed under meets only where every family is.
    fn note_overloaded(&self, read: Option<crate::open_point::OverloadSteps>) {
        let mut taken = self.overloaded.get();
        crate::matching::OverloadedDecomposition::merge_read(&mut taken, read);
        self.overloaded.set(taken);
    }

    /// [`RuleContext::note_overloaded`] of a decomposition a recovery noted, read against the
    /// rule's unread variables.
    fn note_decomposition(&self, noted: Option<&crate::matching::OverloadedDecomposition>) {
        self.note_overloaded(crate::matching::OverloadedDecomposition::read_family(
            noted,
            &self.rule.computed_attributes.unread_variables,
        ));
    }

    /// Whether this level's match took one instance ([`RuleContext::instance`]).
    fn instance_taken(&self) -> bool {
        let head = self.instance.take();
        let taken = head.is_some();
        self.instance.set(head);
        taken
    }

    /// Whether this attempt level recorded `site` last.
    fn last_reached(&self, site: RefutationSite) -> bool {
        self.site.is_some_and(|cell| cell.get() == site)
    }

    /// Run `work` as a nested unit of this attempt level.
    fn nested<T>(&self, work: impl FnOnce() -> T) -> T {
        let start = diagnostic::next_position();
        let result = work();
        self.nested_units
            .borrow_mut()
            .push(start..diagnostic::next_position());
        result
    }
}

/// A phase either hands its result to the next phase or ends the attempt early (`PhaseExit`).
type Phase<T> = Result<T, PhaseExit>;

/// How a phase ends a rule attempt early: with the `RuleAttempt` the caller reports, or with a
/// stop, which leaves the attempt without an outcome, so that no condition of the rule is decided
/// (applicable, refuted or undecided) from a missing answer; the stop unwinds to the step. The
/// exit is the attempt itself and not a boxed one: the `NotApplicable` exit is the hottest path
/// of the step (`Counter::RewriteMatchFailures`), and an allocation per failed attempt would be a
/// cost no phase needs.
enum PhaseExit {
    Attempt(RuleAttempt),
    Stop(Stop),
}

impl From<Stop> for PhaseExit {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

/// A definedness whose decision would need an impure application in an operand a conditional
/// never evaluates ends the attempt with the unsupported-hook failure (`crate::deferred`).
impl From<crate::deferred::DeferredOutcome> for PhaseExit {
    fn from(outcome: crate::deferred::DeferredOutcome) -> Self {
        Self::Attempt(RuleAttempt::Simplification(outcome.into()))
    }
}

/// Invariant: every re-entry (the six recovery splits, the unification solutions, and the
/// bindings extracted from conditions) carries the accumulated `inherited_conditions`, which
/// only grow, and either an empty or strictly shorter `remainder` or a binding of a previously
/// unbound `lhs` variable, so the recursion depth is at most |remainder| + 1 and the
/// one-state re-entry ([`RuleContext::one_state`]) cannot repeat. Before them, an attempt without a partial match
/// re-enters at most once with the rule renamed apart from the subject; the renamed rule meets
/// no scope variable, so it is not renamed again, and that re-entry counts no attempt.
#[allow(clippy::too_many_arguments)]
pub(super) fn apply_rule_with_match(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    assume_initial_defined: bool,
    matched: Option<PartialRuleMatch>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    site: Option<&Cell<RefutationSite>>,
) -> Stoppable<RuleAttempt> {
    // A partial match was computed against the rule this attempt already applies, which is
    // renamed apart from the subject when it had to be.
    if matched.is_none()
        && let Some((renamed, _)) = rename_apart(
            rule,
            &pattern.term.attributes().variables,
            &pattern.constraints,
        )
    {
        return apply_rule_with_match(
            definition,
            &renamed,
            pattern,
            fresh_counter,
            simplification_options,
            solver,
            assume_initial_defined,
            None,
            io,
            ground_halt,
            None,
        );
    }
    let _span = measure::algorithm_span(Algorithm::BackendRewriteApply);
    measure::bump(Counter::RewriteRuleAttempts);
    // A rule holding a machine-integer literal its width cannot hold, whose element K's text
    // leaves open (`crate::literal`, the parameter mint-literal-out-of-range): where its
    // left-hand side may match the subject under some reading, a run in default reading mode
    // records the reading `residue` and goes on with the residue, and strict mode, or any route
    // outside a run, stops the attempt answering open(mint-literal-out-of-range), never skips it,
    // as a skipped successor would be read as one no reading has. Where the left-hand side holds
    // no open literal (`ComputedRuleAttributes::open_literal_in_lhs`), its match is the same
    // under every reading, and otherwise the left-hand side with each value an open literal may
    // have written replaced by a variable (`literal::generalized`) matches whatever it matches
    // under any of them. A failed match of that pattern refutes the rule under every reading, as
    // in any attempt, and takes no reading; a match that succeeds or is undecided (the attempt
    // would go on to read the literal) takes one or stops.
    let facts_before = crate::path_facts::marker();
    let answered_before = crate::open_point::answered();
    if !rule.computed_attributes.open_literals.is_empty() {
        // The rule is apart from the subject here: the renaming above re-entered otherwise. The
        // generalized pattern's own variables are checked apart by the matcher.
        let refuted = matched.is_none()
            && matches!(
                if rule.computed_attributes.open_literal_in_lhs {
                    crate::matching::match_terms_in_definition(
                        crate::matching::MatchMode::Rewrite,
                        definition,
                        &crate::literal::generalized(definition, &rule.lhs, &pattern.term),
                        &pattern.term,
                    )
                } else {
                    match_rule_in_definition(definition, &rule.lhs, &pattern.term)
                },
                MatchResult::Failed(_)
            );
        if refuted {
            if crate::path_facts::noted_since(facts_before)
                || crate::open_point::answered() != answered_before
            {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            }
            measure::bump(Counter::RewriteMatchFailures);
            return Ok(RuleAttempt::NotApplicable);
        }
        if crate::literal::withheld(&rule.computed_attributes.open_literals) {
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            return Ok(RuleAttempt::Indeterminate(IndeterminateReason::OpenPoint {
                rule_id: rule.attributes.unique_id.clone(),
                points: crate::open_point::OpenPoint::MINT_LITERAL_OUT_OF_RANGE.into(),
                at: super::OpenPointAt::Step,
            }));
        }
    }
    // Every contradicted claim the attempt observes, in its match, its conditions or its
    // right-hand side, names this rule (`crate::path_facts`).
    let result = crate::path_facts::observed_by(
        || Some(crate::path_facts::ObservingRule::of(rule)),
        || {
            attempt_rule(
                definition,
                rule,
                pattern,
                fresh_counter,
                simplification_options,
                solver,
                assume_initial_defined,
                matched,
                io,
                ground_halt,
                site,
            )
        },
    );
    if crate::path_facts::noted_since(facts_before)
        || crate::open_point::answered() != answered_before
    {
        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
    }
    result
}

/// The attempt of [`apply_rule_with_match`], of a rule renamed apart from the subject where it
/// has to be.
#[allow(clippy::too_many_arguments)]
fn attempt_rule(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    assume_initial_defined: bool,
    matched: Option<PartialRuleMatch>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    site: Option<&Cell<RefutationSite>>,
) -> Stoppable<RuleAttempt> {
    let nested_units = RefCell::new(Vec::new());
    let instance = Cell::new(None);
    let overloaded = Cell::new(None);
    let context = RuleContext {
        definition,
        rule,
        pattern,
        simplification_options,
        solver,
        assume_initial_defined,
        io,
        ground_halt,
        nested_units: &nested_units,
        site,
        instance: &instance,
        overloaded: &overloaded,
    };
    // The attempt is one retraction scope: a report raised while it was made (of a call left
    // unevaluated in its `requires`, say) is kept only if the attempt's outcome still holds the
    // report's subject, whichever of its conditions, decided by the simplifier or by the solver,
    // dropped it (`RuleAttempt::outcome`).
    let ((attempt, retracted), level) = diagnostic::collect_unit(|| {
        diagnostic::retract_dropped_reporting(
            || match apply_rule_phases(context, fresh_counter, matched) {
                Ok(attempt) | Err(PhaseExit::Attempt(attempt)) => {
                    let final_attempt = match context.instance.take() {
                        Some(head) => by_instance(context, head, attempt),
                        None => by_overloaded(context, attempt),
                    };
                    if !matches!(final_attempt, RuleAttempt::NotApplicable) {
                        crate::coverage::note_tie_matched(&context.rule.attributes.unique_id);
                    }
                    Ok(final_attempt)
                }
                Err(PhaseExit::Stop(stop)) => {
                    crate::coverage::note_tie_matched(&context.rule.attributes.unique_id);
                    Err(stop)
                }
            },
            |attempt| attempt.as_ref().ok().and_then(RuleAttempt::outcome),
        )
    });
    let mut attempt = attempt?;
    // This level's own work (matching, recovery, conditions) is every emission outside its
    // nested units. Every group of the attempt, built here or by a sub-attempt re-entered from
    // here, depends on it. An attempt that produced no group attributes it to no candidate.
    if let RuleAttempt::Unified { groups } = &mut attempt {
        // The nested units attributed their emissions before this scope decided on them.
        for group in groups.iter_mut() {
            if let Some(nested) = &mut group.common {
                retracted.remove_from(nested);
            }
            for application in &mut group.applied {
                retracted.remove_from(&mut application.diagnostics);
            }
            retracted.remove_from(&mut group.trivial_work);
        }
        let nested_units = nested_units.into_inner();
        let own = level
            .into_iter()
            .filter(|sequenced| {
                !nested_units
                    .iter()
                    .any(|unit| unit.contains(&sequenced.position))
            })
            .collect::<Vec<_>>();
        for group in groups {
            group.common = Some(match group.common.take() {
                None => own.clone(),
                Some(nested) => diagnostic::merge_units(&[&own, &nested]),
            });
        }
    }
    Ok(attempt)
}

/// The thirteen phases P1 to P13 in order; each phase's postcondition is what the next may
/// assume.
fn apply_rule_phases(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    matched: Option<PartialRuleMatch>,
) -> Phase<RuleAttempt> {
    let split = matched.is_some();
    let (matching, mut inherited_conditions, anywhere_related) = initial_match(context, matched);
    // Whether the step's match conditions are exactly the residual of the left side's own match
    // on the whole subject, no split of an earlier attempt among them: only then do they state
    // that the subject meets the left side, which `crate::end_writer` records.
    let residual_match = !split
        && inherited_conditions.is_empty()
        && matches!(matching, MatchResult::Indeterminate { .. });
    if !matches!(matching, MatchResult::Failed(_)) {
        // The left-hand side matched the subject, or its match is undecided: whatever the later
        // phases decide, before or after the `requires`, the rule competed at this subject
        // (`crate::coverage`).
        crate::coverage::note_offered(&context.rule.attributes.unique_id);
    }
    let (path_knowledge, mut inherited_knowledge) = knowledge(context, &inherited_conditions);
    if let (MatchResult::Undecided(UndecidedReason::UnstatedFact(_)), Some(related)) =
        (&matching, &anywhere_related)
    {
        crate::coverage::note_tie_matched(&context.rule.attributes.unique_id);
        if let Some(readings) =
            requires_excludes_related(context, fresh_counter, related, &inherited_knowledge)?
        {
            return Err(PhaseExit::Attempt(excluded_by_requires(
                context,
                readings,
                &related.shared,
            )));
        }
    }
    let (substitution, match_conditions) = dispatch_match(
        context,
        fresh_counter,
        matching,
        &mut inherited_conditions,
        &mut inherited_knowledge,
    )?;
    if binds_element_variable_to_set_pattern(&substitution) {
        return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
            IndeterminateReason::Match {
                rule_id: context.rule.attributes.unique_id.clone(),
                substitution,
                remainder: Vec::new(),
            },
        )));
    }
    // A step that writes a hookless literal states its definedness, and one that uses a
    // variable bound to a term holding one more than once reads both copies as one element:
    // both rest on kk:t440-hookless-token-dv's sentence (b), read here, once the left-hand side
    // matched (`crate::hookless`).
    if reads_hookless_literal(context.rule, &substitution) && crate::hookless::decides().is_none() {
        return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
            IndeterminateReason::OpenPoint {
                rule_id: context.rule.attributes.unique_id.clone(),
                points: crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL.into(),
                at: super::OpenPointAt::Step,
            },
        )));
    }
    // A variable bound to a pattern denotes one element of it: an instance that uses it twice,
    // or in a predicate, is the instance with the pattern written in its place only where the
    // pattern denotes at most one element (`matching::instance_missing_one_value`). Where that
    // is not known, whether the rule applies, and to what, is withheld, naming the fact. A fact
    // missing whatever a constructor's reading says is found first, asking no reading: the
    // withheld step relies on none (ruling a8, which sites ask t400 (3)).
    let withheld = |fact| {
        Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
            IndeterminateReason::UnstatedFact {
                rule_id: context.rule.attributes.unique_id.clone(),
                fact,
            },
        )))
    };
    // A binding the right side writes more than once and no predicate uses owes the step none
    // of its constructors' readings: the term built with it holds every successor in every
    // reading, and the count is carried to the claims that rest on it
    // (`matching::repeated_in_right_side_alone`, `AppliedRule::repeated_count`).
    let owed = match crate::matching::step_instance_one_value_owing(context.rule, &substitution) {
        Ok(owed) => owed,
        Err(fact) => return withheld(fact),
    };
    // One that uses a variable bound to a term holding a constructor whose at most one value
    // only kk:t400-ctor-functional's `one-value` gives in a predicate and once more reads both
    // copies as one element too: under `at-least-one` the copies may name different elements,
    // and whether the rule applies would be decided of another instance. Read here, where the
    // step rests on it, so that a strict run stops naming the point before the general check
    // below withholds.
    if let Some(symbol) = repeated_constructor_resting_on_one_value(context.rule, &substitution)
        && !symbol.attributes.constructor_one_value_read()
    {
        return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
            IndeterminateReason::OpenPoint {
                rule_id: context.rule.attributes.unique_id.clone(),
                points: symbol.attributes.constructor_count_point(),
                at: super::OpenPointAt::Step,
            },
        )));
    }
    if let Some(fact) = crate::matching::missing_constructor_one_value(&owed) {
        return withheld(fact);
    }
    let (substitution, conditions) = configuration_bindings(
        context,
        substitution,
        inherited_conditions,
        match_conditions,
    )?
    .into_parts();
    let mut match_conditions = simplify_conditions(context, conditions, &path_knowledge)?;
    definedness(
        context,
        &substitution,
        &path_knowledge,
        &mut match_conditions,
    )?;
    narrowing_sat(context, &match_conditions)?;
    // A `requires` whose condition slot reads a row in a position that is not positive may hold
    // under the row's other reading where the slot's reading refutes it, so whatever the attempt
    // decides of it rests on the row (`crate::rule::RequiresReads::negative`).
    if context.rule.computed_attributes.requires_reads.negative
        && let Some(reason) = requires_reading_answer(context.rule)
    {
        return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(reason)));
    }
    let (requires, match_knowledge, guard) = requires(
        context,
        fresh_counter,
        &substitution,
        &match_conditions,
        path_knowledge,
    )?;
    let (unclear_requires, applicability) = validity_and_applicability(
        context,
        requires,
        &match_knowledge,
        &match_conditions,
        guard,
    )?;
    instantiate(
        context,
        fresh_counter,
        substitution,
        match_conditions,
        match_knowledge,
        unclear_requires,
        (applicability, residual_match),
    )
}

/// Whether a step of `rule` under `substitution` rests on what a hookless literal denotes beyond
/// the subject's premise: the rule writes one that neither its left-hand side nor a term the
/// match binds holds (`hookless::written_unheld`), or binds a variable it uses more than once
/// outside its left-hand side to a term holding one.
pub(crate) fn reads_hookless_literal(rule: &RewriteRule, substitution: &Substitution) -> bool {
    crate::hookless::written_unheld(
        &rule.computed_attributes.written_hookless_literals,
        substitution,
    ) || rule
        .computed_attributes
        .hookless_repeated
        .iter()
        .any(|variable| {
            substitution
                .get(variable)
                .is_some_and(Term::holds_hookless_literal)
        })
}

/// The first constructor whose at most one value rests on kk:t400-ctor-functional's `one-value`
/// (`Term::constructor_resting_on_one_value`) in the binding of a variable the rule uses more
/// than once outside its left side (`hookless::repeated_variables`), a predicate of the rule
/// among the uses. One the right side's terms alone repeat owes the step nothing
/// (`matching::repeated_in_right_side_alone`).
fn repeated_constructor_resting_on_one_value<'a>(
    rule: &RewriteRule,
    substitution: &'a Substitution,
) -> Option<&'a Arc<crate::term::Symbol>> {
    let carried = crate::matching::repeated_in_right_side_alone(rule);
    rule.computed_attributes
        .hookless_repeated
        .iter()
        .filter(|variable| !carried.contains(*variable))
        .find_map(|variable| {
            substitution
                .get(variable)
                .and_then(Term::constructor_resting_on_one_value)
        })
}

/// Re-enter the attempt with a partial match, the recursion of the invariant above.
fn reenter(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    matched: PartialRuleMatch,
) -> Stoppable<RuleAttempt> {
    context.nested(|| {
        apply_rule_with_match(
            context.definition,
            context.rule,
            context.pattern,
            fresh_counter,
            context.simplification_options,
            context.solver,
            context.assume_initial_defined,
            Some(matched),
            context.io,
            context.ground_halt,
            None,
        )
    })
}

/// P1: the match of `rule.lhs` against the subject in `Rewrite` mode, or the caller's partial
/// match rebuilt as `Success` / `Indeterminate`; the caller's conditions come with it.
/// ```toml algorithm-site
/// id = "backend.matching.syntactic"
/// role = "part"
/// sites = ["initial_match"]
/// ```
fn initial_match(
    context: RuleContext<'_>,
    matched: Option<PartialRuleMatch>,
) -> (
    MatchResult,
    Vec<Predicate>,
    Option<crate::matching::AnywhereRelated>,
) {
    if let Some(matched) = matched {
        let matching = if matched.remainder.is_empty() {
            MatchResult::Success(matched.substitution)
        } else {
            MatchResult::Indeterminate {
                substitution: matched.substitution,
                remainder: matched.remainder,
            }
        };
        (matching, matched.conditions, None)
    } else {
        // `apply_rule_with_match` renamed the rule apart from the subject's variables before
        // reaching this match, or found it apart.
        let (matching, head, overloaded, related) = match_rule_reporting_instance(
            context.definition,
            &context.rule.lhs,
            &context.pattern.term,
            &context.rule.computed_attributes.unread_variables,
        );
        context.instance.set(head);
        context.note_overloaded(overloaded);
        (matching, Vec::new(), related)
    }
}

/// Whether the rule's `requires` is false at every instance of its left side the anywhere
/// equations' congruence may relate to the subject, where the initial match is undecided only
/// at one anywhere pair ([`crate::matching::AnywhereRelated`]; k-rust-a8's ruling Q1,
/// 2026-12-02, restated 2026-12-03: where a rule's `requires` excludes every instance the
/// congruence relates, the `requires` decides the pair).
///
/// An instance the congruence relates to the subject has, at the pair, its pattern side's own
/// root form among the related forms (`head::anywhere_related_forms`). So at each form, an
/// argument the pattern side writes as a variable no other part of it holds, and the match
/// bound nowhere else, is a term of that form's roots there: where the roots are an injection's
/// from `S` it is `inj{S, T}(Y)` for some `Y` of `S`, written with a fresh `Y`; other roots
/// bind nothing, the variable standing for any term of its sort. The `requires`, instantiated
/// by the other pairs' bindings and these, is simplified as [`requires_refuted_in_every_reading`]
/// simplifies it (taking no reading); false at every form, no related instance satisfies it.
/// Nothing is excluded where the `requires` is left undecided, true, or stops at some form.
///
/// The variable is bound under any constructor root its roots give, not only an injection's
/// (k-rust-a8's ruling Q29 of 2026-12-04, (2)): Q1's argument does not depend on the root
/// above the variable. So roots `inj{S, T}` of a free constructor `c` at no anywhere side's
/// root bind `inj{S, T}(c(Y1, .., Yn))`, and so on down ([`related_binding`]).
///
/// The forms are first those no reading narrows; where the `requires` does not exclude them
/// all, the forms the readings leave (`AnywhereRelated::narrowed`), whose exclusion rests on
/// the readings their narrowing used. `Some(readings)` where the `requires` excludes them, the
/// readings beside `congruence-apart` the exclusion rests on.
fn requires_excludes_related(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    related: &crate::matching::AnywhereRelated,
    known: &[Predicate],
) -> Stoppable<Option<crate::term::ValueReadings>> {
    let TermKind::Application { arguments, .. } = related.pattern.kind() else {
        return Ok(None);
    };
    let mut names_to_avoid = related.substitution.values().fold(
        StateNames::of(context.pattern),
        StateNames::with_variables_of,
    );
    let mut excludes = |forms: &[Vec<crate::term::head::ArgumentRoots>]| -> Stoppable<bool> {
        for roots in forms {
            let mut substitution = related.substitution.clone();
            for (argument, roots) in arguments.iter().zip(roots) {
                let TermKind::Variable(variable) = argument.kind() else {
                    continue;
                };
                let held_once = arguments
                    .iter()
                    .filter(|other| other.attributes().variables.contains(variable))
                    .count()
                    == 1;
                if !held_once || substitution.contains_key(variable) {
                    continue;
                }
                let mut fresh = |sort: crate::term::Sort| {
                    let seed = Variable::new(variable.name.clone(), sort);
                    fresh_variable(&seed, &mut names_to_avoid, fresh_counter)
                };
                if let Some(binding) =
                    related_binding(context.definition, roots, variable.sort, &mut fresh)
                {
                    substitution.insert(variable.clone(), binding);
                }
            }
            if !requires_refuted_in_every_reading(context, &substitution, known)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    if excludes(&related.forms)? {
        return Ok(Some(crate::term::ValueReadings::default()));
    }
    if let Some((forms, readings)) = &related.narrowed
        && excludes(forms)?
    {
        return Ok(Some(*readings));
    }
    Ok(None)
}

/// The term of sort `sort` every term of `roots` is an instance of, built from the constructor
/// roots `roots` names ([`requires_excludes_related`]): an injection's of its inner term, a free
/// constructor's at no anywhere side's root (`ArgumentRoots::Own`, a symbol with no sort
/// variable) of its arguments', a fresh variable of `fresh` for any other argument. `None`
/// where the roots name no such root.
fn related_binding(
    definition: &crate::definition::BackendDefinition,
    roots: &crate::term::head::ArgumentRoots,
    sort: crate::term::Sort,
    fresh: &mut dyn FnMut(crate::term::Sort) -> Term,
) -> Option<Term> {
    use crate::term::head::ArgumentRoots;
    match roots {
        ArgumentRoots::Injection(source, inner) => {
            let inner = related_binding(definition, inner, *source, fresh)
                .unwrap_or_else(|| fresh(*source));
            Some(Term::injection(*source, sort, inner))
        }
        ArgumentRoots::Own(name, arguments) => {
            let symbol = definition.symbols().get(name)?;
            if !symbol.sort_variables.is_empty()
                || symbol.result_sort != sort
                || symbol.argument_sorts.len() != arguments.len()
            {
                return None;
            }
            let arguments = symbol
                .argument_sorts
                .iter()
                .zip(arguments)
                .map(|(sort, roots)| {
                    related_binding(definition, roots, *sort, fresh).unwrap_or_else(|| fresh(*sort))
                })
                .collect();
            Some(Term::application(
                Arc::clone(symbol),
                Vec::<crate::term::Sort>::new(),
                arguments,
            ))
        }
        ArgumentRoots::Any | ArgumentRoots::Class(..) | ArgumentRoots::Overloaded(..) => None,
    }
}

/// The attempt whose `requires` excludes every related instance ([`requires_excludes_related`]):
/// the related forms are the closure's under the anywhere equations, which is the reading of
/// kk:t818-kore-anywhere-apart's row `congruence-apart`, so the rule does not apply where the
/// row's reading is taken (default mode records it), and strict mode stops at the row's point,
/// as a free constructor's clash with an anywhere production whose forms are apart is held
/// (`matching::Matcher::conclude`). The refutation's site is reset either way, so the refutation
/// memo, whose replay would take the reading without recording it, records nothing. Where the
/// related forms were narrowed by readings (`readings`), the exclusion rests on them too, asked
/// with the row's (`open_point::rests_on_anywhere_apart`).
///
/// The related instances are built from the other pairs' bindings, and the `requires` is
/// instantiated by them. Where a variable the left side writes twice was bound twice to one
/// term (`shared`, `AnywhereRelated::shared`) and the `requires` reads that variable, it speaks
/// of the element both occurrences name, which the instantiated `requires` does only where that
/// term denotes at most one: so the exclusion rests on its constructors' one value too, asked
/// after the row's as a success asks it once the match is otherwise settled (ruling a8, which
/// sites ask t400 (3)); where it is not read the attempt is undecided on that fact, as such a
/// match is. Where the `requires` does not read the variable (k-rust-a8's Q44, 2026-12-04), its
/// falsity at every related instance holds whatever element each occurrence names, and two
/// occurrences naming two elements only fail the left side more: the exclusion rests on the
/// row's reading alone. The `requires` is all the decision reads of the instances
/// ([`requires_refuted_in_every_reading`]), so its free variables are what it reads.
fn excluded_by_requires(
    context: RuleContext<'_>,
    readings: crate::term::ValueReadings,
    shared: &[crate::matching::SharedVariable],
) -> RuleAttempt {
    context.reached(RefutationSite::Other);
    let read = context
        .rule
        .requires
        .iter()
        .flat_map(Predicate::free_variables)
        .collect::<std::collections::BTreeSet<_>>();
    let resting = shared
        .iter()
        .filter(|shared| read.contains(&shared.variable))
        .flat_map(|shared| shared.constructors.iter().cloned())
        .collect::<Vec<_>>();
    if !crate::open_point::rests_on_anywhere_apart(readings) {
        RuleAttempt::Indeterminate(IndeterminateReason::Match {
            rule_id: context.rule.attributes.unique_id.clone(),
            substitution: Substitution::new(),
            remainder: vec![(context.rule.lhs.clone(), context.pattern.term.clone())],
        })
    } else if let Some(fact) = crate::matching::missing_constructor_one_value(&resting) {
        RuleAttempt::Indeterminate(IndeterminateReason::UnstatedFact {
            rule_id: context.rule.attributes.unique_id.clone(),
            fact,
        })
    } else {
        RuleAttempt::NotApplicable
    }
}

/// The outcome of an attempt whose match (its initial match, or a pair its recovery matched)
/// decomposed two applications of one production of a ruled overload family whose open
/// variables the rule reads ([`RuleContext::overloaded`]), and took no instance. A refutation
/// (`NotApplicable`) and the completeness of the successors (`Unified`) rest on the bindings
/// being the only ones, which is the production's injectivity at uncovered arguments: the row
/// is asked ([`overloaded_answer`]). Where it is read (default mode, a family closed under
/// meets) the attempt stands and records the reading; elsewhere it ends undecided at the
/// point. A refutation's site is reset either way, so the refutation memo
/// (`rewrite::refutation_memo`), whose replay would take the reading without recording it,
/// records nothing. An attempt that is already undecided claims neither, and asks nothing.
fn by_overloaded(context: RuleContext<'_>, attempt: RuleAttempt) -> RuleAttempt {
    let Some(steps) = context.overloaded.get() else {
        return attempt;
    };
    match attempt {
        RuleAttempt::NotApplicable | RuleAttempt::Unified { .. } => {
            if matches!(attempt, RuleAttempt::NotApplicable) {
                context.reached(RefutationSite::Other);
            }
            overloaded_answer(context, Some(steps)).unwrap_or(attempt)
        }
        attempt @ (RuleAttempt::Indeterminate(_) | RuleAttempt::Simplification(_)) => attempt,
    }
}

/// The outcome of an attempt whose initial match took one instance at the non-free head `head`
/// (`matching::match_rule_reporting_instance`). The rule applies by that instance: an equation
/// holds at every instance of its sides, and a rewrite axiom's step at an instance is a step,
/// so its candidates stand, marked with `head` (as are its undefined sub-cases), and the step
/// withholds the completeness of their successors (`step::with_instance_alternative`). But
/// equal applications of `head` need not have equal arguments, so another instance of the
/// left-hand side may match the same subject: a condition false at this instance (a `requires`,
/// an `ensures`, a definedness obligation, a satisfiability check) refutes this instance alone,
/// not the rule. Such an attempt ends undecided, naming the missing fact, and its site is reset,
/// so the refutation memo (`rewrite::refutation_memo`) records nothing.
fn by_instance(
    context: RuleContext<'_>,
    head: crate::term::Name,
    attempt: RuleAttempt,
) -> RuleAttempt {
    match attempt {
        RuleAttempt::NotApplicable => {
            context.reached(RefutationSite::Other);
            RuleAttempt::Indeterminate(IndeterminateReason::UnstatedFact {
                rule_id: context.rule.attributes.unique_id.clone(),
                fact: crate::matching::MissingFact::Injectivity(head),
            })
        }
        RuleAttempt::Unified { mut groups } => {
            for group in &mut groups {
                for application in &mut group.applied {
                    application.applied.instance_head = Some(head.clone());
                }
                for entry in &mut group.trivial {
                    entry.instance_head = Some(head.clone());
                }
            }
            RuleAttempt::Unified { groups }
        }
        attempt @ (RuleAttempt::Indeterminate(_) | RuleAttempt::Simplification(_)) => attempt,
    }
}

/// The attempt by collection solutions of which some was matched through a decomposition of
/// two applications of one production of a ruled overload family whose open variables the rule
/// reads (`overloaded`, whether every family so decomposed is closed under meets:
/// `matching::CollectionSolution::read_overloaded_family`), where it ends before applying by
/// them; `None` where it goes on and reads them as forced.
///
/// The decomposition binds the pattern application's arguments to the subject's, which makes
/// the two equal: the rule applies by those bindings in every reading. Other arguments may make
/// them equal too, unless the production is injective at the arguments no more specific
/// production covers, which is `overload-equal`'s injectivity (kk:t407-overload-uncovered). A
/// refutation by a condition false under the bindings, and the completeness of the step's
/// successors, rest on it. Where the attempt already applies by one instance ([`by_instance`]),
/// it claims neither, and nothing is asked. Otherwise the row is asked
/// ([`crate::open_point::separates_overload_family`]): where its policy picks `overload-equal`
/// (a family closed under meets) a default-mode run reads the bindings as the only ones and
/// records the reading; elsewhere (a family not closed under meets, a strict run, work that
/// takes no reading) the attempt ends undecided at the point, claiming no refutation and no
/// completeness, and a run stops there (`open(overload-uncovered-arguments)`).
fn overloaded_answer(
    context: RuleContext<'_>,
    overloaded: Option<crate::open_point::OverloadSteps>,
) -> Option<RuleAttempt> {
    let steps = overloaded?;
    if context.instance_taken() || crate::open_point::separates_overload_family(steps) {
        return None;
    }
    Some(RuleAttempt::Indeterminate(IndeterminateReason::OpenPoint {
        rule_id: context.rule.attributes.unique_id.clone(),
        points: crate::open_point::OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into(),
        at: super::OpenPointAt::Step,
    }))
}

/// P2: `path_knowledge` is the path (plus `ceil(subject)` when the initial subject is assumed
/// defined); `inherited_knowledge` adds the inherited conditions; both duplicate-free.
fn knowledge(
    context: RuleContext<'_>,
    inherited_conditions: &[Predicate],
) -> (Vec<Predicate>, Vec<Predicate>) {
    let mut path_knowledge = context.pattern.constraints.clone();
    if context.assume_initial_defined {
        // Assumed facts: a definedness that depends on an impure application in an operand a
        // conditional never evaluates is left out, which only weakens them.
        extend_unique(
            &mut path_knowledge,
            ceil_term(context.definition, &context.pattern.term).unwrap_or_default(),
        );
    }
    let mut inherited_knowledge = path_knowledge.clone();
    extend_unique(
        &mut inherited_knowledge,
        inherited_conditions.iter().cloned(),
    );
    (path_knowledge, inherited_knowledge)
}

/// P3: `Failed` ends the attempt (`Counter::RewriteMatchFailures`), `Success` yields the
/// substitution with no match conditions, `Indeterminate` goes through the recovery ladder
/// (P4 to P6), and `Undecided` (a question the matcher does not answer, such as a sort question
/// that depends on a sort-parametric rule's sort variable) ends the attempt undecided: some
/// instance of the rule may apply, so it is neither dropped nor recorded as refuted.
fn dispatch_match(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    matching: MatchResult,
    inherited_conditions: &mut Vec<Predicate>,
    inherited_knowledge: &mut Vec<Predicate>,
) -> Phase<(Substitution, Vec<Predicate>)> {
    let undecided = |reason: UndecidedReason| -> Phase<(Substitution, Vec<Predicate>)> {
        let rule_id = context.rule.attributes.unique_id.clone();
        Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
            match reason {
                UndecidedReason::UnstatedFact(fact) => {
                    IndeterminateReason::UnstatedFact { rule_id, fact }
                }
                UndecidedReason::SharedVariables(_)
                | UndecidedReason::Subsorting(_)
                | UndecidedReason::OpenSorts(..)
                | UndecidedReason::HooklessLiteral
                | UndecidedReason::ReadingPair(_)
                | UndecidedReason::ConstructorAttribute
                | UndecidedReason::UnstatedApartness
                | UndecidedReason::RangeMapWriting(..) => IndeterminateReason::Match {
                    rule_id,
                    substitution: Substitution::new(),
                    remainder: vec![(context.rule.lhs.clone(), context.pattern.term.clone())],
                },
            },
        )))
    };
    match matching {
        MatchResult::Failed(_) => {
            measure::bump(Counter::RewriteMatchFailures);
            context.reached(RefutationSite::Match);
            Err(PhaseExit::Attempt(RuleAttempt::NotApplicable))
        }
        MatchResult::Undecided(reason) => undecided(reason),
        MatchResult::Indeterminate {
            substitution,
            remainder,
        } => {
            let recovered = recover_by_simplification(
                context,
                substitution,
                remainder,
                inherited_conditions,
                inherited_knowledge,
            )?;
            match recovered {
                MatchResult::Failed(_) => {
                    measure::bump(Counter::RewriteMatchFailures);
                    Err(PhaseExit::Attempt(RuleAttempt::NotApplicable))
                }
                MatchResult::Undecided(reason) => undecided(reason),
                MatchResult::Success(substitution) => Ok((substitution, Vec::new())),
                MatchResult::Indeterminate {
                    substitution,
                    remainder,
                } => {
                    if let Some(attempt) = recover_by_split(
                        context,
                        fresh_counter,
                        &substitution,
                        &remainder,
                        inherited_conditions,
                    ) {
                        return Err(PhaseExit::Attempt(attempt?));
                    }
                    recover_by_unification(
                        context,
                        fresh_counter,
                        substitution,
                        remainder,
                        inherited_conditions,
                        inherited_knowledge,
                    )
                }
            }
        }
        MatchResult::Success(substitution) => {
            // A match by one instance decides nothing a later `requires` could refute
            // ([`by_instance`]), so it is no site the refutation memo reads; nor is one through
            // an overloaded production whose refutation rests on a reading ([`by_overloaded`]).
            if !context.instance_taken() && context.overloaded.get().is_none() {
                context.reached(RefutationSite::Matched);
            }
            Ok((substitution, Vec::new()))
        }
    }
}

/// P4: `recover_indeterminate_match` (ladder step 0) runs once; its conditions join both
/// inherited lists; the result is `Failed`, `Success`, or an `Indeterminate` with a remainder
/// no larger than before.
fn recover_by_simplification(
    context: RuleContext<'_>,
    substitution: Substitution,
    remainder: Vec<(Term, Term)>,
    inherited_conditions: &mut Vec<Predicate>,
    inherited_knowledge: &mut Vec<Predicate>,
) -> Phase<MatchResult> {
    let mut overloaded = None;
    let recovered = recover_indeterminate_match(
        context.definition,
        &context.rule.lhs.attributes().variables,
        substitution,
        remainder,
        inherited_knowledge,
        context.simplification_options,
        context.solver,
        &mut overloaded,
    );
    context.note_decomposition(overloaded.as_ref());
    let recovered = match recovered? {
        Ok(recovered) => recovered,
        Err(error) => {
            return Err(PhaseExit::Attempt(RuleAttempt::Simplification(error)));
        }
    };
    match recovered {
        RecoveredMatch::Failed(reason) => Ok(MatchResult::Failed(reason)),
        RecoveredMatch::Undecided(reason) => Ok(MatchResult::Undecided(reason)),
        RecoveredMatch::Matched {
            solution,
            remainder,
        } => {
            let (substitution, conditions) = solution.into_parts();
            extend_unique(inherited_conditions, conditions.iter().cloned());
            extend_unique(inherited_knowledge, conditions);
            Ok(if remainder.is_empty() {
                MatchResult::Success(substitution)
            } else {
                MatchResult::Indeterminate {
                    substitution,
                    remainder,
                }
            })
        }
    }
}

/// P5: the six splitting strategies (boolean, symbolic map key, map-not-in-keys, equality,
/// ite, collection narrowing), each either producing partial matches that re-enter with an
/// empty or strictly shorter remainder (combined by `combine_rule_attempts`) or declining.
/// `None` means every strategy declined; a stop of a re-entered attempt is the split's result.
/// ```toml algorithm-site
/// id = "backend.rewrite.recover"
/// role = "part"
/// sites = ["recover_by_split", "recover_by_unification"]
/// ```
fn recover_by_split(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    substitution: &Substitution,
    remainder: &[(Term, Term)],
    inherited_conditions: &[Predicate],
) -> Option<Stoppable<RuleAttempt>> {
    let _span = measure::algorithm_span(Algorithm::BackendRewriteRecover);
    let definition = context.definition;
    let rule = context.rule;
    let pattern = context.pattern;
    let reenter_with = |fresh_counter: &mut FreshCounter, mut matched: PartialRuleMatch| {
        let mut conditions = inherited_conditions.to_vec();
        conditions.append(&mut matched.conditions);
        matched.conditions = conditions;
        reenter(context, fresh_counter, matched)
    };
    if let Some(matches) = recover_boolean_matches(definition, substitution.clone(), remainder) {
        return Some(combine_rule_attempts(
            matches
                .into_iter()
                .map(|matched| reenter_with(fresh_counter, matched)),
        ));
    }
    let mut overloaded = None;
    let symbolic_keys = recover_symbolic_map_key_matches(
        definition,
        substitution.clone(),
        remainder,
        &mut overloaded,
    );
    context.note_decomposition(overloaded.as_ref());
    if let Some(matches) = symbolic_keys {
        return Some(combine_rule_attempts(
            matches
                .into_iter()
                .map(|matched| reenter_with(fresh_counter, matched)),
        ));
    }
    if let Some(matches) = recover_map_not_in_keys_matches(
        definition,
        rule,
        pattern,
        substitution.clone(),
        remainder,
        fresh_counter,
        context.one_state(),
    ) {
        return Some(combine_rule_attempts(
            matches
                .into_iter()
                .map(|matched| reenter_with(fresh_counter, matched)),
        ));
    }
    let mut overloaded = None;
    let equalities = recover_equality_matches(
        definition,
        rule,
        pattern,
        substitution.clone(),
        remainder,
        fresh_counter,
        context.one_state(),
        &mut overloaded,
    );
    context.note_decomposition(overloaded.as_ref());
    if let Some(matches) = equalities {
        return Some(combine_rule_attempts(
            matches
                .into_iter()
                .map(|matched| reenter_with(fresh_counter, matched)),
        ));
    }
    // A branch whose condition the path refutes, by its known predicates or then by the
    // solver, is dropped before its operand is matched (`recover_ite_matches`). A query the
    // solver did not decide, or one that took no reading of a hookless literal it needed
    // (`Refutation::Undecided`), leaves the branch undecided: keeping it would give a successor
    // whose instances may not exist, and dropping it would lose one they may have, so the
    // attempt ends undecided with that cause instead (at the point, or with the solver's answer).
    let mut undecided: Option<UndecidedCause> = None;
    let mut refuted = |condition: &Predicate| -> Stoppable<bool> {
        let mut known = pattern.constraints.clone();
        extend_unique(&mut known, inherited_conditions.iter().cloned());
        let simplified = match simplify_predicates_with_solver(
            definition,
            std::slice::from_ref(condition),
            &known,
            context.simplification_options,
            context.solver,
        )? {
            Ok(simplified) => simplified,
            Err(_) => vec![condition.clone()],
        };
        if predicates_truth(&simplified) == Truth::False {
            return Ok(true);
        }
        known.extend(simplified);
        Ok(match solver_refutation(context.solver, &known)? {
            Refutation::Refuted => true,
            Refutation::NotRefuted => false,
            Refutation::Undecided(cause) => {
                undecided.get_or_insert(cause);
                false
            }
        })
    };
    let mut overloaded = None;
    let branches = recover_ite_matches(
        definition,
        substitution.clone(),
        remainder,
        &mut refuted,
        &mut overloaded,
    );
    context.note_decomposition(overloaded.as_ref());
    if let Some(matches) = branches {
        let matches = match matches {
            Ok(matches) => matches,
            Err(stop) => return Some(Err(stop)),
        };
        if let Some(cause) = undecided {
            return Some(Ok(RuleAttempt::Indeterminate(
                cause.reason(rule.attributes.unique_id.clone()),
            )));
        }
        return Some(combine_rule_attempts(
            matches
                .into_iter()
                .map(|matched| reenter_with(fresh_counter, matched)),
        ));
    }
    if let Some(matches) = solve_collection_remainders_with_narrowing(
        definition,
        pattern,
        substitution.clone(),
        remainder,
        fresh_counter,
    ) {
        // No solution is a refutation: the solver leaves undecided every alternative it reached
        // through a solution by one instance and could not continue, as that refutes the
        // instance's bindings alone (`matching::collections`, `solve_collection_pair`).
        if matches.is_empty() {
            return Some(Ok(RuleAttempt::NotApplicable));
        }
        // A solution by one instance at a non-free head: the rule applies by it, but another
        // instance may match too, so the solutions are not shown to be every way the rule
        // matches, and a condition false under one of them refutes nothing. The attempt applies
        // by one instance as a whole ([`by_instance`]). Another instance differs from it only
        // in its open variables, so where the rule reads none of them (each among its
        // `unread_variables`) every instance gives the same conditions and successor, and the
        // solutions decide the attempt as forced ones do.
        let unread = &rule.computed_attributes.unread_variables;
        context.take_instance(crate::matching::CollectionSolution::read_instance_head(
            &matches, unread,
        ));
        // A solution through a decomposition of an overloaded production: as by an instance,
        // but its bindings are the only ones by a row of the registry, which is asked.
        if let Some(attempt) = overloaded_answer(
            context,
            crate::matching::CollectionSolution::read_overloaded_family(&matches, unread),
        ) {
            return Some(Ok(attempt));
        }
        return Some(combine_rule_attempts(matches.into_iter().map(|solution| {
            let (substitution, solution_conditions) = solution.matched.into_parts();
            let (substitution, _) = freshen_unbound_rule_variables(
                rule,
                pattern,
                substitution,
                fresh_counter,
                context.one_state(),
            );
            let (substitution, solution_conditions) =
                MatchSolution::from_parts(substitution, solution_conditions).into_parts();
            let mut conditions = inherited_conditions.to_vec();
            extend_unique(&mut conditions, solution_conditions);
            match collection_unification_definedness(definition, remainder, &substitution) {
                Ok(definedness) => extend_unique(&mut conditions, definedness),
                Err(outcome) => return Ok(RuleAttempt::Simplification(outcome.into())),
            }
            reenter(
                context,
                fresh_counter,
                PartialRuleMatch {
                    substitution,
                    conditions,
                    remainder: Vec::new(),
                },
            )
        })));
    }
    if crate::stop::check_cancelled()
        && let Err(stop) = crate::stop::check()
    {
        return Some(Err(stop));
    }
    None
}

/// P6: overload recovery, else general unification (one solution falls through as bindings
/// plus constraints, several re-enter, `Bottom` ends the attempt); when unification is
/// unsupported, the functional-symbolic and function-equality witnesses are tried, and
/// otherwise the attempt is `Indeterminate` unless the solver refutes the unclear `requires`.
#[deny(clippy::wildcard_enum_match_arm)]
fn recover_by_unification(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    substitution: Substitution,
    remainder: Vec<(Term, Term)>,
    inherited_conditions: &[Predicate],
    inherited_knowledge: &[Predicate],
) -> Phase<(Substitution, Vec<Predicate>)> {
    let _span = measure::algorithm_span(Algorithm::BackendRewriteRecover);
    let definition = context.definition;
    let rule = context.rule;
    let pattern = context.pattern;
    if let Some(recovered) = recover_overload_symbolic_match(
        definition,
        pattern,
        substitution.clone(),
        &remainder,
        fresh_counter,
    ) {
        return Ok(recovered);
    }
    let general = recover_general_unification(
        definition,
        rule,
        pattern,
        substitution.clone(),
        &remainder,
        fresh_counter,
        context.one_state(),
    );
    if crate::stop::check_cancelled() {
        crate::stop::check()?;
    }
    match general {
        GeneralUnificationRecovery::Unified {
            mut solutions,
            instance_head,
            overloaded,
        } => {
            // A collection solution by one instance: the attempt applies by it, at this level
            // whether its one solution goes on here or each re-enters ([`by_instance`]).
            context.take_instance(instance_head);
            // One through a decomposition of an overloaded production asks its row.
            if let Some(attempt) = overloaded_answer(context, overloaded) {
                return Err(PhaseExit::Attempt(attempt));
            }
            if solutions.len() == 1 {
                Ok(solutions.pop().expect("one unification solution"))
            } else {
                Err(PhaseExit::Attempt(combine_rule_attempts(
                    solutions
                        .into_iter()
                        .map(|(substitution, mut constraints)| {
                            let mut conditions = inherited_conditions.to_vec();
                            conditions.append(&mut constraints);
                            reenter(
                                context,
                                fresh_counter,
                                PartialRuleMatch {
                                    substitution,
                                    conditions,
                                    remainder: Vec::new(),
                                },
                            )
                        }),
                )?))
            }
        }
        GeneralUnificationRecovery::Bottom => Err(PhaseExit::Attempt(RuleAttempt::NotApplicable)),
        GeneralUnificationRecovery::Outcome(outcome) => Err(outcome.into()),
        GeneralUnificationRecovery::Unsupported => {
            if let Some(recovered) = recover_functional_symbolic_match(
                definition,
                rule,
                pattern,
                substitution.clone(),
                &remainder,
                fresh_counter,
                context.one_state(),
            ) {
                return Ok(recovered);
            }
            if let Some(recovered) = recover_function_equality_match(
                rule,
                pattern,
                substitution.clone(),
                &remainder,
                fresh_counter,
                context.one_state(),
            ) {
                return Ok(recovered);
            }
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            let requires = match simplify_rule_condition(
                definition,
                rule.requires.instantiate(&substitution),
                inherited_knowledge,
                context.simplification_options,
                context.solver,
            )? {
                Ok(requires) => requires,
                Err(error) => {
                    return Err(PhaseExit::Attempt(RuleAttempt::Simplification(error)));
                }
            };
            if predicates_truth(&requires) == Truth::False {
                return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
            }
            let unclear = requires
                .into_iter()
                .filter(|predicate| {
                    predicates_truth(std::slice::from_ref(predicate)) == Truth::Unknown
                        && !inherited_knowledge.contains(predicate)
                })
                .collect::<Vec<_>>();
            if !unclear.is_empty()
                && matches!(
                    context.solver.check_predicates(
                        inherited_knowledge,
                        &Substitution::new(),
                        &unclear
                    )?,
                    Ok(Validity::Refuted)
                )
            {
                return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
            }
            Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
                IndeterminateReason::Match {
                    rule_id: rule.attributes.unique_id.clone(),
                    substitution,
                    remainder,
                },
            )))
        }
    }
}

/// P7: the substitution binds only `rule.lhs` variables afterwards; every binding of a subject
/// variable became `Equals(variable, value)` plus `ceil(value)` among the match conditions.
/// The inherited conditions, then the match conditions, leave under that substitution
/// ([`MatchSolution`]): they were recorded while later recovery steps (a split strategy's match,
/// the collection solver, unification, the freshening of unbound rule variables) still bound rule
/// variables, and the attempt instantiates the rule by the substitution and uses its bindings up.
fn configuration_bindings(
    context: RuleContext<'_>,
    mut substitution: Substitution,
    mut inherited_conditions: Vec<Predicate>,
    mut match_conditions: Vec<Predicate>,
) -> Phase<MatchSolution> {
    let configuration_bindings = substitution
        .iter()
        .filter(|(variable, _)| !context.rule.lhs.attributes().variables.contains(variable))
        .map(|(variable, value)| {
            (
                variable.clone(),
                value.clone(),
                Predicate::Equals(Term::variable(variable.clone()), value.clone()),
            )
        })
        .collect::<Vec<_>>();
    for (variable, value, condition) in configuration_bindings {
        substitution.remove(&variable);
        if !match_conditions.contains(&condition) {
            match_conditions.push(condition);
        }
        extend_unique(
            &mut match_conditions,
            ceil_term(context.definition, &value)?,
        );
    }
    inherited_conditions.append(&mut match_conditions);
    Ok(MatchSolution::from_parts(
        substitution,
        inherited_conditions,
    ))
}

/// P8: the conditions of P7 simplified under the path; `False` ends the attempt; what remains
/// are the `Unknown` conditions.
fn simplify_conditions(
    context: RuleContext<'_>,
    conditions: Vec<Predicate>,
    path_knowledge: &[Predicate],
) -> Phase<Vec<Predicate>> {
    let conditions = match simplify_predicates_with_solver(
        context.definition,
        &conditions,
        path_knowledge,
        context.simplification_options,
        context.solver,
    )? {
        Ok(conditions) => conditions,
        Err(error) => {
            return Err(PhaseExit::Attempt(RuleAttempt::Simplification(error)));
        }
    };
    if predicates_truth(&conditions) == Truth::False {
        return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
    }
    Ok(conditions
        .into_iter()
        .filter(|condition| predicates_truth(std::slice::from_ref(condition)) == Truth::Unknown)
        .collect::<Vec<_>>())
}

/// P9: `ceil` of every non-variable binding and of every subject collection the left-hand side
/// consumes by a collection pattern ([`consumed_collections`]), simplified under the path and
/// the match conditions; `False` means the rule applies vacuously (`Unified { trivial }`); the
/// `Unknown` ones join the match conditions.
fn definedness(
    context: RuleContext<'_>,
    substitution: &Substitution,
    path_knowledge: &[Predicate],
    match_conditions: &mut Vec<Predicate>,
) -> Phase<()> {
    // A consumed collection is the subject's, so it may hold a subject variable the match bound
    // (P7 left `X = value` among the match conditions, as when unification splits a symbolic
    // map). The step's instances are those of the binding, so the obligation is stated of the
    // collection they hold, which the simplifier decomposes against what the binding's own
    // definedness already states, rather than of the variable.
    let configuration = match_conditions
        .iter()
        .filter_map(|condition| match condition {
            Predicate::Equals(left, right) => match left.kind() {
                TermKind::Variable(variable)
                    if !context.rule.lhs.attributes().variables.contains(variable) =>
                {
                    Some((variable.clone(), right.clone()))
                }
                _ => None,
            },
            _ => None,
        })
        .collect::<Substitution>();
    let subject = if configuration.is_empty() {
        context.pattern.term.clone()
    } else {
        substitute(&context.pattern.term, &configuration)
    };
    let mut definedness_conditions = Vec::new();
    consumed_collections(
        context.definition,
        &context.rule.lhs,
        &subject,
        &mut definedness_conditions,
    )?;
    for value in substitution
        .values()
        .filter(|value| !matches!(value.kind(), TermKind::Variable(_)))
    {
        extend_unique(
            &mut definedness_conditions,
            ceil_term(context.definition, value)?,
        );
    }
    let mut definedness_knowledge = path_knowledge.to_vec();
    extend_unique(&mut definedness_knowledge, match_conditions.iter().cloned());
    let definedness_conditions = match simplify_predicates_with_solver(
        context.definition,
        &definedness_conditions,
        &definedness_knowledge,
        context.simplification_options,
        context.solver,
    )? {
        Ok(conditions) => conditions,
        Err(error) => {
            return Err(PhaseExit::Attempt(RuleAttempt::Simplification(error)));
        }
    };
    if predicates_truth(&definedness_conditions) == Truth::False {
        let applicability = Applicability::close(context.pattern, std::mem::take(match_conditions));
        // What fails is the definedness of what the match binds or consumes of the subject:
        // the instances are no configuration, under every reading of the right-hand side.
        return Err(PhaseExit::Attempt(RuleAttempt::Unified {
            groups: vec![RuleApplicationGroup {
                applied: Vec::new(),
                trivial: vec![trivial_application(
                    context.rule,
                    context.pattern,
                    &applicability,
                    Predicate::False,
                    Vec::new(),
                    None,
                    false,
                )],
                common: None,
                trivial_work: Vec::new(),
            }],
        }));
    }
    // An undecided `\ceil` of a term the subject or a carried `\ceil` reaches along application
    // arguments (one whose set's value rests on a withheld `hook-carries` among them) is a
    // condition the step carries already: the subject's definedness implies it
    // (`definedness::ceil_implied`, a8 Q69). Stated again, it would leave the attempt to the
    // solver, which cannot read it, though it holds on every instance the step rewrites.
    let definedness_conditions = crate::definedness::without_implied_ceils(
        definedness_conditions,
        &[&context.pattern.term, &subject],
        path_knowledge,
    );
    extend_unique(
        match_conditions,
        definedness_conditions.into_iter().filter(|condition| {
            predicates_truth(std::slice::from_ref(condition)) == Truth::Unknown
        }),
    );
    Ok(())
}

/// The definedness of each collection of `subject` that a collection pattern of `lhs` consumes,
/// appended to `conditions`.
///
/// A rewrite step is a transition: its successor may denote only states its predecessor reaches.
/// A map or set is defined only where its keys (elements) are distinct, so a pattern that splits
/// one, such as `(c |-> V) M`, matches `{c |-> 1, Y |-> 2}` only where `Y` is not `c`; the
/// bindings `V = 1` and `M = Y |-> 2` are defined everywhere and do not state it, so the step
/// takes `\ceil` of the consumed collection itself. A list's concatenation is total, but a list
/// pattern consumes its elements alike, so the same holds of it. A variable binds its subterm
/// whole and P9 charges the binding instead. The walk follows the positions where `lhs` and
/// `subject` share a constructor, the positions a syntactic match reads; a position the
/// matcher did not read structurally (unification, a domain value) is not charged here, and a
/// recovery that unifies collections states their definedness itself
/// (`collection_unification_definedness`). A subject collection whose stored `ceil_free`
/// attribute is set costs one read of it. The walk recurses over the left-hand side, whose
/// depth is that of the rule as written.
fn consumed_collections(
    definition: &BackendDefinition,
    lhs: &Term,
    subject: &Term,
    conditions: &mut Vec<Predicate>,
) -> Result<(), crate::deferred::DeferredOutcome> {
    match (lhs.kind(), subject.kind()) {
        (TermKind::And(left, right), _) => {
            consumed_collections(definition, left, subject, conditions)?;
            consumed_collections(definition, right, subject, conditions)?;
        }
        (TermKind::Map { .. } | TermKind::Set { .. } | TermKind::List { .. }, _) => {
            if !subject.ceil_free() {
                extend_unique(conditions, ceil_term(definition, subject)?);
            }
        }
        (
            TermKind::Application {
                symbol,
                arguments: patterns,
                ..
            },
            TermKind::Application {
                symbol: subject_symbol,
                arguments,
                ..
            },
        ) if symbol == subject_symbol && patterns.len() == arguments.len() => {
            for (pattern, argument) in patterns.iter().zip(arguments) {
                consumed_collections(definition, pattern, argument, conditions)?;
            }
        }
        (
            TermKind::Injection {
                source,
                target,
                term,
            },
            TermKind::Injection {
                source: subject_source,
                target: subject_target,
                term: subject_term,
            },
        ) if source == subject_source && target == subject_target => {
            consumed_collections(definition, term, subject_term, conditions)?;
        }
        _ => {}
    }
    Ok(())
}

/// The instance of `rule` at the subject `pattern` that an untried entry of its guard is made
/// under (`step::enter_untried_rules`), with `knowledge` the path conditions an attempt is
/// decided under (P2): the rule renamed apart from the subject where an attempt renames it, and
/// the bindings of its left-hand side's match, where the match decides the instance by itself.
/// That is where P1 matches with `Success`, binding the rule's variables only, and every
/// definedness obligation P9 states of a binding or of a consumed collection is one of
/// `knowledge`, which P9's simplification under it discharges: an attempt then reaches P11 with
/// exactly these bindings and no match condition, so its entry is this one. `None` where the
/// left-hand side does not match, and where only the attempt's later phases decide its instances
/// (the recovery of an indeterminate match, an equality of a subject variable, a definedness
/// obligation the path does not state), each of which may ask the solver: an untried entry asks
/// none, and claims nothing there.
pub(super) fn untried_instance<'r>(
    definition: &BackendDefinition,
    rule: &'r RewriteRule,
    pattern: &Pattern,
    knowledge: &[Predicate],
) -> Option<(std::borrow::Cow<'r, RewriteRule>, Substitution)> {
    let rule = match rename_apart(
        rule,
        &pattern.term.attributes().variables,
        &pattern.constraints,
    ) {
        Some((renamed, _)) => std::borrow::Cow::Owned(renamed),
        None => std::borrow::Cow::Borrowed(rule),
    };
    // A match through an overloaded production whose open variables the rule reads decides its
    // instance only by a row an attempt asks (`by_overloaded`), which an untried entry does not.
    let (MatchResult::Success(substitution), overloaded) =
        crate::matching::match_rule_noting_overloads(definition, &rule.lhs, &pattern.term)
    else {
        return None;
    };
    if crate::matching::OverloadedDecomposition::read_family(
        overloaded.as_ref(),
        &rule.computed_attributes.unread_variables,
    )
    .is_some()
    {
        return None;
    }
    let variables = &rule.lhs.attributes().variables;
    if substitution
        .iter()
        .any(|(variable, _)| !variables.contains(variable))
        || binds_element_variable_to_set_pattern(&substitution)
    {
        return None;
    }
    let mut obligations = Vec::new();
    consumed_collections(definition, &rule.lhs, &pattern.term, &mut obligations).ok()?;
    for value in substitution
        .values()
        .filter(|value| !matches!(value.kind(), TermKind::Variable(_)))
    {
        extend_unique(&mut obligations, ceil_term(definition, value).ok()?);
    }
    obligations.retain(|obligation| !knowledge.contains(obligation));
    (predicates_truth(&obligations) == Truth::True).then_some((rule, substitution))
}

/// P10: with match conditions present, the path plus the conditions must be satisfiable;
/// `Unsat` ends the attempt, `Unknown` or a solver error makes it `Indeterminate` (or the
/// unsupported-hook failure where the conditions carry an application the backend does not
/// compute, `undecided_conditions`), and a stop ends it with the stop.
#[deny(clippy::wildcard_enum_match_arm)]
fn narrowing_sat(context: RuleContext<'_>, match_conditions: &[Predicate]) -> Phase<()> {
    if match_conditions.is_empty() {
        return Ok(());
    }
    let mut narrowed = context.pattern.constraints.clone();
    extend_unique(&mut narrowed, match_conditions.iter().cloned());
    match context.solver.is_sat(&narrowed, &Substitution::new())? {
        Ok(Satisfiability::Sat) => Ok(()),
        Ok(Satisfiability::Unsat) => Err(PhaseExit::Attempt(RuleAttempt::NotApplicable)),
        Ok(Satisfiability::Unknown(reason)) => Err(undecided_conditions(
            context,
            match_conditions,
            IndeterminateReason::Smt {
                rule_id: context.rule.attributes.unique_id.clone(),
                error: SmtError::Unknown(reason),
            },
        )),
        Err(error) => Err(undecided_conditions(
            context,
            match_conditions,
            IndeterminateReason::Smt {
                rule_id: context.rule.attributes.unique_id.clone(),
                error,
            },
        )),
    }
}

/// Report what the attempt decided about its `requires` to the condition record of its entry and
/// to its guard entry `guard`, when the run records one (`coverage::rule_condition_verdict`);
/// nothing otherwise.
#[inline]
fn condition_verdict(guard: Option<GuardHandle>, decided: Decided) {
    if crate::coverage::records_conditions() {
        crate::coverage::rule_condition_verdict(guard, decided);
    }
}

/// P11: `requires` under the substitution, simplified under the path plus the match
/// conditions (the `match_knowledge` returned with it); `False` ends the attempt; for a
/// one-state subject ([`RuleContext::one_state`]), bindings of still-unbound `lhs` variables
/// found in the conditions (an `\equals(X, v)` atom, or a match condition or `requires` conjunct
/// linear in one of them at coefficient `±1`, [`solve_open_linear_equalities`]) re-enter the
/// attempt once with them composed in.
fn requires(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    substitution: &Substitution,
    match_conditions: &[Predicate],
    path_knowledge: Vec<Predicate>,
) -> Phase<(Vec<Predicate>, Vec<Predicate>, Option<GuardHandle>)> {
    let rule = context.rule;
    crate::coverage::note_matched(&rule.attributes.unique_id);
    let mut match_knowledge = path_knowledge;
    extend_unique(&mut match_knowledge, match_conditions.iter().cloned());
    let guard = if crate::coverage::records_conditions() {
        // What this entry saw, for a caller that named the rule
        // (`coverage::enter_rule_condition`); the evaluation is isolated from the attempt.
        crate::coverage::enter_rule_condition(
            context.definition,
            rule,
            substitution,
            &match_knowledge,
            context.simplification_options,
        )
    } else {
        None
    };
    // The instance satisfies `requires` only where its terms are defined; state that before the
    // simplifier or a solver can answer for instances where they are not.
    let mark = crate::open_point::stops();
    // A variable the match left unbound is the conditions' to bind (the re-entry below): an atom
    // of the `requires` over it completes the match, and is not discharged as implied by the
    // match conditions; a match condition that fixes its one unit value completes it too.
    let open = rule
        .lhs
        .attributes()
        .variables
        .iter()
        .filter(|variable| !substitution.contains_key(*variable))
        .cloned()
        .collect::<BTreeSet<_>>();
    let simplified = {
        let _open = crate::simplify::MatchOpenScope::enter(open.clone());
        simplify_rule_condition(
            context.definition,
            rule.requires.instantiate(substitution),
            &match_knowledge,
            context.simplification_options,
            context.solver,
        )
    };
    if simplified.is_err() {
        condition_verdict(guard, Decided::Stopped);
    }
    let requires = match simplified? {
        Ok(requires) => requires,
        Err(SimplificationError::OpenPoint { .. })
            if requires_refuted_in_every_reading(context, substitution, &match_knowledge)? =>
        {
            crate::open_point::withdraw_stops(mark);
            condition_verdict(guard, Decided::Refuted);
            return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
        }
        Err(error) => {
            condition_verdict(guard, Decided::Undecided(AttemptCause::Simplification));
            return Err(PhaseExit::Attempt(RuleAttempt::Simplification(error)));
        }
    };
    if predicates_truth(&requires) == Truth::False {
        condition_verdict(guard, Decided::Refuted);
        if match_conditions.is_empty() && context.last_reached(RefutationSite::Matched) {
            context.reached(RefutationSite::Requires);
        }
        return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
    }
    if context.one_state() {
        // Conditions can finish an otherwise incomplete match (for example, requires E = value).
        // Re-enter application with those bindings so the remaining functional equalities and
        // requires are simplified under the covering substitution before coverage is checked.
        let mut conditions = match_conditions.to_vec();
        extend_unique(&mut conditions, requires.iter().cloned());
        let (bindings, _) = extract_substitution(&conditions, context.definition.sort_graph());
        let mut bindings = bindings
            .into_iter()
            .filter(|(variable, _)| {
                rule.lhs.attributes().variables.contains(variable)
                    && !substitution.contains_key(variable)
            })
            .collect::<Substitution>();
        solve_open_linear_equalities(context.definition, &conditions, &open, &mut bindings);
        if !bindings.is_empty() {
            condition_verdict(guard, Decided::Reentered);
            #[expect(
                clippy::disallowed_methods,
                reason = "bindings extracted from these conditions; the re-entered attempt states their definedness in phase P9"
            )]
            return Err(PhaseExit::Attempt(reenter(
                context,
                fresh_counter,
                PartialRuleMatch {
                    substitution: compose(&bindings, substitution),
                    conditions: substitute_predicates(&conditions, &bindings),
                    remainder: Vec::new(),
                },
            )?));
        }
    }
    Ok((requires, match_knowledge, guard))
}

/// Add to `bindings` the value of each variable of `open` (those the match left unbound) still
/// without one that a conjunct of `conditions` (the match conditions, then the simplified
/// `requires`) determines as a linear integer equality with that variable at coefficient `±1`
/// and nothing else open or symbolic in it
/// (`confluence::conditions::solved_unit_linear_equality`): `A +Int 0 = 2` and `5 -Int A = 3`
/// each bind `A` to `2`. The conjunct is equivalent to the binding by the integer hooks alone,
/// so the binding is the unique value of the variable where the conditions hold, and the
/// re-entry under it keeps every model of the step. It is a binding as an `\equals(X, v)` atom is:
/// the conjunct stays among the re-entered conditions, the binding substituted into it, so the
/// re-entered attempt still decides it. The first conjunct to determine a variable binds it;
/// another that disagrees is refuted under that binding when the attempt re-enters.
///
/// A match condition is read as a `requires` conjunct is: the pair `plus(A, 1) = 3` that the
/// match of `re(plus(A, 1))` against `re(3)` leaves is the ML equality under which the rule's
/// instance is the subject, and it holds exactly where `A` is `2`. That value is the one
/// instance of the left side at the subject, not a sufficient instance among others, so binding
/// it completes the match and decides nothing the match did not. A pair that fixes no unit value
/// (`plus(A, A) = 4`, or two variables left open) binds nothing and stays the match's undecided
/// pair (`instantiate`).
fn solve_open_linear_equalities(
    definition: &BackendDefinition,
    conditions: &[Predicate],
    open: &BTreeSet<Variable>,
    bindings: &mut Substitution,
) {
    fn conjuncts<'p>(predicate: &'p Predicate, into: &mut Vec<&'p Predicate>) {
        match predicate {
            Predicate::And(inner) => inner.iter().for_each(|inner| conjuncts(inner, into)),
            predicate => into.push(predicate),
        }
    }
    let mut flat = Vec::new();
    conditions
        .iter()
        .for_each(|predicate| conjuncts(predicate, &mut flat));
    for conjunct in flat {
        if let Some((variable, value)) =
            crate::confluence::conditions::solved_unit_linear_equality(definition, conjunct, open)
        {
            bindings.entry(variable).or_insert(value);
        }
    }
}

/// Whether the rule's `requires`, instantiated by `substitution`, whose simplification under
/// `known` stopped at an open point, is false in every reading of the parameters it meets:
/// simplified as work that must hold in every reading (`open_point::reading_free`), which takes
/// no reading and leaves each point it meets undecided (an application left as written, its
/// definedness unknown) instead of stopping, it is `\bottom`. Such a refutation rests on the
/// condition's other parts only (`false andBool B`, with `B` the application's reader, is
/// `false` under `\ceil(B)`, and `\bottom` where `B` has no value), so the instance satisfies
/// the `requires` under no reading, and the attempt's outcome, a refutation, depends on no point
/// the stopped simplification met. Anything else (a condition left undecided, true, or a
/// failure) answers `false`, and the attempt stops at the point as before: what it would decide
/// past the stop may differ between the readings. What the work emits explains no result: a
/// refuted attempt keeps no report, and an attempt that stops keeps the reports of its own
/// stopped simplification only.
fn requires_refuted_in_every_reading(
    context: RuleContext<'_>,
    substitution: &Substitution,
    known: &[Predicate],
) -> Stoppable<bool> {
    let simplified = crate::open_point::reading_free(|| {
        diagnostic::discarded(|| {
            simplify_rule_condition(
                context.definition,
                context.rule.requires.instantiate(substitution),
                known,
                context.simplification_options,
                context.solver,
            )
        })
    })?;
    Ok(matches!(simplified, Ok(requires) if predicates_truth(&requires) == Truth::False))
}

/// A rewrite rule's `requires` or `ensures`, instantiated, simplified under `known` with the
/// definedness of its Boolean terms explicit (`InstantiatedCondition::simplify`).
fn simplify_rule_condition(
    definition: &BackendDefinition,
    conditions: InstantiatedCondition,
    known: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Vec<Predicate>, SimplificationError>> {
    conditions.simplify(
        definition,
        known,
        known,
        |conditions, known, first_attempt| {
            let options = if first_attempt {
                SimplificationOptions {
                    budget: BudgetPolicy::Fail,
                    ..options
                }
            } else {
                options
            };
            simplify_predicates_with_solver(definition, &conditions, known, options, solver)
        },
    )
}

/// P12: the unclear `requires` are checked for validity (`Valid` empties them, `Refuted` ends
/// the attempt, solver trouble makes it `Indeterminate`, or the unsupported-hook failure where
/// they carry an application the backend does not compute (`undecided_conditions`), a stop ends it
/// with the stop); the
/// applicability is the
/// existential closure of the match conditions and the unclear `requires`, and an attempt
/// whose negated applicability is already on the path (alpha-equivalently) ends.
#[deny(clippy::wildcard_enum_match_arm)]
fn validity_and_applicability(
    context: RuleContext<'_>,
    requires: Vec<Predicate>,
    match_knowledge: &[Predicate],
    match_conditions: &[Predicate],
    guard: Option<GuardHandle>,
) -> Phase<(Vec<Predicate>, Applicability)> {
    let rule = context.rule;
    let pattern = context.pattern;
    let mut unclear_requires = requires
        .into_iter()
        .filter(|predicate| {
            predicates_truth(std::slice::from_ref(predicate)) == Truth::Unknown
                && !pattern.constraints.contains(predicate)
        })
        .collect::<Vec<_>>();
    if !unclear_requires.is_empty() {
        let decided = decide_condition(&unclear_requires, match_knowledge, context.solver);
        if decided.is_err() {
            condition_verdict(guard, Decided::Stopped);
        }
        match decided? {
            Ok(RuleCondition::Satisfied) => unclear_requires.clear(),
            Ok(RuleCondition::Refuted) => {
                condition_verdict(guard, Decided::Refuted);
                return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
            }
            Ok(RuleCondition::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate
                | ConditionIndeterminacy::NonFunctionalBinding
                | ConditionIndeterminacy::UnboundResultVariables(_),
            )) => {}
            Ok(RuleCondition::Indeterminate(ConditionIndeterminacy::NoSolver)) => {
                condition_verdict(guard, Decided::Undecided(AttemptCause::NoSolver));
                return Err(undecided_conditions(
                    context,
                    &unclear_requires,
                    IndeterminateReason::Requires {
                        rule_id: rule.attributes.unique_id.clone(),
                        predicates: unclear_requires.clone(),
                    },
                ));
            }
            Ok(RuleCondition::Indeterminate(ConditionIndeterminacy::InconsistentPathCondition)) => {
                condition_verdict(guard, Decided::Undecided(AttemptCause::InconsistentPath));
                return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
                    IndeterminateReason::Smt {
                        rule_id: rule.attributes.unique_id.clone(),
                        error: SmtError::InconsistentGroundTruth,
                    },
                )));
            }
            Ok(RuleCondition::Indeterminate(ConditionIndeterminacy::SmtUnknown(reason))) => {
                condition_verdict(guard, Decided::Undecided(AttemptCause::SolverUnknown));
                return Err(undecided_conditions(
                    context,
                    &unclear_requires,
                    IndeterminateReason::Smt {
                        rule_id: rule.attributes.unique_id.clone(),
                        error: SmtError::Unknown(reason),
                    },
                ));
            }
            Ok(RuleCondition::Indeterminate(ConditionIndeterminacy::Untranslatable(error))) => {
                condition_verdict(guard, Decided::Undecided(AttemptCause::Untranslatable));
                return Err(undecided_conditions(
                    context,
                    &unclear_requires,
                    IndeterminateReason::Smt {
                        rule_id: rule.attributes.unique_id.clone(),
                        error: SmtError::Translation(error),
                    },
                ));
            }
            Err(error) => {
                condition_verdict(guard, Decided::Undecided(AttemptCause::SolverError));
                return Err(undecided_conditions(
                    context,
                    &unclear_requires,
                    IndeterminateReason::Smt {
                        rule_id: rule.attributes.unique_id.clone(),
                        error,
                    },
                ));
            }
        }
    }

    let mut applicability = match_conditions.to_vec();
    applicability.extend(unclear_requires.iter().cloned());
    let applicability = Applicability::close(pattern, applicability);
    if *applicability.as_predicate() != Predicate::True
        && conjunctively_contains_alpha_equivalent(
            &pattern.constraints,
            &Predicate::Not(Arc::new(applicability.as_predicate().clone())),
        )
    {
        condition_verdict(guard, Decided::Refuted);
        return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable));
    }
    // What is left open, the attempt applies the rule under.
    condition_verdict(
        guard,
        if unclear_requires.is_empty() {
            Decided::Held
        } else {
            Decided::Undecided(AttemptCause::Open)
        },
    );
    Ok((unclear_requires, applicability))
}

/// The pairs of a match left undecided among `conditions` that hold one of `unbound`: each
/// equality or membership with a side holding one, as the pair (that side, the other side). On a
/// one-state subject the subject's side holds no variable, so the first is the rule's part and
/// the second the subject it was not decided against. Conditions of any other shape name no pair.
fn undecided_pairs_holding<'a>(
    unbound: &BTreeSet<Variable>,
    conditions: impl IntoIterator<Item = &'a Predicate>,
) -> Vec<(Term, Term)> {
    let holds = |term: &Term| {
        term.attributes()
            .variables
            .iter()
            .any(|variable| unbound.contains(variable))
    };
    let mut pairs = Vec::new();
    for condition in conditions {
        let (Predicate::Equals(left, right) | Predicate::In(left, right)) = condition else {
            continue;
        };
        let pair = if holds(left) {
            (left.clone(), right.clone())
        } else if holds(right) {
            (right.clone(), left.clone())
        } else {
            continue;
        };
        if !pairs.contains(&pair) {
            pairs.push(pair);
        }
    }
    pairs
}

/// P13: a one-state subject ([`RuleContext::one_state`]) with an unbound `lhs` variable is
/// `Indeterminate`: an undecided match (`Match`) naming the pairs of the match left undecided
/// that hold the unbound variables ([`undecided_pairs_holding`]), or `Instantiation` where no
/// such pair is left; the existentials are freshened; every right-hand-side alternative goes
/// through `apply_rhs_alternative`, and the attempt is `Unified` with the applications and
/// trivial results collected (an `Indeterminate` alternative ends it).
#[deny(clippy::wildcard_enum_match_arm)]
fn instantiate(
    context: RuleContext<'_>,
    fresh_counter: &mut FreshCounter,
    substitution: Substitution,
    match_conditions: Vec<Predicate>,
    match_knowledge: Vec<Predicate>,
    unclear_requires: Vec<Predicate>,
    (applicability, residual_match): (Applicability, bool),
) -> Phase<RuleAttempt> {
    let rule = context.rule;
    let pattern = context.pattern;
    if context.one_state() {
        let missing_variables = rule
            .lhs
            .attributes()
            .variables
            .iter()
            .filter(|variable| !substitution.contains_key(*variable))
            .cloned()
            .collect::<BTreeSet<_>>();
        if !missing_variables.is_empty() {
            // The configuration is one state, so wherever the rule applies that state fixes
            // every left-hand-side variable. One the match left unbound sits under a part of
            // the left side whose subject the matcher did not decide (an application no
            // equation evaluates, say), which the recovery kept as a condition for a `requires`,
            // or the condition itself where it fixes one unit value (`requires`'
            // `solve_open_linear_equalities`), to complete. None did: whether the rule applies is
            // undecided at those pairs, and
            // the attempt says so by naming them, as any other undecided match does. Only the
            // match's own conditions name pairs: an equality of the `requires` holding such a
            // variable is no part of the subject, and leaves the outcome `Instantiation`.
            let remainder = undecided_pairs_holding(&missing_variables, &match_conditions);
            return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(
                if remainder.is_empty() {
                    IndeterminateReason::Instantiation {
                        rule_id: rule.attributes.unique_id.clone(),
                        missing_variables,
                    }
                } else {
                    IndeterminateReason::Match {
                        rule_id: rule.attributes.unique_id.clone(),
                        substitution,
                        remainder,
                    }
                },
            )));
        }
    }

    // A rule variable that neither the match nor the requires bound denotes, at each
    // application, some value the rule introduces; so does a right-hand-side existential. Each
    // is minted from the request's counter, here, before the successor and every condition it
    // carries are instantiated, so they all name the same new variable and no other variable of
    // the request or of an earlier application.
    let minted = mint_unbound_rule_variables(rule, pattern, &substitution, fresh_counter);
    let (substitution, match_conditions, match_knowledge, unclear_requires) = if minted.is_empty() {
        (
            substitution,
            match_conditions,
            match_knowledge,
            unclear_requires,
        )
    } else {
        #[expect(
            clippy::disallowed_methods,
            reason = "renaming rule variables to fresh variables preserves definedness"
        )]
        let rename = |predicates: &[Predicate]| substitute_predicates(predicates, &minted);
        (
            compose(&minted, &substitution),
            rename(&match_conditions),
            rename(&match_knowledge),
            rename(&unclear_requires),
        )
    };
    // Every alternative's application records this substitution; they share one map.
    let substitution = Arc::new(substitution);
    let existential_substitution = freshen_existentials(rule, pattern, fresh_counter);
    let mut condition_knowledge = match_knowledge;
    extend_unique(&mut condition_knowledge, unclear_requires.iter().cloned());
    let alternatives = match &rule.rhs {
        RuleRhs::Term(rhs) => vec![(rhs, &rule.ensures, None)],
        RuleRhs::Disjunction(alternatives) => alternatives
            .iter()
            .enumerate()
            .map(|(index, alternative)| (&alternative.term, &alternative.ensures, Some(index)))
            .collect(),
        RuleRhs::Top => return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable)),
        RuleRhs::Bottom => {
            // The rule applies here, building no term, by its condition slot's reading, as an
            // alternative does (`apply_rhs_alternative`): that it applies, and so that the rules
            // of a later priority group are not tried, rests on `can-evaluate-to-true`.
            if !rule.computed_attributes.requires_reads.negative
                && let Some(reason) = requires_reading_answer(rule)
            {
                return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(reason)));
            }
            // So does it on the readings the axiom rests on (`axiom_reading_answer`).
            if let Some(reason) = axiom_reading_answer(rule) {
                return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(reason)));
            }
            // A declared `preserves-definedness` claims the result defined where the match and
            // the `requires` hold, and a `#Bottom` right-hand side is defined nowhere: the step
            // applies, so the claim is refuted at this instance. The right-hand side builds no
            // term, so the record names the configuration the step applied to as both the
            // instance and where `\bottom` was found; it is ground when that is variable-free and
            // the premises were decided on it alone, as on the console route.
            if rule.attributes.preserves_definedness && crate::path_facts::checking_claims() {
                crate::path_facts::note_preservation(
                    crate::path_facts::ObservingRule::of(rule),
                    &pattern.term,
                    pattern.term.clone(),
                    unassumed(&pattern.constraints, &match_conditions, &unclear_requires),
                );
            }
            return Err(PhaseExit::Attempt(RuleAttempt::Unified {
                groups: vec![RuleApplicationGroup {
                    applied: Vec::new(),
                    trivial: vec![trivial_application(
                        rule,
                        pattern,
                        &applicability,
                        Predicate::False,
                        Vec::new(),
                        None,
                        true,
                    )],
                    common: None,
                    trivial_work: Vec::new(),
                }],
            }));
        }
        RuleRhs::Predicates(_) => return Err(PhaseExit::Attempt(RuleAttempt::NotApplicable)),
    };
    let mut applications = Vec::new();
    let mut trivial = Vec::new();
    let mut trivial_work = Vec::new();
    // A declared `preserves-definedness` over a disjunctive right-hand side claims the
    // disjunction defined, which is refuted only when every alternative's result is `\bottom`:
    // what each alternative showed, `None` while its successor is still to be normalized, as
    // long as every one may be `\bottom` (`DisjunctionBottom`).
    let mut disjunction = (rule.attributes.preserves_definedness
        && matches!(rule.rhs, RuleRhs::Disjunction(_))
        && crate::path_facts::checking_claims())
    .then(Vec::new);
    for (rhs, alternative_ensures, rhs_index) in alternatives {
        let ensures = rule.ensures.merged(alternative_ensures);
        // The alternative's own work (its right-hand side's construction and simplification)
        // is its candidate's: the path facts it noted (`crate::path_facts`) are emitted into its
        // unit, so they follow its diagnostics to the paths derived from it, and to the
        // undefined-step entry it becomes when its result is undefined.
        let (attempt, own_diagnostics) = context.nested(|| {
            diagnostic::collect_unit(|| {
                let (attempt, facts) = crate::path_facts::owned(|| {
                    note_fresh_association(rule);
                    apply_rhs_alternative(
                        context.definition,
                        rule,
                        pattern,
                        (rhs, rhs_index),
                        &ensures,
                        &substitution,
                        &existential_substitution,
                        &condition_knowledge,
                        // A match that took one instance at a non-free head
                        // (`RuleContext::instance`) states less than that the subject meets
                        // the left side, so it records nothing.
                        (
                            &match_conditions,
                            residual_match && !context.instance_taken(),
                        ),
                        &unclear_requires,
                        &applicability,
                        context.simplification_options,
                        context.solver,
                        context.io,
                    )
                });
                crate::path_facts::emit(&facts);
                attempt
            })
        });
        let attempt = attempt?;
        if let Some(shown) = &mut disjunction {
            match &attempt {
                RhsAlternativeAttempt::Applied(_) => shown.push(None),
                RhsAlternativeAttempt::Trivial {
                    result_bottom: Some(found),
                    ..
                } => shown.push(Some((**found).clone())),
                RhsAlternativeAttempt::Trivial { .. }
                | RhsAlternativeAttempt::Indeterminate(_)
                | RhsAlternativeAttempt::Simplification(_) => disjunction = None,
            }
        }
        match attempt {
            RhsAlternativeAttempt::Applied(mut application) => {
                if let Some(carried) = application.carried.take() {
                    trivial.push(carried_trivial_application(
                        rule,
                        pattern,
                        &applicability,
                        &application,
                        carried.conjunction(),
                    ));
                }
                application.diagnostics = own_diagnostics;
                applications.push(application);
            }
            RhsAlternativeAttempt::Trivial {
                obligation,
                effects,
                contradicted_total,
                result_bottom: _,
                right_side,
            } => {
                trivial.push(trivial_application(
                    rule,
                    pattern,
                    &applicability,
                    obligation,
                    effects,
                    contradicted_total,
                    right_side,
                ));
                trivial_work.extend(own_diagnostics);
            }
            RhsAlternativeAttempt::Indeterminate(reason) => {
                return Err(PhaseExit::Attempt(RuleAttempt::Indeterminate(reason)));
            }
            RhsAlternativeAttempt::Simplification(error) => {
                return Err(PhaseExit::Attempt(RuleAttempt::Simplification(error)));
            }
        }
    }
    if let Some(shown) = disjunction {
        note_disjunction_bottom(&context, &applications, shown)?;
    }
    Ok(RuleAttempt::Unified {
        groups: vec![RuleApplicationGroup {
            applied: applications,
            trivial,
            common: None,
            trivial_work,
        }],
    })
}

/// Note, in an execution, that the candidate being built is one of an association-open rule
/// ([`crate::rule::ComputedRuleAttributes::association_open`]): its right-hand side and `ensures`
/// hold k-rust's association of the rule's two or more `!` names with counter offsets (or, for a
/// rule marked by failing closed, a counter the load could not read as an advance by 0 or 1),
/// which the definition leaves open (`docs/compatibility.md`, "Compiler-resolved fresh constants"), so
/// the candidate's result is one association's (`ChosenClass::FreshAssociation`, named by the
/// rule's `UNIQUE_ID`). The caller notes it inside the candidate-owned scope, before the
/// right-hand side is built, so it covers the right-hand side's construction and
/// simplification, the `ensures` and the undefined-step entry, and `crate::path_facts`
/// attributes it as any fact of the candidate's own work. A proof route takes k-rust's
/// association as the definition's and notes nothing (no execution).
fn note_fresh_association(rule: &RewriteRule) {
    if rule.computed_attributes.association_open
        && crate::evaluation::current() == crate::evaluation::EvaluationMode::Execution
    {
        crate::path_facts::note(crate::path_facts::PathFact::ChosenValue(
            crate::builtin::ChosenValue::new(
                Arc::from(rule.attributes.unique_id.as_str()),
                crate::builtin::ChosenClass::FreshAssociation,
            ),
        ));
    }
}

/// Whether a step assumed nothing but `\top` of its instance: the pattern's `constraints` are
/// `\top`, and the match and `requires` were decided on it rather than carried
/// (`match_conditions`, `unclear_requires`), so the step's premises hold on the instance alone
/// (`crate::path_facts::ContradictedClaim::ground`).
fn unassumed(
    constraints: &[Predicate],
    match_conditions: &[Predicate],
    unclear_requires: &[Predicate],
) -> bool {
    predicates_truth(constraints) == Truth::True
        && match_conditions.is_empty()
        && unclear_requires.is_empty()
}

/// Note the contradicted `preserves-definedness` of `context`'s rule, whose right-hand side is a
/// disjunction, when every alternative's result term is `\bottom`: `shown` holds, per
/// alternative in order, what the step found of its result (`Some`), or `None` for an
/// alternative whose successor (in `applications`, in the same order) is normalized here to
/// decide it (`execute::alternatives_bottom`). The record names the first alternative, and is
/// ground when every alternative's is.
fn note_disjunction_bottom(
    context: &RuleContext<'_>,
    applications: &[RuleApplication],
    shown: Vec<Option<(Term, Term, bool)>>,
) -> Stoppable<()> {
    let built = applications
        .iter()
        .map(|application| &application.applied.pattern)
        .collect::<Vec<_>>();
    let mut normalized = if built.is_empty() {
        Vec::new()
    } else {
        match super::execute::alternatives_bottom(
            context.definition,
            &built,
            &context.pattern.constraints,
            context.simplification_options,
            context.solver,
        )? {
            Some(found) => found,
            None => return Ok(()),
        }
    }
    .into_iter()
    .zip(built)
    .map(|((undefined, unassumed), successor)| (successor.term.clone(), undefined, unassumed));
    let mut alternatives = Vec::with_capacity(shown.len());
    for found in shown {
        match found.or_else(|| normalized.next()) {
            Some(found) => alternatives.push(found),
            None => return Ok(()),
        }
    }
    let unassumed = alternatives
        .iter()
        .all(|(instance, _, unassumed)| *unassumed && instance.attributes().variables.is_empty());
    if let Some((instance, undefined, _)) = alternatives.into_iter().next() {
        crate::path_facts::note_preservation(
            crate::path_facts::ObservingRule::of(context.rule),
            &instance,
            undefined,
            unassumed,
        );
    }
    Ok(())
}

// Returned once per right-hand-side alternative and unpacked at once; `Applied` is the common
// variant, and boxing it would add an allocation per candidate to save stack in a short-lived value.
#[allow(clippy::large_enum_variant)]
enum RhsAlternativeAttempt {
    Applied(RuleApplication),
    Trivial {
        obligation: Predicate,
        effects: Vec<BuiltinEffect>,
        contradicted_total: Option<Box<ContradictedTotal>>,
        /// For a declared `preserves-definedness`, when the result term itself is `\bottom`:
        /// the instance, where `\bottom` was found, and whether the premises hold.
        result_bottom: Option<Box<(Term, Term, bool)>>,
        /// Whether the right-hand side may be what has no value
        /// (`TrivialApplication::right_side_may_be_undefined`).
        right_side: bool,
    },
    Indeterminate(IndeterminateReason),
    Simplification(SimplificationError),
}

enum ObligationVerdict {
    Discharged,
    Trivial,
    Carried,
}

#[deny(clippy::wildcard_enum_match_arm)]
fn rhs_obligation_verdict(condition: Result<RuleCondition, SmtError>) -> ObligationVerdict {
    match condition {
        Ok(RuleCondition::Satisfied) => ObligationVerdict::Discharged,
        Ok(
            RuleCondition::Refuted
            | RuleCondition::Indeterminate(ConditionIndeterminacy::InconsistentPathCondition),
        ) => ObligationVerdict::Trivial,
        Ok(RuleCondition::Indeterminate(_)) | Err(_) => ObligationVerdict::Carried,
    }
}

enum EnsuresStepVerdict {
    Cleared,
    Trivial,
    Carried,
    Indeterminate(SmtError),
}

#[deny(clippy::wildcard_enum_match_arm)]
fn rhs_ensures_verdict(condition: Result<RuleCondition, SmtError>) -> EnsuresStepVerdict {
    match condition {
        Ok(RuleCondition::Satisfied) => EnsuresStepVerdict::Cleared,
        Ok(
            RuleCondition::Refuted
            | RuleCondition::Indeterminate(ConditionIndeterminacy::InconsistentPathCondition),
        ) => EnsuresStepVerdict::Trivial,
        Ok(RuleCondition::Indeterminate(
            ConditionIndeterminacy::ImplicationIndeterminate
            | ConditionIndeterminacy::NoSolver
            | ConditionIndeterminacy::NonFunctionalBinding
            | ConditionIndeterminacy::UnboundResultVariables(_),
        )) => EnsuresStepVerdict::Carried,
        Ok(RuleCondition::Indeterminate(ConditionIndeterminacy::SmtUnknown(reason))) => {
            EnsuresStepVerdict::Indeterminate(SmtError::Unknown(reason))
        }
        Ok(RuleCondition::Indeterminate(ConditionIndeterminacy::Untranslatable(error))) => {
            EnsuresStepVerdict::Indeterminate(SmtError::Translation(error))
        }
        Err(error) => EnsuresStepVerdict::Indeterminate(error),
    }
}

/// Where a strict run would stop at kk:t397-functional-attribute-alone's point
/// (`open_point::functional_axiom_would_stop`) at a step whose rule's definedness was discharged
/// by `functional-axiom` (`ComputedRuleAttributes::discharge_rests_on_functional_axiom`): stop
/// the run once, at every point the step's answer rests on together, and give `true`; elsewhere
/// ask nothing and give `false`, the caller asking t397's point as before.
///
/// `rhs` is the step's instantiated right-hand side. What the step gives rests on
///
/// - t397's point: under `functional-axiom` each application whose one value rests on the
///   attribute alone has exactly one value, so the right-hand side is defined;
/// - the points the right-hand side's evaluation meets (a hook's open point, such as
///   kk:t447-replaceat-memset-negative-start's at a negative start): which value it has, or
///   whether it has none, which under `functional-axiom` is a text with no model
///   (kk:t836-written-facts-no-denotation (c));
/// - where that evaluation finds the right-hand side with no value, kk:t03-applied-rule-blocks'
///   point: under another reading of t397 the attribute states no value, the application whose
///   evaluation is empty has none, and the rule applies with a result that has no value, so
///   whether it blocks, giving the instance no successor, or not, leaving it final, is t03's.
///
/// The evaluation is done provisionally (`open_point::provisionally`), under the readings a
/// default-mode run takes, to gather the points it meets, and isolated
/// (`coverage::isolated_on_the_clock`): nothing it notes, emits or memoizes reaches the run,
/// which stops here. The stop names points and takes no reading, so it is the same whichever
/// reading the evaluation took. A point the run's named readings take is left out of the stop
/// (`PendingReads::stop_jointly`); where some point met is no point's ask (a reading of the
/// load), nothing stops here and the caller stops at t397's point alone, as before.
fn functional_axiom_joint_stop(
    definition: &BackendDefinition,
    rhs: &Term,
    condition_knowledge: &[Predicate],
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> bool {
    use crate::open_point::{
        APPLIED_BLOCKS, FUNCTIONAL_AXIOM, OpenPoint, PendingReads, functional_axiom_would_stop,
        parameter_reading, provisionally,
    };
    if !functional_axiom_would_stop() {
        return false;
    }
    let mut asks =
        PendingReads::of_point(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING, &[FUNCTIONAL_AXIOM]);
    let (evaluated, met) = provisionally(|| {
        crate::coverage::isolated_on_the_clock(|| {
            simplify_with_solver(
                definition,
                rhs,
                condition_knowledge,
                simplification_options,
                solver,
            )
        })
        .0
    });
    asks.absorb(met);
    let no_value = matches!(
        &evaluated,
        Ok(Ok(simplified)) if simplified.undefined_term.is_some() || simplified.bottom.is_some()
    );
    if no_value {
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        asks.absorb(PendingReads::of_point(
            blocks,
            &[parameter_reading!(
                OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
                APPLIED_BLOCKS
            )],
        ));
    }
    asks.stop_jointly()
}

#[allow(clippy::too_many_arguments)]
fn apply_rhs_alternative(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    (rhs, rhs_index): (&Term, Option<usize>),
    ensures: &Condition,
    substitution: &Arc<Substitution>,
    existential_substitution: &Substitution,
    condition_knowledge: &[Predicate],
    (match_conditions, residual_match): (&[Predicate], bool),
    unclear_requires: &[Predicate],
    applicability: &Applicability,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    io: Option<&ExecutionIoState>,
) -> Stoppable<RhsAlternativeAttempt> {
    // The equations that discharged the rule's definedness at load stand for the obligations
    // this alternative's construction would otherwise decide, here, where the rule's `requires`
    // held and its result is built (`ComputedRuleAttributes::discharged_by`): a refuted or
    // undecided `requires` builds nothing, and decides none of them.
    crate::coverage::replay(&rule.computed_attributes.discharged_by);
    // The rule applies here by its condition slot's reading of `\equals{Bool, S}(P, true)` as
    // "`P` holds", where the written equality may not hold (`crate::rule::RequiresReads`): what
    // this alternative builds rests on `can-evaluate-to-true`, recorded on its unit's paths, and
    // a strict run stops here. An encoding in a position that is not positive was answered
    // before the `requires` was decided (`apply_rule_phases`).
    if !rule.computed_attributes.requires_reads.negative
        && let Some(reason) = requires_reading_answer(rule)
    {
        return Ok(RhsAlternativeAttempt::Indeterminate(reason));
    }
    // What this alternative builds is what the axiom states only under the readings it rests on
    // (`axiom_reading_answer`): a default run records them on its unit's paths, a strict run
    // stops here.
    if let Some(reason) = axiom_reading_answer(rule) {
        return Ok(RhsAlternativeAttempt::Indeterminate(reason));
    }
    // Where that discharge rested on kk:t491-anywhere-production-value#is-value, so does this
    // construction: a strict run stops here, and the attempt names the parameter
    // (`apply_rule_reporting`); a default run took it before its first step.
    if rule.computed_attributes.discharge_rests_on_production_value {
        let _ = crate::open_point::rests_on_load_reading(
            crate::open_point::ANYWHERE_PRODUCTION_IS_VALUE,
        );
    }
    // The right side as the rule writes it, before the match's bindings are put in its place.
    let rhs_term = rhs;
    let rhs = substitute(&substitute(rhs, substitution), existential_substitution);
    // Where it rested on kk:t397-functional-attribute-alone#functional-axiom, so does this
    // construction, and the reading is asked here, where it is used: a default run records it
    // on this alternative's results, and a strict run stops here, at every point the step's
    // answer rests on together ([`functional_axiom_joint_stop`]; the attempt names them).
    if rule.computed_attributes.discharge_rests_on_functional_axiom
        && !functional_axiom_joint_stop(
            definition,
            &rhs,
            condition_knowledge,
            simplification_options,
            solver,
        )
    {
        let _ = crate::open_point::rests_on_functional_axiom();
    }
    let io = io.filter(|_| {
        pattern.constraints.is_empty()
            && rhs.attributes().variables.is_empty()
            && condition_knowledge.is_empty()
            && match_conditions.is_empty()
            && unclear_requires.is_empty()
    });
    let mut condition_knowledge = condition_knowledge.to_vec();
    let mut io_evaluation = io.map(ExecutionIoState::begin_evaluation);
    // The result term as the step built it, which a declared `preserves-definedness` claims
    // defined (`crate::path_facts::note_contradicted_preservation`).
    let instance = (rule.attributes.preserves_definedness && crate::path_facts::checking_claims())
        .then(|| rhs.clone());
    let (rhs, rhs_conditions, effects, undefined_term, contradicted_total, bottom) =
        if rule.computed_attributes.undefined_symbols.is_empty() && io_evaluation.is_none() {
            (
                rhs,
                ResultConditions::default(),
                Vec::new(),
                None,
                None,
                None,
            )
        } else {
            let simplified = match io_evaluation.as_mut() {
                Some(execution) => simplify_in_execution_with_solver(
                    definition,
                    &rhs,
                    &condition_knowledge,
                    simplification_options,
                    solver,
                    execution,
                ),
                None => simplify_with_solver(
                    definition,
                    &rhs,
                    &condition_knowledge,
                    simplification_options,
                    solver,
                ),
            }?;
            match simplified {
                Ok(simplified) => {
                    let bottom = simplified.bottom.as_ref().map(|found| found.term.clone());
                    let simplified = simplified.into_parts();
                    (
                        simplified.term,
                        simplified.conditions,
                        simplified.effects,
                        simplified.undefined_term,
                        simplified.contradicted_total,
                        bottom,
                    )
                }
                Err(error) => {
                    return Ok(RhsAlternativeAttempt::Simplification(error));
                }
            }
        };
    // The step applied (its match and `requires` held), and the result term's own
    // simplification is `\bottom`, by any route: a declared `preserves-definedness` is refuted at
    // this instance, ground when the premises were decided on the instance alone. Only the
    // console route simplifies a declared rule's result here; the others leave it to the
    // successor's normalization (`normalize_successor`).
    let result_bottom = |undefined: Term| {
        instance.as_ref().map(|instance| {
            let found = (
                undefined,
                unassumed(&pattern.constraints, match_conditions, unclear_requires),
            );
            crate::path_facts::note_contradicted_preservation(instance, || Some(found.clone()));
            Box::new((instance.clone(), found.0, found.1))
        })
    };
    if let Some(term) = undefined_term.clone() {
        return Ok(RhsAlternativeAttempt::Trivial {
            result_bottom: result_bottom(term.clone()),
            obligation: Predicate::Ceil(term),
            effects,
            contradicted_total,
            right_side: true,
        });
    }
    if predicates_truth(rhs_conditions.as_slice()) == Truth::False {
        return Ok(RhsAlternativeAttempt::Trivial {
            result_bottom: result_bottom(bottom.unwrap_or_else(|| rhs.clone())),
            obligation: conjunction(rhs_conditions.as_slice()),
            effects,
            contradicted_total: None,
            right_side: true,
        });
    }
    extend_unique(
        &mut condition_knowledge,
        rhs_conditions.as_slice().iter().cloned(),
    );
    // The definedness of the instantiated right-hand side that the condition knowledge leaves
    // open: obligations the result carries after the right-hand side's own conditions (those it
    // repeats are not restated).
    let mut rhs_definedness = None;
    if !rule.computed_attributes.undefined_symbols.is_empty() {
        let obligations = match RhsDefinedness::of(definition, &rhs) {
            Ok(obligations) => obligations,
            Err(outcome) => return Ok(RhsAlternativeAttempt::Simplification(outcome.into())),
        };
        let reported_obligation = undefined_term
            .map(Predicate::Ceil)
            .unwrap_or_else(|| conjunction(obligations.as_slice()));
        // An undecided `\ceil` of a term the subject, its constraints or the match's conditions
        // reach along application arguments is carried already (`definedness::ceil_implied`, a8
        // Q69): the right-hand side owes it on no instance the step rewrites. The right-hand
        // side's own simplification conditions are not read so, since one may be an assumption.
        let carried = pattern
            .constraints
            .iter()
            .chain(match_conditions)
            .cloned()
            .collect::<Vec<_>>();
        let obligations = match obligations.simplify(|obligations| {
            Ok(simplify_predicates_with_solver(
                definition,
                obligations,
                &condition_knowledge,
                simplification_options,
                solver,
            )?
            .map(|simplified| {
                crate::definedness::without_implied_ceils(simplified, &[&pattern.term], &carried)
            }))
        })? {
            Ok(obligations) => obligations,
            Err(error) => {
                return Ok(RhsAlternativeAttempt::Simplification(error));
            }
        };
        match rhs_obligation_verdict(decide_condition(
            obligations.as_slice(),
            &condition_knowledge,
            solver,
        )?) {
            ObligationVerdict::Discharged => {}
            ObligationVerdict::Trivial => {
                return Ok(RhsAlternativeAttempt::Trivial {
                    result_bottom: None,
                    obligation: reported_obligation,
                    effects,
                    contradicted_total: None,
                    right_side: true,
                });
            }
            ObligationVerdict::Carried => rhs_definedness = Some(obligations),
        }
    }
    let ensures = ensures
        .instantiate(substitution)
        .rename(existential_substitution);
    let reported_ensures = ensures.report();
    // An `ensures` constrains the successor only where its terms are defined, as a `requires`
    // constrains the instance.
    let mut ensures = match simplify_rule_condition(
        definition,
        ensures,
        &condition_knowledge,
        simplification_options,
        solver,
    )? {
        Ok(ensures) => ensures,
        Err(error) => {
            return Ok(RhsAlternativeAttempt::Simplification(error));
        }
    };
    // Whether the right-hand side's own definedness is left open on some instances: its
    // simplification's obligations or its definedness obligations are carried. Otherwise it was
    // shown defined, wherever the match and the `requires` hold.
    let right_side_carried = rhs_definedness.is_some()
        || rhs_conditions
            .obligations()
            .any(|obligation| *obligation.as_predicate() != Predicate::True);
    match rhs_ensures_verdict(decide_condition(&ensures, &condition_knowledge, solver)?) {
        EnsuresStepVerdict::Cleared => ensures.clear(),
        EnsuresStepVerdict::Trivial => {
            // A result emptied by the `ensures` alone, its right-hand side shown defined, blocks
            // under both readings of kk:t03-applied-rule-blocks (its [ruling.kore], last case).
            return Ok(RhsAlternativeAttempt::Trivial {
                result_bottom: None,
                obligation: reported_ensures,
                effects,
                contradicted_total: None,
                right_side: right_side_carried,
            });
        }
        EnsuresStepVerdict::Carried => {}
        EnsuresStepVerdict::Indeterminate(error) => {
            return Ok(RhsAlternativeAttempt::Indeterminate(
                IndeterminateReason::Smt {
                    rule_id: rule.attributes.unique_id.clone(),
                    error,
                },
            ));
        }
    }
    let alias_variables = rule
        .computed_attributes
        .lhs_alias_variables
        .get_or_init(|| term_alias_variables(&rule.lhs));
    // Without alias variables the diagnostic view is the substitution itself, shared.
    let rule_substitution = if alias_variables.is_empty() {
        Arc::clone(substitution)
    } else {
        Arc::new(
            substitution
                .iter()
                .filter(|(variable, _)| !alias_variables.contains(*variable))
                .map(|(variable, value)| (variable.clone(), value.clone()))
                .collect(),
        )
    };
    // What the step knows of a match it left undecided, beside the residual it reasons with
    // (`crate::end_writer`): its successor is where the subject meets the bound left side, its
    // remainder the subject outside every instance of the left side.
    let remainder = applicability.remainder();
    let written = if !residual_match || match_conditions.is_empty() {
        Vec::new()
    } else {
        crate::end_writer::WrittenCondition::of_undecided_match(
            rule,
            !alias_variables.is_empty(),
            &pattern.term,
            &substitute(&rule.lhs, substitution),
            match_conditions,
            unclear_requires,
            remainder.as_predicate(),
        )
    };
    let mut rule_predicates = Vec::new();
    extend_unique(&mut rule_predicates, match_conditions.iter().cloned());
    extend_unique(&mut rule_predicates, unclear_requires.iter().cloned());
    let applicability_conditions = rule_predicates.len();
    extend_unique(
        &mut rule_predicates,
        rhs_conditions.as_slice().iter().cloned().chain(
            rhs_definedness
                .iter()
                .flat_map(|definedness| definedness.as_slice())
                .cloned(),
        ),
    );
    // What the result adds to the applicability: the right-hand side's obligations, its carried
    // definedness obligations and the carried `ensures`. The instances of the applicability
    // where it fails have no result from this alternative. An assumption of the right-hand
    // side's simplification (an applied equation's open `ensures`) is not among them: it is what
    // the definition asserts of that equation's result wherever the equation applies, a trusted
    // axiom rather than a condition for the result to exist. The successor keeps it.
    let carried = CarriedCondition::collect(
        rhs_conditions
            .obligations()
            .chain(
                rhs_definedness
                    .into_iter()
                    .flat_map(RhsDefinedness::into_obligations),
            )
            .chain(ensures.iter().cloned().map(Obligation::of_rule_ensures)),
        &rule_predicates[..applicability_conditions],
        &rhs_conditions,
    );
    extend_unique(&mut rule_predicates, ensures);
    let defined = match &carried {
        Some(carried) => DefinedSubcase::restricted(
            pattern,
            &rule_predicates[..applicability_conditions],
            carried,
        ),
        None => DefinedSubcase::whole(applicability),
    };
    // The step gives a successor here. Whether it reaches every element the built term denotes
    // rests on the count of the applications the right side as written makes of symbols
    // kk:t400-ctor-functional's reader's test selects (`Term::written_selected_count`), which is
    // read here, asking nothing, and asked only where a decision rests on it: an end the
    // successor reaches, or the successor taken as its state's one successor (`execute`'s owed
    // count, `step::introduced_count`). An attempt refused or stopped after this point, or a
    // step that another rule leaves undecided, gives no successor, so nothing rests on the count.
    let written_count = rhs_term.written_selected_count();
    // So does the count of the constructors in a binding the right side writes more than once
    // (`matching::repeated_binding_count`), read here too, asking nothing.
    let repeated_count = crate::matching::repeated_binding_count(rule, substitution);
    let mut constraints = pattern.constraints.clone();
    extend_unique(&mut constraints, rule_predicates.iter().cloned());
    crate::coverage::note_applied(&rule.attributes.unique_id);
    // What the instance bound, read from the match's substitution and recorded only where the
    // run commits to the successor (`coverage::read_bindings`); nothing is evaluated.
    let bindings = crate::coverage::CarriedBindings(
        crate::coverage::read_bindings(definition, rule, rhs_index, substitution).map(Arc::from),
    );
    Ok(RhsAlternativeAttempt::Applied(RuleApplication {
        applied: AppliedRule {
            before: pattern.clone(),
            pattern: Pattern {
                term: rhs,
                constraints,
            },
            label: rule.attributes.label.clone(),
            unique_id: rule.attributes.unique_id.clone(),
            identity: crate::path_facts::RuleIdentity::of(rule),
            // What the successor's normalization inherits of this attempt's work, which decided
            // the step's premises: asked only where the rule's claim can be refuted there.
            premises_depend: if crate::path_facts::claims_defined_result(rule)
                && crate::path_facts::checking_claims()
            {
                crate::path_facts::rule_work_depends()
            } else {
                crate::path_facts::Dependence::default()
            },
            substitution: Arc::clone(substitution),
            rule_substitution,
            rule_predicates,
            written,
            effects,
            remainder_simplifications: Vec::new(),
            io: io_evaluation.map(|execution| execution.commit()),
            normalized: NormalizedSuccessor::default(),
            bindings,
            diagnostics: Vec::new(),
            observations: Vec::new(),
            // The attempt marks its candidates where its match took one instance
            // (`mark_instance`).
            instance_head: None,
            written_count,
            repeated_count,
            written_right_side: super::WrittenRightSide(
                written_count.is_some().then(|| rhs_term.clone()),
            ),
        },
        remainder,
        defined,
        carried,
        right_side_carried,
        diagnostics: Vec::new(),
    }))
}

fn term_alias_variables(term: &Term) -> BTreeSet<Variable> {
    fn collect(term: &Term, output: &mut BTreeSet<Variable>) {
        match term.kind() {
            TermKind::And(left, right) => {
                if let TermKind::Variable(variable) = left.kind() {
                    output.insert(variable.clone());
                }
                if let TermKind::Variable(variable) = right.kind() {
                    output.insert(variable.clone());
                }
                collect(left, output);
                collect(right, output);
            }
            TermKind::Application { arguments, .. } => {
                for argument in arguments {
                    collect(argument, output);
                }
            }
            TermKind::Injection { term, .. } => collect(term, output),
            TermKind::Map { entries, rest, .. } => {
                for (key, value) in entries {
                    collect(key, output);
                    collect(value, output);
                }
                if let Some(rest) = rest {
                    collect(rest, output);
                }
            }
            TermKind::List { heads, rest, .. } => {
                for head in heads {
                    collect(head, output);
                }
                if let Some((middle, tails)) = rest {
                    collect(middle, output);
                    for tail in tails {
                        collect(tail, output);
                    }
                }
            }
            TermKind::Set { elements, rest, .. } => {
                for element in elements {
                    collect(element, output);
                }
                if let Some(rest) = rest {
                    collect(rest, output);
                }
            }
            TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        }
    }

    let mut variables = BTreeSet::new();
    collect(term, &mut variables);
    variables
}

/// Combine the attempts of a split's sub-cases, evaluated in order: the first undecided
/// sub-case, or the first stop, ends the combination before the later sub-cases are attempted.
#[deny(clippy::wildcard_enum_match_arm)]
fn combine_rule_attempts(
    attempts: impl IntoIterator<Item = Stoppable<RuleAttempt>>,
) -> Stoppable<RuleAttempt> {
    let mut groups = Vec::new();
    for attempt in attempts {
        match attempt? {
            RuleAttempt::NotApplicable => {}
            RuleAttempt::Unified { groups: found } => groups.extend(found),
            attempt @ (RuleAttempt::Indeterminate(_) | RuleAttempt::Simplification(_)) => {
                return Ok(attempt);
            }
        }
    }
    Ok(if groups.is_empty() {
        RuleAttempt::NotApplicable
    } else {
        RuleAttempt::Unified { groups }
    })
}

/// The rule variables that the left-hand side does not bind and that the match and the
/// requires left unbound, each renamed to a mint of the request's counter that keeps its name
/// as the base, with the `Ex#` marker in place of `Rule#`.
fn mint_unbound_rule_variables(
    rule: &RewriteRule,
    pattern: &Pattern,
    substitution: &Substitution,
    fresh_counter: &mut FreshCounter,
) -> Substitution {
    let unbound = rule
        .computed_attributes
        .unbound_variables
        .iter()
        .filter(|variable| !substitution.contains_key(*variable))
        .collect::<Vec<_>>();
    if unbound.is_empty() {
        return Substitution::new();
    }
    let mut names_to_avoid = substitution
        .values()
        .fold(StateNames::of(pattern), StateNames::with_variables_of);
    unbound
        .into_iter()
        .map(|variable| {
            let (_, base) = split_marker(
                &variable.name,
                &[VariableProvenance::Rule, VariableProvenance::Equation],
            );
            let seed = variable
                .with_name(base.into_owned())
                .with_provenance(VariableProvenance::Existential);
            (
                variable.clone(),
                fresh_variable(&seed, &mut names_to_avoid, fresh_counter),
            )
        })
        .collect()
}

/// The rule's existentials, each renamed to a mint of the request's counter that keeps its
/// `Ex#` marker (`Ex#Var'Ques'X!3`).
///
/// A rule without one returns at once, as `mint_unbound_rule_variables` does; with one, each
/// candidate name is looked up in the state's variable sets ([`StateNames`]), so a step pays
/// for the names it tries, not for the configuration's variables.
fn freshen_existentials(
    rule: &RewriteRule,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
) -> Substitution {
    if rule.existentials.is_empty() {
        return Substitution::new();
    }
    let mut names_to_avoid = StateNames::of(pattern);
    rule.existentials
        .iter()
        .cloned()
        .map(|variable| {
            let fresh = fresh_variable(&variable, &mut names_to_avoid, fresh_counter);
            (variable, fresh)
        })
        .collect()
}

#[cfg(test)]
mod tests {

    use super::*;
    use crate::term::Sort;

    #[test]
    fn rule_diagnostics_omit_term_alias_binders() {
        let sort = Sort::simple("SortS");
        let alias = Variable::new("Rule#Alias", sort);
        let ordinary = Variable::new("Rule#Ordinary", sort);
        let lhs = Term::application(
            std::sync::Arc::new(Symbol::constructor("pair", vec![sort, sort], sort)),
            Vec::new(),
            vec![
                Term::and(
                    Term::raw_domain_value(sort, "value"),
                    Term::variable(alias.clone()),
                ),
                Term::variable(ordinary.clone()),
            ],
        );

        assert_eq!(term_alias_variables(&lhs), BTreeSet::from([alias]));
        assert!(!term_alias_variables(&lhs).contains(&ordinary));
    }

    /// A rule whose right-hand side is `\bottom` and an unconditional rule of the same priority
    /// both match `wrap(value)`. The survivor alone empties the group remainder and the entry's
    /// `undefined`, so only the rewrite-internal fields show the trivial rule's own sub-case:
    /// the whole subject, with an empty complement.
    #[test]
    fn a_mixed_group_trivial_entry_covers_the_whole_subject() {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        use crate::rewrite::{RewriteResult, TrivialKind, rewrite_step};

        // `SortS` carries a hook the backend does not know: the rules write its literals as
        // values, each one element, with no reading.
        let source = r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortC{} []
                symbol wrap{}(SortS{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
                symbol done{}(SortS{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                    \and{SortC{}}(done{}(\dv{SortS{}}("discarded")), \bottom{SortC{}}())
                ) [label{}("trivial")]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                    done{}(\dv{SortS{}}("survivor"))
                ) [label{}("survivor")]
            endmodule []"#;
        let definition = BackendDefinition::internalize(
            &parse_definition(source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize");
        let initial = Pattern {
            term: definition
                .internalize_term(
                    &parse_pattern(r#"wrap{}(\dv{SortS{}}("value"))"#).unwrap(),
                    &[],
                )
                .expect("subject should internalize"),
            constraints: Vec::new(),
        };
        let mut fresh = crate::fresh::FreshCounter::default();

        let RewriteResult::Branch {
            branches,
            remainder: None,
            trivial,
            ..
        } = rewrite_step(&definition, &initial, &mut fresh).expect("no stop is armed")
        else {
            panic!("a mixed group must retain its bottom sub-case");
        };
        assert_eq!(branches.len(), 1);
        let [entry] = trivial.as_slice() else {
            panic!("one trivial entry: {trivial:?}");
        };
        assert_eq!(entry.rule_id, "trivial");
        assert_eq!(entry.before, initial);
        assert_eq!(entry.kind, TrivialKind::Refuted);
        assert_eq!(*entry.applicability.as_predicate(), Predicate::True);
        assert_eq!(*entry.remainder.as_predicate(), Predicate::False);
        assert_eq!(entry.undefined, Predicate::False);
    }
}
