//! Rewrite steps and execution over internalized theories, the set of homes of
//! backend.rewrite.apply, backend.rewrite.step, and backend.rewrite.execute:
//! `apply` (one-rule conditional rewriting, backend.rewrite.apply),
//! `recover` (its indeterminate-match recovery ladder, backend.rewrite.apply), `step` (the
//! priority-grouped step with remainder, backend.rewrite.step), `execute` (depth-first
//! exploration of the rewrite tree, backend.rewrite.execute, with `path_trace`, the trace an
//! execution path shares with the paths it forked from), and `predicates` (predicate
//! truth, alpha equivalence, and constructor-domain coverage). This file holds the shared
//! types, the public entry points, and the re-exports that keep every `crate::rewrite::` path
//! of the tests unchanged; each home's head states its cost and counters. In one line: O(c)
//! rule attempts per step for c candidates and O(states) steps per execution;
//! `Counter::RewriteRuleAttempts`, `Counter::RewriteRulesApplied`, `Counter::RewriteSteps`.

mod apply;
mod execute;
mod exploration_merge;
pub(crate) mod path_trace;
mod predicates;
mod probe;
mod recover;
mod refutation_memo;
mod roles;
mod state_match;
pub mod state_watch;
mod step;
mod stop_condition;
pub(crate) mod unread_cells;
pub use unread_cells::{CandidateCell, CellReader, EquationKey, EquationTheory, RuleClause};
mod work;

pub(crate) use apply::reads_hookless_literal;
use apply::{
    BooleanSplit, EqualitySplit, MapNotInKeysSplit, PartialRuleMatch, RuleAttempt, apply_rule,
};
#[cfg(test)]
pub(crate) use execute::PHASE_RAISES;
use execute::execute_using;
pub(crate) use execute::{
    SearchPhases, Sibling, SuccessorNormalization, UndefinedDecision, UndefinedGroup,
    UndefinedPart, conjoins_bottom, decide_undefined_step, entry_undefined_part,
    note_undefined_result, polled_phase, sibling_undefined_parts, simplify_leaf_pattern,
    simplify_result_pattern_holding, successor_undefinedness,
};
pub use predicates::substitute_predicates;
pub(crate) use predicates::{
    Refutation, UndecidedCause, alpha_normal, check_concreteness,
    conjunctively_contains_alpha_equivalent, free_variables_by_first_occurrence,
    predicate_root_truth, predicate_truth, predicates_truth, quantify_introduced_variables,
    solver_refutation, violates_finite_constructor_domain,
};
use predicates::{StateNames, extend_unique, pattern_variable_names};
pub use probe::{
    CellHandle, MarkFacts, Probe, ProbeArrival, ProbeCycle, ProbeDecision, ProbeLeaf, ProbeMark,
    ProbePath, ProbeRules, ProbeState,
};
use recover::{
    GeneralUnificationRecovery, freshen_unbound_rule_variables, recover_boolean_matches,
    recover_equality_matches, recover_function_equality_match, recover_functional_symbolic_match,
    recover_general_unification, recover_ite_matches, recover_map_not_in_keys_matches,
    recover_overload_symbolic_match, recover_symbolic_map_key_matches,
    solve_collection_remainders_with_narrowing,
};
pub(crate) use recover::{
    RecoveredMatch, collection_unification_definedness, functional_pattern_node_owing,
    functional_pattern_owing, is_functional_pattern, recover_indeterminate_match,
};
use roles::{Applicability, Remainder};
pub use state_match::{
    ChainCompletion, ChainMatches, ChainOptions, ChainPart, ChainStep, ChainUndecided,
    CheckedChain, CountReadings, InvalidChain, PartialKey, Payload, Progress, StateMatch,
    StateMatchOptions, StateMatches, StepHit, UndecidedMatchReason, UndecidedStateMatches,
    UnlessPart,
};
#[cfg(test)]
pub(crate) use step::rewrite_step_all_first_group_for_tests;
pub(crate) use step::{
    OwedCount, WrittenSuccessor, ask_owed_count, carry_owed_count, written_successor,
};
use step::{rewrite_step_all, rewrite_step_any};
pub use stop_condition::{
    Arrival as StopArrival, Candidate as SuccessorCandidate, InProcess, StopCondition,
    StopConditionRefusal, StopDecision, StopSide, SuccessorReading,
};

use std::{collections::BTreeSet, hash::Hash, num::NonZeroU64, sync::Arc, time::Duration};

use crate::{
    builtin::BuiltinEffect,
    definition::BackendDefinition,
    diagnostic::BackendDiagnostic,
    evaluation::EvaluationMode,
    fresh::{FreshCounter, RequestNames},
    matching::SortGraph,
    rule::Predicate,
    search::ResultModality,
    simplify::{
        ContradictedTotal, DEFAULT_MAX_SIMPLIFICATION_ITERATIONS, SimplificationError,
        SimplificationOptions, refuse_uncomputed_applications, simplify_predicates_with_solver,
    },
    smt::{NoSolver, Satisfiability, SmtError, SmtSolver},
    stop::{StopCause, Stoppable},
    substitution::{Substitution, extract_substitution, substitute, substitution_binding},
    term::{Term, Variable},
    transition::{
        ExecutionIoState, ObservationEvent, ObservationOptions, TransitionId,
        UncommittedObservation,
    },
};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Pattern {
    pub term: Term,
    pub constraints: Vec<Predicate>,
}

impl Pattern {
    pub(crate) fn macro_or_alias_symbol(&self) -> Option<crate::term::Name> {
        if let Some(symbol) = self.term.macro_or_alias_symbol() {
            return Some(symbol);
        }
        let mut found = None;
        for predicate in &self.constraints {
            predicate.visit_terms(&mut |term| {
                if found.is_none() {
                    found = term.macro_or_alias_symbol();
                }
            });
            if found.is_some() {
                break;
            }
        }
        found
    }
}

/// Apply the acyclic substitution encoded by a pattern's equality constraints while retaining
/// canonical equality predicates for later RPC projection.
pub fn normalize_pattern_substitution(pattern: &mut Pattern, sorts: &SortGraph) -> Substitution {
    let (substitution, remaining) = extract_substitution(&pattern.constraints, sorts);
    if substitution.is_empty() {
        return substitution;
    }
    pattern.term = substitute(&pattern.term, &substitution);
    let mut constraints = substitution_predicates(&substitution);
    #[expect(
        clippy::disallowed_methods,
        reason = "the pattern's own equalities, which stay among its constraints and state that their values are defined"
    )]
    for predicate in substitute_predicates(&remaining, &substitution) {
        if !constraints.contains(&predicate) {
            constraints.push(predicate);
        }
    }
    pattern.constraints = constraints;
    substitution
}

fn substitution_predicates(substitution: &Substitution) -> Vec<Predicate> {
    substitution
        .iter()
        .map(|(variable, value)| Predicate::Equals(Term::variable(variable.clone()), value.clone()))
        .collect()
}

pub(crate) fn retain_substitution_predicates(
    constraints: &mut Vec<Predicate>,
    substitution: &Substitution,
    sorts: &SortGraph,
) {
    for (variable, value) in substitution {
        let represented = constraints.iter().any(|predicate| {
            substitution_binding(predicate, sorts)
                .is_some_and(|(represented, _)| represented == *variable)
        });
        if !represented {
            constraints.insert(
                0,
                Predicate::Equals(Term::variable(variable.clone()), value.clone()),
            );
        }
    }
}

#[derive(Clone, Eq, PartialEq)]
pub struct AppliedRule {
    /// The constrained pattern against which this application was constructed.
    pub before: Pattern,
    pub pattern: Pattern,
    pub label: Option<String>,
    pub unique_id: String,
    /// The rule's shared identity: its id, label and origin, what a contradicted claim its
    /// successor's normalization observes names (`crate::path_facts::ObservingRule`), and whether
    /// it claims `pattern`'s term defined, which that normalization can refute
    /// (`crate::path_facts::claims_defined_result`).
    pub(crate) identity: Arc<crate::path_facts::RuleIdentity>,
    /// Whether the attempt that built this candidate depended on something that may differ
    /// between models before the candidate was built (it decided the step's premises), which a
    /// record of the rule's claim the successor's normalization observes rests on too
    /// (`crate::path_facts::Dependence`; equality ignores it).
    pub(crate) premises_depend: crate::path_facts::Dependence,
    /// The rule variables' bindings, shared by the applications of one match's alternatives.
    pub substitution: Arc<Substitution>,
    /// Rule-variable bindings suitable for execution diagnostics. Variables introduced solely as
    /// term aliases (`P #as X`) are implementation details and are omitted from this view; for a
    /// rule without aliases it is the same map as `substitution`.
    pub rule_substitution: Arc<Substitution>,
    /// Conditions introduced by this rule application, before they are merged with the incoming
    /// path constraints. RPC diagnostics use this provenance to report `rule-predicate` exactly.
    pub rule_predicates: Vec<Predicate>,
    /// What the step knows of the match it left undecided, beside the residual among
    /// `rule_predicates` (`crate::end_writer`): the taken match's record, which the successor's
    /// path carries, and the remainder's, which the step's remainder carries. Empty where the
    /// match was decided or the convention does not apply.
    pub(crate) written: Vec<Arc<crate::end_writer::WrittenCondition>>,
    pub effects: Vec<BuiltinEffect>,
    /// Simplifications of a higher-priority remainder that precede this lower-priority rewrite.
    pub(crate) remainder_simplifications: Vec<RemainderSimplification>,
    /// Console state tentatively produced while evaluating this candidate's right-hand side.
    pub(crate) io: Option<ExecutionIoState>,
    /// The normalization of `pattern` its step already did, which the successor state reuses.
    pub(crate) normalized: NormalizedSuccessor,
    /// What the instance bound that the run's binding collection records, read from
    /// `substitution` when the step built the candidate and recorded where the run commits to its
    /// successor (`crate::coverage::read_bindings`); equality ignores it.
    pub(crate) bindings: crate::coverage::CarriedBindings,
    /// The backend diagnostics of the work this candidate's path went through in the step that
    /// produced it: its own construction and simplification, the step work on the part of the
    /// subject it was derived from (a lower-priority candidate inherits its remainder's), and
    /// the step work shared by every candidate. Each distinct diagnostic once, in emission order.
    pub diagnostics: Vec<BackendDiagnostic>,
    /// Under observation, the events this candidate adds to its parent's branch when an
    /// execution reports it without committing it (a `Branch` or `CutPointRule` halt): the
    /// evaluations of its higher-priority remainder, its transition, and the evaluations of its
    /// normalization, anchored as on the branch it would extend. Empty otherwise.
    pub observations: Vec<ObservationEvent>,
    /// The head of the instance the rule's left-hand side matched the subject by, where the match
    /// took one instance at a non-free head (`matching::match_rule_reporting_instance`): other
    /// instances may match the same subject, so the step's successors through it are not shown
    /// complete (`step::with_instance_alternative`). `None` for a match whose bindings are forced.
    pub(crate) instance_head: Option<crate::term::Name>,
    /// What fixes the count of the applications the rule's right side as written makes of
    /// symbols kk:t400-ctor-functional's reader's test selects (`Term::written_selected_count`),
    /// `None` where it makes none: the run carries it to the end or the single successor that
    /// rests on it (`step::introduced_count`). `Debug` leaves it out: it is read of the rule
    /// alone.
    pub(crate) written_count: Option<crate::term::WrittenSelectedCount>,
    /// What fixes the count of the constructors in the bindings of variables the rule's right
    /// side writes more than once and no predicate of it uses
    /// (`matching::repeated_binding_count`), `None` where there are none: the built term holds
    /// each successor in every reading, and the run carries the count to the claims that rest
    /// on it, as it carries `written_count`. `Debug` leaves it out: it is read of the
    /// `substitution`.
    pub(crate) repeated_count: Option<crate::term::WrittenSelectedCount>,
    /// The rule's right side as written, kept where `written_count` is `Some`: the step asks the
    /// count only of the applications its successor holds that the match did not bind
    /// (`Term::introduced_selected_count`), which needs the nodes the rule writes.
    pub(crate) written_right_side: WrittenRightSide,
}

/// The right side a candidate's rule writes ([`AppliedRule::written_right_side`]). It is read
/// of the rule alone: equality ignores it, as `Debug` does.
#[derive(Clone, Default)]
pub(crate) struct WrittenRightSide(pub(crate) Option<Term>);

impl PartialEq for WrittenRightSide {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for WrittenRightSide {}

impl AppliedRule {
    /// The rule, as a contradicted claim its successor's normalization observes names it.
    pub(crate) fn observing_rule(&self) -> crate::path_facts::ObservingRule {
        crate::path_facts::ObservingRule::with(Arc::clone(&self.identity), self.premises_depend)
    }
}

/// Every field but the `normalized` cache, which is work derived from `pattern`, and the rule's
/// `identity`, which `unique_id` names within a definition, and
/// `premises_depend`, a fact of the work that built it.
impl std::fmt::Debug for AppliedRule {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("AppliedRule")
            .field("before", &self.before)
            .field("pattern", &self.pattern)
            .field("label", &self.label)
            .field("unique_id", &self.unique_id)
            .field("substitution", &self.substitution)
            .field("rule_substitution", &self.rule_substitution)
            .field("rule_predicates", &self.rule_predicates)
            .field("effects", &self.effects)
            .field("remainder_simplifications", &self.remainder_simplifications)
            .field("io", &self.io)
            .field("diagnostics", &self.diagnostics)
            .field("observations", &self.observations)
            .finish()
    }
}

/// The normalization of an applied candidate's successor that its step already did
/// ([`execute::SuccessorNormalization`]), for the successor state to take instead of repeating
/// it. It is a cache of work derived from the candidate's `pattern`: equality ignores it, and a
/// step that changes the pattern after the normalization drops it.
#[derive(Clone, Default)]
pub(crate) struct NormalizedSuccessor(pub(crate) Option<Arc<execute::SuccessorNormalization>>);

impl PartialEq for NormalizedSuccessor {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for NormalizedSuccessor {}

impl std::fmt::Debug for NormalizedSuccessor {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(if self.0.is_some() { "Some(..)" } else { "None" })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RemainderSimplification {
    pub before: Pattern,
    pub after: Pattern,
    pub applied_rules: Vec<String>,
    pub effects: Vec<BuiltinEffect>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RemainderBranch {
    pub pattern: Pattern,
    pub rule_ids: Vec<String>,
    /// Effects pending on this remainder candidate.
    pub effects: Vec<BuiltinEffect>,
    /// Simplifications performed while folding this remainder through lower priority groups.
    pub simplifications: Vec<RemainderSimplification>,
    /// A lower priority group that could not be decided. Earlier branches remain valid, while
    /// this remainder alone is reported as undecided.
    pub indeterminate: Option<UndecidedStep>,
    /// What the step knows of the matches it left undecided and did not take, beside their
    /// negated applicabilities among `pattern`'s constraints (`crate::end_writer`, W1).
    pub written: Vec<Arc<crate::end_writer::WrittenCondition>>,
    /// The backend diagnostics of the work this remainder's path went through in the step: the
    /// simplification of its conditions and term, the lower-priority attempts on it, and the
    /// step work shared by every candidate. Each distinct diagnostic once, in emission order.
    pub diagnostics: Vec<BackendDiagnostic>,
    /// Under observation, the events this remainder adds to its parent's branch when a `Branch`
    /// halt reports it: its transition and the evaluations of its simplifications and
    /// normalization, anchored as on the branch it would extend. Empty otherwise.
    pub observations: Vec<ObservationEvent>,
}

/// Why a rewrite step could not decide the successors of a pattern.
///
/// The kind says what an undecided remainder stands for. `Indeterminate` and `Simplification`:
/// instances of the step's subject that no candidate covers and whose successors no named rule
/// decides (a lower priority group left undecided, a remainder whose satisfiability is unknown),
/// so a step with such a remainder beside its candidates branches. `Incomplete`: no instance of
/// its own, only further successors of the instances the candidates already cover, which the step
/// does not name, so its successor set is withheld as incomplete; such a remainder is no
/// successor state, and a step stopping at branches goes on with its candidates beside it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UndecidedStep {
    /// The rules' applicability could not be decided for the pattern.
    Indeterminate(IndeterminateReason),
    /// Simplifying a term or condition of a rule application failed.
    Simplification(SimplificationError),
    /// The step's candidates are successors of every instance they cover, and `reason` withholds
    /// that they are all of them: further successors of the same instances may exist (the open
    /// alternative of rewrite-free-set-variable, `step::with_set_variable_alternative`).
    Incomplete(IndeterminateReason),
}

impl UndecidedStep {
    /// The step result that reports this undecided step for `pattern`. An `Incomplete` one is
    /// indeterminate there: what the pattern's successors are beyond those named is undecided.
    pub fn into_result(self, pattern: Pattern) -> RewriteResult {
        match self {
            Self::Indeterminate(reason) | Self::Incomplete(reason) => {
                RewriteResult::Indeterminate { pattern, reason }
            }
            Self::Simplification(error) => RewriteResult::Simplification { pattern, error },
        }
    }
}

/// Which part of a rule application's sub-case a [`TrivialApplication`] stands for.
///
/// Tests only: a consumer decides on an entry by its `undefined` instances, whichever kind
/// produced them, so no production code reads the kind.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum TrivialKind {
    /// The application's result is bottom on its whole sub-case: its right-hand side, a
    /// definedness obligation or its `ensures` was refuted, or the right-hand side is `\bottom`.
    /// The rule has no applied candidate for this sub-case.
    Refuted,
    /// The application's result condition was carried, not decided: the right-hand side's
    /// simplification constraints, an undischarged definedness obligation, or an `ensures` that
    /// neither holds nor fails on every instance. The applied candidate of the same rule and
    /// sub-case keeps the instances where that condition holds; this entry is the rest of the
    /// sub-case, where the result is bottom.
    Carried,
}

/// A rule application whose rewritten result is bottom on some instances. Its applicability
/// condition still removes those instances from the priority group's remainder, so lower
/// priorities never see them.
///
/// Such an instance is not stuck, since a rule applies to it and blocks the lower priorities,
/// and it has no successor from this rule: its step is undefined.
///
/// Outside `rewrite` the entry's verdict is `undefined`, the instances whose step is undefined.
/// The sub-case `applicability` and its complement `remainder` are inputs of the priority
/// group's remainder, which `rewrite` alone builds, so they cannot be read outside it:
///
/// ```compile_fail,E0616
/// use k_rust_backend::{rewrite::TrivialApplication, rule::Predicate};
///
/// fn undefined_instances(trivial: &TrivialApplication) -> &Predicate {
///     &trivial.applicability
/// }
/// ```
///
/// The entry's verdict is readable:
///
/// ```
/// use k_rust_backend::{rewrite::TrivialApplication, rule::Predicate};
///
/// fn undefined_instances(trivial: &TrivialApplication) -> &Predicate {
///     &trivial.undefined
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TrivialApplication {
    pub rule_id: String,
    pub label: Option<String>,
    /// Which sub-case this entry stands for; no consumer's decision depends on it.
    #[cfg(test)]
    pub(crate) kind: TrivialKind,
    /// The definedness or ensures obligation that fails on the instances this entry stands for:
    /// either the obligation refuted on the application's whole sub-case, or the carried result
    /// condition whose failure leaves the instances in `undefined`.
    pub obligation: Predicate,
    /// The sub-case this application rewrites to bottom, under `before`'s constraints.
    ///
    /// For an entry whose obligation was refuted on the whole sub-case it is the rule's
    /// applicability `A` (match conditions and undecided `requires`, existentially closed over
    /// the variables the match introduced). For an entry left by a carried result condition it
    /// is `A /\ not D`, where `D` is the existential closure, over those variables and the
    /// rule's freshened existentials (`?X`), of the match conditions, undecided `requires` and
    /// carried result condition: `D` is the sub-case with a defined result of this application.
    pub(in crate::rewrite) applicability: Applicability,
    /// The complementary sub-case retained in the priority-group remainder: `not A` in either
    /// case, so an entry left by a carried result condition does not change the group remainder.
    pub(in crate::rewrite) remainder: Remainder,
    /// Whether the instances of this entry may be ones where the rule's right-hand side, read
    /// without its `ensures`, has no value: there kk:t03-applied-rule-blocks' readings part,
    /// `applied-blocks` letting the application block the larger priority numbers and
    /// `undefined-rhs-does-not-block` letting them be tried (`open_point`,
    /// `rule-blocks-with-undefined-result`). `false` only where that right-hand side is shown
    /// to have a value on the entry's instances and the result is emptied by the `ensures`
    /// alone, which blocks under both readings (that entry's [ruling.kore], its last case), or
    /// where what fails is the definedness of what the match binds or consumes of the subject,
    /// whose instances there are no configuration under either reading.
    pub(in crate::rewrite) right_side_may_be_undefined: bool,
    /// The instances of `before` whose step is undefined because of this entry: `applicability`
    /// conjoined with `not D_j` for every applied candidate `j` of the same priority group, so
    /// that an instance another rule (or another right-hand-side alternative) takes to a defined
    /// successor is excluded. The sequential (`Any`) step offers the entry's instances to the
    /// later rules of the same priority and restricts it by the candidates it follows of its own
    /// rule and of those later rules (`before` already excludes the earlier rules' defined
    /// sub-cases). Not checked for satisfiability; it may be syntactically `\bottom`.
    pub undefined: Predicate,
    /// The pattern the rule was applied to: the step's subject for the first productive priority
    /// group, the (simplified) remainder of the higher groups for a lower one.
    pub before: Pattern,
    /// Effects produced while constructing the candidate that simplified to bottom.
    pub effects: Vec<BuiltinEffect>,
    /// The backend diagnostics of the work `undefined` was derived from: the matching, conditions
    /// and right-hand sides of every application of its priority group, after the work on the
    /// remainder it was applied to. Each distinct diagnostic once, in emission order.
    pub diagnostics: Vec<BackendDiagnostic>,
    /// Simplifications of a higher-priority remainder that precede this lower-priority attempt.
    pub(crate) remainder_simplifications: Vec<RemainderSimplification>,
    /// Set when the result is bottom because an equation of a `total` symbol reduced an
    /// application of it to bottom: a diagnostic about the definition that changes nothing else
    /// about the entry ([`ContradictedTotal`]).
    pub contradicted_total: Option<Box<ContradictedTotal>>,
    /// Whether the rule's left side holds a set variable, so that the step through it has, in
    /// other models, successors it does not name (`path_facts::RuleIdentity::binds_set_variable`).
    pub(crate) binds_set_variable: bool,
    /// The head of the instance the rule matched by ([`AppliedRule::instance_head`]).
    pub(crate) instance_head: Option<crate::term::Name>,
}

impl TrivialApplication {
    /// The instances whose step is undefined because of this entry: the pattern the rule was
    /// applied to (`before`), its constraints conjoined with the conjuncts of `undefined`.
    /// `None` when the result is syntactically `\bottom`; no solver is asked, so the pattern may
    /// have no instance (the crate-internal `decided_undefined_instances` asks).
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Predicate is syntax; only the listed variants are special here"
    )]
    pub fn undefined_instances(&self) -> Option<Pattern> {
        let mut pattern = self.before.clone();
        match &self.undefined {
            Predicate::And(conjuncts) => {
                extend_unique(&mut pattern.constraints, conjuncts.iter().cloned());
            }
            Predicate::True => {}
            predicate => {
                extend_unique(&mut pattern.constraints, std::iter::once(predicate.clone()))
            }
        }
        (predicates_truth(&pattern.constraints) != Truth::False).then_some(pattern)
    }

    /// [`Self::undefined_instances`], its constraints simplified, or `None` when they are shown
    /// to have no instance.
    ///
    /// Unlike a successor, this set is not one the step found non-empty: it is the complement of
    /// the defined sub-cases, and it is empty whenever they cover the rule's applicability, for
    /// example when an `ensures ?X >Int 0` always has a witness. An empty set holds no instance,
    /// so a caller reports nothing for it; a set not shown empty (satisfiable or undecided) is
    /// kept, with the emptiness query's answer ([`predicates::Refutation`]: a query the solver
    /// did not decide, or one that took no reading of a hookless literal it needed, is
    /// `Undecided`, and the caller's leaf ends undecided with that cause, never a `Trivial`
    /// final). A failed or stopped simplification only loses precision, so the unsimplified
    /// constraints are kept then; a stop of the emptiness query itself is returned, since
    /// keeping the set would then report an undefined step from a missing answer.
    ///
    /// It is the one emptiness test of the set: the step asks it before taking a reading of
    /// `rule-blocks-with-undefined-result` at the entry (`step::blocking_entry`), and the
    /// undefined part of a leaf asks it again (`execute::entry_undefined_part`), both in the
    /// run's reading scope.
    pub(crate) fn decided_undefined_instances(
        &self,
        definition: &BackendDefinition,
        max_simplification_iterations: usize,
        solver: &dyn SmtSolver,
    ) -> Stoppable<Option<(Pattern, predicates::Refutation)>> {
        let Some(mut pattern) = self.undefined_instances() else {
            return Ok(None);
        };
        match simplify_predicates_with_solver(
            definition,
            &pattern.constraints,
            &[],
            SimplificationOptions::keep_partial(max_simplification_iterations),
            solver,
        ) {
            Ok(Ok(constraints)) => pattern.constraints = constraints,
            // A failed simplification only loses precision: the unsimplified constraints are kept.
            Ok(Err(_failure)) => {}
            // Kept outcome: the unsimplified constraints, which are the same condition; the
            // simplification only refines them. The emptiness query below takes a stop of its
            // own.
            Err(stop) => stop.forgo_refinement(),
        }
        if predicates_truth(&pattern.constraints) == Truth::False {
            return Ok(None);
        }
        let emptiness = predicates::solver_refutation(solver, &pattern.constraints)?;
        Ok((!emptiness.refuted()).then_some((pattern, emptiness)))
    }
}

/// Alpha equality of trivial entries for the cascade differential tests. It compares and
/// renames every field, including the rewrite-internal `applicability` and `remainder`, so it
/// lives where those fields are visible.
#[cfg(test)]
impl crate::tests::alpha::AlphaComparable for TrivialApplication {
    fn collect_alpha(
        &self,
        other: &Self,
        context: &mut crate::tests::alpha::AlphaContext,
    ) -> Result<(), String> {
        use crate::tests::alpha::collect_predicate;
        collect_predicate(&self.obligation, &other.obligation, context)?;
        self.applicability
            .collect_alpha(&other.applicability, context)?;
        self.remainder.collect_alpha(&other.remainder, context)?;
        collect_predicate(&self.undefined, &other.undefined, context)?;
        self.before.collect_alpha(&other.before, context)?;
        self.remainder_simplifications
            .collect_alpha(&other.remainder_simplifications, context)?;
        if self.rule_id != other.rule_id
            || self.label != other.label
            || self.kind != other.kind
            || self.right_side_may_be_undefined != other.right_side_may_be_undefined
            || self.effects != other.effects
            || self.binds_set_variable != other.binds_set_variable
            || self.instance_head != other.instance_head
        {
            return Err("non-predicate trivial-application fields differ".into());
        }
        self.diagnostics
            .collect_alpha(&other.diagnostics, context)?;
        Ok(())
    }

    fn rename_alpha(&self, context: &crate::tests::alpha::AlphaContext) -> Result<Self, String> {
        use crate::tests::alpha::rename_predicate;
        Ok(Self {
            rule_id: self.rule_id.clone(),
            label: self.label.clone(),
            kind: self.kind,
            obligation: rename_predicate(&self.obligation, context),
            applicability: self.applicability.rename_alpha(context)?,
            remainder: self.remainder.rename_alpha(context)?,
            right_side_may_be_undefined: self.right_side_may_be_undefined,
            undefined: rename_predicate(&self.undefined, context),
            before: self.before.rename_alpha(context)?,
            effects: self.effects.clone(),
            diagnostics: self.diagnostics.rename_alpha(context)?,
            remainder_simplifications: self.remainder_simplifications.rename_alpha(context)?,
            contradicted_total: self.contradicted_total.clone(),
            binds_set_variable: self.binds_set_variable,
            instance_head: self.instance_head.clone(),
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RewriteResult {
    Stuck(Pattern),
    Trivial(Pattern, Vec<TrivialApplication>),
    Vacuous(Pattern),
    Finished(AppliedRule),
    Branch {
        original: Pattern,
        branches: Vec<AppliedRule>,
        remainder: Option<RemainderBranch>,
        /// Bottom-result sub-cases: execution reports each as a `Trivial` leaf over its
        /// `undefined` instances, search ignores them, and a proof makes each one it does not
        /// show empty a `Trivial` leaf, which the vacuity policy rejects.
        trivial: Vec<TrivialApplication>,
    },
    Indeterminate {
        pattern: Pattern,
        reason: IndeterminateReason,
    },
    /// Simplifying a term or condition of a rule application failed, so the step's successors
    /// are unknown; `pattern` is the configuration (or remainder) being rewritten.
    Simplification {
        pattern: Pattern,
        error: SimplificationError,
    },
}

/// Where a strict run's stop at an open point stands ([`IndeterminateReason::OpenPoint::at`];
/// ruling a8, 2026-12-02, T400-END (C)).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Hash)]
pub enum OpenPointAt {
    /// At a step: the step's successors depend on the point, so it gives none. Every stop in a
    /// rule's attempt, and the ask a step makes of the count its one successor owes before the
    /// step is taken (`execute`'s single-successor ask under `StopAtBranch` or a stop rule).
    #[default]
    Step,
    /// At an end: the state is reached by its path and reported (a final or bound leaf, a
    /// terminal, cut-point or branch leaf, a probe's leaf or the mark of its latch, a search's
    /// result, bound entry or witness), and the claim that each element of its pattern is a
    /// reached state rests on the count its path owes (`step::ask_owed_count`). Nothing after the state is withheld by the stop: the end is
    /// where the path stops anyway, and only the claim about the state is open.
    End,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IndeterminateReason {
    /// A preprocessing symbol survived into an executable backend term.
    SurvivingMacroOrAlias {
        symbol: crate::term::Name,
    },
    Match {
        rule_id: String,
        substitution: Substitution,
        remainder: Vec<(Term, Term)>,
    },
    /// Concrete execution must instantiate every free variable on the rule's left-hand side.
    Instantiation {
        rule_id: String,
        missing_variables: BTreeSet<Variable>,
    },
    Requires {
        rule_id: String,
        predicates: Vec<Predicate>,
    },
    Smt {
        rule_id: String,
        error: SmtError,
    },
    Remainder {
        rule_ids: Vec<String>,
        predicates: Vec<Predicate>,
        satisfiability: Result<Satisfiability, SmtError>,
    },
    /// The rule's attempt (its left-hand side, its right-hand side, its conditions, or what they
    /// evaluate) stopped at a step depending on `point`'s parameter ([`crate::open_point`]),
    /// taking no reading of it (strict mode, an undecided parameter, or a route outside a run):
    /// the configuration's successors may differ between the parameter's readings, so the step
    /// gives none and names it. A rule holding a machine-integer literal its width cannot
    /// hold answers `mint-literal-out-of-range` (`crate::literal`). `points` is the set the stop
    /// is open at: one point, or several where the answer parts only if every one of them takes
    /// another reading (`open_point::answer_either`).
    ///
    /// `at` tells where the stop stands ([`OpenPointAt`]): at a step, which then gives no
    /// successors, or at an end, whose state's claim to be reached rests on the points.
    OpenPoint {
        rule_id: String,
        points: crate::open_point::OpenPoints,
        at: OpenPointAt,
    },
    /// The rule's match needs a fact of a symbol that no sentence of the definition states
    /// ([`crate::matching::UndecidedReason::UnstatedFact`]): the step meets the named silence
    /// `fact.silence()` and names it. What is withheld depends on the fact:
    ///
    /// - [`crate::matching::MissingFact::OneValue`]: whether the rule applies is unsupported,
    ///   so the step gives no successors.
    /// - [`crate::matching::MissingFact::Injectivity`]: the rule matched by one instance at a
    ///   non-free head, which is a step, so the step gives that instance's successors; what is
    ///   withheld is that they are all, and that the instances the step does not cover are
    ///   refuted. The reason then stands beside the successors, as the cause of an undecided
    ///   remainder: `UndecidedStep::Incomplete` where every instance is covered,
    ///   `UndecidedStep::Indeterminate` over the instances left
    ///   (`step::with_instance_alternative`). Only where a condition is false at the instance
    ///   (refuting it, not the rule) is the attempt this reason alone, with no successor
    ///   (`apply::by_instance`).
    UnstatedFact {
        rule_id: String,
        fact: crate::matching::MissingFact,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecutionOptions {
    pub max_depth: u64,
    pub max_breadth: Option<usize>,
    pub max_simplification_iterations: usize,
    pub mode: ExecutionMode,
    pub branch_mode: ExecutionBranchMode,
    pub cut_point_rules: BTreeSet<String>,
    pub terminal_rules: BTreeSet<String>,
    /// The arrival at a stop at which a path ends (1, the default: its first).
    ///
    /// An *arrival* is a step by a rule that [`Self::cut_point_rules`] or
    /// [`Self::terminal_rules`] selects, where the step is its state's one successor and that
    /// successor is defined: the steps that end a path at a stop rule
    /// ([`ExecutionResult::passed_stops`] names the others). A path counts its arrivals
    /// ([`ExecutionLeaf::stops`]). It ends at its `stop_count`th, before the step of a cut-point
    /// rule and after the step of a terminal rule, as at a first arrival without a count; an
    /// earlier arrival is a step of the path like any other, committed and normalized where the
    /// path goes on. So the run to the Nth arrival takes the steps of the run without stop rules,
    /// up to that arrival, and is one path, which keeps its structural sharing, its memos and
    /// its trace through every arrival.
    ///
    /// A state's subtree under a count rests on the arrivals its path passed, so the state-set
    /// merges compare them: a state merges only into a state of the same count, and a leaf only
    /// into a leaf whose path passed as many arrivals before its own halt. With a count of 1
    /// every state and every leaf has passed none, so the count changes nothing there.
    ///
    /// An in-process execution may add a stop condition ([`execute_with_stop_condition`],
    /// `stop_condition`): then the count counts the arrivals where the condition holds of the
    /// arrival's stop state, and every other arrival is taken as any other step.
    pub stop_count: NonZeroU64,
    pub step_timeout: Option<Duration>,
    pub moving_average_timeout: bool,
    /// Treat the current configuration and its partial subterms as defined while matching rules.
    pub assume_initial_defined: bool,
    /// How the result reads its leaves.
    ///
    /// `StateSet` (the default) is a disjunction of configurations: a final configuration equal to
    /// an earlier one merges into the first earlier leaf that stands for it (a leaf of a stop that
    /// ended the run is never merged, and a terminal-rule leaf merges only with stuck and
    /// terminal-rule leaves), which carries the diagnostics of every leaf merged into it. `PathSet`
    /// keeps one leaf per explored path, so paths that converge on one configuration keep their own
    /// trace, branch identity, and observations. A `StateSet` run that explores every branch also
    /// expands each distinct state of a depth once: a state equal at its depth to one whose
    /// expansion completed, with the same effects, console and console availability and no
    /// diagnostic the other's path lacks (path facts aside, whose marks and records go to
    /// [`ExecutionResult::implementation_chosen_values`] and
    /// [`ExecutionResult::contradicted_claims`]), is merged into it, so converging paths cost the distinct
    /// states; exploration stays depth-first, and the leaves are those of the unmerged run but for
    /// the duplicates of `Trivial` and `Vacuous` leaves in a merged subtree. Such a run's
    /// `max_breadth` bounds the pending states of the merged exploration, so where the unmerged run
    /// exceeds the bound the merged run reaches it later or not at all, and its frontier can lie
    /// deeper, so a state the unmerged run ends as `BreadthBound` can be missing from the result. `ExecutionMode::Any`
    /// gives each configuration the successors of the first rule, in priority then definition
    /// order, that gives it a defined result (and a symbolic remainder where none applies), keeping
    /// that rule's right-hand-side alternatives, so it can yield several leaves; the two readings
    /// coincide only when no two leaves share a configuration.
    pub result_modality: ResultModality,
    /// Retain the full path trace in each result leaf. Callers that only consume the final
    /// configuration can discard previous entries while keeping the latest rewrite for halts.
    pub retain_trace: bool,
    /// Further names of the request: the spellings of its patterns as the caller received them
    /// (`RequestNames::of_received`), which unfolding their aliases may have dropped from the
    /// internalized patterns, and of its patterns other than the initial ones, such as a target
    /// the caller matches the results against. The execution mints no name spelled like one of
    /// them, nor like a variable of the initial patterns (`fresh::FreshCounter`).
    pub request_names: RequestNames,
    /// Whether the run is an execution of a program (`Execution`), which lists the items of
    /// `keys_list`, `values` and `Set2List` in k-rust's documented order, or a request whose
    /// results may decide a proof (`Proof`, the default), which leaves such a listing of two or
    /// more items unevaluated, as a defined value the definition does not determine
    /// ([`crate::evaluation`]). Every evaluation of the run sees it, the conditions of rules and
    /// equations included. A caller that runs a program sets `Execution`; the states of a
    /// `Proof` run are the ones a prover may read.
    pub evaluation: EvaluationMode,
    /// Collect the run's coverage: the rules and equations it applied, and those whose condition
    /// it began to decide for a matched instance, reported as [`ExecutionResult::coverage`]
    /// ([`crate::coverage::RunCoverage`] states the contract). Off by default; collecting
    /// changes nothing else in the result. The collection opens after the definition has been
    /// selected and covers seeding, exploration and final leaf selection, whatever the result
    /// modality, so the sets include what was applied on paths whose leaves a state-set merge
    /// drops.
    pub collect_coverage: bool,
    /// With [`Self::collect_coverage`], also collect the offered level
    /// ([`crate::coverage::RunCoverage::offered`]): the axioms whose left-hand side matched a
    /// subject the run selected them as candidates for, tried there or not. Off by default;
    /// ignored without `collect_coverage`. A candidate a site never tried costs one isolated
    /// match of its left-hand side (`Counter::CoverageOfferMatches`) at every visit of the site
    /// while it has not matched, so the cost grows with the visits times the skipped
    /// candidates; asking changes nothing else in the result.
    pub collect_offered: bool,
    /// With [`Self::collect_coverage`], also report how many times the run applied each axiom
    /// of `applied` ([`crate::coverage::RunCoverage::applied_counts`]). Off by default; ignored
    /// without `collect_coverage`. The collection counts at no cost beyond the set's, so asking
    /// costs only the result's map and changes nothing else in the result.
    pub collect_counts: bool,
    /// With [`Self::collect_coverage`], also record the condition entries of the rewrite rules it
    /// names ([`crate::coverage::RunCoverage::conditions`]): for each entry into a named rule's
    /// `requires` for a matched instance, the bindings of the variables the condition reads, the
    /// condition with every node's truth and its atoms' operands evaluated under the instance, and
    /// the attempt's verdict, up to the collection's caps
    /// ([`crate::coverage::ConditionCollection`]). Off by default (`None`); ignored without
    /// `collect_coverage`. Each new entry of a named rule costs about one more evaluation of the
    /// condition, isolated, without a solver, off the run's clock (the step deadline is not
    /// charged with it) and bounded by its own budget of polls; an entry equal to one recorded
    /// costs a lookup, and a run that names no rule entered pays nothing. Recording changes
    /// nothing else in the result, also under a step timeout.
    pub collect_conditions: Option<crate::coverage::ConditionCollection>,
    /// With [`Self::collect_coverage`], also collect the guard outcomes of the rules and equations
    /// it names ([`crate::coverage::RunCoverage::guards`]): for each node of a named axiom's
    /// written `requires`, the outcomes it took on the entries where it was reached, the entries'
    /// guard outcomes and their valuation combinations, within the collection's bounds
    /// ([`crate::coverage::GuardCollection`]). Off by default (`None`); ignored without
    /// `collect_coverage`. Each distinct entry the bounded cache does not recognize costs one
    /// more evaluation of the condition, isolated, without a solver, off the run's clock and
    /// bounded by its own budget of polls. Collecting changes nothing else in the result.
    pub collect_guards: Option<crate::coverage::GuardCollection>,
    /// With [`Self::collect_coverage`], also collect the bindings of fired instances
    /// ([`crate::coverage::RunCoverage::bindings`]): per axiom, the symbols the collection names
    /// that were the head of an operand of a committed rewrite step or of a term equation's
    /// instance that gave a result, and the values of the template binders it selects, capped
    /// ([`crate::coverage::BindingCollection`]), and, under a collection with a depth `D` above 1,
    /// the syntax paths of length up to `D` they touched. Off by default (`None`); ignored without
    /// `collect_coverage`. It evaluates nothing: each fired instance costs one pass over the
    /// substitution its match produced, and with a depth a walk of its axiom's text and of each
    /// read value to `D - 1` positions below its root. Collecting changes nothing else in the
    /// result.
    pub collect_bindings: Option<crate::coverage::BindingCollection>,
    /// With [`Self::collect_coverage`], also collect agreement pruning's telemetry
    /// ([`crate::coverage::RunCoverage::tie_matched`],
    /// [`crate::coverage::RunCoverage::definedness_trusted`]): what the run consulted only
    /// speculatively and which definedness claims it relied on. Off by default; ignored without
    /// `collect_coverage`. Off, the run is the run that existed before the telemetry did: no
    /// stored verdict is withheld for want of it and no speculative check is collected.
    pub collect_prune_telemetry: bool,
    /// The most states the run may visit across all its paths (`None`, the default: no bound).
    ///
    /// A state is visited when the run takes it from its worklist, whatever becomes of it, so an
    /// initial state taken from the worklist, a state that ends as a leaf and a state that
    /// reaches a configuration another path reached each count once; the count is
    /// [`ExecutionResult::work`]. The run takes states in a fixed order, so it stops at the same
    /// state, with the same leaves finished before it, wherever its result is the same: within
    /// the execution determinism contract and its exclusions (docs/compatibility.md,
    /// "Determinism and concurrency", "Execute"), which leave out, among others, in a build with
    /// Z3, a run whose result reports a nonzero [`ExecutionResult::smt_unknowns`]. When a state
    /// remains after `max_work` states, that state becomes the one [`HaltReason::WorkBound`]
    /// leaf, the last of the result, and the other pending states are dropped unexplored; a
    /// budget at least the unbounded run's count leaves every leaf's configuration, halt and
    /// order, the counts and the result's lists unchanged, and its only change is that every
    /// leaf's diagnostics gain the run's path facts (below); a budget of 0 makes the first
    /// initial state, as given, that leaf.
    ///
    /// The budget bounds the states, the leaves and the worklist; it does not bound the work of
    /// one state's step (a ground function evaluation runs to its value), the size of values, or
    /// the length of traces. Under `StateSet` a leaf finished before the stop carries the
    /// diagnostics of the paths merged into it before the stop only, so they may differ from the
    /// same leaf's in a run with a larger budget. In a run with `max_work` or `max_breadth` set,
    /// every leaf carries every path fact the run noted so far (each mark of
    /// [`ExecutionResult::implementation_chosen_values`] and each record of
    /// [`ExecutionResult::contradicted_claims`] the run observed), since whether a bound fires
    /// rests on the exploration of every path, in every model.
    ///
    /// Every leaf finished before the [`HaltReason::WorkBound`] leaf is a leaf of every run of the
    /// same request with a larger budget or none, at the same position: the result without its
    /// `WorkBound` leaf is a prefix of theirs. Under `PathSet` the leaf is the same in every
    /// field but its path facts, which are among the larger run's; under `StateSet` it is the
    /// same in every field but its diagnostics, which are among the larger run's (a later path
    /// merged into it adds its own). This holds within the determinism contract above
    /// (docs/compatibility.md, "Work budget").
    pub max_work: Option<u64>,
    /// The most polls the run may count (`None`, the default: no bound), the unit
    /// [`ExecutionResult::polls`] reports: the backend's interruption point (`stop::check`),
    /// taken at every round of the simplifier, at every phase of a state's step and inside the
    /// hook loops, with every walk over a term the simplifier charges counted by its nodes in
    /// its place, and each solver query counted once (`stop::counting_run_polls`).
    ///
    /// Unlike [`Self::max_work`] it bounds the work inside a step too: a ground function
    /// evaluation whose equation applies itself forever, a growing descent and a hook loop all
    /// poll. The poll that finds the count at the bound raises [`StopCause::PollBound`] in the
    /// work that made it, which ends the run as a cancellation does: the state being expanded
    /// becomes a [`HaltReason::Stopped`] leaf with that cause, the state as it stood when the
    /// stop was observed, the last leaf of the result, and the other pending states are dropped
    /// unexplored. It is no fault of the host: [`ExecutionResult::stopped`] stays `None`, and
    /// [`Self::discard_stopped`] keeps the leaves. The leaf's configuration is no result; the
    /// result is incomplete.
    ///
    /// The count, and so the point where the bound stops the run, is a function of the request
    /// and the definition wherever the result is (docs/compatibility.md, "Poll budget"): the
    /// same on a fresh backend and on one that served other requests first, with or without
    /// coverage, a state match, a probe, a stop condition or an observer, whose work is off the
    /// run's count.
    pub max_polls: Option<u64>,
    /// Build no result after a stop that ends the run (a cancellation, a failed solver prelude),
    /// for a caller that will not read a stopped run's leaves (`false`, the default: the leaves
    /// finished before the stop are returned, with the stopped state's leaf).
    ///
    /// When it is set, a run that such a stop ended returns no leaves and does no final merge,
    /// with the cause in [`ExecutionResult::stopped`]; and every pass after the exploration that
    /// builds or compares leaves (draining the frontier at the breadth bound, the state-set final
    /// merge) polls for a stop once per state or leaf, so a cancellation that arrives during it
    /// ends it the same way. Without it nothing polls there.
    pub discard_stopped: bool,
    /// Match every state the run reaches against a target pattern, and report the verdicts'
    /// summary as [`ExecutionResult::state_matches`] (`None`, the default: nothing is matched
    /// and the result has no summary). The states matched, the verdicts, what makes a reach
    /// clean, and the isolation that leaves every other field of the result unchanged are
    /// stated in `state_match`'s module documentation. Matching stops after the first clean
    /// reach; the run never stops for a match. It costs one match per state matched (two when
    /// [`StateMatchOptions::proof_agreement`] is set), off the run's clock, and holds at most a
    /// few matched states.
    pub match_states: Option<StateMatchOptions>,
    /// Additional target patterns matched against every reached state alongside
    /// [`Self::match_states`], each isolated in its own `StateMatcher` and reported in order in
    /// [`ExecutionResult::extra_state_matches`]; empty by default. None may carry a chain.
    pub extra_match_states: Vec<StateMatchOptions>,
    /// With [`Self::collect_coverage`], also report
    /// [`crate::coverage::RunCoverage::committed`]: the rewrite rules whose successor the run
    /// committed to (off by default; ignored without `collect_coverage`). Asking costs one set
    /// insert per normalized successor and changes nothing else in the result.
    pub collect_committed: bool,
    /// With [`Self::collect_coverage`], also report [`crate::coverage::RunCoverage::windows`]:
    /// every sequence of at most `d` rewrite rules some path committed to as consecutive steps
    /// (`None`, the default: no windows; ignored without `collect_coverage`). Each path carries
    /// its last `d - 1` committed steps; under `state-set`, the merge table also keeps, for each
    /// state it records, the rule sequences shorter than `d` that start there, so that a merged
    /// arrival takes the windows that go on into the recorded state's subtree (the cost is stated
    /// in `coverage::windows`). Asking changes nothing else in the result.
    pub collect_windows: Option<std::num::NonZeroUsize>,
    /// The machine-integer literals of the request whose width cannot hold them
    /// (mint-literal-out-of-range), as written (`definition::Admitted::for_execution`): every
    /// path reads them, so in default mode each initial state, and every leaf after it, records
    /// the reading `residue`, and in strict mode each initial state stops, taking no reading of
    /// them ([`ExecutionLeaf::readings`]; empty by default).
    pub request_literals: Vec<std::sync::Arc<str>>,
    /// The readings of KCore's registry the initial states' own content rests on, each a reading
    /// under which the start is what it is and under another of whose parameter it is not: a
    /// kompiled definition's admitted start writes its `<generatedCounter>` content under
    /// `start-counter`'s `initializer-value` (k-rust's `AdmittedStart::content_readings`). Every
    /// path starts from that content, so in default mode each initial state, and every leaf after
    /// it, records the reading, and in strict mode each initial state stops at
    /// `open(<parameter>)`, taking no reading of it, unless [`Self::named_readings`] grants it
    /// (`open_point::unread_start_reading`; empty by default, as for a request's own pattern,
    /// whose content is as written).
    pub start_readings: Vec<crate::open_point::ParameterReading>,
    /// The rules whose steps an in-process probe observes, on their before or after side
    /// (`probe`, [`execute_with_probe`]); none by default. Without a probe nothing is asked and
    /// the selection changes nothing.
    pub probe_rules: ProbeRules,
    /// How the run reads the parameters of KCore's registry (`crate::open_point`):
    /// [`ReadingMode::Default`](crate::open_point::ReadingMode::Default), the default, steps on
    /// a decided parameter's default or policy pick and records it on each leaf whose path took
    /// it ([`ExecutionLeaf::readings`]); `Strict` stops at such a step, taking no reading of it
    /// (the `open(<parameter>)` halt). The
    /// load of the definition reads no mode.
    pub reading_mode: crate::open_point::ReadingMode,
    /// The named readings the run runs under (`crate::open_point::NamedReadings`), as
    /// `crate::search::SearchOptions::named_readings` says: at a point they name the run takes
    /// their reading, in either mode, and every leaf records them whole. A strict run under a
    /// named reading of a start reading ([`Self::start_readings`]) takes it at its start and
    /// steps on. Empty by default.
    pub named_readings: crate::open_point::NamedReadings,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutionMode {
    All,
    Any,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutionBranchMode {
    StopAtBranch,
    ExploreAll,
}

impl Default for ExecutionOptions {
    fn default() -> Self {
        Self {
            max_depth: u64::MAX,
            max_breadth: None,
            max_simplification_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            mode: ExecutionMode::All,
            branch_mode: ExecutionBranchMode::ExploreAll,
            cut_point_rules: BTreeSet::new(),
            terminal_rules: BTreeSet::new(),
            stop_count: NonZeroU64::MIN,
            step_timeout: None,
            moving_average_timeout: false,
            assume_initial_defined: false,
            result_modality: ResultModality::StateSet,
            retain_trace: true,
            request_names: RequestNames::default(),
            evaluation: EvaluationMode::Proof,
            collect_coverage: false,
            collect_offered: false,
            collect_counts: false,
            collect_conditions: None,
            collect_guards: None,
            collect_bindings: None,
            collect_prune_telemetry: false,
            max_work: None,
            max_polls: None,
            discard_stopped: false,
            match_states: None,
            extra_match_states: Vec::new(),
            collect_committed: false,
            collect_windows: None,
            request_literals: Vec::new(),
            start_readings: Vec::new(),
            probe_rules: ProbeRules::default(),
            reading_mode: crate::open_point::ReadingMode::Default,
            named_readings: crate::open_point::NamedReadings::default(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TraceEntry {
    pub depth: u64,
    pub kind: TraceKind,
    pub label: Option<String>,
    pub unique_id: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceKind {
    Simplification,
    Rewrite,
    Claim,
    Remainder,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HaltReason {
    /// The state's step, or the request, stopped before the step produced its answer: the leaf
    /// is the state as it stood when the stop was observed. `Cancelled`, `PollBound` (the run's
    /// [`ExecutionOptions::max_polls`]) and `SolverPrelude` end the execution; `Deadline` and
    /// `StackExhausted` end this state only.
    Stopped(StopCause),
    /// No sort-correct ground substitution satisfying the leaf pattern's constraints gives
    /// its term a rewrite successor. The set of satisfying instances may be empty.
    Stuck,
    /// An undefined step: under the leaf pattern's constraints, some rule applies to every
    /// instance (it matches, its `requires` holds, and it blocks the lower priorities), and no
    /// instance has a defined successor. `ExecutionMode::Any` offers such instances to every
    /// later application group of the rule and every later rule of the same priority, so there
    /// too no rule of that priority gives an instance a defined successor.
    /// `rule_id` names the rule when one application is responsible. The set of satisfying
    /// instances may be empty.
    Trivial {
        /// Semantic depth after the rule that produced the empty successor.
        depth: u64,
        rule_id: Option<String>,
        label: Option<String>,
        obligation: Predicate,
        /// Set when the undefined result comes from an equation of a `total` symbol that
        /// reduced an application of it to bottom ([`ContradictedTotal`]). A diagnostic about
        /// the definition only: the leaf is the same with or without it.
        contradicted_total: Option<Box<ContradictedTotal>>,
    },
    /// A state with no instance: its constraints were shown `\bottom`. A step's successor that
    /// normalizes to `\bottom`, however that is found, denotes no state and is no successor: it
    /// is the step's `Trivial` leaf, or no leaf where another candidate of the step takes its
    /// instances. So a `Vacuous` leaf is an initial configuration with no instance, a state no
    /// step's candidate built (a remainder), or the successor of a step whose pre-step
    /// configuration itself has no instance, which only the step exposed: one leaf for the
    /// step, which names no rule, since nothing applied to an instance.
    Vacuous {
        /// Semantic depth at which the path constraint became false.
        depth: u64,
        rule_id: Option<String>,
        label: Option<String>,
        constraint: Predicate,
        /// As for `Trivial`: set when the constraint became false because an equation of a
        /// `total` symbol reduced an application of it to bottom.
        contradicted_total: Option<Box<ContradictedTotal>>,
    },
    /// The step branches where the request stops at branches (`ExecutionBranchMode::StopAtBranch`):
    /// the leaf is the state at the branch point, with the step's candidates in `branches` and
    /// its undecided remainder in `remainder`. The leaf reports that state as reached, each
    /// element of its pattern claimed a reached state, which rests on the count the path to it
    /// owes (`step::ask_owed_count`), so it is an end. `open` is the open point a strict run
    /// stopped that claim at, as for [`Self::TerminalRule`]: the leaf is still the stop the
    /// request asked for, carrying the point (ruling a8, 2026-12-02). `None` where the claim owes
    /// nothing or a reading answered it. The remainder is boxed: it is the variant's bulk, and
    /// every other halt reason would otherwise be as large.
    Branch {
        branches: Vec<AppliedRule>,
        remainder: Option<Box<RemainderBranch>>,
        open: Option<IndeterminateReason>,
    },
    /// The path arrived at a cut-point rule the request selected: the leaf is the state the rule
    /// applies to, where the user asked the path to stop, with the rule's proposed successor in
    /// `next_states`. It is the user's stop whatever the state's claim rests on. The leaf
    /// reports that state as reached: each element of its pattern is claimed a reached state,
    /// which rests on the count the path to it owes (`step::ask_owed_count`), so it is an end.
    /// `open` is the open point a strict run stopped that claim at, as for
    /// [`Self::TerminalRule`]: the leaf is still the state the user's stop made, carrying the
    /// point (ruling a8, 2026-12-02). `None` where the claim owes nothing or a reading answered
    /// it.
    CutPointRule {
        rule: String,
        next_states: Vec<AppliedRule>,
        open: Option<IndeterminateReason>,
    },
    /// The path arrived at a terminal rule the request selected: the leaf is the normalized
    /// successor of the rule's step, where the user asked the path to stop. It is the user's stop
    /// whatever the state's claim rests on. `open` is the open point a strict run stopped that
    /// claim at (each element of the state's pattern is a reached state, which rests on the count
    /// the path owes: `step::ask_owed_count`), as for [`Self::DepthBound`]: the leaf is still the
    /// state the user's stop made, carrying the point (ruling a8, 2026-12-02). `None` where the
    /// claim owes nothing or a reading answered it.
    TerminalRule {
        rule: String,
        open: Option<IndeterminateReason>,
    },
    /// The path's arrival at a stop of `rule` where the stop condition was left undecided
    /// (`stop_condition`, [`StopDecision::Undecided`]): continuing would run past a possible
    /// stop, and stopping would claim an event that was not shown, so the path ends here. The
    /// leaf is the arrival's stop state: the state before a cut-point rule's step, the
    /// normalized successor of a terminal rule's. Only an execution asked with a stop condition
    /// has it; it is no result of the run and never merged with another leaf.
    StopUndecided {
        rule: String,
        reason: String,
    },
    /// An in-process probe answered that the run differs at a point of `rule` on `side`
    /// (`probe`, [`ProbeDecision::Differs`]), with `reason`: the request ended there. The leaf
    /// is the point's observed state: the state before the step for a before point, the
    /// normalized successor for an after point. Where the probe answered at a return of the path
    /// to an earlier state (`probe`, "Cycles", [`Probe::cycled`]), `rule` is the rule whose step
    /// reached the state, by its label or else its `UNIQUE_ID`, `side` is after, and the leaf is
    /// that state. It is no end of the system, only a request with a probe has it, and it is never
    /// merged with another leaf. It is an end of the run all the same: the leaf reports its state
    /// as reached, each element of its pattern claimed a reached state, which rests on the count
    /// the path to it owes (`step::ask_owed_count`). `open` is the open point a strict run stopped
    /// that claim at, as for [`Self::TerminalRule`]: the leaf is still the stop the probe's answer
    /// made, carrying the point (ruling a8, 2026-12-02). `None` where the claim owes nothing or a
    /// reading answered it.
    ProbeDifference {
        rule: String,
        side: StopSide,
        reason: String,
        open: Option<IndeterminateReason>,
    },
    /// An in-process probe answered that it needs nothing more of the path at a point of `rule`
    /// on `side` (`probe`, [`ProbeDecision::Done`]): the path ended there. The leaf is the
    /// point's observed state, or the state of a return, as for [`Self::ProbeDifference`]. It is
    /// no end of the system, only a request with a probe has it, and it is never merged with
    /// another leaf. Its state's claim, and `open`, are as for [`Self::ProbeDifference`].
    ProbeDone {
        rule: String,
        side: StopSide,
        open: Option<IndeterminateReason>,
    },
    /// The halt of a mark (`probe`, [`ProbeDecision::Latch`], [`ProbeMark`]): an in-process probe
    /// latched a difference at a point of `rule` on `side`, with `reason`, and the path went on.
    /// The mark's leaf is the leaf a [`ProbeDecision::Differs`] answer would have made there,
    /// with this halt in place of [`Self::ProbeDifference`]. It is never a leaf of the run: only
    /// a mark has it ([`ExecutionResult::marks`]). The mark reports its state as reached, as that
    /// leaf does, so it is an end site of the claim that each element of its pattern is a reached
    /// state (ruling T400-END (C): a probe's Latch is an end site, a8 2026-12-03): `open` is the
    /// open point a strict run stopped that claim at, as for [`Self::ProbeDifference`], while the
    /// path goes on. `None` where the claim owes nothing or a reading answered it.
    ProbeMark {
        rule: String,
        side: StopSide,
        reason: String,
        open: Option<IndeterminateReason>,
    },
    /// The path reached the depth bound the request asked for: the leaf is the state there, not
    /// stepped. It is the user's limit whatever the state's claim rests on. `open` is the open
    /// point a strict run stopped that claim at (each element of the state's pattern is a reached
    /// state, which rests on the count the path owes: `step::ask_owed_count`), taking no reading
    /// of it: the state is still the one the bound stopped at, and the leaf carries the point so
    /// that a reader of the state learns its claim is open there. `None` where the claim owes
    /// nothing or a reading answered it.
    DepthBound {
        open: Option<IndeterminateReason>,
    },
    BreadthBound,
    /// The request's `ExecutionOptions::max_work` was reached before this state was visited: the
    /// leaf's pattern is the state where exploration stopped, as it was taken from the worklist,
    /// unexpanded and unnormalised. It is no result: its term may be unnormalised and its
    /// constraints unsatisfiable. The states still pending were not explored, so the result is
    /// incomplete; the leaf is the last of the result and never merged with another.
    WorkBound,
    Indeterminate(IndeterminateReason),
    Simplification(SimplificationError),
}

/// The result of a step on `pattern` that no rule rewrites: `Stuck`, except that a pattern
/// carrying an application whose value the backend does not compute halts with the
/// unsupported-hook error that names it (`simplify::refuse_uncomputed_applications`).
///
/// No rule's applicability depended on that value (a match or condition over it is refused when
/// the rule is attempted), so the pattern is stuck whatever the value is; but a run that ends
/// there would report a final configuration holding a value the backend did not compute, which
/// reads as the semantics' answer. The error says instead that the backend could not finish it.
pub(crate) fn stuck(definition: &BackendDefinition, pattern: &Pattern) -> Stoppable<RewriteResult> {
    Ok(
        match refuse_uncomputed_applications(definition, Some(&pattern.term), &pattern.constraints)?
        {
            Ok(()) => RewriteResult::Stuck(pattern.clone()),
            Err(error) => RewriteResult::Simplification {
                pattern: pattern.clone(),
                error,
            },
        },
    )
}

fn false_constraint(pattern: &Pattern) -> Predicate {
    refuted_constraint(&pattern.constraints)
}

/// Constraints shown to have no instance, as the one predicate an undefined step names (`False`
/// for none).
fn refuted_constraint(constraints: &[Predicate]) -> Predicate {
    match constraints {
        [] => Predicate::False,
        [constraint] => constraint.clone(),
        constraints => Predicate::And(constraints.to_vec().into()),
    }
}

fn trivial_halt(depth: u64, pattern: &Pattern) -> HaltReason {
    HaltReason::Trivial {
        depth,
        rule_id: None,
        label: None,
        obligation: false_constraint(pattern),
        contradicted_total: None,
    }
}

fn applied_trivial_halt(depth: u64, application: &TrivialApplication) -> HaltReason {
    HaltReason::Trivial {
        depth,
        rule_id: Some(application.rule_id.clone()),
        label: application.label.clone(),
        obligation: application.obligation.clone(),
        contradicted_total: application.contradicted_total.clone(),
    }
}

/// The `Vacuous` halt of a state at `depth` whose constraints are false, naming `applied`, the
/// latest rewrite entry of its path, as the rule that produced it.
fn vacuous_halt(
    depth: u64,
    pattern: &Pattern,
    applied: Option<&TraceEntry>,
    contradicted_total: Option<Box<ContradictedTotal>>,
) -> HaltReason {
    HaltReason::Vacuous {
        depth,
        rule_id: applied.map(|entry| entry.unique_id.clone()),
        label: applied.and_then(|entry| entry.label.clone()),
        constraint: false_constraint(pattern),
        contradicted_total,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
/// One explored path's final constrained pattern.
///
/// Its predicate implies the definedness of every partial term that a `requires`, `ensures`,
/// right-hand side, or simplified state relied on along that path, with or without a solver,
/// subject to any initial-state definedness assumption.
/// Builtin hooks are strict in all arguments, and rule and equation conditions state the
/// definedness of their Boolean terms when instantiated.
/// This guarantee uses the definition's `total`, `functional`, and `preserves-definedness`
/// attributes as axioms; a partial function declared total is outside the contract.
pub struct ExecutionLeaf {
    pub pattern: Pattern,
    pub depth: u64,
    pub trace: Vec<TraceEntry>,
    /// Stable semantic path prefix when observation was enabled, independent of its rule filter.
    /// Unobserved execution leaves this empty; an empty allowlist retains every identity.
    pub branch: Vec<TransitionId>,
    /// Ordered structured events retained for this branch: transition events name the elements
    /// of `branch` in order, and evaluation events are anchored between them.
    pub observations: Vec<ObservationEvent>,
    /// Ordered effects committed by this branch.
    pub effects: Vec<BuiltinEffect>,
    /// Buffered console state retained by this branch.
    pub io: ExecutionIoState,
    pub halt_reason: HaltReason,
    /// The backend diagnostics of the work this leaf's path went through, in the order the path
    /// first met them, each distinct diagnostic once.
    ///
    /// A leaf of a `StateSet` result into which leaves of other paths with the same configuration
    /// were merged also carries their diagnostics: its own first, then each new one in the order
    /// the merged leaves were met. Such a list may name work that is not on the leaf's own trace,
    /// and the result is free of diagnostics exactly when the `PathSet` result of the same
    /// request is. A merged diagnostic names variables as the path that met it named them, so a
    /// variable the request does not name may not occur in this leaf's state (it is never one of
    /// the leaf's own variables), and diagnostics equal up to such names are each listed.
    ///
    /// A non-empty list means the leaf's pattern may not be the normal form a larger budget
    /// would reach, or that a condition or predicate was left undecided on the path: the
    /// configuration is equivalent to the one reached, but not known normalized and its
    /// constraints not known refuted. A `Branch` or `CutPointRule` leaf is the parent state: the
    /// candidates it reports carry their own diagnostics (`AppliedRule::diagnostics`,
    /// `RemainderBranch::diagnostics`). A `RuleConditionUnsimplified` qualifies an earlier
    /// `SimplificationBudgetExhausted` over `Predicates` with the same limit. A caller collecting
    /// with `diagnostic::collect` around the execution still receives every diagnostic.
    pub diagnostics: Vec<BackendDiagnostic>,
    /// The arrivals at a stop this leaf's path counted ([`ExecutionOptions::stop_count`]): the
    /// arrival it ends at included, for a `CutPointRule` or `TerminalRule` leaf, whose count is
    /// then `stop_count`; 0 on a run without stop rules. Under a stop condition
    /// (`stop_condition`) it counts the stop events, the arrivals where the condition held.
    pub stops: u64,
    /// The arrivals at a stop this leaf's path passed, whatever a stop condition answered there
    /// (`stop_condition`); equal to [`Self::stops`] on a run without a stop condition.
    pub arrivals: u64,
}

impl ExecutionLeaf {
    /// The readings of open parameters the steps of this leaf's path took (default mode,
    /// `crate::open_point`), in the attempts of every rule each step tried, those that gave no
    /// successor or gave another one included, since the step's successor set rests on each
    /// of them; sorted, each once: those its diagnostics record
    /// ([`BackendDiagnostic::ParameterReading`]), so a `StateSet` leaf lists those of every path
    /// merged into it. Empty where no step met an open parameter, and always in strict mode.
    pub fn readings(&self) -> Vec<crate::open_point::ParameterReading> {
        crate::diagnostic::parameter_readings(&self.diagnostics)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecutionResult {
    /// The reading of `leaves` selected by `ExecutionOptions::result_modality`.
    pub modality: ResultModality,
    pub leaves: Vec<ExecutionLeaf>,
    /// The committed transcript when final selection retained exactly one leaf.
    ///
    /// Multi-leaf executions expose one transcript on each `ExecutionLeaf` and leave this
    /// single-stream compatibility field empty.
    pub effects: Vec<BuiltinEffect>,
    /// Attempted transitions discarded before they could belong to a surviving branch.
    pub discarded: Vec<UncommittedObservation>,
    /// The run's coverage when [`ExecutionOptions::collect_coverage`] asked for it, `None`
    /// otherwise. A run that a stop or a bound cut short carries what it collected before it
    /// ended.
    pub coverage: Option<crate::coverage::RunCoverage>,
    /// The states the run visited across all its paths, the unit
    /// [`ExecutionOptions::max_work`] bounds; reported whether or not a budget was set.
    pub work: u64,
    /// The polls the run counted, the unit [`ExecutionOptions::max_polls`] bounds; reported
    /// whether or not a bound was set. A poll the bound refused is not counted, so a run the
    /// bound stopped counts at least the bound (more by the nodes of a walk charged on the
    /// poll before the refused one). It is a function of the request and the definition
    /// wherever the result is: the same on a fresh backend and on a reused one, and with or
    /// without the work that only describes the run (docs/compatibility.md, "Poll budget").
    pub polls: u64,
    /// The visited states whose rewrite step ran and answered, whatever the answer (successors, a
    /// branch or cut-point report, or a stuck, trivial, vacuous, indeterminate or
    /// simplification-failure verdict); at most [`ExecutionResult::work`]. The step's guards
    /// answer a state whose constraints are `\bottom` (vacuous) or that carries a surviving
    /// macro or alias (indeterminate) without matching a rule, and such a state is expanded too;
    /// so is a depth-0 state whose contradiction only the input substitution exposes, which is
    /// stepped from its unsimplified pattern. A visited state whose step does not run (the run
    /// ended it before the step, or it is a remainder, decided by its parent's step) or does not
    /// answer (a stop interrupted it) is not expanded, and the state a work budget stopped at is
    /// neither visited nor expanded. Reported whether or not a budget was set, and deterministic
    /// exactly where `work` is (docs/compatibility.md, "Work budget").
    pub expanded: u64,
    /// The stops for lack of native stack the run met in the states it explored (a state-set run
    /// skips a state equal to one of its depth already expanded, and the stops of its subtree):
    /// those that ended a state (a leaf halted
    /// with [`crate::stop::StopCause::StackExhausted`]) and those met while a result was only
    /// refined (normalising a leaf's state, simplifying a definedness condition, folding a
    /// hook, deciding an undefined instance), which a site dismisses, keeping the sound but less
    /// simplified result. Whether such a stop happens depends on the thread's stack, on
    /// `nesting::with_simplification_stack_budget`, and on the stack other threads of the process
    /// hold, so a run's result is a function of its inputs only when this is zero.
    pub stack_stops: usize,
    /// The undecided answers the solver delivered to the run's decisions: an `Unknown` from
    /// [`SmtSolver::is_sat`] or [`SmtSolver::check_predicates`] (a timeout, the
    /// solver's resource limit, or its incompleteness), and an `Unknown` model other than the one
    /// that reports an approximate translation, each counted once as the run received it, after
    /// the solver's retries. A run reads such an answer as an over-approximation, so another run
    /// of the same request in which the query was decided may give another result. A decided
    /// answer is a function of the query and the build, and the solver's cache holds only decided
    /// answers, so a run whose count is zero took every decision from a fact about its queries:
    /// within the execution determinism contract it gives one result on a fresh solver and on a
    /// reused one (docs/compatibility.md, "Determinism and concurrency"). A failure (`Err`: no
    /// solver in the build, a query that does not translate) and a stop are not counted, so a run
    /// without a solver counts zero. A state-set run does not ask the queries of a subtree it does
    /// not explore. An equation-condition verdict served within one outermost condition
    /// (`simplify::ConditionMemo`) asks no query: the memo keeps no verdict whose decision received
    /// an undecided answer, except in the solver's clock-free mode
    /// (`SmtSolver::undecided_answers_reproducible`), where such answers are a function of the
    /// query and a served verdict does not count its decision's answers again. The count is then
    /// smaller than the answers a decision at every meeting would receive, and zero exactly when
    /// that one is.
    pub smt_unknowns: usize,
    /// The cause of the stop that ended the run (a cancellation or a failed solver prelude), if
    /// one did; `None` when the run ended by itself, by a bound (its bound of polls included,
    /// whose stopped leaf names it) or by its work budget, unless,
    /// under [`ExecutionOptions::discard_stopped`], a pass after the exploration (the breadth
    /// drain or the state-set final merge) observed such a stop. Under `discard_stopped` a run
    /// with a cause here has no leaves.
    pub stopped: Option<StopCause>,
    /// Every distinct value the definition leaves open that the run read, in the order the run
    /// first noted it (`builtin::chosen_value`, `crate::path_facts`): those on the paths of its
    /// leaves (`BackendDiagnostic::ImplementationChosenValue`), and those of work that ended on
    /// no reported leaf, such as a candidate that vanished, a state a state-set merge absorbed,
    /// or a state whose successors were all absorbed. Empty exactly when no evaluation of the
    /// run took a value the definition leaves open: then every model of the definition that
    /// agrees with the request's inputs and k-rust's order of console effects gives the run the
    /// same leaves. An evaluation that only decided a definedness every model gives alike does
    /// not count.
    pub implementation_chosen_values: Vec<crate::builtin::ChosenValue>,
    /// Every distinct contradicted claim the run observed, in the order the run first noted it
    /// (`crate::path_facts::ContradictedClaim`), and those the load of its definition observed
    /// (`BackendDefinition::load_record`), first: those on the paths of its leaves
    /// (`BackendDiagnostic::ContradictedClaim`), and those of work that ended on no reported
    /// leaf (a candidate a defined sibling covered, a state a state-set merge absorbed). Empty
    /// when no evaluation of the run, and none of the load, reduced an application of a symbol
    /// declared `total` to defined arguments to bottom through one of its own equations. The
    /// list is complete for contradictions found by evaluation; a symbolic state trusts the
    /// claim, so it gives no evidence that a non-ground run rests on no false claim. Each record
    /// says who observed it (`ContradictedClaim::observed_in`); the load's are on no leaf, and a
    /// contradiction the load and the run both observed is listed once for each.
    pub contradicted_claims: Vec<crate::path_facts::ContradictedClaim>,
    /// Every distinct `Bytes` result the memory allowance refused (`crate::allowance`) in the
    /// run or in the load of its definition, in the order first met, whatever became of the work
    /// that met it: a refusal inside an attempt that was undone or passed over, which leaves no
    /// diagnostic, is listed too. When it is empty, every application of a hook the allowance
    /// bounds was computed, so the run gives the same result under every allowance of at least
    /// as many bytes (docs/compatibility.md, "Resource bounds").
    pub allowance_refusals: Vec<crate::path_facts::UnevaluatedHook>,
    /// Every distinct application the run, or the load of its definition, left unevaluated as an
    /// unsupported hook other than an allowance refusal, in the order first met, whatever became
    /// of the work that met it (the `UnsupportedHookUnevaluated` reports and the unsupported-hook
    /// failures, kept or dropped).
    pub unsupported_hooks: Vec<crate::path_facts::UnevaluatedHook>,
    /// Every distinct place where the run, or the load of its definition, used the strict
    /// definedness of an operand that a short-circuiting reading skips and did not find it
    /// defined ([`crate::path_facts::ShortCircuitReading`]), in first-observed order, whatever
    /// became of the work: a fact of the run only, on no leaf. The load's are the undefined
    /// readings it noted (`BackendDefinition::load_record`). When it is empty and the run
    /// completed, a reading that evaluates the deciding operand of `#if`, `andThenBool`,
    /// `orElseBool`, `andBool`, `orBool` and `impliesBool` and skips the operand after it once
    /// that operand decides gives the run the same states, leaves and lists as k-rust's strict
    /// reading (docs/compatibility.md, "Short-circuit readings").
    pub short_circuit_readings: Vec<crate::path_facts::ShortCircuitReading>,
    /// Each rule that [`ExecutionOptions::cut_point_rules`] or
    /// [`ExecutionOptions::terminal_rules`] selects and that the run went on past at a step where
    /// it was not its state's one successor, with the shallowest depth at which it did, in order
    /// of depth and then of name ([`PassedStop`]); one entry per rule, so the list is no longer
    /// than the selected rules. A stop rule stops the run only as its state's one successor, so a
    /// run that lists one went on past a step at which a system that ends at every step of a
    /// selected rule would end, and its leaves need not be that system's final configurations.
    /// Empty when the request selects no stop rule, and under
    /// [`ExecutionBranchMode::StopAtBranch`], where a step with several successors ends its path
    /// as a `Branch` leaf (docs/compatibility.md, "Passed stops").
    pub passed_stops: Vec<PassedStop>,
    /// The summary of the run's state matches when [`ExecutionOptions::match_states`] asked for
    /// them, `None` otherwise. A run that a stop, a bound or the work budget cut short reports
    /// the states it matched before it ended.
    pub state_matches: Option<StateMatches>,
    /// The summaries of the run's [`ExecutionOptions::extra_match_states`], in request order;
    /// empty when none were requested.
    pub extra_state_matches: Vec<StateMatches>,
    /// The marks the run's probe made, one per [`ProbeDecision::Latch`] answer, in the order of
    /// the answers (`probe`, "Marks"); empty for a run without a probe. A mark is never a leaf:
    /// its path went on, and [`Self::leaves`] holds where it ended.
    pub marks: Vec<ProbeMark>,
}

/// A selected stop rule the run went on past ([`ExecutionResult::passed_stops`]): at some step
/// the rule had a candidate that the step's normalization did not show undefined, and the step
/// had another successor (another such candidate or a remainder), so the run went on through
/// every successor.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PassedStop {
    /// The depth of the state of the shallowest such step.
    pub depth: u64,
    /// The name the request selected the rule by: its label or its `UNIQUE_ID`, as
    /// [`ExecutionOptions::cut_point_rules`] and [`ExecutionOptions::terminal_rules`] name it.
    pub rule: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InitialSimplificationStatus {
    simplified_to_bottom: bool,
}

impl InitialSimplificationStatus {
    /// Whether every nonempty input disjunct completed initial simplification as false.
    pub fn simplified_to_bottom(self) -> bool {
        self.simplified_to_bottom
    }
}

/// What a rewrite step knows of its subject's definedness.
#[derive(Clone, Copy, Debug)]
pub(crate) enum SubjectDefinedness<'a> {
    /// The caller assumes the subject defined: its `⌈t⌉` is known, and not stated, while the
    /// rules' conditions and the remainder they leave are decided
    /// (`ExecutionOptions::assume_initial_defined`).
    Assumed,
    /// Not assumed. The subject denotes its defined instances only, those where these decided
    /// obligations hold ([`initial_definedness`]); none are given when nothing beyond its
    /// constraints is decided. The rules of the first priority that applies see the subject as
    /// it is, and decide their conditions without these obligations. Every part of the step is
    /// restricted to the instances where they hold, since the others are no configuration to
    /// rewrite or to report: each applied successor carries them beside the obligations its own
    /// step states, and so does what the step leaves over (its remainder, the part offered to
    /// lower priorities or to the later rules of an `Any` step, a subject no rule applies to). A
    /// successor needs them because a subterm the step consumed by a recovery, rather than by a
    /// binding or a collection pattern whose definedness the step states, leaves no other trace
    /// of its definedness in the successor.
    Where(&'a [Predicate]),
}

impl<'a> SubjectDefinedness<'a> {
    pub(crate) const NOTHING_DECIDED: Self = Self::Where(&[]);

    pub(crate) const fn of_assumption(assumed: bool) -> Self {
        if assumed {
            Self::Assumed
        } else {
            Self::NOTHING_DECIDED
        }
    }

    pub(crate) const fn assumed(self) -> bool {
        matches!(self, Self::Assumed)
    }

    /// The obligations that restrict what the step produces and leaves over; none when assumed,
    /// since the rules then decide their conditions under the subject's whole definedness.
    pub(crate) const fn restriction(self) -> &'a [Predicate] {
        match self {
            Self::Assumed => &[],
            Self::Where(obligations) => obligations,
        }
    }
}

/// `pattern` restricted to the instances where `obligations` hold.
pub(crate) fn restricted_to(pattern: &Pattern, obligations: &[Predicate]) -> Pattern {
    let mut restricted = pattern.clone();
    extend_unique(&mut restricted.constraints, obligations.iter().cloned());
    restricted
}

/// Where the initial configuration of a run that does not assume it defined is defined
/// ([`initial_definedness`]).
pub(crate) enum InitialDefinedness {
    /// No instance satisfying the constraints is defined: the configuration denotes nothing.
    Undefined,
    /// The configuration is defined exactly on its instances where these obligations hold; none
    /// when its constraints establish its definedness.
    Where(Vec<Predicate>),
    /// Its definedness depends on an impure application in an operand a conditional never
    /// evaluates (`crate::deferred`): the unsupported-hook outcome. Also, where the solver does
    /// not decide whether an instance satisfying the constraints and the open obligations
    /// exists, the failure of their simplification or the refusal of a `\ceil` of an
    /// application the backend does not compute among them: that is why they are open.
    Unsupported(crate::simplify::SimplificationError),
}

/// The definedness of the initial configuration `t ∧ φ` of an execution or a search that does
/// not assume it defined.
///
/// A configuration pattern denotes its defined instances only, `⌈t⌉ ∧ t ∧ φ`: where a subterm
/// of `t` is undefined (a partial application outside its domain, a map whose keys coincide) the
/// application holding it is undefined too, and the instance is no configuration. Such an
/// instance has no successor, so no rule is stuck on it, and it is no result. The obligations
/// `⌈t⌉` are therefore decided under `φ` before the first step: refuted, the configuration has no
/// instance; otherwise the obligations left open restrict what its step produces and leaves
/// over ([`SubjectDefinedness::Where`]), so that no successor, remainder, lower priority or stuck
/// leaf is given the instances where they fail. A rule's own conditions are not obligations of `t`: an
/// instance on which a `requires` is undefined is a configuration all the same, and stays stuck
/// where no rule applies to it. A failed simplification states the obligations as `⌈t⌉` gives
/// them, which denote the same instances.
///
/// A point the run's scope stopped at in this work without raising it (an apartness of two keys
/// the walk did not take, so it stated their disequality; a simplification that left an
/// obligation undecided) is polled here ([`crate::open_point::polled`]): whether the start is
/// defined, and where, may differ between the parameter's readings, so the start stops there
/// (the `open(<parameter>)` halt, [`InitialDefinedness::Unsupported`] with
/// [`crate::simplify::SimplificationError::OpenPoint`] at the start's term), except where the
/// obligations are refuted, which holds in every reading. A raised open point is named as it was.
pub(crate) fn initial_definedness(
    definition: &BackendDefinition,
    pattern: &Pattern,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<InitialDefinedness> {
    let (definedness, stopped) = crate::open_point::polled(
        || initial_definedness_unpolled(definition, pattern, options, solver, None),
        |definedness| matches!(definedness, Ok(InitialDefinedness::Undefined)),
    );
    Ok(match (definedness?, stopped) {
        (
            raised @ InitialDefinedness::Unsupported(
                crate::simplify::SimplificationError::OpenPoint { .. },
            ),
            _,
        ) => raised,
        (_, Some(point)) => {
            InitialDefinedness::Unsupported(crate::simplify::SimplificationError::OpenPoint {
                points: point,
                term: pattern.term.clone(),
            })
        }
        (definedness, None) => definedness,
    })
}

/// [`initial_definedness`] for a caller that may withdraw a stop of the start's definedness at
/// the run's end (`search`'s deferred start stops): the definedness, with the point its work
/// stopped at where the caller may run on and decide at the end whether any result rests on it.
///
/// The decision only refutes: where it is not refuted, the start is run on the instances where
/// its obligations hold, and an instance where they fail denotes no configuration, in every
/// reading. So a stop is deferrable where the verdict is [`InitialDefinedness::Where`]: its
/// obligations, decided in work that read the stop as an undecided outcome, denote the start's
/// definedness in every reading.
///
/// Where the obligations' own simplification raised a point (c425's `\ceil` of `f()`, a8's
/// ruling of 2026-12-02 for the start's step), the obligations it left are not decided, and
/// carried into the start's step as its restriction they would be asked again there. They are
/// given apart instead (the third value), with the point and an empty restriction
/// (`InitialDefinedness::Where` of none): the start's step leaves them unasked, so none of its
/// choices (its matches, which rule applies, the rules' conditions) takes them as knowledge;
/// a rule whose match or condition rests on the undecided subterm asks the point itself and
/// stops there. The caller holds the point, and a result keeps the start's definedness only by
/// keeping its term (`search::DeferredStartStop`): an instance where the start denotes nothing
/// then has a result that denotes nothing, pointwise. Any other verdict that stopped is the
/// start's halt, as [`initial_definedness`] gives it, with no point returned.
pub(crate) fn initial_definedness_deferrable(
    definition: &BackendDefinition,
    pattern: &Pattern,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<(
    InitialDefinedness,
    Option<crate::open_point::OpenPoints>,
    Vec<Predicate>,
)> {
    let mut raised_open = Vec::new();
    let (definedness, stopped) = crate::open_point::polled(
        || {
            initial_definedness_unpolled(
                definition,
                pattern,
                options,
                solver,
                Some(&mut raised_open),
            )
        },
        |definedness| matches!(definedness, Ok(InitialDefinedness::Undefined)),
    );
    let definedness = definedness?;
    if !raised_open.is_empty() {
        let raised = match &definedness {
            InitialDefinedness::Unsupported(crate::simplify::SimplificationError::OpenPoint {
                points,
                ..
            }) => Some(*points),
            _ => None,
        };
        if let (false, Some(point)) = (
            matches!(definedness, InitialDefinedness::Undefined),
            stopped.or(raised),
        ) {
            return Ok((
                InitialDefinedness::Where(Vec::new()),
                Some(point),
                raised_open,
            ));
        }
    }
    Ok(match (definedness, stopped) {
        (
            raised @ InitialDefinedness::Unsupported(
                crate::simplify::SimplificationError::OpenPoint { .. },
            ),
            _,
        ) => (raised, None, Vec::new()),
        (definedness @ InitialDefinedness::Where(_), stopped) => (definedness, stopped, Vec::new()),
        (_, Some(points)) => (
            InitialDefinedness::Unsupported(crate::simplify::SimplificationError::OpenPoint {
                points,
                term: pattern.term.clone(),
            }),
            None,
            Vec::new(),
        ),
        (definedness, None) => (definedness, None, Vec::new()),
    })
}

/// [`initial_definedness`]'s work, unpolled. Where `raised_open` is given and the obligations'
/// simplification raised a point, the obligations it left open are written there
/// ([`initial_definedness_deferrable`]).
fn initial_definedness_unpolled(
    definition: &BackendDefinition,
    pattern: &Pattern,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    raised_open: Option<&mut Vec<Predicate>>,
) -> Stoppable<InitialDefinedness> {
    let obligations = match crate::definedness::ceil_term(definition, &pattern.term) {
        Ok(obligations) => obligations,
        Err(outcome) => return Ok(InitialDefinedness::Unsupported(outcome.into())),
    };
    let obligations = obligations
        .into_iter()
        .filter(|obligation| !pattern.constraints.contains(obligation))
        .collect::<Vec<_>>();
    if obligations.is_empty() {
        return Ok(InitialDefinedness::Where(obligations));
    }
    let open = match simplify_predicates_with_solver(
        definition,
        &obligations,
        &pattern.constraints,
        options,
        solver,
    )? {
        Ok(simplified) if predicates_truth(&simplified) == Truth::False => {
            return Ok(InitialDefinedness::Undefined);
        }
        Ok(simplified) => (
            simplified
                .into_iter()
                .filter(|obligation| {
                    obligation != &Predicate::True && !pattern.constraints.contains(obligation)
                })
                .collect::<Vec<_>>(),
            None,
        ),
        Err(failure) => (obligations, Some(failure)),
    };
    let (open, failure) = open;
    if open.is_empty() {
        return Ok(InitialDefinedness::Where(open));
    }
    if let (Some(raised_open), Some(crate::simplify::SimplificationError::OpenPoint { .. })) =
        (raised_open, &failure)
    {
        raised_open.clone_from(&open);
    }
    // The simplification decides each obligation alone; the solver decides them together under
    // `φ`. No instance where they all hold: the configuration has no instance. No instance where
    // one fails: `φ` establishes the definedness, so there is nothing to restrict or to name.
    let all_hold = match open.as_slice() {
        [obligation] => obligation.clone(),
        _ => Predicate::And(open.clone().into()),
    };
    let mut defined = pattern.constraints.clone();
    defined.extend(open.iter().cloned());
    match solver_refutation(solver, &defined)? {
        Refutation::Refuted => return Ok(InitialDefinedness::Undefined),
        Refutation::NotRefuted => {}
        // Whether a defined instance exists is not decided, so the configuration is neither read
        // as empty nor stepped as defined: it is stepped on its instances where the obligations
        // hold, carried as the condition of every answer it reaches (`Where(open)` below). With
        // no such instance each of those answers holds vacuously; the Vacuous leaf a refutation
        // would give is never claimed. Where the obligations' simplification failed, or an
        // obligation is the `\ceil` of an application the backend does not compute
        // (`refuse_uncomputed_applications`), that is why they are open, and it is the run's
        // halt instead.
        Refutation::Undecided(_) => {
            if let Some(failure) = failure {
                return Ok(InitialDefinedness::Unsupported(failure));
            }
            if let Err(refusal) =
                crate::simplify::refuse_uncomputed_applications(definition, None, &open)?
            {
                return Ok(InitialDefinedness::Unsupported(refusal));
            }
        }
    }
    let mut undefined = pattern.constraints.clone();
    undefined.push(Predicate::Not(Arc::new(all_hold)));
    match solver_refutation(solver, &undefined)? {
        // `φ` entails the obligations, so the configuration is defined on each of its instances
        // and the condition adds nothing, whether or not the first query was decided.
        Refutation::Refuted => Ok(InitialDefinedness::Where(Vec::new())),
        // Where `φ` already establishes the obligations, restricting the configuration to them
        // keeps exactly its instances, so the restriction stands whether or not the solver
        // decides that they fail somewhere.
        Refutation::NotRefuted | Refutation::Undecided(_) => Ok(InitialDefinedness::Where(open)),
    }
}

pub fn execute(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
) -> ExecutionResult {
    execute_with_solver(definition, initial, options, &NoSolver)
}

/// Execute one ordinary branch set with pre-buffered console input.
///
/// Console hooks are available only through this ordinary-execution entry point.
pub fn execute_with_io_state(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    io: ExecutionIoState,
) -> ExecutionResult {
    execute_using(
        definition,
        vec![initial],
        options,
        &NoSolver,
        Some(io),
        None,
        |_| {},
    )
    .0
}

pub fn execute_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
) -> ExecutionResult {
    execute_with_solver_and_observer(definition, initial, options, solver, |_| {})
}

/// Execute with branch-local structured transition observation enabled.
pub fn execute_observed(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    observation: &ObservationOptions,
) -> ExecutionResult {
    execute_observed_with_solver(definition, initial, options, &NoSolver, observation)
}

/// Execute with structured observation and the supplied SMT solver.
pub fn execute_observed_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observation: &ObservationOptions,
) -> ExecutionResult {
    execute_using(
        definition,
        vec![initial],
        options,
        solver,
        None,
        Some(observation),
        |_| {},
    )
    .0
}

pub fn execute_with_solver_and_observer(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observe: impl FnMut(&BuiltinEffect),
) -> ExecutionResult {
    execute_using(
        definition,
        vec![initial],
        options,
        solver,
        None,
        None,
        observe,
    )
    .0
}

pub fn execute_disjunction_with_solver_and_observer(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observe: impl FnMut(&BuiltinEffect),
) -> ExecutionResult {
    execute_using(definition, initial, options, solver, None, None, observe).0
}

/// Execute a disjunction and report the outcome of its initial simplification phase.
pub fn execute_disjunction_with_solver_and_observer_with_initial_status(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observe: impl FnMut(&BuiltinEffect),
) -> (ExecutionResult, InitialSimplificationStatus) {
    execute_using(definition, initial, options, solver, None, None, observe)
}

/// Execute an ordinary disjunction with pre-buffered console input and report initial
/// simplification status.
///
/// The caller remains responsible for selecting one retained transcript and delivering it to
/// host descriptors. Search and protocol callers use the context-free entry points above.
pub fn execute_disjunction_with_solver_and_io_state_and_observer_with_initial_status(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    io: ExecutionIoState,
    observe: impl FnMut(&BuiltinEffect),
) -> (ExecutionResult, InitialSimplificationStatus) {
    execute_using(
        definition,
        initial,
        options,
        solver,
        Some(io),
        None,
        observe,
    )
}

/// Execute with a stop condition asked at each arrival at a stop (`stop_condition`): a path
/// ends at its `stop_count`th arrival where `condition` holds. In-process only: the condition is
/// a callback, which no wire request carries.
///
/// # Errors
///
/// Returns the condition's refusal ([`StopConditionRefusal`]) when it refused at an arrival:
/// the stop criterion is undefined on this run, so the request has no result.
pub fn execute_with_stop_condition(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    condition: &mut dyn StopCondition,
) -> Result<ExecutionResult, StopConditionRefusal> {
    execute_in_process(
        definition,
        initial,
        options,
        solver,
        observation,
        InProcess {
            condition: Some(condition),
            reading: None,
            probe: None,
        },
    )
}

/// Execute with a probe asked at the points of the rules `options.probe_rules` selects
/// (`probe`), and with a stop condition where `condition` gives one, asked as
/// [`execute_with_stop_condition`] asks it. In-process only: the probe is a callback, which no
/// wire request carries. A probe that always continues leaves the result as it is without it.
///
/// # Errors
///
/// As [`execute_with_stop_condition`].
pub fn execute_with_probe<'a>(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    condition: Option<&'a mut dyn StopCondition>,
    probe: &'a mut dyn Probe,
) -> Result<ExecutionResult, StopConditionRefusal> {
    execute_in_process(
        definition,
        initial,
        options,
        solver,
        observation,
        InProcess {
            condition,
            reading: None,
            probe: Some(probe),
        },
    )
}

/// Execute with what an in-process caller adds ([`InProcess`]): a stop condition asked at each
/// arrival at a stop, as [`execute_with_stop_condition`] asks it, a reading of the
/// candidates of a stop rule's step, which decides whether the step is its state's one successor
/// (`stop_condition`, "Successors read by the caller"), and a probe asked at the points of the
/// rules `options.probe_rules` selects ([`execute_with_probe`]). Without any it runs as
/// [`execute_with_solver`] does, observed where `observation` asks.
///
/// # Errors
///
/// As [`execute_with_stop_condition`].
pub fn execute_in_process(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    in_process: InProcess<'_>,
) -> Result<ExecutionResult, StopConditionRefusal> {
    execute::execute_with_condition(
        definition,
        vec![initial],
        options,
        solver,
        observation,
        in_process,
    )
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum Truth {
    True,
    False,
    #[default]
    Unknown,
}

pub fn rewrite_step(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
) -> Stoppable<RewriteResult> {
    rewrite_step_with_solver(definition, pattern, fresh_counter, &NoSolver)
}

pub fn rewrite_step_with_solver(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    solver: &dyn SmtSolver,
) -> Stoppable<RewriteResult> {
    rewrite_step_with_options(
        definition,
        pattern,
        fresh_counter,
        SimplificationOptions::default(),
        solver,
    )
}

/// Apply rewrite rules sequentially, feeding each rule only the remainder left by earlier rules.
///
/// Each instance of the configuration takes the successors of at most one rule
/// (`ExecutionMode::Any`), chosen among the rules of the highest priority that applies to it:
/// the first of them, in the order rule selection lists that priority's rules, that gives it a
/// defined result. Rules of one priority are alternatives, so any of them is a valid choice and
/// that order is not part of the semantics. An instance to which the rules of that priority
/// apply only with undefined results has no successor, since a rule that applies blocks the
/// lower priorities whether or not its result is defined. A one-path reachability claim needs
/// some path to reach its target, so following one rule per instance is enough to establish it.
pub fn rewrite_step_sequential_with_solver(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    solver: &dyn SmtSolver,
) -> Stoppable<RewriteResult> {
    rewrite_step_with_mode(
        definition,
        pattern,
        fresh_counter,
        SimplificationOptions::default(),
        solver,
        ExecutionMode::Any,
        false,
    )
}

pub(crate) fn rewrite_step_with_options(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<RewriteResult> {
    rewrite_step_with_mode(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        ExecutionMode::All,
        false,
    )
}

/// [`rewrite_step_with_options`] on a subject defined where `defined_where` holds
/// ([`SubjectDefinedness::Where`]), reading a variable-free subject as one state when
/// `ground_halt` is set (search's step).
pub(crate) fn rewrite_step_restricted(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    defined_where: &[Predicate],
    ground_halt: bool,
) -> Stoppable<RewriteResult> {
    rewrite_step_with_optional_execution(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        ExecutionMode::All,
        SubjectDefinedness::Where(defined_where),
        None,
        ground_halt,
        None,
    )
}

/// The one-path proof's sequential step: [`rewrite_step_sequential_with_solver`]'s, under
/// `simplification_options`, where a successor whose normalized constraints have no instance is
/// no successor, as the proof reads its states (`step::SuccessorSatisfiability::Asked`).
pub(crate) fn rewrite_step_sequential_with_options(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<RewriteResult> {
    if let Some(symbol) = pattern.macro_or_alias_symbol() {
        return Ok(RewriteResult::Indeterminate {
            pattern: pattern.clone(),
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
        });
    }
    if predicates_truth(&pattern.constraints) == Truth::False {
        return Ok(RewriteResult::Vacuous(pattern.clone()));
    }
    rewrite_step_any(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        &[],
        None,
        false,
        None,
        None,
        step::SuccessorSatisfiability::Asked,
    )
}

/// The sequential step of [`rewrite_step_sequential_with_options`], and whether it may have
/// dropped a successor of some configuration of `pattern` (`step::SequentialDeterminism`).
/// When it did not, every configuration of `pattern` has exactly the successors the result
/// keeps, as in the all-path step.
pub(crate) fn rewrite_step_sequential_tracking_dropped(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<(RewriteResult, bool)> {
    if let Some(symbol) = pattern.macro_or_alias_symbol() {
        let result = RewriteResult::Indeterminate {
            pattern: pattern.clone(),
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
        };
        return Ok((result, true));
    }
    if predicates_truth(&pattern.constraints) == Truth::False {
        return Ok((RewriteResult::Vacuous(pattern.clone()), true));
    }
    let mut determinism = step::SequentialDeterminism::default();
    let result = rewrite_step_any(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        &[],
        None,
        false,
        Some(&mut determinism),
        None,
        step::SuccessorSatisfiability::Asked,
    )?;
    Ok((result, determinism.dropped))
}

pub(crate) fn rewrite_step_with_mode(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    mode: ExecutionMode,
    assume_initial_defined: bool,
) -> Stoppable<RewriteResult> {
    rewrite_step_with_optional_execution(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        mode,
        SubjectDefinedness::of_assumption(assume_initial_defined),
        None,
        false,
        None,
    )
}

/// One rewrite step under `mode`. `ground_halt` reads a variable-free subject as one state
/// (`RuleContext::one_state` in apply.rs): execution and search set it, and the proof steps and
/// the public step functions do not.
#[allow(clippy::too_many_arguments)]
fn rewrite_step_with_optional_execution(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    mode: ExecutionMode,
    subject_definedness: SubjectDefinedness<'_>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    refutations: Option<&mut refutation_memo::RefutationMemo>,
) -> Stoppable<RewriteResult> {
    if let Some(symbol) = pattern.macro_or_alias_symbol() {
        return Ok(RewriteResult::Indeterminate {
            pattern: pattern.clone(),
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
        });
    }
    if predicates_truth(&pattern.constraints) == Truth::False {
        return Ok(RewriteResult::Vacuous(pattern.clone()));
    }
    match mode {
        ExecutionMode::All => rewrite_step_all(
            definition,
            pattern,
            fresh_counter,
            simplification_options,
            solver,
            subject_definedness,
            io,
            ground_halt,
        ),
        // The sequential step decides its rules' conditions without assuming the subject
        // defined, whatever the caller assumes.
        ExecutionMode::Any => rewrite_step_any(
            definition,
            pattern,
            fresh_counter,
            simplification_options,
            solver,
            subject_definedness.restriction(),
            io,
            ground_halt,
            None,
            refutations,
            step::SuccessorSatisfiability::NotAsked,
        ),
    }
}
