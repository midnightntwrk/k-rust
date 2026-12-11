//! ```toml algorithm
//! id = "backend.rewrite.step"
//! name = "priority-grouped rewriting with a complete remainder"
//! sites = ["rewrite_step_all", "rewrite_step_any", "apply_priority_group", "first_productive_group", "fold_lower_priority_groups", "SequentialDeterminism::record"]
//! variable = "c = candidate rules; k = sub-cases the dropped-successor tracker compares within one priority"
//! counters = ["RewriteRulesApplied", "CoverageOfferMatches"]
//! span = "per call"
//! consumes = [
//!   { type = "k_rust_backend::definition::BackendDefinition", role = "internalized theory" },
//!   { type = "k_rust_backend::rewrite::Pattern", role = "internalized pattern" },
//! ]
//! produces = [{ type = "k_rust_backend::rewrite::RewriteResult", role = "rewrite result" }]
//!
//! [[cost]]
//! mode = "All"
//! bound = "O(c) rule attempts plus one SAT check per productive group and one remainder term simplification before the first lower group and after each productive lower group, plus, for each undefined sub-case a productive group leaves that may stand for a right-hand side with no value, up to the first not shown empty (blocking_entry), one predicate simplification of its instances' constraints and one SAT check of them (TrivialApplication::decided_undefined_instances, which the undefined part of a leaf repeats for each entry, execute::entry_undefined_part), and, at that first one where the run collects the offered level, per candidate of the larger numbers, at most one isolated left-hand-side match on a variable-free subject or one walk of the left-hand side and the subject together, reading no equation, on a subject with variables (offer_blocked_rules, clashes_at_every_instance)"
//!
//! [[cost]]
//! mode = "Any"
//! bound = "O(c) rule attempts plus one predicate simplification per applied application group and per priority whose rules left some applicable instance without a defined result, one SAT check per candidate of an application group after a rule's first (restricted to the instances the earlier groups left), one SAT check per step, and one normalization (a predicate simplification and a term simplification, execute::normalize_successor) of each applied candidate's successor when a later application group of its rule or a later rule of its priority is left, which a kept candidate's successor takes instead of normalizing itself (the one-path proof route normalizes it again, and also asks one SAT check of each such normalized successor's constraints, SuccessorSatisfiability::Asked), plus, for each undefined sub-case a priority leaves that may stand for a right-hand side with no value, up to the first not shown empty (blocking_entry), one predicate simplification of its instances' constraints and one SAT check of them (TrivialApplication::decided_undefined_instances, which the undefined part of a leaf repeats for each entry, execute::entry_undefined_part), and, at that first one where the run collects the offered level, per candidate of the larger numbers, at most one isolated left-hand-side match on a variable-free subject or one walk of the left-hand side and the subject together, reading no equation, on a subject with variables (offer_blocked_rules, clashes_at_every_instance)"
//!
//! [[cost]]
//! mode = "collecting the offered coverage level (ExecutionOptions::collect_offered)"
//! bound = "the cost of the mode plus at most one isolated left-hand-side match per candidate the step never tried, none for an axiom the run's coverage already holds (CoverageOfferMatches)"
//!
//! [[cost]]
//! mode = "Any with dropped-successor tracking (SequentialDeterminism)"
//! bound = "the Any cost plus up to c rule attempts on the whole subject (one per candidate of a priority that already applied, including candidates after the remaining subject is refuted) and O(k^2) is_sat overlap queries, until the tracker first reports a possible drop"
//! ```
//!
//! RefutationMemo may skip an eligible failed attempt after checking agreement on the regions it
//! read; backend.rewrite.refutation_memo states the lookup, read-plan and retention costs.
//!
//! Priority-grouped rewrite step with remainder: `All` mode folds the remainder through every
//! priority group, so a configuration's successors are those of every rule of the first priority
//! that applies to it, while `Any` mode threads it through the rules sequentially, so each instance
//! follows, among the rules of the first priority that applies to it, the first that gives it a
//! defined result (and, among that rule's application groups, the first that does), and none
//! when each of them that applies gives an undefined one. The returned remainder is complete in
//! both modes. Within a priority, `Any` feeds each rule, and each application group of a rule,
//! the instances no earlier one took to a defined result, so the instances where a rule applies
//! but its result is undefined reach the later rules of its priority, and only the priority's end
//! excludes every instance one of its rules applies to through any of its application groups.
//! O(c) rule attempts per step for the c candidates of `rule::applicable_rewrite_groups` plus one
//! SAT check per productive group (`All`) or one predicate simplification per applied application
//! group, one SAT check per candidate of a rule's application group after its first, one SAT
//! check per step, and one normalization of each applied candidate's successor that a later
//! group or rule could stand in for, which decides whether its result is undefined before the
//! step commits to it and which the successor reuses (`Any`); the one-path proof route also asks
//! whether each such normalized successor's constraints have an instance
//! (`SuccessorSatisfiability::Asked`); `Counter::RewriteRulesApplied`. A one-path proof step also asks `Any` whether it may have
//! dropped a successor (`SequentialDeterminism`): a rule of a priority that already applied is
//! attempted once more on the whole subject, and the sub-cases of one priority are compared
//! pairwise for overlap.
//!
//! The step asks nothing of kk:t400-ctor-functional's count of its successors (ruling a8, which
//! sites ask t400): it carries each element of the successor it builds independently, and the
//! pattern it answers, which states where every successor lies, is the same under `one-value`
//! and `at-least-one`. Only a decision that claims each element is reached (one that counts the
//! states, or claims a single end) depends on the count; none is placed yet, and
//! `with_successor_count`, the normalization such a site would ask the count after, is kept
//! unused.

use std::{collections::BTreeMap, sync::Arc};

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    coverage::{Selection, by_priority, every, offer_all},
    definedness::ceil_term,
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic, extend_distinct, in_emission_order},
    fresh::FreshCounter,
    matching::{MatchResult, match_rule_in_definition},
    rule::{
        Predicate, RewriteRule, RuleRhs, SubjectKey, applicable_rewrite_groups, rename_apart,
        subject_index,
    },
    simplify::{
        SimplificationError, SimplificationOptions, simplify_predicates_with_solver,
        simplify_with_solver,
    },
    smt::{Satisfiability, SmtSolver},
    stop::Stoppable,
    substitution::{Substitution, substitute},
    term::{HeadRole, Sort, Symbol, Term, TermKind},
    transition::ExecutionIoState,
};

use super::{
    AppliedRule, IndeterminateReason, NormalizedSuccessor, Pattern, RemainderBranch,
    RemainderSimplification, RewriteResult, RuleAttempt, SubjectDefinedness, TrivialApplication,
    Truth, UndecidedStep,
    apply::{exclude_defined, restrict_to_undefined, undefined_successor_application},
    apply_rule,
    execute::{SuccessorCheck, UndefinedSuccessor, normalize_successor},
    extend_unique,
    predicates::{Refutation, UndecidedCause, solver_refutation},
    predicates_truth,
    refutation_memo::RefutationMemo,
    restricted_to,
    roles::{DefinedSubcase, SequentialSubject},
    stuck, violates_finite_constructor_domain,
};

/// The outcome of one priority group. A `Productive` outcome attributes every diagnostic emitted
/// while it was computed to the candidates it concerns (`AppliedRule::diagnostics`,
/// `RemainderBranch::diagnostics`); the other outcomes attribute none, and the caller's own
/// collection holds them.
// One outcome per priority group, returned and matched at once: the inline remainder costs no
// copy worth a box.
#[allow(clippy::large_enum_variant)]
enum PriorityGroupOutcome {
    NotProductive,
    Productive {
        branches: Vec<AppliedRule>,
        trivial: Vec<TrivialApplication>,
        remainder: Option<RemainderBranch>,
    },
    Undecided {
        step: UndecidedStep,
        /// The position in the group of the rule whose attempt left the group undecided, after
        /// which no rule of the group was tried; `None` where every rule was tried and the
        /// remainder was left undecided.
        stopped_at: Option<usize>,
    },
}

#[allow(clippy::too_many_arguments)]
#[deny(clippy::wildcard_enum_match_arm)]
fn apply_priority_group<'r>(
    definition: &BackendDefinition,
    pattern: &Pattern,
    rules: impl IntoIterator<Item = &'r Arc<RewriteRule>>,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    subject_definedness: SubjectDefinedness<'_>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
) -> Stoppable<PriorityGroupOutcome> {
    let mut applied = Vec::new();
    let mut trivial = Vec::new();
    // The subject's decided definedness the constraints do not already state: every part of the
    // step (each successor, the remainder) is restricted to the instances where it holds.
    let restriction = subject_definedness
        .restriction()
        .iter()
        .filter(|obligation| !pattern.constraints.contains(obligation))
        .cloned()
        .collect::<Vec<_>>();
    // The work every application of the group (candidate or refuted) depends on: the remainder
    // is built from the negation of each application's applicability, so it depends on all of it.
    let mut remainder_work = Vec::new();
    // The work every `Trivial` leaf of the group depends on: its own sub-case is excluded from
    // the defined sub-case of every applied candidate, so it derives from all of it.
    let mut undefined_work = Vec::new();
    for (position, rule) in rules.into_iter().enumerate() {
        if crate::stop::check_cancelled() {
            crate::stop::check()?;
        }
        // A rule attempt attributes its own work (`RuleApplicationGroup::common`,
        // `RuleApplication::diagnostics`); the work of an attempt that does not apply is on no
        // candidate's path, since no successor is derived from it.
        match apply_rule(
            definition,
            rule,
            pattern,
            fresh_counter,
            simplification_options,
            solver,
            subject_definedness.assumed(),
            io,
            ground_halt,
        )? {
            RuleAttempt::NotApplicable => {}
            RuleAttempt::Unified { groups } => {
                measure::bump(Counter::RewriteRulesApplied);
                for group in groups {
                    let common = group.common.unwrap_or_default();
                    for mut application in group.applied {
                        restrict_successor(definition, &mut application.applied, &restriction);
                        application.applied.diagnostics =
                            in_emission_order([common.as_slice(), &application.diagnostics]);
                        undefined_work.extend(application.diagnostics.iter().cloned());
                        applied.push(application);
                    }
                    trivial.extend(group.trivial);
                    undefined_work.extend(group.trivial_work);
                    undefined_work.extend(common.iter().cloned());
                    remainder_work.extend(common);
                }
            }
            // The step ends undecided here: the rules after this one are never tried, which
            // the caller's selection offers, and which get untried guard entries
            // (`enter_untried_rules`).
            RuleAttempt::Indeterminate(reason) => {
                return Ok(PriorityGroupOutcome::Undecided {
                    step: UndecidedStep::Indeterminate(reason),
                    stopped_at: Some(position),
                });
            }
            RuleAttempt::Simplification(error) => {
                return Ok(PriorityGroupOutcome::Undecided {
                    step: UndecidedStep::Simplification(error),
                    stopped_at: Some(position),
                });
            }
        }
    }
    if applied.is_empty() && trivial.is_empty() {
        return Ok(PriorityGroupOutcome::NotProductive);
    }
    restrict_to_undefined(&mut trivial, &applied);
    let undefined_diagnostics = in_emission_order([undefined_work.as_slice()]);
    for entry in &mut trivial {
        entry.diagnostics.clone_from(&undefined_diagnostics);
    }
    let rule_ids = applied
        .iter()
        .map(|application| application.applied.unique_id.clone())
        .chain(
            trivial
                .iter()
                .map(|application| application.rule_id.clone()),
        )
        .collect::<Vec<_>>();
    let raw_remainder = applied
        .iter()
        .map(|application| application.remainder.as_predicate().clone())
        .chain(
            trivial
                .iter()
                .map(|application| application.remainder.as_predicate().clone()),
        )
        .collect::<Vec<_>>();
    // The remainder is the part of the subject no rule of the group applies to, among its
    // instances: those where its decided definedness fails are none, so it is simplified
    // knowing that definedness and states it, `simplify(R | D) ∧ D` being `R ∧ D`.
    //
    // An assumed definedness `A` (`SubjectDefinedness::Assumed`) is known in the same way and is
    // not stated: each rule's applicability `C_i` was decided under `A` (`apply::knowledge`), so
    // the remainder is `¬C_1 ∧ .. ∧ ¬C_n` among the instances where `A` holds, and the instances
    // where it fails are no configuration to rewrite or to leave over. Deciding the remainder
    // without `A` would keep instances that no rule was asked about: under the solver's faithful
    // reading, `¬(t >Int 5) ∧ ¬(t <=Int 5)` holds where the partial `t` is undefined, which `A`
    // excludes.
    let assumed = if subject_definedness.assumed() {
        // As for the rules' knowledge: a definedness that depends on an impure application in an
        // operand a conditional never evaluates is left out, which only weakens it.
        ceil_term(definition, &pattern.term)
            .unwrap_or_default()
            .into_iter()
            .filter(|fact| !pattern.constraints.contains(fact))
            .collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    let known = if restriction.is_empty() && assumed.is_empty() {
        std::borrow::Cow::Borrowed(pattern.constraints.as_slice())
    } else {
        let mut known = pattern.constraints.clone();
        extend_unique(&mut known, restriction.iter().cloned());
        extend_unique(&mut known, assumed.iter().cloned());
        std::borrow::Cow::Owned(known)
    };
    let (remainder, remainder_diagnostics) = diagnostic::collect(|| {
        simplify_predicates_with_solver(
            definition,
            &raw_remainder,
            &known,
            simplification_options,
            solver,
        )
    });
    let mut remainder = match remainder? {
        Ok(remainder) => remainder,
        Err(error) => {
            return Ok(PriorityGroupOutcome::Undecided {
                step: UndecidedStep::Simplification(error),
                stopped_at: None,
            });
        }
    };
    if !restriction.is_empty() && predicates_truth(&remainder) != Truth::False {
        extend_unique(&mut remainder, restriction);
    }
    let stops = crate::open_point::stops();
    let remainder_result = if predicates_truth(&remainder) == Truth::False {
        Ok(Satisfiability::Unsat)
    } else {
        let mut predicates = pattern.constraints.clone();
        predicates.extend(remainder.iter().cloned());
        extend_unique(&mut predicates, assumed.iter().cloned());
        if violates_finite_constructor_domain(definition, &predicates) {
            Ok(Satisfiability::Unsat)
        } else {
            // A stop leaves the remainder, and so the group's successor set, without an answer.
            solver.is_sat(&predicates, &Substitution::new())?
        }
    };
    // A query undecided at a point its work stopped at (a8's T400-SMT (7)): whether the
    // remainder has an instance may differ between the readings, so the group is undecided
    // there, at `open(<parameter>)`, not by the solver.
    if let Some(points) = super::predicates::undecided_at_point(&stops, &remainder_result) {
        return Ok(PriorityGroupOutcome::Undecided {
            step: UndecidedStep::Simplification(SimplificationError::OpenPoint {
                points,
                term: pattern.term.clone(),
            }),
            stopped_at: None,
        });
    }
    if !matches!(
        remainder_result,
        Ok(Satisfiability::Unsat | Satisfiability::Sat)
    ) {
        return Ok(PriorityGroupOutcome::Undecided {
            step: UndecidedStep::Indeterminate(IndeterminateReason::Remainder {
                rule_ids,
                predicates: remainder,
                satisfiability: remainder_result,
            }),
            stopped_at: None,
        });
    }
    let remainder = if matches!(remainder_result, Ok(Satisfiability::Sat)) {
        let mut remainder_pattern = pattern.clone();
        extend_unique(
            &mut remainder_pattern.constraints,
            remainder.iter().cloned(),
        );
        // What each application knows of the instances its undecided match did not take
        // (`crate::end_writer`, W1). A trivial entry's remainder records nothing, so where the
        // group has one, its negated applicability keeps the backend's spelling.
        let mut written = Vec::new();
        for record in applied
            .iter()
            .flat_map(|application| &application.applied.written)
            .filter(|record| !record.is_taken())
        {
            if !written.contains(record) {
                written.push(Arc::clone(record));
            }
        }
        Some(RemainderBranch {
            pattern: remainder_pattern,
            rule_ids,
            effects: Vec::new(),
            simplifications: Vec::new(),
            indeterminate: None,
            written,
            diagnostics: {
                // The attempts all precede the remainder's simplification.
                let mut diagnostics = in_emission_order([remainder_work.as_slice()]);
                extend_distinct(&mut diagnostics, &remainder_diagnostics);
                diagnostics
            },
            observations: Vec::new(),
        })
    } else {
        // Without a remainder the work on it concerns no path: its conditions, possibly left
        // partially simplified, were refuted, and a refutation of an equivalent condition holds.
        None
    };
    let branches = applied
        .into_iter()
        .map(|application| application.applied)
        .collect::<Vec<_>>();
    Ok(PriorityGroupOutcome::Productive {
        branches,
        trivial,
        remainder,
    })
}

#[allow(clippy::too_many_arguments)]
fn first_productive_group<'r, G: IntoIterator<Item = &'r Arc<RewriteRule>>>(
    definition: &BackendDefinition,
    pattern: &Pattern,
    groups: impl Iterator<Item = G>,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    subject_definedness: SubjectDefinedness<'_>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
) -> Stoppable<PriorityGroupOutcome> {
    // An unproductive group's attempts did not apply: no successor depends on their work.
    for rules in groups {
        if crate::stop::check_cancelled() {
            crate::stop::check()?;
        }
        match apply_priority_group(
            definition,
            pattern,
            rules,
            fresh_counter,
            simplification_options,
            solver,
            subject_definedness,
            io,
            ground_halt,
        )? {
            PriorityGroupOutcome::NotProductive => {}
            outcome @ PriorityGroupOutcome::Undecided { .. } => return Ok(outcome),
            outcome @ PriorityGroupOutcome::Productive { .. } => return Ok(outcome),
        }
    }
    Ok(PriorityGroupOutcome::NotProductive)
}

/// Put `earlier`, the diagnostics of work every candidate was derived through and which all
/// precede the candidates' own, before each candidate's own.
fn inherit_diagnostics(
    branches: &mut [AppliedRule],
    remainder: Option<&mut RemainderBranch>,
    earlier: &[BackendDiagnostic],
) {
    if earlier.is_empty() {
        return;
    }
    let inherit = |diagnostics: &mut Vec<BackendDiagnostic>| {
        let mut inherited = earlier.to_vec();
        extend_distinct(&mut inherited, diagnostics);
        *diagnostics = inherited;
    };
    for branch in branches {
        inherit(&mut branch.diagnostics);
    }
    if let Some(remainder) = remainder {
        inherit(&mut remainder.diagnostics);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn classify_first_group(
    pattern: &Pattern,
    mut branches: Vec<AppliedRule>,
    trivial: Vec<TrivialApplication>,
    remainder: Option<RemainderBranch>,
) -> RewriteResult {
    match (branches.len(), trivial.is_empty(), remainder) {
        (0, false, None) => RewriteResult::Trivial(pattern.clone(), trivial),
        (1, true, None) => RewriteResult::Finished(branches.pop().unwrap()),
        (_, _, remainder) => RewriteResult::Branch {
            original: pattern.clone(),
            branches,
            remainder,
            trivial,
        },
    }
}

/// `successor`, built by a rule applied to a subject whose decided definedness is `restriction`
/// ([`SubjectDefinedness::Where`]), restricted to the instances where that definedness holds.
///
/// A step is a transition: its successor may denote only states some defined instance of the
/// subject reaches. The subject denotes `⌈t⌉ ∧ t ∧ φ`, and `restriction` is what `⌈t⌉` leaves
/// open under `φ`, so restricting the successor by it removes only instances reached from no
/// configuration. The step states the definedness of what it binds and of the collections it
/// consumes, but a subterm a recovery consumed (decided by a condition over its operands, such as
/// an equality's operands or a conditional's taken branch) may leave nothing in the successor's
/// term or constraints that keeps an instance where it is undefined out; stating the subject's
/// definedness keeps every such instance out, whichever recovery consumed it. A successor's
/// normalization has not run yet: the step's caller (or the sequential step, after this) does it
/// on the restricted constraints.
///
/// The restriction is stated of the subject instance the step's bindings build
/// ([`instantiated_restriction`]), so the successor does not restate, in an undecomposed form,
/// a definedness its step already stated of that instance.
fn restrict_successor(
    definition: &BackendDefinition,
    successor: &mut AppliedRule,
    restriction: &[Predicate],
) {
    if !restriction.is_empty() {
        let restriction = instantiated_restriction(definition, successor, restriction);
        extend_unique(&mut successor.pattern.constraints, restriction);
    }
}

/// `restriction`, the subject's decided definedness, stated of the subject instance `σ(t)` that
/// `successor`'s step binds, where its match bound subject variables (`X = u` among the step's
/// conditions, as when unification splits a symbolic collection); `restriction` itself where it
/// bound none.
///
/// Every instance of the successor satisfies the bindings, so the predecessor instances it is
/// reached from are those of `σ(t)`, and the definedness to state is `⌈σ(t)⌉`, which
/// `ceil_term(σ(t))` states. An obligation of `restriction` that mentions no bound variable is
/// unchanged by `σ` and is kept. One that mentions a bound variable and is a member of
/// `ceil_term(t)` is the definedness of a subterm the bindings rewrite; `ceil_term(σ(t))` states
/// the definedness of each rewritten subterm by its members that are not members of
/// `ceil_term(t)` (a subterm `σ` leaves alone gives the same members in both), and those replace
/// it. Stated this way they are decomposed through the bound value, as the step's own
/// obligations of what it binds and consumes are, so the successor's normalization finds the
/// ones the step already stated instead of carrying an undecomposed instance such as
/// `\not(in_keys(a, (K |-> V) F))` beside them. An obligation that is no member of
/// `ceil_term(t)` (the simplification under `φ` rewrote it) is kept as it is, and so is the
/// whole restriction where either `ceil_term` cannot be stated: the normalization then replaces
/// the bound variables in it, which states the same instances.
fn instantiated_restriction(
    definition: &BackendDefinition,
    successor: &AppliedRule,
    restriction: &[Predicate],
) -> Vec<Predicate> {
    let subject = &successor.before.term;
    let mut bindings = successor
        .rule_predicates
        .iter()
        .filter_map(|predicate| match predicate {
            Predicate::Equals(left, right) => match left.kind() {
                TermKind::Variable(variable)
                    if subject.attributes().variables.contains(variable) =>
                {
                    Some((variable.clone(), right.clone()))
                }
                _ => None,
            },
            _ => None,
        })
        .collect::<Substitution>();
    // A binding whose value mentions a bound variable is left out, so that `σ` is idempotent and
    // `σ(t)` mentions no bound variable.
    let bound = bindings.keys().cloned().collect::<Vec<_>>();
    bindings.retain(|_, value| {
        !bound
            .iter()
            .any(|variable| value.attributes().variables.contains(variable))
    });
    let touches = |obligation: &Predicate| {
        obligation
            .free_variables()
            .iter()
            .any(|variable| bindings.contains_key(variable))
    };
    if bindings.is_empty() || !restriction.iter().any(touches) {
        return restriction.to_vec();
    }
    let (Ok(stated), Ok(instantiated)) = (
        ceil_term(definition, subject),
        ceil_term(definition, &substitute(subject, &bindings)),
    ) else {
        return restriction.to_vec();
    };
    let mut result = restriction
        .iter()
        .filter(|obligation| !touches(obligation) || !stated.contains(obligation))
        .cloned()
        .collect::<Vec<_>>();
    result.extend(
        instantiated
            .into_iter()
            .filter(|obligation| !stated.contains(obligation)),
    );
    result
}

/// The subject of a step no rule applies to, as its stuck result: its instances where its
/// decided definedness (`restriction`) fails are no configuration, so it is restricted to the
/// others.
fn stuck_subject(
    definition: &BackendDefinition,
    pattern: &Pattern,
    restriction: &[Predicate],
) -> Stoppable<RewriteResult> {
    if restriction.is_empty() {
        stuck(definition, pattern)
    } else {
        stuck(definition, &restricted_to(pattern, restriction))
    }
}

/// The probe of a rule a step selected for `pattern` and never tried
/// (`crate::coverage::Selection`): whether its left-hand side matches the step's subject, by the
/// match an attempt begins with (P1), of the rule renamed apart from the subject where they share
/// a variable; an undecided match counts.
fn rule_probe<'a>(
    definition: &'a BackendDefinition,
    pattern: &'a Pattern,
) -> impl FnMut(&RewriteRule) -> bool + 'a {
    move |rule| {
        let renamed = rename_apart(rule, &pattern.term.attributes().variables, &[]);
        let rule = renamed.as_ref().map_or(rule, |(renamed, _)| renamed);
        !matches!(
            match_rule_in_definition(definition, &rule.lhs, &pattern.term),
            MatchResult::Failed(_)
        )
    }
}

/// Whether the run collects the guard of `rule` and an untried entry can be made of it: its
/// `requires` is not empty and it holds no literal whose element the definition leaves open
/// (`crate::literal`), whose attempt rests on k-rust's element, which an untried entry cannot
/// mark, and it rests on no reading of its K text (`RuleAttributes::rests_on_readings`), where an
/// outcome of its guard is what the rule states only under that reading, which an untried entry
/// takes none of and cannot mark either (an attempt of it asks the reading where it applies).
fn untried_candidate(rule: &RewriteRule) -> bool {
    !rule.requires.is_empty()
        && rule.computed_attributes.open_literals.is_empty()
        && !rule.attributes.rests_on_readings()
        && crate::coverage::collects_guard_of(&rule.attributes)
}

/// The instance of a rule an untried entry is made under (`apply::untried_instance`).
type UntriedRule<'r> = (std::borrow::Cow<'r, RewriteRule>, Substitution);

/// The path conditions an attempt at the subject `pattern` is decided under (P2): its
/// constraints, and its definedness where it is assumed.
fn untried_knowledge(
    definition: &BackendDefinition,
    pattern: &Pattern,
    assume_initial_defined: bool,
) -> Vec<Predicate> {
    let mut knowledge = pattern.constraints.clone();
    if assume_initial_defined {
        // As for an attempt's knowledge: a definedness that depends on an impure application in
        // an operand a conditional never evaluates is left out, which only weakens it.
        let definedness = crate::coverage::untried_step(|| {
            crate::stop::off_the_clock(u64::MAX, || {
                ceil_term(definition, &pattern.term).unwrap_or_default()
            })
            .0
        })
        .unwrap_or_default();
        extend_unique(&mut knowledge, definedness);
    }
    knowledge
}

/// The instances of `rules` at `pattern` that untried entries are made under, decided under the
/// path conditions `knowledge` (`apply::untried_instance`), found by a matching isolated from the
/// run and off its clock (`coverage::untried_step`); `None` for a rule whose match does not
/// decide an instance by itself.
fn untried_instances<'r>(
    definition: &BackendDefinition,
    pattern: &Pattern,
    knowledge: &[Predicate],
    rules: impl IntoIterator<Item = &'r RewriteRule>,
) -> Vec<Option<UntriedRule<'r>>> {
    crate::coverage::untried_step(|| {
        crate::stop::off_the_clock(u64::MAX, || {
            rules
                .into_iter()
                .map(|rule| super::apply::untried_instance(definition, rule, pattern, knowledge))
                .collect::<Vec<_>>()
        })
        .0
    })
    .unwrap_or_default()
}

/// Make the untried entries of `instances` under the path conditions `knowledge`, with the
/// outcome each one's evaluation gives (`coverage::enter_untried`), isolated from the run
/// (`coverage::untried_step`).
fn enter_instances(
    definition: &BackendDefinition,
    knowledge: &[Predicate],
    instances: Vec<UntriedRule<'_>>,
    options: SimplificationOptions,
) {
    if instances.is_empty() {
        return;
    }
    crate::coverage::untried_step(|| {
        for (rule, substitution) in instances {
            crate::coverage::enter_untried(
                definition,
                &rule.attributes,
                rule.requires.conjuncts(),
                &substitution,
                knowledge,
                options,
            );
        }
    });
}

/// The untried guard entries of the rules `untried`, rules of the priority group that decides
/// the subject `pattern` which an `All` step never tries there, after the rule whose attempt
/// left the group undecided (`coverage::guards`).
///
/// A rewrite rule of a priority states a transition from the instances of a subject its
/// left-hand side matches where its `requires` holds and no rule of a higher priority applies,
/// so its guard decides something at exactly the subjects its left-hand side matches whose
/// deciding group is its own: the first group, in priority order, that applies to the subject or
/// that the step leaves undecided there. The groups above it were refuted in full there. The
/// groups below it state nothing where it applies, and where it is undecided whether it applies
/// they are not known to state anything: none of their rules gets an entry, unless the step gives
/// them a subject of their own (the remainder of an `All` step). An `All` step tries every rule
/// of a productive group, and stops early only at a rule whose attempt leaves the group
/// undecided; each rule of the group after it gets an untried entry where its match decides its
/// instance by itself (`apply::untried_instance`). Out of line, so that its work is no part of a
/// step's frame.
#[inline(never)]
fn enter_untried_rules(
    definition: &BackendDefinition,
    pattern: &Pattern,
    untried: &[Arc<RewriteRule>],
    assume_initial_defined: bool,
    options: SimplificationOptions,
) {
    if !crate::coverage::records_guards() {
        return;
    }
    let candidates = untried
        .iter()
        .map(AsRef::as_ref)
        .filter(|rule| untried_candidate(rule))
        .collect::<Vec<_>>();
    if candidates.is_empty() {
        return;
    }
    let knowledge = untried_knowledge(definition, pattern, assume_initial_defined);
    let instances = untried_instances(definition, pattern, &knowledge, candidates)
        .into_iter()
        .flatten()
        .collect();
    enter_instances(definition, &knowledge, instances, options);
}

/// The guard entries of one priority group of a sequential step (`ExecutionMode::Any`), made
/// against the subject the group decides, the instances no higher priority applies to, when the
/// step leaves the group (`coverage::guards`).
///
/// The sequential step feeds each rule of the group the instances no earlier rule of the group
/// took to a defined result, and stops at the rule that takes every instance or whose attempt
/// leaves the group undecided. A rule's entry made by its own attempt would therefore depend on
/// the order the definition does not state: a rule tried after another one is decided under the
/// other's negation (of `A <Int 5` and `A >=Int 5` on a symbolic `A`, the one tried second
/// would read held, and neither refuted), and a rule after the one that ended the step has no
/// attempt. So the group's rules have their entries made here, each against the subject the
/// group was entered with, under the path conditions an attempt is made under there, with the
/// outcome the evaluation gives (`coverage::enter_untried`), the one classification every rule
/// of the group shares, whichever the step tried: every rule of the group whose match decides
/// its instance by itself (`apply::untried_instance`) has one entry per step, whatever the
/// order, and its attempt, if any, makes none (`coverage::rule_entry_aside`). A rule whose match
/// only its attempt's later phases decide keeps the entry its attempt makes, where the step tries
/// it, under the instances the attempt is fed.
///
/// A step that stops (its deadline, its budget, a cancellation) decides no subject and makes the
/// entries of none of its groups.
struct SequentialGuards<'r> {
    subject: Pattern,
    group: &'r [Arc<RewriteRule>],
    /// Per rule of the group, its instance where it was looked for already: `Some(None)` where
    /// the rule is no candidate or its match decides no instance by itself.
    instances: Vec<Option<Option<UntriedRule<'r>>>>,
}

impl<'r> SequentialGuards<'r> {
    fn new(subject: Pattern, group: &'r [Arc<RewriteRule>]) -> Self {
        Self {
            subject,
            group,
            instances: group.iter().map(|_| None).collect(),
        }
    }

    /// The instance of the group's rule at `position`, looked for once.
    fn instance_at(&mut self, definition: &BackendDefinition, position: usize) -> bool {
        if self.instances[position].is_none() {
            let rule = self.group[position].as_ref();
            let instance = if untried_candidate(rule) {
                untried_instances(definition, &self.subject, &self.subject.constraints, [rule])
                    .pop()
                    .flatten()
            } else {
                None
            };
            self.instances[position] = Some(instance);
        }
        matches!(self.instances[position], Some(Some(_)))
    }

    /// Whether the group makes the entry of `rule`, which the step is about to try, so that its
    /// attempt makes none.
    fn makes_entry_of(&mut self, definition: &BackendDefinition, rule: &Arc<RewriteRule>) -> bool {
        self.group
            .iter()
            .position(|member| Arc::ptr_eq(member, rule))
            .is_some_and(|position| self.instance_at(definition, position))
    }

    /// Make the entries of every rule of the group whose match decides its instance by itself.
    #[inline(never)]
    fn enter(mut self, definition: &BackendDefinition, options: SimplificationOptions) {
        for position in 0..self.group.len() {
            self.instance_at(definition, position);
        }
        let instances = self.instances.into_iter().flatten().flatten().collect();
        enter_instances(definition, &self.subject.constraints, instances, options);
    }
}

/// The step from `pattern` where the order of the rewrite axioms at its sort is an open point
/// (`rule_order`), unless it runs on the readings its parameters' choices give there
/// (`open_point::takes_readings`: default mode, which records them): it gives no successors and
/// names the point, whichever rule would apply, since the readings of the point give the sort's
/// rules different guards (t410's and t424's [ruling.kore], "Where it bears").
fn open_rule_order(definition: &BackendDefinition, pattern: &Pattern) -> Option<RewriteResult> {
    let order = definition.open_rule_order(|| pattern.term.sort())?;
    if crate::open_point::takes_readings(order.point, &order.readings) {
        return None;
    }
    Some(RewriteResult::Indeterminate {
        pattern: pattern.clone(),
        reason: IndeterminateReason::OpenPoint {
            rule_id: order.rule.clone(),
            points: order.point.into(),
            at: super::OpenPointAt::Step,
        },
    })
}

/// `result`, a step from `pattern`, with the readings of the open rule order at its sort that
/// the step took (`open_rule_order`, default mode) recorded on each candidate it gives: which
/// rules a step tries, and so which candidates it gives, rest on the order, so each candidate
/// rests on those readings, as its leaf does. A step that took none is `result` itself.
fn with_order_readings(
    definition: &BackendDefinition,
    pattern: &Pattern,
    mut result: Stoppable<RewriteResult>,
) -> Stoppable<RewriteResult> {
    if crate::open_point::current() != Some(crate::open_point::ReadingMode::Default) {
        return result;
    }
    let Some(order) = definition.open_rule_order(|| pattern.term.sort()) else {
        return result;
    };
    let candidates = match &mut result {
        Ok(RewriteResult::Finished(applied)) => std::slice::from_mut(applied),
        Ok(RewriteResult::Branch { branches, .. }) => branches.as_mut_slice(),
        _ => return result,
    };
    for applied in candidates {
        for reading in &order.readings {
            let diagnostic = crate::diagnostic::BackendDiagnostic::ParameterReading(*reading);
            if !applied.diagnostics.contains(&diagnostic) {
                applied.diagnostics.push(diagnostic);
            }
        }
    }
    result
}

/// kk:t03-applied-rule-blocks' default, `applied-blocks`, as the reading a step takes of
/// `rule-blocks-with-undefined-result`.
fn applied_blocks() -> crate::open_point::ParameterReading {
    crate::open_point::parameter_reading!(
        crate::open_point::OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
        crate::open_point::APPLIED_BLOCKS,
    )
}

/// The priorities of `groups` of a number larger than `priority`, each with its candidates.
fn groups_below(
    groups: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
    priority: u64,
) -> Vec<&[Arc<RewriteRule>]> {
    groups
        .range((
            std::ops::Bound::Excluded(priority),
            std::ops::Bound::Unbounded,
        ))
        .map(|(_, rules)| rules.as_slice())
        .collect()
}

/// The first entry of `trivial`, the undefined sub-cases a priority group left at the end of its
/// priority, at whose instances the step's successors or finality depend on
/// `rule-blocks-with-undefined-result` (kk:t03-applied-rule-blocks), `below` being the priorities
/// of a larger number the selection holds for the subject the group was applied to, each with the
/// candidates it keeps.
///
/// At such an instance a rule of the group applies and every rule of the group that applies has
/// a result with no value (`TrivialApplication::undefined`, which excludes the instances an
/// applied candidate of the priority takes to a defined successor). Under `applied-blocks` that
/// rule applies there: the instance has no successor, and it is no final configuration, since a
/// final configuration is one no rule applies to (kk:t06-final-configuration). Under
/// `undefined-rhs-does-not-block` no rule of the priority applies there, and the rules of the
/// larger numbers are tried. The readings then differ at the instance in either of two ways:
///
/// - (a) some rule of a larger number applies there with a defined result: the instance has a
///   successor, which it has not under `applied-blocks`;
/// - (b) no rule of a larger number applies there: no rule of any priority applies to the
///   instance (the earlier priorities left it, and the rules of its own that apply all have a
///   right-hand side with no value), so it is a final configuration, which it is not under
///   `applied-blocks`. With no larger number in `below` this is every instance.
///
/// They agree at the instance only where it has no successor and is not final under
/// `undefined-rhs-does-not-block` either: some rule applies there under that reading and every
/// one that does has an empty result, which takes a rule (of a larger number, or of the
/// priority beside the entry's) whose right-hand side has a value there and whose `ensures`
/// empties its result. The step depends on the parameter where an entry
///
/// - may stand for a right-hand side with no value (`right_side_may_be_undefined`): a result
///   emptied by its `ensures` alone, its right-hand side shown defined, applies the rule under
///   both readings, so the instance has no successor and is not final under either; and an
///   undefined binding of the subject is no configuration under either;
/// - and has instances: its instances are not shown empty
///   ([`TrivialApplication::decided_undefined_instances`], the test the undefined part of a leaf
///   makes, `execute::entry_undefined_part`): their constraints, simplified with `max_iterations`
///   rounds, are neither `\bottom` nor refuted by a solver's `Unsat`. The raw constraints are no
///   such test: they may hold a ceiling of a ground application (¬⌈rangeLookup(m, 0)⌉) that only
///   its evaluation shows defined, and an entry whose instances are empty is no point at which
///   the readings differ.
///
/// It does not ask whether a rule of `below` applies, so it counts (a) and (b) alike and
/// over-approximates where another rule's `ensures` alone empties its result. Each test may only
/// over-approximate, so the step stops (strict mode) or records the reading (default mode)
/// wherever the readings could differ, and possibly at a step where they agree.
///
/// The simplification is the run's work, in the run's reading scope (no scope of its own): a
/// reading it takes is the run's, recorded in its scope (default mode), and a point it meets
/// where the run takes no reading is a stop of the run there: an entry not shown empty after
/// such a stop, or whose emptiness query was left undecided at a point it took no reading of
/// (`UndecidedCause::Point`), is returned with the point (`BlockingEntry::opened`), at which
/// the step stops, since whether its instances are empty, and so whether the step depends on
/// `rule-blocks-with-undefined-result` at all, rests on that point; an entry shown empty all
/// the same is so in every reading of it, and the stop is withdrawn. An entry shown empty with the
/// help of a reading lets the step go past it, which it would not do under another reading of
/// that parameter, so the facts its work noted that go to paths (`PathFact::on_paths`: the
/// readings, chosen values) are gathered in `blocking`, which [`with_blocking_reading`]
/// records on the step's result. The entry returned needs no such record: it blocks, which
/// takes `applied-blocks` (recorded) or stops (`blocking_answer`), and under `applied-blocks`
/// the step is the same whether its instances are empty or not. Its own undefined part
/// decides its emptiness again, with its work.
///
/// The rules of `below` that may apply at the entry returned are offered, where the run collects
/// the offered level ([`offer_blocked_rules`]).
fn blocking_entry<'t>(
    definition: &BackendDefinition,
    trivial: &'t [TrivialApplication],
    below: &[&[Arc<RewriteRule>]],
    max_iterations: usize,
    solver: &dyn SmtSolver,
    blocking: &mut Blocking,
) -> Stoppable<Option<BlockingEntry<'t>>> {
    for entry in trivial {
        if !entry.right_side_may_be_undefined {
            continue;
        }
        // A set whose emptiness the solver did not decide counts as one that may have an
        // instance, the weaker verdict here: the entry then blocks, which takes `applied-blocks`
        // (recorded) or stops at `rule-blocks-with-undefined-result` (`blocking_answer`). Either
        // way, where the instances are in fact empty, blocking on them withholds nothing from
        // the lower rules and makes no configuration final or not. A query undecided at a
        // hookless literal is undecided only in work that takes no reading (no scope, a
        // withholding or a strict scope); there the step stops at that point, which decides
        // whether it depends on `rule-blocks-with-undefined-result` at all, so no step is
        // decided by it.
        let mark = crate::open_point::stops();
        let (instances, work) = crate::path_facts::collect_with_diagnostics(|| {
            entry.decided_undefined_instances(definition, max_iterations, solver)
        });
        if let Some((_, emptiness)) = instances? {
            offer_blocked_rules(definition, entry, below);
            // The emptiness query itself may need a reading the work does not take (a hookless
            // literal, `UndecidedCause::Point`), which no stop marks.
            let unread = match emptiness {
                Refutation::Undecided(UndecidedCause::Point(point)) => Some(point),
                Refutation::Undecided(UndecidedCause::Solver(_))
                | Refutation::Refuted
                | Refutation::NotRefuted => None,
            };
            let mut opened = crate::open_point::stopped_since(&mark).or(unread);
            // A default-mode step never needs the emptiness to go on: under `applied-blocks`, the
            // reading it takes, the entry's instances have no successor whether they are empty
            // or not, so the step is the same either way. An emptiness left open only decides
            // whether the point is reached: the entry counts as possibly non-empty, the step
            // takes (and records) `applied-blocks` with what the work noted, and the stop the
            // work met is no stop of the step's. A strict step stops at the opened point.
            if opened.is_some()
                && crate::open_point::current() == Some(crate::open_point::ReadingMode::Default)
            {
                crate::open_point::withdraw_stops(mark);
                blocking.note_emptiness(&work);
                opened = None;
            }
            return Ok(Some(BlockingEntry { entry, opened }));
        }
        // Shown empty: the work that stopped at a point read the stop as no information (an
        // application left as written), so the refutation rests on the rest of its work and
        // holds in every reading of the point; the step does not depend on it there.
        crate::open_point::withdraw_stops(mark);
        blocking.note_emptiness(&work);
    }
    Ok(None)
}

/// The entry [`blocking_entry`] returned, with the points at which deciding its emptiness
/// stopped, taking no reading, if it did.
struct BlockingEntry<'t> {
    entry: &'t TrivialApplication,
    opened: Option<crate::open_point::OpenPoints>,
}

/// What a step's tests of `rule-blocks-with-undefined-result` ([`blocking_entry`]) leave to
/// record on its result ([`with_blocking_reading`]).
#[derive(Default)]
struct Blocking {
    /// Whether the step took `applied-blocks` at some entry.
    took: bool,
    /// The path facts (as diagnostics) of the work that showed an entry's instances empty, each
    /// once: the step went past that entry on them.
    emptiness: Vec<BackendDiagnostic>,
}

impl Blocking {
    /// Gather the facts of `work`, the work showing an entry's instances empty, that go to the
    /// paths resting on it (`PathFact::on_paths`).
    fn note_emptiness(&mut self, work: &[BackendDiagnostic]) {
        for diagnostic in work {
            let on_paths = crate::path_facts::PathFact::of_diagnostic(diagnostic)
                .is_some_and(|fact| fact.on_paths());
            if on_paths && !self.emptiness.contains(diagnostic) {
                self.emptiness.push(diagnostic.clone());
            }
        }
    }
}

/// Offer (`coverage::offer`) each rule of `below` that may apply at the instances of `entry`, an
/// undefined sub-case [`blocking_entry`] returned: under `undefined-rhs-does-not-block` it is
/// tried there, so it competes at the step though the step under `applied-blocks` never tries it
/// there. Which rules these are decides nothing of the step ([`blocking_entry`] reads none of
/// them): each test runs only where the run collects the offered level, isolated from the run
/// and in a scope that takes no reading, where an open point's weaker answer, "may apply", holds.
///
/// On a variable-free subject a rule may apply unless the match an attempt begins with fails on
/// the subject's term (`rule_probe`, an undecided match counting as one that may apply), the rule
/// index dropping a candidate only where that match fails (`rule::rule_index`): the subject is
/// one configuration, which no condition restricts further. On a subject with variables a rule
/// may apply unless its left-hand side clashes with the subject at a position no instance and no
/// simplification of the subject changes ([`clashes_at_every_instance`]): under an entry's
/// stronger condition the subject may simplify to a term whose heads the probe did not read
/// (the remainder's re-selection, `fold_lower_priority_groups`), while a clash holds of every
/// value the subject denotes. On either, a rule holding a literal whose element is open may
/// apply.
fn offer_blocked_rules(
    definition: &BackendDefinition,
    entry: &TrivialApplication,
    below: &[&[Arc<RewriteRule>]],
) {
    if !crate::coverage::offering() {
        return;
    }
    let subject = &entry.before.term;
    let mut probe = rule_probe(definition, &entry.before);
    let ground = subject.attributes().variables.is_empty();
    for rule in below.iter().flat_map(|rules| rules.iter()) {
        crate::coverage::offer(&rule.attributes.unique_id, || {
            let _withholding = crate::open_point::ReadingScope::withholding();
            !rule.computed_attributes.open_literals.is_empty()
                || if ground {
                    probe(rule.as_ref())
                } else {
                    !clashes_at_every_instance(definition, &rule.lhs, subject)
                }
        });
    }
}

/// Whether no instance of `subject` is an instance of `pattern`, a rule's left-hand side, by a
/// clash at a position whose root no valuation of the subject's variables and no simplification
/// of it changes. The walk descends from the roots of both together and reads only:
///
/// - two applications of symbols each declared `constructor` (with a free-constructor role, so
///   no `anywhere`, macro, alias or algebraic axiom, and in no overload relation, whose
///   equations may identify an application with another production's), with closed sort
///   arguments: distinct symbols clash, and one symbol with equal sort arguments and arity
///   clashes where some argument pair does. This is no confusion between constructors that head
///   no equation (a free-constructor role), which every reading of
///   `constructor-attribute-meaning` (kk:t396-ctor-attribute-alone, default
///   `constructors-unless-equated`) states, `kseq` and `dotk` included (kk:t104-kseq-attributes
///   adds nothing to a written text's theory under any of its readings), so the backend builds
///   it in at every site and records nowhere (as the matcher's constructor clashes);
/// - two injections with the same closed source and target sort, which clash where their
///   operands do: an injection is the embedding of its source sort in its target
///   (docs/compatibility.md, "Sorts of compiled terms"), so equal injections have equal operands:
///   injection injectivity, one of the injection axioms the unifier reads, a structural default
///   the backend builds in and records nowhere, beside the two readings above;
/// - two domain values of one closed sort with different texts, two distinct literals: a
///   literal's element is fixed where its text is read (`crate::literal`), and every value is
///   stored in its kind's canonical text (`term::domain`). At a hooked sort the hook makes
///   distinct canonical texts distinct elements; at an unhooked sort, whose values KORE gives no
///   domain and no axiom separates, that distinct token texts are distinct elements (and each
///   text one element) is sentence (a) of `hookless-token-literal` (`kk:t440-hookless-token-dv`),
///   read only where the walk takes the reading `distinct-elements`
///   (`hookless::decides_symbolically`: a default-mode scope, which records it). Elsewhere two
///   hookless literals do not clash: "no clash" is the weaker answer here, a rule that may
///   apply, so no step rests on the point;
/// - a conjunction on either side, which clashes where one of its conjuncts does.
///
/// Anything else may match: a variable on either side, a function or partial application, an
/// equation head, a collection, a symbol carrying no `constructor` attribute (an overload
/// greater among them), two injections of different sorts, an injection or a literal against
/// an application, and a sort variable. The walk reads no equation, rule or solver, and no
/// variable binding, so a non-linear pattern is read as its linear generalization: it only
/// over-approximates where a rule may apply.
/// Whether two domain values of one sort and different texts clash in
/// [`clashes_at_every_instance`]'s walk: in every reading, unless their separation rests on one
/// (`head::ReadingPair`). Hookless literals clash where the walk takes `distinct-elements`, and
/// the two zero tokens of a Float format where it takes `written-sign`, each in a default-mode
/// scope, which records it (`open_point::decides_symbolically`); so does a pair with an
/// above-range Float side whose two values differ under krust's pick `overflow-to-infinity`,
/// where the walk takes that pick, in a default-mode scope too. One that the pick reads as one
/// infinity never clashes, no reading separating it. "No clash" is the weaker answer.
fn clash_of_domain_values(pattern: &Term, subject: &Term) -> bool {
    use crate::term::head::ReadingPair;
    match ReadingPair::of_domain_values(pattern, subject) {
        None => true,
        Some(ReadingPair::HooklessTexts) => crate::hookless::decides_symbolically(),
        Some(pair @ ReadingPair::FloatZeroSigns) => crate::open_point::decides_symbolically(
            pair.point(),
            &[Some(crate::open_point::WRITTEN_SIGN)],
        ),
        Some(pair @ ReadingPair::FloatAboveRange) => crate::open_point::decides_symbolically(
            pair.point(),
            &[Some(crate::open_point::OVERFLOW_TO_INFINITY)],
        ),
        // No pair of domain values is kk:t764-array-sort's pair of applications.
        Some(ReadingPair::FloatAboveRangeOneInfinity | ReadingPair::ArrayRepresentations) => false,
    }
}

fn clashes_at_every_instance(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> bool {
    match (pattern.kind(), subject.kind()) {
        (TermKind::And(first, second), _) => {
            clashes_at_every_instance(definition, first, subject)
                || clashes_at_every_instance(definition, second, subject)
        }
        (_, TermKind::And(first, second)) => {
            clashes_at_every_instance(definition, pattern, first)
                || clashes_at_every_instance(definition, pattern, second)
        }
        (
            TermKind::DomainValue {
                sort: pattern_sort,
                value: pattern_value,
            },
            TermKind::DomainValue {
                sort: subject_sort,
                value: subject_value,
            },
        ) => {
            pattern_sort == subject_sort
                && !pattern_sort.has_variable()
                && pattern_value != subject_value
                && clash_of_domain_values(pattern, subject)
        }
        (
            TermKind::Injection {
                source: pattern_source,
                target: pattern_target,
                term: pattern_operand,
            },
            TermKind::Injection {
                source: subject_source,
                target: subject_target,
                term: subject_operand,
            },
        ) => {
            pattern_source == subject_source
                && pattern_target == subject_target
                && !pattern_source.has_variable()
                && !pattern_target.has_variable()
                && clashes_at_every_instance(definition, pattern_operand, subject_operand)
        }
        (
            TermKind::Application {
                symbol: pattern_symbol,
                sort_arguments: pattern_sorts,
                arguments: pattern_arguments,
            },
            TermKind::Application {
                symbol: subject_symbol,
                sort_arguments: subject_sorts,
                arguments: subject_arguments,
            },
        ) => {
            let declared_free = |symbol: &Symbol| {
                symbol.attributes.declares_constructor()
                    && symbol.attributes.head_role() == HeadRole::FreeConstructor
                    && !definition.overloads().is_overloaded(&symbol.name)
            };
            if !declared_free(pattern_symbol)
                || !declared_free(subject_symbol)
                || pattern_sorts.iter().any(Sort::has_variable)
                || subject_sorts.iter().any(Sort::has_variable)
            {
                return false;
            }
            if pattern_symbol.name != subject_symbol.name {
                return true;
            }
            // kk:t764-array-sort's pair is apart only under `representations`, which no work
            // takes (`open_point::separates_array_pair`): no clash, the weaker answer.
            if crate::term::array_pair(pattern, subject) {
                return false;
            }
            pattern_sorts == subject_sorts
                && pattern_arguments.len() == subject_arguments.len()
                && pattern_arguments
                    .iter()
                    .zip(subject_arguments)
                    .any(|(pattern, subject)| {
                        clashes_at_every_instance(definition, pattern, subject)
                    })
        }
        _ => false,
    }
}

/// How a step answers `rule-blocks-with-undefined-result` at `blocked` ([`blocking_entry`]):
/// `None` where it takes `applied-blocks` (default mode, which records it,
/// `open_point::takes_readings`) and goes on as that reading gives, the open point naming the
/// entry's rule otherwise, at which the step stops taking no reading (strict mode, or no
/// reading scope). Where deciding the entry's emptiness stopped at a point
/// (`BlockingEntry::opened`, set only outside default mode) the step stops there first: whether
/// the step depends on `rule-blocks-with-undefined-result` at all rests on that point's reading.
///
/// Where the entry's failing condition (`TrivialApplication::obligation`, its right-hand side's
/// definedness) is the opaque `\ceil` of a set whose value rests on the reading `hook-carries`
/// of hook-at-declared-sort, left so where the work withheld that reading, and the step's
/// subject and constraints do not already imply it, the right-hand side is defined under
/// `hook-carries` (the rule applies) and may have no value under the other reading, where
/// `rule-blocks-with-undefined-result` then decides the step: outside default mode the point is
/// asked as a rule attempt asks it ([`crate::definedness::ask_element_value_at_step`]), and a
/// stop there names both points (a8 Q61, 2026-12-04), hook-at-declared-sort first: the other
/// bears only under its reading other than `hook-carries` (`open_point::BEARS_UNDER`). The stop
/// is joint, and so conditional (`OpenPointsKind::Conditional`): the answer needs
/// hook-at-declared-sort, and rule-blocks-with-undefined-result only where hook-at-declared-sort
/// is not `hook-carries`; a reading of rule-blocks-with-undefined-result alone does not answer
/// it, so it is not alternatives. A default-mode step took `hook-carries` in the walk already and asks nothing
/// more here.
fn blocking_answer(blocked: &BlockingEntry<'_>) -> Option<IndeterminateReason> {
    let rule_id = blocked.entry.rule_id.clone();
    if let Some(points) = blocked.opened {
        return Some(IndeterminateReason::OpenPoint {
            rule_id,
            points,
            at: super::OpenPointAt::Step,
        });
    }
    let point = crate::open_point::OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
    if let Some(element) = withheld_right_side(blocked.entry) {
        let points = crate::open_point::OpenPoints::joint(element.iter().chain([point]))
            .expect("a stop names a point");
        return Some(IndeterminateReason::OpenPoint {
            rule_id,
            points,
            at: super::OpenPointAt::Step,
        });
    }
    if crate::open_point::takes_readings(point, &[applied_blocks()]) {
        return None;
    }
    Some(IndeterminateReason::OpenPoint {
        rule_id,
        points: point.into(),
        at: super::OpenPointAt::Step,
    })
}

/// Where `entry`'s failing condition (`TrivialApplication::obligation`, the carried definedness
/// of its rule's right-hand side) is the opaque `\ceil` of a set whose value rests on the reading
/// `hook-carries` of hook-at-declared-sort, which the work withheld, and the entry's subject and
/// constraints do not imply it: the point that the step, outside default mode, stops at there
/// (asked as a rule attempt asks it, [`crate::definedness::ask_element_value_at_step`]). `None`
/// in default mode, which took `hook-carries` in the walk already, and where the condition is
/// another or implied.
fn withheld_right_side(entry: &TrivialApplication) -> Option<crate::open_point::OpenPoints> {
    if crate::open_point::current() == Some(crate::open_point::ReadingMode::Default) {
        return None;
    }
    let mark = crate::open_point::stops();
    crate::definedness::ask_element_value_at_step(
        std::slice::from_ref(&entry.obligation),
        &entry.before.term,
        &entry.before.constraints,
    );
    crate::open_point::stopped_since(&mark)
}

/// How a productive step answers the readings its successors' existence rests on, past
/// `rule-blocks-with-undefined-result` ([`blocking_answer`]): the open point naming the rule of
/// the first entry of `trivial` whose right-hand side's definedness is the withheld `\ceil` of a
/// set whose value rests on `hook-carries` ([`withheld_right_side`]), `None` where there is none.
///
/// Such a rule applies and gives its successor under `hook-carries`, under which the set has its
/// value; under the other reading of hook-at-declared-sort the set may have none
/// (kk:t207-hook-result-sort), and the rule then gives no successor there. The step's successor
/// set differs between the readings even where another rule of the priority takes the entry's
/// instances (its `undefined` part empty, so no later rule waits on it and
/// `rule-blocks-with-undefined-result` does not bear): the step depends on the point alone, and
/// a strict step stops there rather than carrying the opaque condition on the successor
/// silently (a8, 2026-12-04, on Q50). A default-mode step took `hook-carries` and asks nothing.
fn withheld_successor_answer(trivial: &[TrivialApplication]) -> Option<IndeterminateReason> {
    trivial
        .iter()
        .filter(|entry| entry.right_side_may_be_undefined)
        .find_map(|entry| {
            withheld_right_side(entry).map(|points| IndeterminateReason::OpenPoint {
                rule_id: entry.rule_id.clone(),
                points,
                at: super::OpenPointAt::Step,
            })
        })
}

/// `result`, a step whose tests of `rule-blocks-with-undefined-result` left `blocking`, with
/// what they rest on recorded on every candidate, remainder and undefined sub-case it gives:
/// `applied-blocks` where the step took it (`Blocking::took`), and the path facts of the work
/// that showed an entry's instances empty (`Blocking::emptiness`). Which instances have no
/// successor, and so what the step's successor set is, rests on them. A step that took none and
/// went past no entry on such facts is `result` itself.
fn with_blocking_reading(
    mut result: Stoppable<RewriteResult>,
    blocking: Blocking,
) -> Stoppable<RewriteResult> {
    let mut recorded = Vec::new();
    if blocking.took {
        recorded.push(BackendDiagnostic::ParameterReading(applied_blocks()));
    }
    extend_distinct(&mut recorded, &blocking.emptiness);
    if recorded.is_empty() {
        return result;
    }
    let record = |diagnostics: &mut Vec<BackendDiagnostic>| {
        extend_distinct(diagnostics, &recorded);
    };
    match &mut result {
        Ok(RewriteResult::Finished(applied)) => record(&mut applied.diagnostics),
        Ok(RewriteResult::Branch {
            branches,
            remainder,
            trivial,
            ..
        }) => {
            for applied in branches {
                record(&mut applied.diagnostics);
            }
            if let Some(remainder) = remainder {
                record(&mut remainder.diagnostics);
            }
            for entry in trivial {
                record(&mut entry.diagnostics);
            }
        }
        Ok(RewriteResult::Trivial(_, trivial)) => {
            for entry in trivial {
                record(&mut entry.diagnostics);
            }
        }
        _ => {}
    }
    result
}

/// `result`, a step from `pattern`, with the open alternative of the registry row
/// rewrite-free-set-variable (kk:t411-rewrite-free-set-variable) where a rule whose left side
/// holds a set variable applied in it.
///
/// Such a rule's attempt took the reading `model-condition` (`apply::set_variable_answer`) and
/// bound each set variable to one element: its candidates are the diagonal successors, which
/// every model has. Under `model-condition` a model may also have cross edges (`a(n) => b(m)`
/// through `a(@X) => b(@X)`, witnessed by `@X = {n, m}`), which the step does not name, so its
/// successor set is not complete. The step keeps its candidates and gains a remainder that names
/// the point, of the kind `UndecidedStep::Incomplete` (`RemainderBranch::indeterminate`),
/// standing for those unnamed successors: its pattern is the step's subject, it holds no instance
/// of its own, and every consumer of an undecided remainder withholds what rests on completeness
/// (an execution ends it as an `Indeterminate` leaf beside the candidates it goes on with, also
/// when it stops at branches, a search reports it incomplete, a proof cannot close over it). The
/// reading is recorded on that remainder and on each of the rules' candidates and undefined
/// sub-cases. A remainder the step already has (its subject's part where no rule applies, such
/// as where a candidate's `requires` fails) is the one slot: it holds instances no candidate
/// covers, so it is left undecided with the point as `UndecidedStep::Indeterminate`, a branch
/// beside the candidates, unless it is undecided already, which withholds its own stuck answer
/// too.
fn with_set_variable_alternative(
    pattern: &Pattern,
    result: Stoppable<RewriteResult>,
) -> Stoppable<RewriteResult> {
    let (original, mut branches, remainder, mut trivial) = match result? {
        RewriteResult::Finished(applied) if applied.identity.binds_set_variable => {
            (pattern.clone(), vec![applied], None, Vec::new())
        }
        RewriteResult::Branch {
            original,
            branches,
            remainder,
            trivial,
        } if branches
            .iter()
            .any(|applied| applied.identity.binds_set_variable)
            || trivial.iter().any(|entry| entry.binds_set_variable) =>
        {
            (original, branches, remainder, trivial)
        }
        RewriteResult::Trivial(original, trivial)
            if trivial.iter().any(|entry| entry.binds_set_variable) =>
        {
            (original, Vec::new(), None, trivial)
        }
        other => return Ok(other),
    };
    let reading = BackendDiagnostic::ParameterReading(super::apply::model_condition());
    let record = |diagnostics: &mut Vec<BackendDiagnostic>| {
        if !diagnostics.contains(&reading) {
            diagnostics.push(reading.clone());
        }
    };
    let mut rule_ids = Vec::<String>::new();
    for (binds, rule_id, diagnostics) in branches
        .iter_mut()
        .map(|applied| {
            (
                applied.identity.binds_set_variable,
                &applied.unique_id,
                &mut applied.diagnostics,
            )
        })
        .chain(trivial.iter_mut().map(|entry| {
            (
                entry.binds_set_variable,
                &entry.rule_id,
                &mut entry.diagnostics,
            )
        }))
    {
        if binds {
            if !rule_ids.contains(rule_id) {
                rule_ids.push(rule_id.clone());
            }
            record(diagnostics);
        }
    }
    let open = IndeterminateReason::OpenPoint {
        rule_id: rule_ids
            .first()
            .cloned()
            .expect("a rule binding a set variable applied"),
        points: crate::open_point::OpenPoint::REWRITE_FREE_SET_VARIABLE.into(),
        at: super::OpenPointAt::Step,
    };
    let remainder = match remainder {
        // The remainder the step has holds instances no candidate covers (where a candidate's
        // `requires` fails, or a lower group's part): taking the point there leaves those
        // instances undecided, so the step branches over them (`UndecidedStep::Indeterminate`).
        Some(mut remainder) => {
            if remainder.indeterminate.is_none() {
                remainder.indeterminate = Some(UndecidedStep::Indeterminate(open));
                record(&mut remainder.diagnostics);
            }
            remainder
        }
        // Every instance is covered: the remainder holds none of its own and withholds only the
        // completeness of the candidates' successors (`UndecidedStep::Incomplete`).
        None => RemainderBranch {
            pattern: original.clone(),
            rule_ids,
            effects: Vec::new(),
            simplifications: Vec::new(),
            indeterminate: Some(UndecidedStep::Incomplete(open)),
            written: Vec::new(),
            diagnostics: vec![reading.clone()],
            observations: Vec::new(),
        },
    };
    Ok(RewriteResult::Branch {
        original,
        branches,
        remainder: Some(remainder),
        trivial,
    })
}

/// `result`, a step from `pattern`, with the withheld completeness of a step through a rule whose
/// left-hand side matched by one instance at a non-free head (kk:t493, `apply::by_instance`).
///
/// A rule written `f(X) => r` matched against `f(t)`, `f` a function or another symbol no
/// sentence states injective, binds `X = t`: an instance of the rule, so its step is a step.
/// But equal applications of `f` need not have equal arguments, so other bindings may match the
/// same subject and give other successors, which the step does not name: its successor set is
/// not shown complete. As in [`with_set_variable_alternative`], the step keeps its candidates
/// and gains a remainder of the kind `UndecidedStep::Incomplete` standing for those unnamed
/// successors, its pattern the step's subject, naming the missing fact (the head's injectivity,
/// `MissingFact::Injectivity`, the named silence unstated-symbol-fact). A remainder the step
/// already has holds instances no candidate covers (where a candidate's `requires` fails at the
/// instance): it is left undecided with the fact as `UndecidedStep::Indeterminate`, unless it is
/// undecided already.
fn with_instance_alternative(
    pattern: &Pattern,
    result: Stoppable<RewriteResult>,
) -> Stoppable<RewriteResult> {
    let (original, branches, remainder, trivial) = match result? {
        RewriteResult::Finished(applied) if applied.instance_head.is_some() => {
            (pattern.clone(), vec![applied], None, Vec::new())
        }
        RewriteResult::Branch {
            original,
            branches,
            remainder,
            trivial,
        } if branches
            .iter()
            .any(|applied| applied.instance_head.is_some())
            || trivial.iter().any(|entry| entry.instance_head.is_some()) =>
        {
            (original, branches, remainder, trivial)
        }
        RewriteResult::Trivial(original, trivial)
            if trivial.iter().any(|entry| entry.instance_head.is_some()) =>
        {
            (original, Vec::new(), None, trivial)
        }
        other => return Ok(other),
    };
    let (rule_ids, open) =
        instance_cause(&branches, &trivial).expect("a rule matched by one instance applied");
    let remainder = match remainder {
        // Instances no candidate covers, left undecided: the step branches over them.
        Some(mut remainder) => {
            if remainder.indeterminate.is_none() {
                remainder.indeterminate = Some(UndecidedStep::Indeterminate(open));
            }
            remainder
        }
        // Every instance is covered: the remainder withholds only the completeness of the
        // candidates' successors.
        None => RemainderBranch {
            pattern: original.clone(),
            rule_ids,
            effects: Vec::new(),
            simplifications: Vec::new(),
            indeterminate: Some(UndecidedStep::Incomplete(open)),
            written: Vec::new(),
            diagnostics: Vec::new(),
            observations: Vec::new(),
        },
    };
    Ok(RewriteResult::Branch {
        original,
        branches,
        remainder: Some(remainder),
        trivial,
    })
}

/// Where some of `branches` and `trivial` matched by one instance at a non-free head
/// (`apply::by_instance`): the rules of those, in order and each once, and the cause their step
/// withholds its exactness under, the first one's head's injectivity
/// (`MissingFact::Injectivity`) naming the first one's rule. `None` where every match among them
/// is forced.
fn instance_cause(
    branches: &[AppliedRule],
    trivial: &[TrivialApplication],
) -> Option<(Vec<String>, IndeterminateReason)> {
    let mut rule_ids = Vec::<String>::new();
    let mut first_head = None;
    for (rule_id, head) in branches
        .iter()
        .map(|applied| (&applied.unique_id, &applied.instance_head))
        .chain(
            trivial
                .iter()
                .map(|entry| (&entry.rule_id, &entry.instance_head)),
        )
    {
        if let Some(head) = head {
            if !rule_ids.contains(rule_id) {
                rule_ids.push(rule_id.clone());
            }
            first_head.get_or_insert_with(|| head.clone());
        }
    }
    let open = IndeterminateReason::UnstatedFact {
        rule_id: rule_ids.first()?.clone(),
        fact: crate::matching::MissingFact::Injectivity(first_head?),
    };
    Some((rule_ids, open))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn rewrite_step_all(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    subject_definedness: SubjectDefinedness<'_>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
) -> Stoppable<RewriteResult> {
    let mut blocking = Blocking::default();
    let result = rewrite_step_all_ranked(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        subject_definedness,
        io,
        ground_halt,
        &mut blocking,
    );
    let result = with_blocking_reading(result, blocking);
    let result = with_set_variable_alternative(pattern, result);
    let result = with_instance_alternative(pattern, result);
    // The successor count is not asked here: a step's answer does not depend on it (ruling a8,
    // which sites ask t400; [`introduced_count`]).
    with_order_readings(definition, pattern, result)
}

/// What fixes the count of the applications of symbols kk:t400-ctor-functional's reader's test
/// selects that `term`, a step's successor as its normalization settles it, holds and the
/// step's match (`bound`) did not bind, read beside `written`, the rule's right side as written
/// (`Term::introduced_selected_count`); `None` where it holds none.
///
/// A rewrite axiom states that each element of its left side has a successor among the
/// elements of its right side, not that every one of them is: an application the right side
/// writes denotes exactly one element at each match under `one-value` and may denote several
/// under `at-least-one`. An application the match bound was in the state before the step, and
/// the right side's variable it is bound to denotes one element of it at each match, so it adds
/// no count of its own. The step itself owes nothing on this count: its successors lie among
/// the elements of the built term in every reading (ruling a8, which sites ask t400). What is
/// computed here is carried on the successor state as owed and asked only where a decision
/// claims each element of the term is reached or counts the states: an end leaf, a search's
/// result bound, a single successor under `StopAtBranch` or a stop rule (`execute`).
pub(super) fn introduced_count(
    definition: &BackendDefinition,
    written: &Term,
    bound: &crate::substitution::Substitution,
    term: &Term,
) -> Option<crate::term::WrittenSelectedCount> {
    // The heads whose applications the normalization rewrites only by rebuilding them from
    // their arguments: a free constructor or an unhooked plain symbol (no attribute gives it a
    // role, so only an equation indexed at it rewrites it at its root), outside an overload
    // family, that no function or simplification equation is indexed at, and an injection where
    // none is indexed at injections. None where an equation is indexed at a variable or a
    // conjunction, which may rewrite any node.
    let theories = [
        definition.function_theory(),
        definition.simplification_theory(),
    ];
    let indexed =
        |index: &crate::rule::TermIndex| theories.iter().any(|theory| theory.contains_key(index));
    let anything =
        indexed(&crate::rule::TermIndex::Variable) || indexed(&crate::rule::TermIndex::And);
    let followed = |node: &Term| {
        !anything
            && match node.kind() {
                crate::term::TermKind::Application { symbol, .. } => {
                    let rebuilt = match symbol.attributes.head_role() {
                        crate::term::HeadRole::FreeConstructor => true,
                        crate::term::HeadRole::Plain => symbol.attributes.hook.is_none(),
                        _ => false,
                    };
                    rebuilt
                        && symbol.attributes.overload_family.is_none()
                        && !indexed(&crate::rule::term_index(node))
                }
                crate::term::TermKind::Injection { .. } => {
                    !indexed(&crate::rule::TermIndex::Injection)
                }
                _ => false,
            }
    };
    term.introduced_selected_count(written, bound, &followed)
}

/// What a state owes on kk:t400-ctor-functional's `constructor-term-value-count`: the readings
/// that fix how many elements the selected applications its path's steps wrote, and that its
/// term still may hold, denote ([`introduced_count`]), and the rule of the latest step that
/// added to it. An execution's state carries it (`execute::ExecutionState::owed_count`), and so
/// does a search's (`search::SearchWorkState::owed`).
///
/// A step `a => b` states that each element of `a` has a successor among the elements of `b`,
/// which holds under `one-value` and `at-least-one` alike, so the step owes nothing on `b`'s
/// count. What rests on it is a claim that each element of `b` is reached (an end: a final,
/// depth-bound or terminal leaf, a search's result), or a count of states (a single successor
/// under `StopAtBranch` or a stop rule, a search's result bound). The count is carried to such
/// a site and asked there ([`ask_owed_count`]; ruling a8, which sites ask t400: the end, not
/// the step).
///
/// It is carried by reading, not by occurrence: a later step keeps a reading only where the
/// term it builds still holds a selected application whose count rests on it
/// ([`carry_owed_count`]). An owed application can reach a later state only through a variable
/// its rule's match bound, as every other node the step's successor holds is the step's own, so
/// where none holds the reading the owed occurrence left the term (`a => b`, `b => 1` ends at
/// `1` owing nothing). Where one does, the debt is kept though that application may be another
/// one, the configuration's own: an over-ask, conservative, since the reading is then asked of
/// an end that may not rest on it.
#[derive(Clone, Debug)]
pub(crate) struct OwedCount {
    count: crate::term::WrittenSelectedCount,
    rule_id: String,
}

impl OwedCount {
    /// The readings the count asks: all that an ask of it reads ([`owed_count_answered`]), and
    /// all that a later step's carry reads of it beside the term ([`carry_owed_count`]), the
    /// rule it names being only the cause a strict stop reports.
    pub(crate) fn asked(&self) -> crate::term::WrittenSelectedCount {
        self.count
    }

    /// A count asking `count`'s readings, as a step by a rule named `owing` would leave it.
    #[cfg(test)]
    pub(crate) fn owing(count: crate::term::WrittenSelectedCount) -> Self {
        Self {
            count,
            rule_id: "owing".to_owned(),
        }
    }
}

/// What a step adds to the count its successor owes ([`written_successor`]): its rule's right
/// side as written with its match, where the right side writes an application of a selected
/// symbol, and the count of the constructors in the bindings the right side writes more than
/// once (`AppliedRule::repeated_count`).
#[derive(Clone, Debug)]
pub(crate) struct WrittenSuccessor {
    written: Option<(Term, Arc<Substitution>)>,
    repeated: Option<crate::term::WrittenSelectedCount>,
}

impl WrittenSuccessor {
    /// What the step adds to the count of `term`, its successor as its normalization settles
    /// it: the selected applications it introduced ([`introduced_count`]) and the repeated
    /// bindings' count.
    fn added(
        &self,
        definition: &BackendDefinition,
        term: &Term,
    ) -> Option<crate::term::WrittenSelectedCount> {
        let introduced = self
            .written
            .as_ref()
            .and_then(|(written, bound)| introduced_count(definition, written, bound, term));
        crate::term::WrittenSelectedCount::joined(introduced, self.repeated)
    }
}

/// What `applied`'s step adds to the count its successor owes, read beside the successor's
/// normalized term ([`carry_owed_count`]): its rule's right side as written with its match,
/// where it writes an application of a selected symbol (`AppliedRule::written_count`), and the
/// count of the bindings it writes more than once (`AppliedRule::repeated_count`). `None` where
/// it adds nothing.
pub(crate) fn written_successor(applied: &AppliedRule) -> Option<WrittenSuccessor> {
    let written = applied
        .written_count
        .and(applied.written_right_side.0.clone())
        .map(|written| (written, applied.substitution.clone()));
    (written.is_some() || applied.repeated_count.is_some()).then_some(WrittenSuccessor {
        written,
        repeated: applied.repeated_count,
    })
}

/// The count `pattern` owes ([`OwedCount`]), `pattern` being the successor of a step by
/// `rule_id` once its normalization shows it defined, `owed` what the state before the step
/// owed, and `written` what the step adds ([`written_successor`]). The step adds the count of
/// the selected applications it introduced ([`introduced_count`]) and of the constructors in
/// the bindings its right side writes more than once; a reading owed before the step is kept
/// only where the successor's term or constraints still hold a selected application whose count
/// rests on it, an owed one being able to reach the successor only through a variable the match
/// bound.
pub(crate) fn carry_owed_count(
    definition: &BackendDefinition,
    owed: Option<OwedCount>,
    pattern: &Pattern,
    written: Option<&WrittenSuccessor>,
    rule_id: &str,
) -> Option<OwedCount> {
    let fresh = written.and_then(|written| written.added(definition, &pattern.term));
    let kept = owed.and_then(|owed| {
        let added = fresh.unwrap_or_default();
        let beyond = owed.count.without(added);
        if beyond == crate::term::WrittenSelectedCount::default() {
            return Some(owed);
        }
        let mut held = pattern.term.written_selected_count();
        for predicate in &pattern.constraints {
            predicate.visit_terms(&mut |term| {
                held =
                    crate::term::WrittenSelectedCount::joined(held, term.written_selected_count());
            });
        }
        let held = held.unwrap_or_default();
        let count = owed.count.and(held);
        (count != crate::term::WrittenSelectedCount::default()).then_some(OwedCount {
            count,
            rule_id: owed.rule_id,
        })
    });
    match (fresh, kept) {
        (Some(fresh), kept) => Some(OwedCount {
            count: crate::term::WrittenSelectedCount::joined(
                Some(fresh),
                kept.map(|kept| kept.count),
            )
            .unwrap_or(fresh),
            rule_id: rule_id.to_owned(),
        }),
        (None, kept) => kept,
    }
}

/// Ask `owed` where a claim rests on it ([`OwedCount`]: an end, a search's result, a count of
/// states), with the path facts the asking noted (`open_point::written_successor_count_stop`):
/// a default-mode run records the readings, which the caller puts on what it reports; a strict
/// run with no named reading stops there, the reason returned naming the latest rule that added
/// to the count; work no run answers with takes the claim as it is.
pub(crate) fn ask_owed_count(
    owed: &OwedCount,
) -> (Option<IndeterminateReason>, Vec<BackendDiagnostic>) {
    let (stopped, facts) =
        crate::path_facts::owned(|| crate::open_point::written_successor_count_stop(owed.count));
    (
        // Every caller asks where a claim about a reached state rests on the count (an end: a
        // search's result, bound entry and witness; `execute`'s `end_halt` asks through
        // [`ask_owed_count_at_end`], for a probe's mark too), so the stop stands at an end.
        stopped.map(|points| IndeterminateReason::OpenPoint {
            rule_id: owed.rule_id.clone(),
            points,
            at: super::OpenPointAt::End,
        }),
        crate::path_facts::diagnostics(&facts),
    )
}

/// [`ask_owed_count`] at an execution's end leaf, whose own claim alone rests on the count: the
/// readings are given to the caller for that leaf and reach no collection and no run record
/// (`path_facts::aside`). The count decides no successor set and no path (a step `a => b` holds
/// in every reading, and a merge of equal states rests on no count, `b ∨ b = b`), so no other
/// leaf rests on it: neither one of the same step's that a collection around the end would give
/// it, nor one that the run's end gives every fact the run noted (a state-set leaf another may
/// absorb, a leaf of a run bounded by its work), such as the undecided undefined part of a split
/// that stays at the start and claims no end.
pub(crate) fn ask_owed_count_at_end(
    owed: &OwedCount,
) -> (Option<IndeterminateReason>, Vec<BackendDiagnostic>) {
    let mark = crate::path_facts::marker();
    let stopped =
        crate::path_facts::aside(|| crate::open_point::written_successor_count_stop(owed.count));
    (
        // The stop stands at the end leaf, as every [`ask_owed_count`] stop does.
        stopped.map(|points| IndeterminateReason::OpenPoint {
            rule_id: owed.rule_id.clone(),
            points,
            at: super::OpenPointAt::End,
        }),
        crate::path_facts::diagnostics(&crate::path_facts::since(mark)),
    )
}

/// [`ask_owed_count`] where a count of states rests on `owed`, the count a matched state's path
/// owes (`state_match`): a reach or a refutation counts the state as one reached state, which
/// rests on how many elements the selected applications its path's steps wrote denote. It is
/// asked in the enclosing scope, the state's match's own, apart from the run
/// (`open_point::read_apart`): a default-mode reading is the match's, listed with the state it
/// counts, as an end's is the end's alone ([`ask_owed_count_at_end`]); a strict scope, which
/// withholds where a run's would stop, takes none. Whether the count was read.
pub(crate) fn owed_count_answered(owed: &OwedCount) -> bool {
    crate::open_point::written_successor_count_read(owed.count)
}

/// What `applied`'s step adds to its successor's count once its normalization settles it
/// ([`written_successor`]: [`introduced_count`] and the repeated bindings' count), where a
/// decision about the step itself rests on the count: that the candidate is its state's one
/// successor (`execute`, a single candidate under `StopAtBranch` or a stop rule). `None` where
/// the successor is not shown defined, or the step adds nothing.
///
/// The normalization is the step's own where it did one of this successor, else one done here
/// under the step's options and console, kept on the candidate where it shows the successor
/// defined, so the successor takes it instead of repeating it. Where it shows the successor
/// undefined, stops at an open point, runs out of a resource of its own (native stack, or a
/// hook module's fuel, memory, time or stack), or fails, the successor is not settled, and
/// nothing is counted: the successor's own normalization meets that point first and reports
/// it, every stop met here being withdrawn (`open_point::withdraw_stops`) as the successor's to
/// report, and the stops of this kind the run counts withdrawn from its count
/// (`StackStopCount::withdraw`), each being counted once, at the successor. A stop of the run (a
/// cancellation, a spent poll budget) and the step's deadline bound the run's work, not this
/// normalization's: they are the step's, and go up as every stop of its work does.
pub(super) fn successor_introduced_count(
    definition: &BackendDefinition,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    io: Option<&ExecutionIoState>,
    applied: &mut AppliedRule,
) -> Stoppable<Option<crate::term::WrittenSelectedCount>> {
    let Some(written) = written_successor(applied) else {
        return Ok(None);
    };
    if let Some(normalization) = &applied.normalized.0
        && normalization.is_of(&applied.pattern)
    {
        return Ok(normalization
            .term()
            .and_then(|term| written.added(definition, term)));
    }
    let mark = crate::open_point::stops();
    let stack_stops = crate::stop::StackStopCount::start();
    let rule = applied.observing_rule();
    let checked = crate::path_facts::observed_by(
        || Some(rule.clone()),
        || {
            super::execute::normalize_successor_unnoted(
                definition,
                &applied.pattern,
                &applied.before.constraints,
                simplification_options,
                solver,
                applied.io.as_ref().or(io),
            )
        },
    );
    let checked = match checked {
        Err(stop)
            if matches!(
                stop.cause(),
                crate::stop::StopCause::StackExhausted(_)
                    | crate::stop::StopCause::HookExhausted { .. }
            ) =>
        {
            let _met_again_at_the_successor = stop.into_cause();
            crate::open_point::withdraw_stops(mark);
            stack_stops.withdraw();
            return Ok(None);
        }
        checked => checked?,
    };
    let normalization = match checked {
        SuccessorCheck {
            undefined: None,
            normalization: Some(normalization),
            ..
        } => normalization,
        _ => {
            crate::open_point::withdraw_stops(mark);
            stack_stops.withdraw();
            return Ok(None);
        }
    };
    drop(stack_stops);
    let count = normalization
        .term()
        .and_then(|term| written.added(definition, term));
    applied.normalized = NormalizedSuccessor(Some(Arc::new(normalization)));
    Ok(count)
}

#[allow(clippy::too_many_arguments)]
fn rewrite_step_all_ranked(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    subject_definedness: SubjectDefinedness<'_>,
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    blocking: &mut Blocking,
) -> Stoppable<RewriteResult> {
    let _apart = crate::rule::ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let _hook_values = crate::deferred::HookValueScope::enter(definition);
    let _span = measure::algorithm_span(Algorithm::BackendRewriteStep);
    if let Some(open) = open_rule_order(definition, pattern) {
        return Ok(open);
    }
    let subject = subject_index(definition, &pattern.term);
    let priority_groups = applicable_rewrite_groups(definition, &subject);
    if priority_groups.is_empty() {
        return stuck_subject(definition, pattern, subject_definedness.restriction());
    }
    // The step stops at its first productive or undecided group: the rules it never tries on
    // the subject are offered (`crate::coverage::Selection`), the lower groups' rules among them,
    // which are tried only on the remainder.
    let selection = Selection::new(
        by_priority(&priority_groups),
        every,
        rule_probe(definition, pattern),
    );
    let mut visited = 0;
    let outcome = first_productive_group(
        definition,
        pattern,
        selection.groups().map(|(priority, rules)| {
            visited = priority;
            rules
        }),
        fresh_counter,
        simplification_options,
        solver,
        subject_definedness,
        io,
        ground_halt,
    )?;
    Ok(match outcome {
        PriorityGroupOutcome::NotProductive => {
            stuck_subject(definition, pattern, subject_definedness.restriction())?
        }
        PriorityGroupOutcome::Undecided { step, stopped_at } => {
            drop(selection);
            if let Some(at) = stopped_at {
                enter_untried_rules(
                    definition,
                    pattern,
                    &priority_groups[&visited][at + 1..],
                    subject_definedness.assumed(),
                    simplification_options,
                );
            }
            step.into_result(pattern.clone())
        }
        PriorityGroupOutcome::Productive {
            mut branches,
            mut trivial,
            mut remainder,
        } => {
            drop(selection);
            // Whether the group's undefined sub-cases block the larger priority numbers, and so
            // whether their instances are final, is `rule-blocks-with-undefined-result`.
            if let Some(entry) = blocking_entry(
                definition,
                &trivial,
                &groups_below(&priority_groups, visited),
                simplification_options.max_iterations,
                solver,
                blocking,
            )? {
                match blocking_answer(&entry) {
                    Some(reason) => {
                        return Ok(RewriteResult::Indeterminate {
                            pattern: pattern.clone(),
                            reason,
                        });
                    }
                    None => blocking.took = true,
                }
            }
            if let Some(reason) = withheld_successor_answer(&trivial) {
                return Ok(RewriteResult::Indeterminate {
                    pattern: pattern.clone(),
                    reason,
                });
            }
            let mut groups = priority_groups;
            groups.retain(|priority, _| *priority > visited);
            fold_lower_priority_groups(
                definition,
                &mut branches,
                &mut trivial,
                &mut remainder,
                LowerGroups {
                    selected_for: subject,
                    visited,
                    groups,
                },
                fresh_counter,
                simplification_options,
                solver,
                subject_definedness,
                ground_halt,
                blocking,
            )?;
            classify_first_group(pattern, branches, trivial, remainder)
        }
    })
}

/// The former lazy All-mode step, retained only as an independent differential-test oracle.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn rewrite_step_all_first_group_for_tests(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    assume_initial_defined: bool,
) -> Stoppable<RewriteResult> {
    let _span = measure::algorithm_span(Algorithm::BackendRewriteStep);
    if let Some(open) = open_rule_order(definition, pattern) {
        return Ok(open);
    }
    let subject = subject_index(definition, &pattern.term);
    let priority_groups = applicable_rewrite_groups(definition, &subject);
    if priority_groups.is_empty() {
        return stuck(definition, pattern);
    }
    Ok(
        match first_productive_group(
            definition,
            pattern,
            priority_groups.values(),
            fresh_counter,
            simplification_options,
            solver,
            SubjectDefinedness::of_assumption(assume_initial_defined),
            None,
            false,
        )? {
            PriorityGroupOutcome::NotProductive => stuck(definition, pattern)?,
            PriorityGroupOutcome::Undecided { step, .. } => step.into_result(pattern.clone()),
            PriorityGroupOutcome::Productive {
                branches,
                trivial,
                remainder,
            } => classify_first_group(pattern, branches, trivial, remainder),
        },
    )
}

/// The priority groups below the first productive one, with the rule-selection keys of the term
/// they were selected for.
struct LowerGroups {
    /// The whole selection key, including whether the term's root is fixed: two terms with one
    /// term index and equal cell keys are offered different buckets when one root is fixed and
    /// the other is not, so a key without that fact would reuse groups selected for the other.
    selected_for: SubjectKey,
    /// The priority of the last group applied.
    visited: u64,
    /// Every priority of the selection above `visited`, each with its candidates.
    groups: BTreeMap<u64, Vec<Arc<RewriteRule>>>,
}

/// Apply each lower priority group once, in priority order, to the remainder. A rule of a lower
/// priority applies only to the instances to which no rule of a higher priority applies, and the
/// remainder is exactly those instances of the parent pattern, so each group is offered precisely
/// the states its priority admits. Applications and trivial sub-cases from later groups are
/// retained in the same step.
/// No lower group receives execution IO because a remainder only carries constraints.
///
/// The rule index drops a candidate only when matching it against the term the index keys were
/// computed from fails (`rule::rule_index`). A remainder is simplified under its own, stronger
/// path condition before a lower group sees it, and simplification can rewrite the very heads
/// the keys read: an `anywhere` equation turns an overloaded application into a different
/// constructor, a function evaluates to a constructor, a new `<k>` cell appears, an equation-head
/// root gains or loses the evidence that fixes it (`rule::subject_index`). So each lower
/// group's candidates are those selected for the term the group is applied to: whenever a
/// simplification changes the remainder's keys, the lower priorities are selected again for it,
/// from just above the last priority applied. Keys that did not change select the same rules.
///
/// Invariant: `remainder` is the part of the parent pattern that no visited group covers, and
/// `lower.groups` holds, for every priority above `lower.visited`, the candidates selected for
/// keys `lower.selected_for`, which are the current remainder term's once it is simplified.
///
/// A failure leaves the remainder undecided (`RemainderBranch::indeterminate`) beside the
/// decided candidates. A stop is returned instead: the remainder's successors, and so the step's
/// successor set, have no answer. A visited group that applied by one instance at a non-free
/// head leaves its remainder undecided too ([`instance_cause`]): it is not shown to be the
/// instances no rule of that group applies to.
#[allow(clippy::too_many_arguments)]
fn fold_lower_priority_groups(
    definition: &BackendDefinition,
    branches: &mut Vec<AppliedRule>,
    trivial: &mut Vec<TrivialApplication>,
    remainder: &mut Option<RemainderBranch>,
    mut lower: LowerGroups,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    subject_definedness: SubjectDefinedness<'_>,
    ground_halt: bool,
    blocking: &mut Blocking,
) -> Stoppable<()> {
    let mut needs_simplification = true;
    // Invariant: each pass either applies and removes one group of `lower.groups` or, at most
    // once per simplification, replaces the groups with a selection above the same `visited`,
    // after which `needs_simplification` is false until a group is applied.
    loop {
        // A priority all of whose rules the keys drop stays in the selection with no candidates
        // (`applicable_rewrite_groups` enters every priority stored under the term index), so an
        // empty selection means the term index has no priority above `visited`, whatever the
        // cell keys of a simplified remainder would be.
        if lower.groups.is_empty() {
            return Ok(());
        }
        let Some(current) = remainder.as_mut() else {
            return Ok(());
        };
        if needs_simplification {
            let before = current.pattern.clone();
            let (simplified, diagnostics) = diagnostic::collect(|| {
                simplify_with_solver(
                    definition,
                    &before.term,
                    &before.constraints,
                    simplification_options,
                    solver,
                )
            });
            extend_distinct(&mut current.diagnostics, &diagnostics);
            match simplified? {
                Ok(simplified) => {
                    let simplified = simplified.into_parts();
                    current.pattern.term = simplified.term;
                    extend_unique(&mut current.pattern.constraints, simplified.conditions);
                    let effects = simplified.effects;
                    let applied_rules = simplified.applied_rules;
                    current.effects.extend(effects.iter().cloned());
                    if current.pattern != before || !applied_rules.is_empty() || !effects.is_empty()
                    {
                        current.simplifications.push(RemainderSimplification {
                            before,
                            after: current.pattern.clone(),
                            applied_rules,
                            effects,
                        });
                    }
                    if predicates_truth(&current.pattern.constraints) == Truth::False {
                        *remainder = None;
                        return Ok(());
                    }
                }
                Err(error) => {
                    // The lower groups are never tried on the remainder.
                    offer_all(
                        by_priority(&lower.groups),
                        every,
                        rule_probe(definition, &current.pattern),
                    );
                    current.indeterminate = Some(UndecidedStep::Simplification(error));
                    return Ok(());
                }
            }
            needs_simplification = false;
            let keys = subject_index(definition, &current.pattern.term);
            if keys != lower.selected_for {
                let mut groups = applicable_rewrite_groups(definition, &keys);
                let visited = lower.visited;
                groups.retain(|priority, _| *priority > visited);
                lower.groups = groups;
                lower.selected_for = keys;
                continue;
            }
        }
        // A group that applied by one instance at a non-free head (kk:t493) leaves a remainder
        // that is not shown to be the instances no rule of it applies to: another instance of
        // its left-hand side may match the same subject where this one's conditions fail, and
        // such a rule then blocks the lower priorities there. So no lower rule, owise included,
        // is taken as the remainder's exact complement: the remainder is left undecided, naming
        // the head's missing injectivity, and the lower groups are never tried on it.
        if let Some((_, reason)) = instance_cause(branches, trivial) {
            let current = remainder
                .as_mut()
                .expect("the current remainder is present");
            offer_all(
                by_priority(&lower.groups),
                every,
                rule_probe(definition, &current.pattern),
            );
            current
                .indeterminate
                .get_or_insert(UndecidedStep::Indeterminate(reason));
            return Ok(());
        }
        let (priority, rules) = lower
            .groups
            .pop_first()
            .expect("the loop continues only while a group is left");
        lower.visited = priority;
        let current = remainder
            .as_ref()
            .expect("remainder survived simplification");
        // The group stops at a rule whose attempt leaves it undecided: the rules after it are
        // offered against the remainder (`crate::coverage::Selection`).
        let selection = Selection::new(
            std::iter::once((priority, rules.as_slice())),
            every,
            rule_probe(definition, &current.pattern),
        );
        let (outcome, diagnostics) = diagnostic::collect(|| {
            apply_priority_group(
                definition,
                &current.pattern,
                selection.groups().flat_map(|(_, rules)| rules),
                fresh_counter,
                simplification_options,
                solver,
                subject_definedness,
                None,
                ground_halt,
            )
        });
        drop(selection);
        let below = &lower.groups;
        match outcome? {
            // The lower group did not apply to the remainder, which goes on unchanged.
            PriorityGroupOutcome::NotProductive => {}
            PriorityGroupOutcome::Undecided {
                step: undecided,
                stopped_at,
            } => {
                let current = remainder
                    .as_mut()
                    .expect("the current remainder is present");
                if let Some(at) = stopped_at {
                    enter_untried_rules(
                        definition,
                        &current.pattern,
                        &rules[at + 1..],
                        subject_definedness.assumed(),
                        simplification_options,
                    );
                }
                // The lower groups after this one are never tried on the remainder.
                offer_all(
                    by_priority(&lower.groups),
                    every,
                    rule_probe(definition, &current.pattern),
                );
                extend_distinct(&mut current.diagnostics, &diagnostics);
                current.indeterminate = Some(undecided);
                return Ok(());
            }
            PriorityGroupOutcome::Productive {
                branches: mut lower,
                trivial: mut lower_trivial,
                remainder: lower_remainder,
            } => {
                // Whether this group's undefined sub-cases block the groups after it, and so
                // whether their instances are final, is `rule-blocks-with-undefined-result`;
                // where the step takes no reading of it the remainder's successors are left
                // open, as an undecided group leaves them.
                let answer = match blocking_entry(
                    definition,
                    &lower_trivial,
                    &below.values().map(Vec::as_slice).collect::<Vec<_>>(),
                    simplification_options.max_iterations,
                    solver,
                    blocking,
                )? {
                    Some(entry) => {
                        let answer = blocking_answer(&entry);
                        blocking.took |= answer.is_none();
                        answer
                    }
                    None => None,
                }
                .or_else(|| withheld_successor_answer(&lower_trivial));
                if let Some(reason) = answer {
                    let current = remainder
                        .as_mut()
                        .expect("the current remainder is present");
                    offer_all(
                        by_priority(below),
                        every,
                        rule_probe(definition, &current.pattern),
                    );
                    extend_distinct(&mut current.diagnostics, &diagnostics);
                    current.indeterminate = Some(UndecidedStep::Indeterminate(reason));
                    return Ok(());
                }
                let previous = remainder.take().expect("the current remainder is present");
                for application in &mut lower {
                    application
                        .remainder_simplifications
                        .splice(0..0, previous.simplifications.iter().cloned());
                }
                for entry in &mut lower_trivial {
                    entry
                        .remainder_simplifications
                        .splice(0..0, previous.simplifications.iter().cloned());
                    let mut diagnostics = previous.diagnostics.clone();
                    extend_distinct(&mut diagnostics, &entry.diagnostics);
                    entry.diagnostics = diagnostics;
                }
                let mut lower_remainder = lower_remainder;
                inherit_diagnostics(&mut lower, lower_remainder.as_mut(), &previous.diagnostics);
                lower.append(branches);
                *branches = lower;
                lower_trivial.append(trivial);
                *trivial = lower_trivial;
                *remainder = lower_remainder.map(|mut next| {
                    next.effects.splice(0..0, previous.effects);
                    next.simplifications.splice(0..0, previous.simplifications);
                    next
                });
                needs_simplification = true;
            }
        }
    }
}

/// Whether a sequential step may have dropped a successor of some configuration of its subject.
///
/// The sequential step feeds each rule only the part of the subject that no earlier rule of its
/// priority took to a defined result (and that no higher priority applies to), feeds each
/// application group of a rule the part no earlier group of it took to a defined result, and
/// keeps one symbolic successor for a rule whose right-hand side chooses a value. A configuration
/// then loses a successor exactly when two applications of the same priority give it a defined
/// result (the later one is fed the complement of the earlier's defined sub-case), which a rule
/// with a second application group may do on its own, or when one application stands for
/// several successors. The tracker is conservative: it reports `dropped`
/// unless each of these is excluded, a pairwise disjointness by a syntactic refutation or an
/// `Unsat` answer (an abstracted query can answer `Sat` spuriously, never `Unsat`). Lower-priority
/// rules are not alternatives where a higher-priority rule applies, so only equal priorities are
/// compared. The instances where an application's result is undefined are fed to the later rules
/// of its priority, so they are covered by none.
#[derive(Default)]
pub(super) struct SequentialDeterminism {
    pub(super) dropped: bool,
    /// The sub-cases covered so far in this step, each with its priority: the constraints of the
    /// pattern the rule was applied to and the sub-case where an application of the rule has a
    /// defined result there.
    covered: Vec<(u64, Vec<Predicate>)>,
}

impl SequentialDeterminism {
    /// Whether the two sub-cases are not shown disjoint. A stop is no answer, so it is returned
    /// rather than read as a possible overlap. A query not posed (undecided, or one that took no
    /// reading of a hookless literal, [`Refutation::Undecided`]) is a possible overlap, the
    /// weaker verdict: it marks the trace as one that may have dropped a successor, which only
    /// keeps a proof from certifying it.
    fn may_overlap(
        left: &[Predicate],
        right: &[Predicate],
        solver: &dyn SmtSolver,
    ) -> Stoppable<bool> {
        let mut query = left.to_vec();
        extend_unique(&mut query, right.iter().cloned());
        Ok(match predicates_truth(&query) {
            Truth::False => false,
            Truth::True => true,
            Truth::Unknown => !matches!(
                solver.is_sat(&query, &Substitution::new())?,
                Ok(Satisfiability::Unsat)
            ),
        })
    }

    /// The sub-cases of a rule attempt that have a successor, each the constraints of `subject`
    /// and the defined sub-case of one applied candidate (`defined`). A refuted or carried entry
    /// gives its instances no successor, so it is no case of its own, and an application's
    /// applicability is no case either: its instances outside the defined sub-case have none.
    fn sub_cases<'a>(
        subject: &Pattern,
        defined: impl IntoIterator<Item = &'a DefinedSubcase>,
    ) -> Vec<Vec<Predicate>> {
        defined
            .into_iter()
            .map(|defined| {
                let mut case = subject.constraints.clone();
                extend_unique(&mut case, std::iter::once(defined.as_predicate().clone()));
                case
            })
            .collect()
    }

    /// Record the attempt of `rule` (priority `priority`) on `remaining`, the subject minus the
    /// sub-cases covered earlier in the step. `pattern` is the whole subject.
    ///
    /// `Err` is a stop observed while deciding whether a successor was dropped: the tracker's
    /// answer would rest on a missing one, so the step ends with the stop instead.
    #[allow(clippy::too_many_arguments)]
    fn record(
        &mut self,
        definition: &BackendDefinition,
        rule: &RewriteRule,
        priority: u64,
        pattern: &Pattern,
        remaining: &Pattern,
        attempt: &RuleAttempt,
        fresh_counter: &FreshCounter,
        simplification_options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Stoppable<()> {
        if self.dropped {
            return Ok(());
        }
        // The rule may also cover a configuration an earlier rule of its priority covered, where
        // the step did not feed it. Try it on the whole subject, on a copy of the fresh-name
        // counter so that the step's own names do not move.
        if self.covered.iter().any(|(earlier, _)| *earlier == priority) {
            let mut counter = fresh_counter.clone();
            match apply_rule(
                definition,
                rule,
                pattern,
                &mut counter,
                simplification_options,
                solver,
                false,
                None,
                false,
            )? {
                RuleAttempt::NotApplicable => {}
                RuleAttempt::Indeterminate(_) | RuleAttempt::Simplification(_) => {
                    self.dropped = true;
                    return Ok(());
                }
                RuleAttempt::Unified { groups } => {
                    for group in &groups {
                        let defined = group.applied.iter().map(|application| &application.defined);
                        for case in Self::sub_cases(pattern, defined) {
                            for (earlier, covered) in &self.covered {
                                if *earlier == priority
                                    && Self::may_overlap(covered, &case, solver)?
                                {
                                    self.dropped = true;
                                    return Ok(());
                                }
                            }
                        }
                    }
                }
            }
        }
        let RuleAttempt::Unified { groups } = attempt else {
            return Ok(());
        };
        let [group] = groups.as_slice() else {
            self.dropped = true;
            return Ok(());
        };
        if !rule_has_one_successor(rule) {
            self.dropped = true;
            return Ok(());
        }
        let cases = Self::sub_cases(
            remaining,
            group.applied.iter().map(|application| &application.defined),
        );
        for (position, case) in cases.iter().enumerate() {
            for earlier in &cases[..position] {
                if Self::may_overlap(earlier, case, solver)? {
                    self.dropped = true;
                    return Ok(());
                }
            }
        }
        self.covered
            .extend(cases.into_iter().map(|case| (priority, case)));
        Ok(())
    }
}

/// A rule instance has one successor: its right-hand side is one term over the variables its
/// left-hand side binds, with no existential and no variable only the right-hand side or the
/// ensures clause mention.
fn rule_has_one_successor(rule: &RewriteRule) -> bool {
    let RuleRhs::Term(rhs) = &rule.rhs else {
        return false;
    };
    let bound = &rule.lhs.attributes().variables;
    rule.existentials.is_empty()
        && rhs.attributes().variables.is_subset(bound)
        && rule.ensures.iter().all(|predicate| {
            predicate
                .free_variables()
                .iter()
                .all(|variable| bound.contains(variable))
        })
}

/// Whether `constraints` may have an instance: refuted by their constants, a finite constructor
/// domain or an `Unsat` answer; undecided where the solver did not decide the query, or where
/// the query took no reading of a hookless literal it needed ([`Refutation::Undecided`]). A stop
/// is no answer, so it is returned.
fn may_have_instance(
    definition: &BackendDefinition,
    constraints: &[Predicate],
    solver: &dyn SmtSolver,
) -> Stoppable<Refutation> {
    Ok(match predicates_truth(constraints) {
        Truth::False => Refutation::Refuted,
        Truth::True => Refutation::NotRefuted,
        Truth::Unknown if violates_finite_constructor_domain(definition, constraints) => {
            Refutation::Refuted
        }
        Truth::Unknown => solver_refutation(solver, constraints)?,
    })
}

/// The step that ends undecided because a feasibility query of `rule_id`'s candidate was not
/// decided (`cause`, [`Refutation::Undecided`]): at a hookless literal the query needed, or with
/// the solver's answer. Keeping the candidate would give a successor whose instances may not
/// exist, and dropping it would lose one they may have.
fn undecided_feasibility(rule_id: &str, cause: UndecidedCause) -> IndeterminateReason {
    cause.reason(rule_id.to_owned())
}

/// Simplify the constraints of `remaining` under those of `pattern`, recording the work.
fn simplify_remaining(
    definition: &BackendDefinition,
    pattern: &Pattern,
    remaining: &mut SequentialSubject,
    remaining_diagnostics: &mut Vec<BackendDiagnostic>,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<(), SimplificationError>> {
    remaining.resimplify(pattern, |constraints| {
        let (constraints, diagnostics) = diagnostic::collect(|| {
            simplify_predicates_with_solver(
                definition,
                constraints,
                &pattern.constraints,
                simplification_options,
                solver,
            )
        });
        extend_distinct(remaining_diagnostics, &diagnostics);
        constraints
    })
}

/// End a priority of the sequential step and move to `priority`: `remaining` also excludes
/// every instance a rule of the ended priority applies to, whether its result there is defined
/// or not.
#[allow(clippy::too_many_arguments)]
fn close_priority(
    definition: &BackendDefinition,
    pattern: &Pattern,
    remaining: &mut SequentialSubject,
    priority: Option<u64>,
    blocked_diagnostics: &mut Vec<BackendDiagnostic>,
    remaining_diagnostics: &mut Vec<BackendDiagnostic>,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<(), SimplificationError>> {
    let narrowed = remaining.enter_priority(priority);
    extend_distinct(remaining_diagnostics, blocked_diagnostics);
    blocked_diagnostics.clear();
    if !narrowed || predicates_truth(&remaining.pattern().constraints) == Truth::False {
        return Ok(Ok(()));
    }
    simplify_remaining(
        definition,
        pattern,
        remaining,
        remaining_diagnostics,
        simplification_options,
        solver,
    )
}

/// Whether the sequential step asks if a successor its normalization counts defined has an
/// instance at all, before committing to it.
///
/// A successor denotes the states its constraints admit, so one whose constraints have none is
/// no successor of its rule, however that was found. The one-path proof route reads a state
/// whose constraints the solver refutes as no state (`proof::state_is_bottom`), so its step
/// must choose among successors by the same reading: otherwise it commits to a rule that gives
/// the instances no successor and drops the later rules of the priority that would give them
/// one. Executions never read a state as empty by a solver query, so they do not ask.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SuccessorSatisfiability {
    /// The normalization alone decides whether a successor is undefined.
    NotAsked,
    /// A successor the normalization counts defined is undefined too when its normalized
    /// constraints are refuted ([`may_have_instance`]).
    Asked,
}

/// `checked`, a candidate's successor check, with a successor its normalization counted defined
/// shown undefined when `satisfiability` asks and its normalized constraints have no instance.
/// The obligation named is those refuted constraints. `Err` with the cause where the query was
/// not decided ([`Refutation::Undecided`]: the solver's answer, or a hookless literal it took no
/// reading of): the successor is neither kept nor rejected.
fn check_successor_satisfiability(
    definition: &BackendDefinition,
    mut checked: SuccessorCheck,
    satisfiability: SuccessorSatisfiability,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<SuccessorCheck, UndecidedCause>> {
    if satisfiability == SuccessorSatisfiability::Asked
        && checked.undefined.is_none()
        && let Some(constraints) = &checked.constraints
    {
        match may_have_instance(definition, constraints, solver)? {
            Refutation::Refuted => {
                checked.undefined = Some(UndefinedSuccessor {
                    obligation: super::refuted_constraint(constraints),
                    contradicted_total: None,
                });
            }
            Refutation::NotRefuted => {}
            Refutation::Undecided(cause) => return Ok(Err(cause)),
        }
    }
    Ok(Ok(checked))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn rewrite_step_any(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    restriction: &[Predicate],
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    determinism: Option<&mut SequentialDeterminism>,
    memo: Option<&mut RefutationMemo>,
    satisfiability: SuccessorSatisfiability,
) -> Stoppable<RewriteResult> {
    let mut blocking = Blocking::default();
    let result = rewrite_step_any_ranked(
        definition,
        pattern,
        fresh_counter,
        simplification_options,
        solver,
        restriction,
        io,
        ground_halt,
        determinism,
        memo,
        satisfiability,
        &mut blocking,
    );
    let result = with_blocking_reading(result, blocking);
    let result = with_set_variable_alternative(pattern, result);
    let result = with_instance_alternative(pattern, result);
    // The successor count is not asked here: a step's answer does not depend on it (ruling a8,
    // which sites ask t400; [`introduced_count`]).
    with_order_readings(definition, pattern, result)
}

/// How the sequential step answers `rule-blocks-with-undefined-result` as it ends the priority
/// `ended` ([`blocking_entry`] over `ended_trivial`, the priority's undefined sub-cases, final once
/// its last rule was tried): the open point where it takes no reading, after which the step
/// stops; `None` where it does not depend on the parameter or took `applied-blocks`
/// (`Blocking::took`). Past that parameter, the point a successor's existence rests on
/// ([`withheld_successor_answer`]), at which the step stops too.
fn sequential_blocking(
    definition: &BackendDefinition,
    priority_groups: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
    ended: Option<u64>,
    ended_trivial: &[TrivialApplication],
    max_iterations: usize,
    solver: &dyn SmtSolver,
    blocking: &mut Blocking,
) -> Stoppable<Option<IndeterminateReason>> {
    let Some(ended) = ended else {
        return Ok(None);
    };
    if ended_trivial.is_empty() {
        return Ok(None);
    }
    let answer = match blocking_entry(
        definition,
        ended_trivial,
        &groups_below(priority_groups, ended),
        max_iterations,
        solver,
        blocking,
    )? {
        Some(entry) => {
            let answer = blocking_answer(&entry);
            blocking.took |= answer.is_none();
            answer
        }
        None => None,
    };
    Ok(answer.or_else(|| withheld_successor_answer(ended_trivial)))
}

#[allow(clippy::too_many_arguments)]
fn rewrite_step_any_ranked(
    definition: &BackendDefinition,
    pattern: &Pattern,
    fresh_counter: &mut FreshCounter,
    simplification_options: SimplificationOptions,
    solver: &dyn SmtSolver,
    restriction: &[Predicate],
    io: Option<&ExecutionIoState>,
    ground_halt: bool,
    mut determinism: Option<&mut SequentialDeterminism>,
    mut memo: Option<&mut RefutationMemo>,
    satisfiability: SuccessorSatisfiability,
    blocking: &mut Blocking,
) -> Stoppable<RewriteResult> {
    let _apart = crate::rule::ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let _hook_values = crate::deferred::HookValueScope::enter(definition);
    let _span = measure::algorithm_span(Algorithm::BackendRewriteStep);
    if let Some(open) = open_rule_order(definition, pattern) {
        return Ok(open);
    }
    let subject = subject_index(definition, &pattern.term);
    let priority_groups = applicable_rewrite_groups(definition, &subject);
    if priority_groups.is_empty() {
        return stuck_subject(definition, pattern, restriction);
    }

    // Invariant: `remaining` narrows only the constraints of `pattern`, never its term, so the
    // rules selected for `pattern.term` above are the candidates for every attempt below and for
    // the dropped-successor tracker, which attempts rules on `pattern` itself.
    //
    // Within one priority, `remaining` excludes only the instances an earlier rule of that
    // priority took to a defined result (`SequentialSubject::exclude_defined`), so the instances
    // where an earlier rule applies but its result is undefined (a refuted or carried result
    // condition) are offered to the later rules of the same priority: one of them may give them
    // a successor. Once the priority's rules are done, `remaining` also excludes every instance a
    // rule of the priority applies to, defined or not (`SequentialSubject::enter_priority`),
    // since a rule that applies blocks the lower priorities.
    let mut remaining = SequentialSubject::new(pattern, restriction);
    let mut remainder_conditions = Vec::new();
    let mut applied = Vec::new();
    let mut trivial: Vec<TrivialApplication> = Vec::new();
    // Diagnostics of the work on `remaining`: every later candidate and the remainder, all
    // derived from it, share them.
    let mut remaining_diagnostics = Vec::new();
    // The work the remainders of the current priority's applications derive from.
    let mut blocked_diagnostics = Vec::new();
    // Where the current priority's trivial entries start in `trivial`.
    let mut priority_trivial = 0;
    // Each rule with whether it is its priority's last, after which no rule of the priority is
    // left to take the instances an undefined result leaves.
    //
    // The step stops at the rule that took the state, or at an undecided attempt: the rules it
    // never tries are offered (`crate::coverage::Selection`); a rule taken from the selection and
    // then not tried is given back.
    let selection = Selection::new(
        by_priority(&priority_groups),
        every,
        rule_probe(definition, pattern),
    );
    let rules = selection.groups().flat_map(|(priority, mut rules)| {
        std::iter::from_fn(move || {
            let rule = rules.next()?;
            Some((priority, rule, rules.is_exhausted()))
        })
    });
    // The guard entries of the current priority's rules, made against the subject it decides
    // when the step leaves it (`SequentialGuards`); kept only when the run collects guards and
    // the priority has an instance to decide.
    let mut group_guards: Option<SequentialGuards<'_>> = None;
    for (priority, rule, last_of_priority) in rules {
        if remaining.priority() != Some(priority) {
            // A priority that applied by one instance at a non-free head (kk:t493) does not
            // show which instances none of its rules applies to (`fold_lower_priority_groups`),
            // so no lower rule, owise included, is offered what it leaves: the step ends here,
            // and what is left is an undecided remainder naming the head's missing injectivity
            // (`with_instance_alternative`).
            if remaining.priority().is_some() && instance_cause(&applied, &trivial).is_some() {
                selection.give_back();
                break;
            }
            if let Some(guards) = group_guards.take() {
                guards.enter(definition, simplification_options);
            }
            // The ended priority's undefined sub-cases block this priority and the later ones.
            if let Some(reason) = sequential_blocking(
                definition,
                &priority_groups,
                remaining.priority(),
                &trivial[priority_trivial..],
                simplification_options.max_iterations,
                solver,
                blocking,
            )? {
                selection.give_back();
                return Ok(RewriteResult::Indeterminate {
                    pattern: pattern.clone(),
                    reason,
                });
            }
            if let Err(error) = close_priority(
                definition,
                pattern,
                &mut remaining,
                Some(priority),
                &mut blocked_diagnostics,
                &mut remaining_diagnostics,
                simplification_options,
                solver,
            )? {
                selection.give_back();
                return Ok(RewriteResult::Simplification {
                    pattern: remaining.into_pattern(),
                    error,
                });
            }
            priority_trivial = trivial.len();
            if crate::coverage::records_guards()
                && predicates_truth(&remaining.pattern().constraints) != Truth::False
            {
                group_guards = Some(SequentialGuards::new(
                    remaining.pattern().clone(),
                    &priority_groups[&priority],
                ));
            }
        }
        if predicates_truth(&remaining.pattern().constraints) == Truth::False {
            // Nothing is left to feed the later rules; the tracker still asks whether they
            // cover a configuration an earlier rule took.
            if let Some(determinism) = determinism.as_deref_mut() {
                determinism.record(
                    definition,
                    rule,
                    priority,
                    pattern,
                    remaining.pattern(),
                    &RuleAttempt::NotApplicable,
                    fresh_counter,
                    simplification_options,
                    solver,
                )?;
                continue;
            }
            // Under `Any` the rule that took the state ends the step: this rule and the ones
            // after it are never tried.
            selection.give_back();
            break;
        }
        let aside = group_guards
            .as_mut()
            .is_some_and(|guards| guards.makes_entry_of(definition, rule));
        let attempt = crate::coverage::rule_entry_aside(aside, || {
            RefutationMemo::apply_rule(
                memo.as_deref_mut(),
                definition,
                rule,
                remaining.pattern(),
                fresh_counter,
                simplification_options,
                solver,
                io,
                ground_halt,
            )
        })?;
        if let Some(determinism) = determinism.as_deref_mut() {
            determinism.record(
                definition,
                rule,
                priority,
                pattern,
                remaining.pattern(),
                &attempt,
                fresh_counter,
                simplification_options,
                solver,
            )?;
        }
        match attempt {
            RuleAttempt::NotApplicable => {}
            RuleAttempt::Unified { groups } => {
                measure::bump(Counter::RewriteRulesApplied);
                // Each application group of the rule (one collection candidate or split case of
                // its match) is a way the rule applies, and each blocks the lower priorities
                // where it applies. They are offered the subject in order, as the rules of a
                // priority are: a group takes the instances no earlier group took to a defined
                // result. The attempt was made before any of them narrowed `remaining`, so a
                // later group's candidates are restricted here by the complements of the earlier
                // groups' defined sub-cases (`excluded`), the conjuncts `remaining` gained from
                // them, and a candidate with no instance left is dropped.
                let mut excluded = Vec::new();
                let mut earlier_defined = Vec::new();
                let group_count = groups.len();
                for (group_index, group) in groups.into_iter().enumerate() {
                    if predicates_truth(&remaining.pattern().constraints) == Truth::False {
                        // The earlier groups took every instance.
                        break;
                    }
                    let common = group.common.unwrap_or_default();
                    let mut group_trivial = group.trivial;
                    // The sequential step offers an undefined result's instances to the groups
                    // and rules after it, so whether a later candidate is taken rests on the
                    // undefined alternatives' own work: the path facts it noted
                    // (`crate::path_facts`) are on the state's path, every successor's.
                    crate::path_facts::replay(&crate::path_facts::of_diagnostics(
                        group
                            .trivial_work
                            .iter()
                            .map(|sequenced| &sequenced.diagnostic),
                    ));
                    // A candidate the step took as defined may still have no successor: its
                    // result, trusted as defined (an equation of a `total` symbol, a declared
                    // `preserves-definedness`), may normalize to `\bottom`, by an undefined
                    // builtin application, an equation whose own result is `\bottom`, a refuted
                    // equation `ensures` or any other conjoined `\bottom`, which only its
                    // successor's normalization finds. A `\bottom` successor denotes no state,
                    // and the sequential step chooses among the successors that exist, so it
                    // decides that here when a later application group of the rule or a later
                    // rule of the priority is left: such a candidate is then an undefined result
                    // like those above, whose instances are offered to them. With none left the
                    // instances have no other successor, so the candidate is kept and its
                    // successor's normalization reports the undefined step, with the same
                    // instances. A kept candidate carries its normalization, which its successor
                    // takes instead of repeating it. When the caller reads a successor whose
                    // constraints the solver refutes as no state (`SuccessorSatisfiability`), the
                    // check asks that too: such a successor is undefined in the same way, and
                    // committing to it would leave its instances on no rule's successor while a
                    // later rule may give them one.
                    let later_alternative = !last_of_priority || group_index + 1 < group_count;
                    let mut applied_group = Vec::with_capacity(group.applied.len());
                    let mut undefined_work = Vec::new();
                    for mut application in group.applied {
                        restrict_successor(definition, &mut application.applied, restriction);
                        if !later_alternative {
                            applied_group.push(application);
                            continue;
                        }
                        // The successor's normalization is its rule's work: a contradicted
                        // claim it observes names the rule (`crate::path_facts`).
                        let checked = crate::path_facts::observed_by(
                            || Some(application.applied.observing_rule()),
                            || {
                                normalize_successor(
                                    definition,
                                    &application.applied.pattern,
                                    &application.applied.before.constraints,
                                    simplification_options,
                                    solver,
                                    application.applied.io.as_ref().or(io),
                                )
                            },
                        )?;
                        // Whether the candidate is kept, or its instances go to the groups and
                        // rules after it, may differ between the readings of a point its
                        // successor's normalization stopped at: the step stops there.
                        if let Some(point) = checked.opened {
                            if let Some(guards) = group_guards.take() {
                                guards.enter(definition, simplification_options);
                            }
                            return Ok(RewriteResult::Indeterminate {
                                pattern: remaining.into_pattern(),
                                reason: IndeterminateReason::OpenPoint {
                                    rule_id: application.applied.unique_id.clone(),
                                    points: point,
                                    at: super::OpenPointAt::Step,
                                },
                            });
                        }
                        let checked = match check_successor_satisfiability(
                            definition,
                            checked,
                            satisfiability,
                            solver,
                        )? {
                            Ok(checked) => checked,
                            Err(cause) => {
                                if let Some(guards) = group_guards.take() {
                                    guards.enter(definition, simplification_options);
                                }
                                return Ok(RewriteResult::Indeterminate {
                                    pattern: remaining.into_pattern(),
                                    reason: undecided_feasibility(
                                        &application.applied.unique_id,
                                        cause,
                                    ),
                                });
                            }
                        };
                        match checked.undefined {
                            Some(undefined) => {
                                // Rejected: its instances go to the groups and rules after it,
                                // which rests on its own work too, as above.
                                crate::path_facts::replay(&crate::path_facts::of_diagnostics(
                                    application
                                        .diagnostics
                                        .iter()
                                        .map(|sequenced| &sequenced.diagnostic),
                                ));
                                if let Some(normalization) = &checked.normalization {
                                    extend_distinct(
                                        &mut undefined_work,
                                        &normalization.diagnostics(),
                                    );
                                }
                                group_trivial.push(undefined_successor_application(
                                    application,
                                    undefined.obligation,
                                    undefined.contradicted_total,
                                ));
                            }
                            None => {
                                application.applied.normalized =
                                    NormalizedSuccessor(checked.normalization.map(Arc::new));
                                applied_group.push(application);
                            }
                        }
                    }
                    restrict_to_undefined(&mut group_trivial, &applied_group);
                    exclude_defined(&mut group_trivial, &earlier_defined);
                    let mut offered = Vec::with_capacity(applied_group.len());
                    for mut application in applied_group {
                        if !excluded.is_empty() {
                            for restricted in [
                                &mut application.applied.before,
                                &mut application.applied.pattern,
                            ] {
                                extend_unique(
                                    &mut restricted.constraints,
                                    excluded.iter().cloned(),
                                );
                            }
                            // The normalization is of the unrestricted successor.
                            application.applied.normalized = NormalizedSuccessor::default();
                            match may_have_instance(
                                definition,
                                &application.applied.pattern.constraints,
                                solver,
                            )? {
                                Refutation::Refuted => {
                                    // Every instance it has a defined result on is an earlier
                                    // group's; where it applies, it still blocks.
                                    extend_unique(
                                        &mut remainder_conditions,
                                        std::iter::once(
                                            application.remainder.as_predicate().clone(),
                                        ),
                                    );
                                    remaining.block(application.remainder);
                                    continue;
                                }
                                Refutation::NotRefuted => {}
                                Refutation::Undecided(cause) => {
                                    if let Some(guards) = group_guards.take() {
                                        guards.enter(definition, simplification_options);
                                    }
                                    return Ok(RewriteResult::Indeterminate {
                                        pattern: remaining.into_pattern(),
                                        reason: undecided_feasibility(
                                            &application.applied.unique_id,
                                            cause,
                                        ),
                                    });
                                }
                            }
                        }
                        offered.push(application);
                    }
                    let candidates_work = in_emission_order(
                        std::iter::once(common.as_slice()).chain(
                            offered
                                .iter()
                                .map(|application| application.diagnostics.as_slice()),
                        ),
                    );
                    // The earlier trivial entries of this priority were offered to this group:
                    // its candidates take their instances in their defined sub-cases.
                    if !offered.is_empty() {
                        let earlier = &mut trivial[priority_trivial..];
                        exclude_defined(
                            earlier,
                            offered.iter().map(|application| &application.defined),
                        );
                        for entry in earlier {
                            extend_distinct(&mut entry.diagnostics, &candidates_work);
                        }
                    }
                    let mut undefined_diagnostics = remaining_diagnostics.clone();
                    extend_distinct(
                        &mut undefined_diagnostics,
                        &in_emission_order(
                            std::iter::once(common.as_slice())
                                .chain(
                                    offered
                                        .iter()
                                        .map(|application| application.diagnostics.as_slice()),
                                )
                                .chain(std::iter::once(group.trivial_work.as_slice())),
                        ),
                    );
                    extend_distinct(&mut undefined_diagnostics, &undefined_work);
                    let mut narrowed = false;
                    // The work the narrowing of `remaining` derives from beyond `common`; the
                    // candidates of this group are not derived from it.
                    let mut narrowing_work = Vec::new();
                    for application in offered {
                        extend_unique(
                            &mut remainder_conditions,
                            std::iter::once(application.remainder.as_predicate().clone()),
                        );
                        let narrowing =
                            remaining.exclude_defined(&application.defined, &application.remainder);
                        if narrowing.restricted {
                            // The defined sub-case also derives from the candidate's own work.
                            narrowing_work.extend(application.diagnostics.iter().cloned());
                        }
                        narrowed |= narrowing.grew;
                        extend_unique(
                            &mut excluded,
                            std::iter::once(application.defined.complement(&application.remainder)),
                        );
                        earlier_defined.push(application.defined);
                        // The work on `remaining` so far precedes this group.
                        let mut candidate = application.applied;
                        let mut diagnostics = remaining_diagnostics.clone();
                        extend_distinct(
                            &mut diagnostics,
                            &in_emission_order([common.as_slice(), &application.diagnostics]),
                        );
                        candidate.diagnostics = diagnostics;
                        applied.push(candidate);
                    }
                    // `remaining` is narrowed by the negation of this group's defined sub-cases,
                    // and at the priority's end by the negation of its applicability, whose work
                    // is `blocked_diagnostics`.
                    extend_distinct(
                        &mut remaining_diagnostics,
                        &in_emission_order([common.as_slice(), narrowing_work.as_slice()]),
                    );
                    extend_distinct(
                        &mut blocked_diagnostics,
                        &in_emission_order([common.as_slice()]),
                    );
                    for mut application in group_trivial {
                        application.diagnostics.clone_from(&undefined_diagnostics);
                        extend_unique(
                            &mut remainder_conditions,
                            std::iter::once(application.remainder.as_predicate().clone()),
                        );
                        remaining.block(application.remainder.clone());
                        trivial.push(application);
                    }
                    // A subject narrowed to a `False` conjunct has no instance left, and nothing
                    // after this reads more of it than that: the next group and the next rule stop
                    // on `predicates_truth` (the determinism tracker reads the remaining pattern
                    // only for an attempt that applied), `close_priority` returns early, the
                    // remainder is `Unsat` and no branch is built from it, so neither its other
                    // conjuncts nor `remaining_diagnostics` are read again. Simplifying it can
                    // only restate `False` (the simplifier makes a conjunction with a false
                    // conjunct `False`) after resimplifying the conjuncts before it, or fail on
                    // one of them, a failure about instances the step no longer has; so it is
                    // skipped, as `close_priority` skips it for the same reason. This is the
                    // subject every application with applicability `True` leaves: its remainder
                    // is `False`, which the narrowing adds as a conjunct. The test reads the
                    // conjuncts for that literal `False` instead of evaluating their truth, so a
                    // narrowing that leaves the subject satisfiable pays no evaluation (and no
                    // `Counter::SimplifyPredicateNodesVisited`) beyond the simplification it
                    // already made; a subject false for another reason is simplified as before.
                    if narrowed
                        && !remaining.pattern().constraints.contains(&Predicate::False)
                        && let Err(error) = simplify_remaining(
                            definition,
                            pattern,
                            &mut remaining,
                            &mut remaining_diagnostics,
                            simplification_options,
                            solver,
                        )?
                    {
                        if let Some(guards) = group_guards.take() {
                            guards.enter(definition, simplification_options);
                        }
                        return Ok(RewriteResult::Simplification {
                            pattern: remaining.into_pattern(),
                            error,
                        });
                    }
                }
            }
            RuleAttempt::Indeterminate(reason) => {
                if let Some(guards) = group_guards.take() {
                    guards.enter(definition, simplification_options);
                }
                return Ok(RewriteResult::Indeterminate {
                    pattern: remaining.into_pattern(),
                    reason,
                });
            }
            RuleAttempt::Simplification(error) => {
                if let Some(guards) = group_guards.take() {
                    guards.enter(definition, simplification_options);
                }
                return Ok(RewriteResult::Simplification {
                    pattern: remaining.into_pattern(),
                    error,
                });
            }
        }
    }
    if let Some(guards) = group_guards.take() {
        guards.enter(definition, simplification_options);
    }
    // The last priority tried: the step may have ended it early, with every instance taken,
    // before the larger numbers were tried.
    if let Some(reason) = sequential_blocking(
        definition,
        &priority_groups,
        remaining.priority(),
        &trivial[priority_trivial..],
        simplification_options.max_iterations,
        solver,
        blocking,
    )? {
        return Ok(RewriteResult::Indeterminate {
            pattern: pattern.clone(),
            reason,
        });
    }
    if let Err(error) = close_priority(
        definition,
        pattern,
        &mut remaining,
        None,
        &mut blocked_diagnostics,
        &mut remaining_diagnostics,
        simplification_options,
        solver,
    )? {
        return Ok(RewriteResult::Simplification {
            pattern: remaining.into_pattern(),
            error,
        });
    }

    if applied.is_empty() && trivial.is_empty() {
        return stuck_subject(definition, pattern, restriction);
    }

    let stops = crate::open_point::stops();
    let remainder_result = if predicates_truth(&remaining.pattern().constraints) == Truth::False
        || violates_finite_constructor_domain(definition, &remaining.pattern().constraints)
    {
        Ok(Satisfiability::Unsat)
    } else {
        // A stop leaves the remainder, and so the step's successor set, without an answer.
        solver.is_sat(&remaining.pattern().constraints, &Substitution::new())?
    };
    // Undecided at a point the query's work stopped at (a8's T400-SMT (7)), as a priority
    // group's remainder is (`super::predicates::undecided_at_point`).
    if let Some(points) = super::predicates::undecided_at_point(&stops, &remainder_result) {
        return Ok(RewriteResult::Simplification {
            pattern: pattern.clone(),
            error: SimplificationError::OpenPoint {
                points,
                term: pattern.term.clone(),
            },
        });
    }
    if !matches!(
        remainder_result,
        Ok(Satisfiability::Unsat | Satisfiability::Sat)
    ) {
        return Ok(RewriteResult::Indeterminate {
            pattern: pattern.clone(),
            reason: IndeterminateReason::Remainder {
                rule_ids: applied
                    .iter()
                    .map(|application| application.unique_id.clone())
                    .chain(
                        trivial
                            .iter()
                            .map(|application| application.rule_id.clone()),
                    )
                    .collect(),
                predicates: remainder_conditions,
                satisfiability: remainder_result,
            },
        });
    }
    let remainder = matches!(remainder_result, Ok(Satisfiability::Sat)).then(|| RemainderBranch {
        pattern: remaining.into_pattern(),
        rule_ids: applied
            .iter()
            .map(|application| application.unique_id.clone())
            .chain(
                trivial
                    .iter()
                    .map(|application| application.rule_id.clone()),
            )
            .collect(),
        effects: Vec::new(),
        simplifications: Vec::new(),
        indeterminate: None,
        written: Vec::new(),
        diagnostics: remaining_diagnostics,
        observations: Vec::new(),
    });
    Ok(match (applied.len(), trivial.is_empty(), remainder) {
        (0, false, None) => RewriteResult::Trivial(pattern.clone(), trivial),
        (1, true, None) => RewriteResult::Finished(applied.pop().unwrap()),
        (_, _, remainder) => RewriteResult::Branch {
            original: pattern.clone(),
            branches: applied,
            remainder,
            trivial,
        },
    })
}
