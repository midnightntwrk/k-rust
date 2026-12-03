//! Pattern targets `at: any-state` (ARCHITECTURE 4.1): the target is reached when a
//! configuration the run reaches matches the pattern. Owners: FZ-ANYSTATE, FZ-STATESET-MATCH.
//!
//! A case runs once, through `Backend::execute_kore` with `matchStates` set to the target's pattern
//! ([`Executor::run_any_state`]), under the same cancellation scope, per-case safety limit and
//! work budget as every case; under all paths as a state set. k-rust matches every state the
//! run reaches in normal form and does not merge into an equal state of its depth, as it reaches
//! it, and reports a summary (`ExecutionResult::state_matches`, docs/compatibility.md "State
//! matches"):
//! - a state *reaches* when it is decided (no constraint, no variable), ceil-free and matched
//!   with empty constraints, in execution mode and, unless the pattern evaluates nothing, in
//!   proof mode too (D16, review B1), exactly as an end leaf's state is judged (ARCHITECTURE
//!   5.2);
//! - a reach is *clean* when the diagnostics of the path that reached it, up to it, carry none of
//!   the leaf facts of ARCHITECTURE 5.2 (an implementation-chosen value, a contradicted claim,
//!   iteration exhaustion, a failed condition simplification, undecided initial definedness);
//! - a state merged into an equal recorded state has that state's verdict (a pattern reads only
//!   the configuration and its constraints), and an arrival on a clean path merged into a
//!   reaching state with a dirty one is reported as the clean reach, with its own prefix.
//!
//! The case is a hit when the summary has a first clean reach, no leaf halted on an internal
//! cause (`internal-halt`, FZ-CRASH-CAUSE: k-rust broke on this run, so nothing of it is
//! evidence), and the run has no run-level reason (an unsupported hook observed in the run, D21;
//! the clock, stack and solver reasons, the matcher's stack stops and solver `unknown`s
//! included, put the case outside the determinism contract, below). What follows the reaching state on its
//! path cannot unmake the reach, so a reaching path a bound later cuts is still a hit
//! (CUT-PATH-HIT); only its prefix's facts bear on it. Under `run-to-completion` the hit also
//! needs the reaching path to end cleanly and naturally (and in data with `data-end`), and a
//! reached state names no leaf: it is a hit only when every leaf of the run is such an end and no
//! run fact lies off the leaves. Otherwise a leaf the classification calls `unsupported` keeps
//! that class and its reason; the case is `reached-unfinished` when the leaves claim nothing
//! unsupported or cut and no path ends naturally (`reached_unfinished_everywhere`, the guard
//! `fired` uses); otherwise `unsupported` with `any-state-unattributed` (S4).
//!
//! Without a clean reach, a dirty reach or an undecided state may hide a hit: the case is then
//! `unsupported`, with the first reason in [`UnjudgedReason`]'s order among theirs and the
//! leaves'. Otherwise every matched state was refuted, and the case is classed by its leaves as
//! a case whose leaves reach nothing ([`crate::exec::classify_ends_explained`]): a state the
//! matcher did not see is the stopped state of a `work-bound`, `timeout` or `cancelled` leaf, or
//! lies on a vanished path whose facts are off the leaves, and either keeps the case from `miss`.
//!
//! The witness records the reaching configuration and its depth ([`HitSite::StateMatch`]); the
//! depth is the first clean reach's in the run's depth-first order, not the least depth at which
//! some path reaches the pattern (kink's query may find a shallower one). Below a merged state a
//! reach keeps the prefix of the arrival the run expanded, so such a reach can be a hit or
//! `unsupported` by the depth-first order, never `miss` (V8). The order is a function of the
//! definition and the request, so the verdict is deterministic.
//!
//! Cost: one match per distinct reached state (two when the pattern evaluates something), inside
//! the run, and nothing held beyond a few matched states (ANY-STATE-MEM: the observed path set
//! held every configuration of every path at once).

use k_rust::{
    backend::{
        BackendDiagnosticOutput, CancellationToken, StateMatchOutput, UndecidedMatchReasonOutput,
    },
    kore::ast::Pattern as KorePattern,
};

use super::{
    HitSite, Judgement, ResolvedTarget, every_leaf_qualifies, hit_unless_demoted,
    observer::{defect, explained, unobserved},
    reached_unfinished_everywhere,
};
use crate::{
    exec::{
        self, AnyStateRun, CaseResult, DeterminismBreak, OutcomeClass, RunHooks, UnjudgedReason,
    },
    report::{EngineDefect, ReasonHook},
};

#[cfg(test)]
#[path = "any_state_tests.rs"]
mod tests;

/// What [`ResolvedTarget::judge_any_state`] gives: the judgement, the reaching configuration of
/// a hit, and the hooks of the dirty reach the judgement read (empty when it read none).
pub(crate) type AnyStateJudgement = (Judgement, Option<StateMatchHit>, Vec<ReasonHook>);

/// An any-state hit's reaching configuration (the first clean reach of the run's state
/// matches): its depth and its state, as KORE.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StateMatchHit {
    /// Committed steps from the initial configuration to it.
    pub(crate) depth: u64,
    /// The configuration, as k-rust reported it.
    pub(crate) configuration: k_rust::kore::ast::Pattern,
}

/// The reasons of a reach whose prefix is not clean: the leaf facts its path's diagnostics
/// carry, as a leaf's would give them (ARCHITECTURE 5.2, `Judge::leaf_reasons`).
fn prefix_reasons<K>(reach: &StateMatchOutput<K>) -> Vec<UnjudgedReason> {
    reach
        .diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            BackendDiagnosticOutput::ImplementationChosenValue { .. } => {
                Some(UnjudgedReason::ImplementationChosenValue)
            }
            BackendDiagnosticOutput::ContradictedClaim(_) => {
                Some(UnjudgedReason::ContradictedClaim)
            }
            BackendDiagnosticOutput::SimplificationBudgetExhausted { .. }
            | BackendDiagnosticOutput::RuleConditionUnsimplified { .. } => {
                Some(UnjudgedReason::IterationExhaustion)
            }
            BackendDiagnosticOutput::RuleConditionFailed { .. } => {
                Some(UnjudgedReason::SimplificationFailure)
            }
            BackendDiagnosticOutput::UndefinedInitialInstances { .. } => {
                Some(UnjudgedReason::UndecidedState)
            }
            BackendDiagnosticOutput::UndecidedCondition { .. }
            | BackendDiagnosticOutput::UndecidedPredicate { .. }
            | BackendDiagnosticOutput::UnsupportedHookUnevaluated { .. }
            // A withdrawn start stop answers nothing: no claim of the reach rests on it.
            | BackendDiagnosticOutput::WithdrawnStartStop { .. } => None,
        })
        .collect()
}

/// The reason of an undecided state.
fn undecided_reason(reason: UndecidedMatchReasonOutput) -> UnjudgedReason {
    match reason {
        UndecidedMatchReasonOutput::UndecidedState => UnjudgedReason::UndecidedState,
        UndecidedMatchReasonOutput::NotCeilFree => UnjudgedReason::NotCeilFree,
        // A list scan stopped at its placement bound is an undecided match, by a counted cause.
        UndecidedMatchReasonOutput::UndecidedMatch | UndecidedMatchReasonOutput::PlacementBound => {
            UnjudgedReason::UndecidedMatch
        }
    }
}

impl ResolvedTarget {
    /// Judge an any-state case from its judged `result` and the run's state matches `run`
    /// ([`Executor::run_any_state`]), with the reaching configuration for a hit (module
    /// documentation), and the hooks of the implementation-chosen values on the first dirty
    /// reach's prefix when the judgement read that reach (UNNAMED-HOOK,
    /// [`crate::exec::RunHooks::chosen_on_reach`]): only a run with no clean reach, inside the
    /// determinism contract, reads it; every other verdict rests on the leaves or the clean
    /// reach, and names no hook of the dirty one.
    ///
    /// A failed run is classed by its failure alone. A case outside the determinism contract,
    /// or whose `cancel` is cancelled by the time it is judged, is classed with no leaf reaching
    /// the target and lifted to `timeout` or `unsupported`, as an observer case is: such a stop
    /// may have hidden a reaching configuration, or decided one by the clock.
    ///
    /// # Errors
    ///
    /// [`EngineDefect`] from classification, when a successful run reports no state matches,
    /// and when a dirty reach carries none of the facts that make a prefix unclean.
    ///
    /// [`Executor::run_any_state`]: crate::exec::Executor::run_any_state
    pub(super) fn judge_any_state(
        &self,
        result: &CaseResult,
        run: Option<&AnyStateRun>,
        cancel: Option<&CancellationToken>,
    ) -> Result<AnyStateJudgement, EngineDefect> {
        let run_to_completion = self.target.run_to_completion;
        let data_end = self.target.requires_data_end();
        if result.failure.is_some() {
            return exec::classify_explained(result, &[], run_to_completion)
                .map(|(class, reason)| (explained(class, reason), None, Vec::new()));
        }
        // A leaf that halted on an internal cause shows k-rust broke on this run, so nothing of
        // the run is evidence, a reached state included (FZ-CRASH-CAUSE).
        if result.internal_halt().is_some() {
            return Ok((
                explained(
                    OutcomeClass::Unsupported,
                    Some(UnjudgedReason::InternalHalt),
                ),
                None,
                Vec::new(),
            ));
        }
        let cancelled = cancel.is_some_and(CancellationToken::is_cancelled);
        let breaks = result.determinism_breaks();
        if result.safety_limit_hit || !breaks.is_empty() || cancelled {
            let clock =
                result.safety_limit_hit || breaks.contains(&DeterminismBreak::Clock) || cancelled;
            return unobserved(result, run_to_completion, clock)
                .map(|judgement| (judgement, None, Vec::new()));
        }
        let Some(run) = run else {
            return Err(defect("an any-state run reported no state matches"));
        };
        let matches = &run.matches;
        if let Some(reach) = &matches.first_clean_reach {
            // A run-level reason taints every path (ARCHITECTURE 5.2), the reaching one too.
            if let Some(reason) = run
                .run_reasons
                .iter()
                .filter_map(UnjudgedReason::of_unclean)
                .min()
            {
                return Ok((
                    explained(OutcomeClass::Unsupported, Some(reason)),
                    None,
                    Vec::new(),
                ));
            }
            if run_to_completion && !every_leaf_qualifies(result, run_to_completion, data_end) {
                // The reached state names no leaf; whether the path through it ends cleanly and
                // naturally is shown only when every path does, or when none does. A leaf the
                // classification calls `unsupported` (a fact, an undecided natural end) keeps
                // that class and its reason, as it does for `fired`.
                let unreached = vec![false; result.leaves.len()];
                let (leaves_class, leaves_reason) =
                    exec::classify_ends_explained(result, &unreached, run_to_completion, data_end)?;
                let judgement = if leaves_class == OutcomeClass::Unsupported {
                    explained(leaves_class, leaves_reason)
                } else if reached_unfinished_everywhere(result, leaves_class) {
                    explained(OutcomeClass::ReachedUnfinished, None)
                } else {
                    explained(
                        OutcomeClass::Unsupported,
                        Some(UnjudgedReason::AnyStateUnattributed),
                    )
                };
                return Ok((judgement, None, Vec::new()));
            }
            let (class, reason) = hit_unless_demoted(result);
            let judgement = self.confirmable(
                Judgement {
                    class,
                    hit_site: (class == OutcomeClass::Hit)
                        .then_some(HitSite::StateMatch { depth: reach.depth }),
                    blocked: false,
                    reason,
                    demoted_from: None,
                },
                result,
                reach.term_conjunction,
            );
            if judgement.class != OutcomeClass::Hit {
                return Ok((judgement, None, Vec::new()));
            }
            let configuration = reach.state.clone();
            return Ok((
                judgement,
                Some(StateMatchHit {
                    depth: reach.depth,
                    configuration,
                }),
                Vec::new(),
            ));
        }
        let reach_hooks = matches
            .first_dirty_reach
            .as_ref()
            .map(RunHooks::chosen_on)
            .unwrap_or_default();
        no_clean_reach(result, matches, run_to_completion, data_end)
            .map(|judgement| (judgement, None, reach_hooks))
    }
}

/// The judgement of an any-state case whose run reports no clean reach (module documentation):
/// a dirty reach or an undecided state may hide one, so the case is `unsupported` with the first
/// of their reasons and the leaves'; otherwise the leaves class it as reaching nothing.
///
/// # Errors
///
/// [`EngineDefect`] from classification, and when a dirty reach carries none of the facts that
/// make a prefix unclean.
fn no_clean_reach(
    result: &CaseResult,
    matches: &k_rust::backend::StateMatchesOutput<KorePattern>,
    run_to_completion: bool,
    data_end: bool,
) -> Result<Judgement, EngineDefect> {
    let unreached = vec![false; result.leaves.len()];
    let (class, reason) =
        exec::classify_ends_explained(result, &unreached, run_to_completion, data_end)?;
    // No clean reach: a dirty reach or an undecided state may hide one.
    let mut unresolved: Vec<UnjudgedReason> = Vec::new();
    if let Some(reach) = &matches.first_dirty_reach {
        let reasons = prefix_reasons(reach);
        if reasons.is_empty() {
            return Err(defect(
                "a reach k-rust reports on a dirty prefix carries no fact that makes a prefix unclean",
            ));
        }
        unresolved.extend(reasons);
    }
    unresolved.extend(
        matches
            .undecided
            .iter()
            .map(|entry| undecided_reason(entry.reason)),
    );
    if let Some(unresolved) = unresolved.into_iter().min() {
        // A configuration that could not be decided may reach the target: never a `miss`.
        let reason = reason.map_or(unresolved, |reason| reason.min(unresolved));
        return Ok(explained(OutcomeClass::Unsupported, Some(reason)));
    }
    if class == OutcomeClass::Hit {
        return Err(defect("leaves that reach nothing were classed `hit`"));
    }
    Ok(explained(class, reason))
}
