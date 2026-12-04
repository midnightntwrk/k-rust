//! Matching every reached state of an execution against a target pattern
//! ([`ExecutionOptions::match_states`](super::ExecutionOptions::match_states)).
//!
//! An existential reachability question ("does some path reach a configuration that matches
//! this pattern?") is answered by the states a run reaches, not by its leaves: a state-set run
//! skips the subtree of a state equal at its depth to one it expanded, and every path's leaf is
//! the end of the path, not the configurations on it. So the run matches each state it reaches,
//! as it reaches it, and reports a summary of the verdicts ([`StateMatches`]).
//!
//! Which states are matched: every state of rewritable kind once its normalization (constraint
//! and term simplification) left it defined and it was not merged into a recorded state of its
//! depth: the initial configuration (after its definedness restriction), every state the run
//! goes on to step, every state the depth bound stops, every successor a terminal rule ends, and
//! every successor of a step at whose before or after point a probe's answer ends the path (the
//! step is taken, so its successor is reached; `probe`).
//! Not matched: a remainder (its term is its parent's, which was matched, under more
//! constraints), a state a stop or the work budget cut before its normalization finished (it is
//! not a reached configuration in normal form), a cut-point rule's proposed successor (the rule
//! is proposed, not committed), and the configuration of an undefined or vacuous leaf (it
//! denotes no reached state; the configuration an undefined step was taken from was matched when
//! it was reached). A state merged into a recorded state of its depth equals it up to a renaming
//! of variables the request does not name, and a pattern reads only the configuration and its
//! constraints, so its verdict is the recorded state's; it is not matched again (the prefix that
//! reached it is handled by [`StateMatcher::absorbed`]).
//!
//! The verdict of a state ([`Verdict`]) is decided as a final configuration's would be: a state
//! *reaches* when it is decided (no variable, and no constraint but the opaque definedness of
//! its own term, `decided_state`), shown to exist
//! ([`BackendDefinition::ground_defined_in_scope`]: it denotes exactly one value; it runs in
//! `Proof` evaluation mode whatever the run's evaluation mode, so it reads no value the
//! definition leaves to the implementation, and in the run's reading mode, as below) and
//! the pattern matches it with
//! empty constraints, in execution mode and, when the
//! request asks for proof agreement, in proof mode too, where a value the definition leaves to
//! the implementation stays unevaluated. It is *refuted* when every required mode refutes it,
//! and *undecided* otherwise. The question is existential, so a pattern that matches the state
//! in several ways (a map or set entry, a list item placed at several positions) matches when one
//! way the matcher decides has empty constraints, whatever it leaves undecided of the others
//! (`match_disjunction_existential_with_solver`); it is refuted only when every way is decided
//! not to match. A list scan that stops at its counted bound of placements before then leaves
//! the state undecided for that reason ([`UndecidedMatchReason::PlacementBound`]).
//! A state with constraints is first simplified once more as a leaf
//! would be (`execute::simplify_leaf_pattern`), which may drop a redundant constraint; a state
//! without constraints is already in that form.
//! A search match states the state's undecided facts in its condition; this module's matcher
//! (`match_disjunction_with_solver`) assumes them, so existence is `ground_defined` here.
//!
//! A reach is *clean* when the diagnostics of the path that reached the state, up to the state,
//! hold nothing the existence of that path may rest on without having been decided: no
//! implementation-chosen value (in another model the path may differ), no contradicted claim (a
//! model of the claim may decide otherwise), no reading of a parameter that KCore's registry
//! does not decide so (under another reading the path may differ; a decided reading, which a default-mode run takes, is KCore's own answer at the step,
//! recorded with the reach, and leaves it clean), no simplification budget exhaustion and no
//! failed
//! condition simplification (a rule may have been left unapplied for lack of budget, or because
//! simplifying its condition failed, rather than because its condition is open, so the path
//! taken may not exist), and no undecided definedness of the initial configuration (the path
//! exists only on the instances where those obligations hold). What follows the state on the
//! path cannot unmake the state's reach, so only the prefix is read. Matching stops after the
//! first clean reach whose term holds no term-level `\and` (a client that confirms a reach by a
//! query may refuse one with such a conjunction); a clean reach with one is kept as the first
//! clean reach until such a later one replaces it. The run goes on unchanged.
//!
//! A chain of patterns, each step at or after the previous one's state on a path, is matched by
//! the chain matcher (`chain`), which reads every state, step and unless through the same
//! machinery ([`StateReader`]).
//!
//! The summary keeps at most five matched states (the first clean reach, the first dirty
//! reach, and the first undecided state of each of the four reasons), each with a copy of its
//! path's diagnostics up to it, and, for each count of states without an entry of their own,
//! the readings their matches took, each once ([`CountReadings`]); nothing else grows with the
//! run.
//!
//! A state's match (its normalization, its match and the existence walk,
//! [`BackendDefinition::ground_defined_in_scope`]) is part of the run's answer, so it reads
//! the registry's open parameters in the run's reading mode, as the run's steps do
//! ([`ExecutionOptions::reading_mode`](super::ExecutionOptions::reading_mode)): a default run's
//! match takes a decided parameter's default reading (two hookless `Id` keys of a map are apart
//! under `distinct-elements` of `hookless-token-literal`), and a strict run's none, its match being left undecided where it would rest on one. It reads apart
//! from the run (`open_point::read_apart`): a point it takes no reading of leaves the match
//! undecided and never stops the run, and the readings it took are the state's own
//! ([`StateMatch::readings`]), never the run's. A count is an answer too, and it holds under the
//! readings the matches of the states it counts took. A state with an entry (the first clean
//! reach, the first dirty reach, the first undecided state of a reason) lists its own; a
//! refuted state, a dirty reach after the first, and a clean reach not kept as the first have
//! none, so the readings of those are kept with each count that counts them
//! ([`StateMatches::count_readings`]: `refuted`, `dirty_reaches`, and `matched` for every refuted
//! state or reach without an entry). An undecided state after its reason's first is no answer and is not
//! listed. A strict
//! run's match takes none, so it decides no state where the verdict would rest on one: a matcher
//! asks a parameter only where its answer depends on it, and a match that takes no reading there
//! is left undecided (`undecided-match`). A chain's parts take no reading (a completion
//! would rest on the readings of every step and unless that made it): a part is withheld
//! undecided where it would rest on one, in every mode. A completion's count is no part's: it
//! is asked as below, in the run's reading mode (`chain`, on counted states).
//!
//! On counted states: a reach or a refutation is an answer that counts the state as one reached
//! state, and every count of [`StateMatches`] is a count of states. Where the path's steps wrote
//! an application of a constructor whose number of elements no sentence fixes, the claim that
//! the state is one reached state rests on that number (kk:t400-ctor-functional's
//! `constructor-term-value-count`), as an end of the run does (`step::OwedCount`, asked by an
//! end at `execute::end_halt`). So the match asks the count the state's path owes where its
//! verdict is an answer, in the match's scope (`step::owed_count_answered`): a default run's
//! match takes the reading, listed with the state's own readings, on its entry or with the
//! counts that count it; a strict run's takes none, and the state is undecided
//! (`undecided-match`). A merged arrival reported as the first clean reach asks its own path's
//! count, which the recorded state's may not be ([`StateMatcher::absorbed`]). A chain's
//! completion reports its last step's state as reached and matched, so it asks that state's
//! count alike (`chain`, on counted states). The run is unchanged either way: the ask is the
//! match's, apart from the run.
//!
//! Matching is isolated from the run (`coverage::isolated_on_the_clock`): it reports to no
//! coverage set, notes no path fact into the run, emits no diagnostic into the run, records no
//! reading into the run, takes nothing from the run's `FreshCounter`, and fills none of the
//! run's memos. Its solver queries
//! go to the request's solver without the run's count of undecided answers, and are counted in
//! [`StateMatches::smt_unknowns`] instead; its stops for lack of native stack are counted in
//! [`StateMatches::stack_stops`], not the run's. It runs on the run's clock, so a request's step
//! deadline bounds it too: a deadline that passes during a match leaves the match undecided and
//! times the step out, as it would have without the match. So every other field of the result
//! is the field of the same request without `match_states`, within the execution determinism
//! contract, with two exceptions that concern every answer of the run: a solver prelude that
//! the matcher's first query finds inconsistent ends the run (it makes every solver answer of
//! the run meaningless, so the run must not go on), and a stop for lack of stack, or a step
//! deadline, which depend on the host. A decided answer the matcher leaves in the solver's
//! cache is a fact about the query, so it answers the run as the solver would; a run with
//! undecided answers is outside the contract anyway.

use std::collections::BTreeMap;

use crate::{
    definition::BackendDefinition,
    diagnostic::{BackendDiagnostic, PathDiagnostics},
    evaluation::{EvaluationMode, with_evaluation},
    open_point::{ParameterReading, ReadingMode},
    search::{
        PatternMatchError, PatternMatches, match_disjunction_decided_with_solver,
        match_disjunction_existential_with_solver,
    },
    simplify::SimplificationOptions,
    smt::{SmtSolver, UndecidedCounting},
    stop::Stoppable,
    substitution::Substitution,
    term::{Term, TermKind, Variable, immediate_children},
};

use super::{OwedCount, Pattern, Truth, predicates_truth, step::owed_count_answered};

mod chain;
pub use chain::{
    ChainCompletion, ChainMatches, ChainOptions, ChainPart, ChainStep, ChainUndecided,
    CheckedChain, InvalidChain, PartialKey, Payload, Progress, StepHit, UnlessPart,
};
pub(super) use chain::{ChainMatcher, ChainMergeKey};

/// What a run matches its states against ([`super::ExecutionOptions::match_states`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateMatchOptions {
    /// The internalized target pattern, with its constraints (a `requires`).
    pub target: Pattern,
    /// Whether a state's verdict must also hold in proof mode, where a value the definition
    /// leaves to the implementation stays unevaluated: a reach then needs both modes to match,
    /// and a refutation both modes to refute; a disagreement is undecided. A target with no
    /// constraints whose every application has a free-constructor head evaluates nothing, so
    /// its verdict is the same in every mode and the second match can be left out. It applies
    /// to every part of `chain` too.
    pub proof_agreement: bool,
    /// A chain of patterns the run also matches its states against (`chain`), reported in
    /// [`StateMatches::chain`]; `target` is matched and reported as without it. Under a chain a
    /// state-set run merges two states only when their chain progresses, and the counts their
    /// paths owe, agree, so it may expand states it would merge without one.
    pub chain: Option<CheckedChain>,
}

/// Why a matched state's verdict is undecided ([`StateMatches::undecided`]), in the order the
/// summary lists them.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UndecidedMatchReason {
    /// The state has a constraint or a variable after its normalization: it may stand for
    /// several configurations, some of which may match. A constraint stating only its own
    /// term's definedness is not one (`decided_state`): the state's existence is asked instead.
    UndecidedState,
    /// The pattern matches, but the state's term is not shown to exist
    /// ([`BackendDefinition::ground_defined`]): it holds an application of a partial function
    /// whose definedness the walk does not discharge, map keys not shown apart, or a term-level
    /// `\and` of different sides, so it may denote nothing. (The name is the wire's
    /// `not-ceil-free`, kept from when the stored `ceil_free` attribute decided it; every term
    /// that attribute accepts is still accepted.)
    NotCeilFree,
    /// The matcher left the match undecided, matched only under constraints, the two required
    /// modes disagreed, or a stop interrupted the match.
    UndecidedMatch,
    /// The pattern holds a list pattern with two or more parts, whose items the matcher placed
    /// on the state's list, and it stopped at its bound of placements tried
    /// ([`crate::matching::MAX_LIST_PLACEMENTS`]) before a way it decided matched: the ways
    /// beyond the bound are not known. A count, never a clock, decides it.
    PlacementBound,
}

/// One matched state: its depth (committed rewrite steps from the initial configuration), its
/// configuration as normalized, and the diagnostics of the path that reached it, up to it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateMatch {
    pub depth: u64,
    pub pattern: Pattern,
    pub diagnostics: Vec<BackendDiagnostic>,
    /// The readings of open parameters the state's own match took (its normalization and its
    /// match, in the run's reading mode; module documentation), sorted, each once; the verdict
    /// holds under them. Those the path's steps took are among `diagnostics`. Empty in strict
    /// mode and for a chain's match.
    pub readings: Vec<ParameterReading>,
    /// The state's term holds a term-level `\and` (equal sides included); `false` for an
    /// undecided state.
    pub term_conjunction: bool,
}

/// The first matched state left undecided for one reason, and how many were.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndecidedStateMatches {
    pub reason: UndecidedMatchReason,
    pub count: u64,
    pub first: StateMatch,
}

/// The summary of a run's state matches ([`super::ExecutionResult::state_matches`]), in the
/// run's depth-first order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StateMatches {
    /// The first state that reaches the target on a clean prefix and whose term holds no
    /// term-level `\and`, where one exists, and otherwise the first clean reach; matching stopped
    /// at the former. A state merged into a recorded reaching state whose prefix was not clean is
    /// reported here with its own, clean prefix ([`StateMatcher::absorbed`]).
    pub first_clean_reach: Option<StateMatch>,
    /// The first state that reaches the target on a prefix that is not clean.
    pub first_dirty_reach: Option<StateMatch>,
    /// The reaching states whose prefix was not clean.
    pub dirty_reaches: u64,
    /// For each reason, the first undecided state and the count, in reason order.
    pub undecided: Vec<UndecidedStateMatches>,
    /// The states matched.
    pub matched: u64,
    /// The states every required mode refuted.
    pub refuted: u64,
    /// For each count of states that have no entry of their own, the readings their matches
    /// took (module documentation).
    pub count_readings: CountReadings,
    /// The undecided answers the solver gave the matcher, which the run's own count leaves out.
    pub smt_unknowns: usize,
    /// The matcher's stops for lack of native stack, which the run's own count leaves out. A
    /// match a stop interrupted is undecided; whether the stop happens depends on the host, so a
    /// summary with a nonzero count is outside the determinism contract, as a run's is.
    pub stack_stops: usize,
    /// The summary of the chain's matching, exactly when the request asked for a chain
    /// ([`StateMatchOptions::chain`]).
    pub chain: Option<ChainMatches>,
}

/// For each count of [`StateMatches`] whose states have no entry of their own, the readings of
/// open parameters those states' own matches took (each a default run's, in the run's reading
/// mode; module documentation), sorted, each once: a count holds under the readings its
/// states' verdicts took. Those their paths took are the run's own. Every list is empty in strict
/// mode, where a verdict that would rest on a reading is undecided instead.
///
/// The other counts need no list: `smt_unknowns` and `stack_stops` count answers and stops, not
/// states, and an undecided state, counted per reason, is no answer.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CountReadings {
    /// Those of the refuted states (`refuted`).
    pub refuted: Vec<ParameterReading>,
    /// Those of the dirty reaches after the first (`dirty_reaches`); the first lists its own
    /// ([`StateMatch::readings`]).
    pub dirty_reaches: Vec<ParameterReading>,
    /// Those of the states counted in `matched` and left without an entry: a refuted state, a
    /// clean reach the first clean reach replaced or never kept, and a dirty reach after the
    /// first (so these overlap `refuted` and `dirty_reaches`, each list being what its own count
    /// rests on). Undecided states are no answer and are not listed.
    pub matched: Vec<ParameterReading>,
}

impl CountReadings {
    /// Whether no count lists a reading.
    pub fn is_empty(&self) -> bool {
        self.refuted.is_empty() && self.dirty_reaches.is_empty() && self.matched.is_empty()
    }
}

/// Add `readings` to the sorted `list`, each once.
fn add_readings(list: &mut Vec<ParameterReading>, readings: &[ParameterReading]) {
    for reading in readings {
        if let Err(index) = list.binary_search(reading) {
            list.insert(index, *reading);
        }
    }
}

/// What the merge table keeps of a recorded state's verdict: whether it reaches, so that an
/// arrival merged into it on a cleaner prefix can be reported.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) enum MatchMark {
    /// Not matched, refuted or undecided.
    #[default]
    Other,
    /// It reaches the target (on a clean prefix or not), under the readings its match took
    /// ([`StateMatch::readings`]).
    Reach {
        term_conjunction: bool,
        readings: Vec<ParameterReading>,
    },
}

/// One state's verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Verdict {
    Reach { term_conjunction: bool },
    Refuted,
    Undecided(UndecidedMatchReason),
}

/// Why the ways a target matches a state are not known to be every way.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Incomplete {
    /// The matcher left a way undecided, matched one only under constraints, a required mode
    /// disagreed, or a stop interrupted the match.
    Undecided,
    /// A list scan stopped at its placement bound.
    Bounded,
}

/// The ways a target matches a decided state, in the modes a request requires: each
/// unconditional way, keyed by the values it gives the variables carried
/// ([`StateReader::ways`]), the first way of each key in the matcher's order; and why some way
/// may be missing, if one may. With no variable carried every way has the one empty key, so a
/// way found is the whole answer and `incomplete` is then `None`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct StateWays {
    found: BTreeMap<Vec<Term>, Substitution>,
    incomplete: Option<Incomplete>,
}

impl StateWays {
    fn undecided() -> Self {
        Self {
            found: BTreeMap::new(),
            incomplete: Some(Incomplete::Undecided),
        }
    }

    /// The unconditional ways of `matches`, keyed by their values of `carried`. A way with a
    /// condition, or without a value for a carried variable, leaves the answer incomplete; a
    /// list scan's placement bound is named before any other cause.
    fn of(matches: PatternMatches, carried: &[Variable]) -> Self {
        let mut found = BTreeMap::new();
        let mut open = false;
        for way in matches.matches {
            if !way.constraints.is_empty() {
                open = true;
                continue;
            }
            match carried
                .iter()
                .map(|variable| way.substitution.get(variable).cloned())
                .collect::<Option<Vec<_>>>()
            {
                Some(values) => {
                    found.entry(values).or_insert(way.substitution);
                }
                None => open = true,
            }
        }
        let incomplete = if carried.is_empty() && !found.is_empty() {
            None
        } else if matches!(
            matches.undecided,
            Some(PatternMatchError::PlacementBound { .. })
        ) {
            Some(Incomplete::Bounded)
        } else if matches.undecided.is_some() || open {
            Some(Incomplete::Undecided)
        } else {
            None
        };
        Self { found, incomplete }
    }

    /// The answer both modes give, from this execution-mode answer and the proof-mode one: the
    /// ways both found; complete when both are complete and found the same keys. A disagreement
    /// is incomplete, for the placement bound when the proof mode stopped at it and this answer
    /// names no cause of its own.
    fn agreeing(mut self, proof: StateWays) -> Self {
        if self.incomplete.is_none()
            && proof.incomplete.is_none()
            && self.found.keys().eq(proof.found.keys())
        {
            return self;
        }
        self.incomplete = self.incomplete.or(Some(match proof.incomplete {
            Some(Incomplete::Bounded) => Incomplete::Bounded,
            Some(Incomplete::Undecided) | None => Incomplete::Undecided,
        }));
        self.found
            .retain(|values, _| proof.found.contains_key(values));
        self
    }
}

/// What the state matcher and the chain matcher share to read one state: the solver without
/// the run's count, the simplification bounds, whether proof agreement is required, and the
/// reading mode its matches read in. Every call runs isolated from the run, inside
/// [`StateReader::apart`] (module documentation).
struct StateReader<'a> {
    proof_agreement: bool,
    /// The run's reading mode for the state matcher; strict, which withholds, for the chain
    /// matcher.
    reading_mode: ReadingMode,
    solver: UndecidedCounting<'a>,
    options: SimplificationOptions,
    max_iterations: usize,
}

/// The matcher of one run: the target, the reader, and the summary so far.
pub(super) struct StateMatcher<'a> {
    target: Pattern,
    reader: StateReader<'a>,
    found: StateMatches,
    /// The kept first clean reach is a state counted in `matched` (not a merged arrival), so its
    /// readings go to [`CountReadings::matched`] if a later reach replaces it.
    first_clean_counted: bool,
}

/// ```toml algorithm-site
/// id = "backend.rewrite.execute"
/// role = "part"
/// sites = ["StateMatcher", "StateMatchOptions", "impl StateMatcher"]
/// ```
impl<'a> StateMatcher<'a> {
    /// The matcher of a run whose reading mode is `reading_mode`, which its matches read in.
    pub(super) fn new(
        options: StateMatchOptions,
        solver: &'a dyn SmtSolver,
        max_iterations: usize,
        reading_mode: ReadingMode,
    ) -> Self {
        Self {
            target: options.target,
            reader: StateReader::new(
                options.proof_agreement,
                solver,
                max_iterations,
                reading_mode,
            ),
            found: StateMatches::default(),
            first_clean_counted: false,
        }
    }

    /// Whether matching is over: a clean reach whose term holds no term-level `\and` was found.
    pub(super) fn done(&self) -> bool {
        self.found
            .first_clean_reach
            .as_ref()
            .is_some_and(|reach| !reach.term_conjunction)
    }

    /// Keep `reach` as the first clean reach unless one is kept already (which, matching not
    /// being over, holds a term-level `\and`) and `reach` is no better. `counted` says whether
    /// `reach` is counted in `matched` (a merged arrival is not); a counted reach left without an
    /// entry, `reach` not kept or the reach it replaces, lists its readings under
    /// [`CountReadings::matched`].
    fn keep_clean(&mut self, reach: StateMatch, counted: bool) {
        if self.found.first_clean_reach.is_none() || !reach.term_conjunction {
            let counted = std::mem::replace(&mut self.first_clean_counted, counted);
            if let Some(replaced) = self.found.first_clean_reach.replace(reach)
                && counted
            {
                add_readings(&mut self.found.count_readings.matched, &replaced.readings);
            }
        } else if counted {
            add_readings(&mut self.found.count_readings.matched, &reach.readings);
        }
    }

    /// Match the state `pattern`, reached at `depth` on a path with `diagnostics` that owes
    /// `owed` (module documentation, on counted states), and record its verdict. Returns what
    /// the merge table keeps of it.
    pub(super) fn observe(
        &mut self,
        definition: &BackendDefinition,
        depth: u64,
        pattern: &Pattern,
        diagnostics: &PathDiagnostics,
        owed: Option<&OwedCount>,
    ) -> MatchMark {
        if self.done() {
            return MatchMark::Other;
        }
        let ((normalized, normalizing_stops, verdict, matching_stops), readings) =
            self.reader.apart(|| {
                let (normalized, normalizing_stops) = self.reader.normalized(definition, pattern);
                let (verdict, matching_stops) =
                    isolated(|| counted(self.verdict(definition, &normalized), owed));
                (normalized, normalizing_stops, verdict, matching_stops)
            });
        self.found.stack_stops += normalizing_stops + matching_stops;
        self.found.matched += 1;
        let state = |term_conjunction| StateMatch {
            depth,
            pattern: normalized.clone(),
            diagnostics: diagnostics.to_vec(),
            readings: readings.clone(),
            term_conjunction,
        };
        match verdict {
            Verdict::Reach { term_conjunction } => {
                if clean(diagnostics) {
                    self.keep_clean(state(term_conjunction), true);
                } else {
                    self.found.dirty_reaches += 1;
                    if self.found.first_dirty_reach.is_none() {
                        self.found.first_dirty_reach = Some(state(term_conjunction));
                    } else {
                        add_readings(&mut self.found.count_readings.dirty_reaches, &readings);
                        add_readings(&mut self.found.count_readings.matched, &readings);
                    }
                }
                MatchMark::Reach {
                    term_conjunction,
                    readings,
                }
            }
            Verdict::Refuted => {
                self.found.refuted += 1;
                add_readings(&mut self.found.count_readings.refuted, &readings);
                add_readings(&mut self.found.count_readings.matched, &readings);
                MatchMark::Other
            }
            Verdict::Undecided(reason) => {
                match self
                    .found
                    .undecided
                    .binary_search_by(|entry| entry.reason.cmp(&reason))
                {
                    Ok(index) => self.found.undecided[index].count += 1,
                    Err(index) => self.found.undecided.insert(
                        index,
                        UndecidedStateMatches {
                            reason,
                            count: 1,
                            first: state(false),
                        },
                    ),
                }
                MatchMark::Other
            }
        }
    }

    /// A state reached at `depth` on a path with `diagnostics` was merged into a recorded state
    /// of its depth whose verdict `mark` holds. Their verdicts are equal (module documentation),
    /// so when the recorded state reaches and this path is clean, this path is a clean reach of
    /// the same configuration: it is reported as the first clean reach, with its own prefix,
    /// unless a clean reach is kept already and this one holds a term-level `\and` too. The
    /// reach is this path's, so it rests on the count this path owes, `owed` (module
    /// documentation, on counted states), which the recorded state's may not be: it is asked
    /// here, its readings listed beside the recorded verdict's, and where the match takes none
    /// (a strict run's) the arrival is not reported.
    pub(super) fn absorbed(
        &mut self,
        mark: MatchMark,
        depth: u64,
        pattern: &Pattern,
        diagnostics: &PathDiagnostics,
        owed: Option<&OwedCount>,
    ) {
        if self.done() {
            return;
        }
        if let MatchMark::Reach {
            term_conjunction,
            mut readings,
        } = mark
            && clean(diagnostics)
        {
            let ((answered, stops), asked) = self
                .reader
                .apart(|| isolated(|| owed.is_none_or(owed_count_answered)));
            self.found.stack_stops += stops;
            if !answered {
                return;
            }
            add_readings(&mut readings, &asked);
            self.keep_clean(
                StateMatch {
                    depth,
                    pattern: pattern.clone(),
                    diagnostics: diagnostics.to_vec(),
                    readings,
                    term_conjunction,
                },
                false,
            );
        }
    }

    /// The summary, with the matcher's undecided solver answers.
    pub(super) fn finish(mut self) -> StateMatches {
        self.found.smt_unknowns = self.reader.solver.undecided();
        self.found
    }

    /// The verdict on `pattern` (module documentation).
    fn verdict(&self, definition: &BackendDefinition, pattern: &Pattern) -> Verdict {
        if !decided_state(pattern) {
            return Verdict::Undecided(UndecidedMatchReason::UndecidedState);
        }
        let ways = self.reader.ways(definition, &self.target, pattern, &[]);
        if !ways.found.is_empty() {
            return if definition.ground_defined_in_scope(&pattern.term) {
                Verdict::Reach {
                    term_conjunction: holds_term_conjunction(&pattern.term),
                }
            } else {
                Verdict::Undecided(UndecidedMatchReason::NotCeilFree)
            };
        }
        match ways.incomplete {
            None => Verdict::Refuted,
            Some(Incomplete::Undecided) => Verdict::Undecided(UndecidedMatchReason::UndecidedMatch),
            Some(Incomplete::Bounded) => Verdict::Undecided(UndecidedMatchReason::PlacementBound),
        }
    }
}

/// Whether `pattern` stands for one configuration at most, so a match decides it: its term has
/// no variable and each constraint states only the term's own definedness
/// ([`crate::simplify::states_the_terms_own_definedness`]: the opaque `\ceil` of a collection a
/// strict run leaves undecided, kept explicit, a8 Q-C3). Such a constraint restricts where the
/// state exists, not which configuration it is: existence is asked of the term itself
/// (`ground_defined_in_scope`), so the state is `not-ceil-free` where it is undecided, as
/// without the conjunct, and a pattern that does not match the term is refuted in every reading.
fn decided_state(pattern: &Pattern) -> bool {
    pattern.term.attributes().variables.is_empty()
        && pattern.constraints.iter().all(|constraint| {
            crate::simplify::states_the_terms_own_definedness(constraint, &pattern.term)
        })
}

/// `verdict` on a state whose path owes `owed` (module documentation, on counted states): a
/// reach or a refutation is an answer that counts the state as one reached state, so it rests
/// on the count, asked here in the match's scope; a match that takes no reading of it (a strict
/// run's) is left undecided. An undecided verdict is no answer and asks nothing.
fn counted(verdict: Verdict, owed: Option<&OwedCount>) -> Verdict {
    match (verdict, owed) {
        (Verdict::Reach { .. } | Verdict::Refuted, Some(owed)) if !owed_count_answered(owed) => {
            Verdict::Undecided(UndecidedMatchReason::UndecidedMatch)
        }
        (verdict, _) => verdict,
    }
}

/// Run `action` isolated from the run (module documentation), with the matcher's stops for lack
/// of native stack it met.
fn isolated<T>(action: impl FnOnce() -> T) -> (T, usize) {
    let (counted, _) =
        crate::coverage::isolated_on_the_clock(|| crate::stop::counting_stack_stops(action));
    counted
}

impl<'a> StateReader<'a> {
    fn new(
        proof_agreement: bool,
        solver: &'a dyn SmtSolver,
        max_iterations: usize,
        reading_mode: ReadingMode,
    ) -> Self {
        Self {
            proof_agreement,
            reading_mode,
            solver: UndecidedCounting::new(solver),
            options: SimplificationOptions {
                max_iterations,
                ..SimplificationOptions::default()
            },
            max_iterations,
        }
    }

    /// Run `action`, the reading of one state, in the reader's reading mode apart from the run
    /// (`open_point::read_apart`), with the readings it took (module documentation).
    fn apart<T>(&self, action: impl FnOnce() -> T) -> (T, Vec<ParameterReading>) {
        crate::open_point::read_apart(self.reading_mode, action)
    }

    /// The state `pattern` as it is matched, isolated from the run, with the stops for lack of
    /// native stack its normalization met. A normal form that a value the definition leaves
    /// open decided is one model's: the state is then matched as the run left it.
    fn normalized(&self, definition: &BackendDefinition, pattern: &Pattern) -> (Pattern, usize) {
        let ((normalized, stops), read_chosen) = crate::coverage::isolated_on_the_clock(|| {
            crate::stop::counting_stack_stops(|| self.normal_form(definition, pattern))
        });
        if read_chosen {
            (pattern.clone(), stops)
        } else {
            (normalized, stops)
        }
    }

    /// The state as a leaf would report it: a state with constraints is simplified once more
    /// (`simplify_leaf_pattern`), which drops a constraint the others and the definition's
    /// lemmas make valid; the result is kept unless the simplification failed, stopped, or found
    /// the constraints `\bottom` (a leaf would then be undefined, which the run decides, not the
    /// matcher). A state without constraints is returned as it is.
    fn normal_form(&self, definition: &BackendDefinition, pattern: &Pattern) -> Pattern {
        if pattern.constraints.is_empty() {
            return pattern.clone();
        }
        let mut trace = Vec::new();
        match super::execute::simplify_leaf_pattern(
            definition,
            pattern,
            self.max_iterations,
            &self.solver,
            0,
            &mut trace,
        ) {
            Ok(Ok(simplified))
                if predicates_truth(&simplified.pattern.constraints) != Truth::False =>
            {
                simplified.pattern
            }
            Ok(_) => pattern.clone(),
            Err(stop) => {
                // Kept outcome: the state as the run normalized it, which denotes the same
                // configurations; a stop of the request stays raised for the run's next poll.
                stop.forgo_refinement();
                pattern.clone()
            }
        }
    }

    /// The ways `target` matches the decided state `pattern` (no variable, no constraint but its
    /// term's own definedness: `decided_state`), keyed by the values of `carried` (module
    /// documentation). The term is matched alone: a constraint stating its definedness is the
    /// state's existence, which the caller asks of the term (`ground_defined_in_scope`), not a
    /// condition of the match. In execution mode, and, when proof
    /// agreement is required, in proof mode too, which is asked only when it can change the
    /// answer: the first mode decided some way or decided that there is none. The two answers
    /// are then combined by [`StateWays::agreeing`]. With nothing carried the matcher stops at
    /// the first unconditional way, which answers the existential question by itself; otherwise
    /// it decides every way it can.
    fn ways(
        &self,
        definition: &BackendDefinition,
        target: &Pattern,
        pattern: &Pattern,
        carried: &[Variable],
    ) -> StateWays {
        let bare;
        let pattern = if pattern.constraints.is_empty() {
            pattern
        } else {
            bare = Pattern {
                term: pattern.term.clone(),
                constraints: Vec::new(),
            };
            &bare
        };
        let execution = self.ways_in(
            definition,
            target,
            pattern,
            carried,
            EvaluationMode::Execution,
        );
        if !self.proof_agreement || (execution.found.is_empty() && execution.incomplete.is_some()) {
            return execution;
        }
        let proof = self.ways_in(definition, target, pattern, carried, EvaluationMode::Proof);
        execution.agreeing(proof)
    }

    /// The ways `target` matches `pattern` in `mode` ([`StateWays::of`]); a stop leaves the
    /// answer undecided, which claims nothing.
    fn ways_in(
        &self,
        definition: &BackendDefinition,
        target: &Pattern,
        pattern: &Pattern,
        carried: &[Variable],
        mode: EvaluationMode,
    ) -> StateWays {
        // The match reads open parameters in the scope its caller opened apart from the run
        // (`StateReader::apart`); an evaluation that would rest on a parameter that scope takes
        // no reading of is left undecided, which claims nothing.
        let outcome: Stoppable<PatternMatches> = with_evaluation(mode, || {
            let subjects = std::slice::from_ref(pattern);
            if carried.is_empty() {
                match_disjunction_existential_with_solver(
                    definition,
                    target,
                    subjects,
                    self.options,
                    &self.solver,
                )
            } else {
                match_disjunction_decided_with_solver(
                    definition,
                    target,
                    subjects,
                    self.options,
                    &self.solver,
                )
            }
        });
        match outcome {
            Ok(found) => StateWays::of(found, carried),
            Err(stop) => {
                // Kept outcome: undecided, which claims nothing; a stop of the request stays
                // raised, and the run's next poll publishes it.
                stop.forgo_refinement();
                StateWays::undecided()
            }
        }
    }
}

/// Whether a path whose diagnostics are `diagnostics` is clean for a reach (module
/// documentation).
fn clean(diagnostics: &PathDiagnostics) -> bool {
    !diagnostics.any(|diagnostic| match diagnostic {
        BackendDiagnostic::ParameterReading(reading) => !decided_reading(*reading),
        diagnostic => matches!(
            diagnostic,
            BackendDiagnostic::ImplementationChosenValue { .. }
                | BackendDiagnostic::ContradictedClaim(_)
                | BackendDiagnostic::SimplificationBudgetExhausted { .. }
                | BackendDiagnostic::RuleConditionUnsimplified { .. }
                | BackendDiagnostic::RuleConditionFailed { .. }
                | BackendDiagnostic::UndefinedInitialInstances { .. }
                | BackendDiagnostic::WithdrawnStartStop { .. }
        ),
    })
}

/// Whether `reading` is one KCore's registry decides for its parameter (its default, or a pick
/// of its policy: `Choice::admits`), as a default-mode run takes it, rather than one it does not
/// decide.
fn decided_reading(reading: ParameterReading) -> bool {
    crate::open_point::Parameter::listed(reading.parameter)
        .is_some_and(|parameter| parameter.choice.admits(reading.reading))
}

/// Whether `term` holds a term-level `\and` anywhere, with equal sides or not; iterative, so a
/// deep term needs no stack.
fn holds_term_conjunction(term: &Term) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if matches!(term.kind(), TermKind::And(..)) {
            return true;
        }
        pending.extend(immediate_children(term.kind()));
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::open_point::OpenPoint;
    use crate::term::{Sort, Variable};

    fn pattern(name: &str) -> Pattern {
        Pattern {
            term: Term::variable(Variable::new(name, Sort::simple("SortS"))),
            constraints: Vec::new(),
        }
    }

    fn reach(name: &str, term_conjunction: bool) -> StateMatch {
        StateMatch {
            depth: 1,
            pattern: pattern(name),
            diagnostics: Vec::new(),
            readings: Vec::new(),
            term_conjunction,
        }
    }

    /// A clean reach whose term holds a term-level `\and` is kept, and matching goes on; a
    /// later one with a conjunction does not replace it; the first without one does, and ends
    /// matching (a client's query may refuse a conjunction).
    #[test]
    fn a_clean_reach_without_a_conjunction_is_preferred_and_ends_matching() {
        let solver = crate::smt::NoSolver;
        let mut matcher = StateMatcher::new(
            StateMatchOptions {
                target: pattern("T"),
                proof_agreement: false,
                chain: None,
            },
            &solver,
            10,
            ReadingMode::Default,
        );
        let kept = |matcher: &StateMatcher<'_>| {
            matcher
                .found
                .first_clean_reach
                .as_ref()
                .map(|reach| reach.pattern.clone())
        };
        matcher.keep_clean(reach("a", true), true);
        assert!(!matcher.done());
        matcher.keep_clean(reach("b", true), true);
        assert_eq!(kept(&matcher), Some(pattern("a")));
        matcher.keep_clean(reach("c", false), true);
        assert!(matcher.done());
        assert_eq!(kept(&matcher), Some(pattern("c")));
    }

    /// A path whose steps took the registry's decided reading of `hookless-token-literal`
    /// (`distinct-elements`, what a default-mode run takes) is clean: that reading is KCore's
    /// answer at the step. The contrast is `unconstrained`, a reading of the same entry the
    /// registry does not decide, which no default-mode run takes: under another reading the
    /// path may differ, so it is not clean.
    #[test]
    fn a_decided_reading_leaves_a_path_clean_and_an_explored_one_does_not() {
        let path = |reading: &'static str| {
            let mut path = PathDiagnostics::new_request();
            path.extend(&[BackendDiagnostic::ParameterReading(ParameterReading {
                parameter: OpenPoint::HOOKLESS_TOKEN_LITERAL.parameter_name(),
                reading,
            })]);
            path
        };
        assert!(clean(&PathDiagnostics::new_request()));
        assert!(clean(&path(crate::open_point::DISTINCT_ELEMENTS)));
        assert!(!clean(&path("unconstrained")));
    }

    /// A map whose keys are literals of an unhooked `SortId`, which are hookless
    /// (`crate::hookless`), in a constructor cell. The map is the library's Map, its element at
    /// `(KItem, KItem)` (kk:t405-hook-attribute [ruling.kore] (2)), whose binding and
    /// concatenation K's text states (kk:t36-map-concat): keys and values are injected into
    /// `KItem`, so the map's existence is its keys' apartness alone, which the test is about.
    fn hookless_map_definition() -> BackendDefinition {
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortKItem{} []
                sort SortId{} [hasDomainValues{}()]
                sort SortV{} []
                sort SortCfg{} []
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortId{}, SortKItem{}}(X:SortId{})))
                    [subsort{SortId{}, SortKItem{}}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortV{}, SortKItem{}}(X:SortV{})))
                    [subsort{SortV{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol v{}() : SortV{} [constructor{}(), functional{}()]
                symbol cfg{}(SortMap{}) : SortCfg{} [constructor{}(), functional{}()]
            endmodule []"#,
        )
        .expect("the hookless map definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the hookless map definition loads")
    }

    fn decided(definition: &BackendDefinition, source: &str) -> Pattern {
        Pattern {
            term: definition
                .internalize_term(
                    &k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses"),
                    &[],
                )
                .expect("the term internalizes"),
            constraints: Vec::new(),
        }
    }

    /// A state match inside a run answers in the run's reading mode, its existence walk too. The
    /// state `cfg(x |-> v  y |-> v)`, `x` and `y` literals of the hookless `SortId`, matches the
    /// target `cfg(x |-> V  R)`, but its map exists only if its keys are apart, which only the
    /// reading that literals of different texts denote distinct elements (`distinct-elements` of
    /// `hookless-token-literal`) gives. In a default-mode run the match takes that reading: the
    /// state reaches, and the reach lists the reading. In a strict run the match takes no
    /// reading: the state is undecided (`not-ceil-free`, its
    /// existence owed), and the run's own record of stops is unchanged.
    #[test]
    fn a_state_match_inside_a_run_takes_the_runs_readings() {
        use crate::open_point::{DISTINCT_ELEMENTS, ReadingScope};

        let definition = hookless_map_definition();
        let key = |name: &str| {
            format!(r#"inj{{SortId{{}}, SortKItem{{}}}}(\dv{{SortId{{}}}}("{name}"))"#)
        };
        let value = "inj{SortV{}, SortKItem{}}(v{}())";
        let state = decided(
            &definition,
            &format!(
                "cfg{{}}(mapConcat{{}}(mapItem{{}}({}, {value}), mapItem{{}}({}, {value})))",
                key("x"),
                key("y")
            ),
        );
        let target = decided(
            &definition,
            &format!(
                "cfg{{}}(mapConcat{{}}(mapItem{{}}({}, inj{{SortV{{}}, SortKItem{{}}}}(V:SortV{{}})), R:SortMap{{}}))",
                key("x")
            ),
        );
        let solver = crate::smt::NoSolver;
        let options = || StateMatchOptions {
            target: target.clone(),
            proof_agreement: false,
            chain: None,
        };
        let path = PathDiagnostics::new_request();
        let distinct = crate::open_point::parameter_reading!(
            OpenPoint::HOOKLESS_TOKEN_LITERAL,
            DISTINCT_ELEMENTS
        );

        // The match's own answer, in each mode: the verdict and its readings.
        for (mode, verdict, readings) in [
            (
                ReadingMode::Default,
                Verdict::Reach {
                    term_conjunction: false,
                },
                vec![distinct],
            ),
            (
                ReadingMode::Strict,
                Verdict::Undecided(UndecidedMatchReason::NotCeilFree),
                Vec::new(),
            ),
        ] {
            let run = ReadingScope::enter(mode);
            let matcher = StateMatcher::new(options(), &solver, 10, mode);
            let (taken, taken_readings) = matcher
                .reader
                .apart(|| matcher.verdict(&definition, &state));
            assert_eq!(taken, verdict, "{mode:?}");
            assert_eq!(taken_readings, readings, "{mode:?}");
            // Nothing of the match reaches the run's scope.
            assert_eq!(run.opened(), None, "{mode:?}");
            assert_eq!(run.readings(), Vec::new(), "{mode:?}");
        }

        // Reported through the run's matcher: the default reach carries its reading.
        let default = {
            let _run = ReadingScope::enter(ReadingMode::Default);
            let mut matcher = StateMatcher::new(options(), &solver, 10, ReadingMode::Default);
            // The state is no step's successor: it owes no count.
            let mark = matcher.observe(&definition, 1, &state, &path, None);
            assert_eq!(
                mark,
                MatchMark::Reach {
                    term_conjunction: false,
                    readings: vec![distinct],
                }
            );
            matcher.finish()
        };
        let reach = default.first_clean_reach.expect("a clean reach");
        assert_eq!(reach.readings, vec![distinct]);
        assert_eq!(
            crate::diagnostic::parameter_readings(&reach.diagnostics),
            Vec::new()
        );
        assert!(default.undecided.is_empty(), "{:?}", default.undecided);

        let strict = {
            let _run = ReadingScope::enter(ReadingMode::Strict);
            let mut matcher = StateMatcher::new(options(), &solver, 10, ReadingMode::Strict);
            assert_eq!(
                matcher.observe(&definition, 1, &state, &path, None),
                MatchMark::Other
            );
            matcher.finish()
        };
        assert!(strict.first_clean_reach.is_none());
        assert!(strict.first_dirty_reach.is_none());
        let [undecided] = strict.undecided.as_slice() else {
            panic!("one undecided reason: {:?}", strict.undecided);
        };
        assert_eq!(undecided.reason, UndecidedMatchReason::NotCeilFree);
        assert_eq!(undecided.first.readings, Vec::new());
    }

    /// A clean reach counted in `matched` and left without an entry lists its match's readings
    /// under `matched`: `b`, which the kept `a` (with a term-level `\and`) keeps out, and `a`,
    /// which `c` (with none) replaces. The kept `c` lists its own only. The contrast: a merged
    /// arrival `d`, not counted in `matched`, that is not kept lists nothing.
    #[test]
    fn a_clean_reach_left_without_an_entry_lists_its_readings_under_matched() {
        let solver = crate::smt::NoSolver;
        let mut matcher = StateMatcher::new(
            StateMatchOptions {
                target: pattern("T"),
                proof_agreement: false,
                chain: None,
            },
            &solver,
            10,
            ReadingMode::Default,
        );
        use crate::open_point::parameter_reading;
        let rest = parameter_reading!(OpenPoint::HOOK_AT_DECLARED_SORT, "rest");
        let dedup = parameter_reading!(OpenPoint::HOOK_AT_DECLARED_SORT, "dedup");
        let carries = parameter_reading!(OpenPoint::HOOK_AT_DECLARED_SORT, "hook-carries");
        let with = |name: &str, term_conjunction: bool, reading: ParameterReading| StateMatch {
            readings: vec![reading],
            ..reach(name, term_conjunction)
        };
        matcher.keep_clean(with("a", true, rest), true);
        matcher.keep_clean(with("d", true, dedup), false);
        assert_eq!(matcher.found.count_readings, CountReadings::default());
        matcher.keep_clean(with("b", true, carries), true);
        assert_eq!(matcher.found.count_readings.matched, [carries]);
        matcher.keep_clean(with("c", false, carries), true);
        let found = matcher.finish();
        assert_eq!(found.first_clean_reach.unwrap().pattern, pattern("c"));
        assert_eq!(
            found.count_readings,
            CountReadings {
                matched: vec![carries, rest],
                ..CountReadings::default()
            }
        );
    }

    /// A clean arrival merged into a recorded reaching state shares its verdict, so it is
    /// reported with the readings the recorded state's match took.
    #[test]
    fn a_merged_clean_reach_carries_the_recorded_match_s_readings() {
        let solver = crate::smt::NoSolver;
        let mut matcher = StateMatcher::new(
            StateMatchOptions {
                target: pattern("T"),
                proof_agreement: false,
                chain: None,
            },
            &solver,
            10,
            ReadingMode::Default,
        );
        let readings = vec![crate::open_point::parameter_reading!(
            OpenPoint::HOOK_AT_DECLARED_SORT,
            "hook-carries"
        )];
        matcher.absorbed(
            MatchMark::Reach {
                term_conjunction: false,
                readings: readings.clone(),
            },
            2,
            &pattern("a"),
            &PathDiagnostics::new_request(),
            None,
        );
        let reach = matcher.finish().first_clean_reach.expect("a clean reach");
        assert_eq!((reach.depth, reach.readings), (2, readings));
    }
}
