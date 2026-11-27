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
//! *reaches* when it is decided (no constraint, no variable), shown to exist
//! ([`BackendDefinition::ground_defined_in_scope`]: it denotes exactly one value; it runs in
//! `Proof` evaluation mode whatever the run's evaluation mode, so it reads no value the
//! definition leaves to the implementation, and in the run's reading mode, "Readings" below) and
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
//! Readings. Whether a state the run reached matches is an answer about that run, so it rests on
//! the run's readings of KCore's parameters (`crate::open_point`): the match and the existence
//! walk ([`BackendDefinition::ground_defined_in_scope`]) run in a scope of the run's reading mode
//! ([`in_run_mode`]). In default mode a step of the match resting on a decided parameter takes its
//! reading (two hookless `Id` keys of a map are apart under `distinct-elements` of
//! `hookless-token-literal`), and the readings the verdict took are recorded with it: a reported
//! state's diagnostics are its path's followed by those readings
//! ([`BackendDiagnostic::ParameterReading`]), and a reach merged into a recorded state carries
//! the recorded verdict's. In strict mode, or at a point an Explore assignment leaves
//! unassigned, the match stops there, taking no reading, and a verdict that stopped claims
//! nothing (`undecided-match`, unless it is undecided for a reason of its own). The match's
//! stops are not the run's: the run goes on as it would without matching. Outside a run's scope
//! (no scope, or work that must hold in every reading) the match withholds and takes nothing.
//! The chain matcher withholds always: its partial progress is carried from state to state and
//! names no readings.
//!
//! A reach is *clean* when the diagnostics of the path that reached the state, up to the state,
//! hold nothing the existence of that path may rest on without having been decided: no
//! implementation-chosen value (in another model the path may differ), no contradicted claim (a
//! model of the claim may decide otherwise), no reading of a parameter that KCore's registry
//! does not decide so, one only an Explore assignment gives (under another reading the path may
//! differ; a decided reading, which a default-mode run takes, is KCore's own answer at the step,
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
//! path's diagnostics up to it; nothing else grows with the run.
//!
//! Matching is isolated from the run (`coverage::isolated_on_the_clock`): it reports to no
//! coverage set, notes no path fact into the run, emits no diagnostic into the run, takes
//! nothing from the run's `FreshCounter`, and fills none of the run's memos. Its solver queries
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
    open_point::{OpenPoint, ParameterReading, ReadingScope},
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

use super::{Pattern, Truth, predicates_truth};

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
    /// state-set run merges two states only when their chain progresses agree, so it may expand
    /// states it would merge without one.
    pub chain: Option<CheckedChain>,
}

/// Why a matched state's verdict is undecided ([`StateMatches::undecided`]), in the order the
/// summary lists them.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UndecidedMatchReason {
    /// The state has a constraint or a variable after its normalization: it may stand for
    /// several configurations, some of which may match.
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

/// What the merge table keeps of a recorded state's verdict: whether it reaches, so that an
/// arrival merged into it on a cleaner prefix can be reported, with the readings the verdict
/// took (module documentation, "Readings"), which the arrival's reach rests on too.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) enum MatchMark {
    /// Not matched, refuted or undecided.
    #[default]
    Other,
    /// It reaches the target (on a clean prefix or not).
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
/// the run's count, the simplification bounds, and whether proof agreement is required. Every
/// call runs isolated from the run (module documentation).
struct StateReader<'a> {
    proof_agreement: bool,
    solver: UndecidedCounting<'a>,
    options: SimplificationOptions,
    max_iterations: usize,
}

/// The matcher of one run: the target, the reader, and the summary so far.
pub(super) struct StateMatcher<'a> {
    target: Pattern,
    reader: StateReader<'a>,
    found: StateMatches,
}

/// ```toml algorithm-site
/// id = "backend.rewrite.execute"
/// role = "part"
/// sites = ["StateMatcher", "StateMatchOptions", "impl StateMatcher"]
/// ```
impl<'a> StateMatcher<'a> {
    pub(super) fn new(
        options: StateMatchOptions,
        solver: &'a dyn SmtSolver,
        max_iterations: usize,
    ) -> Self {
        Self {
            target: options.target,
            reader: StateReader::new(options.proof_agreement, solver, max_iterations),
            found: StateMatches::default(),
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
    /// being over, holds a term-level `\and`) and `reach` is no better.
    fn keep_clean(&mut self, reach: StateMatch) {
        if self.found.first_clean_reach.is_none() || !reach.term_conjunction {
            self.found.first_clean_reach = Some(reach);
        }
    }

    /// Match the state `pattern`, reached at `depth` on a path with `diagnostics`, and record
    /// its verdict. Returns what the merge table keeps of it.
    pub(super) fn observe(
        &mut self,
        definition: &BackendDefinition,
        depth: u64,
        pattern: &Pattern,
        diagnostics: &PathDiagnostics,
    ) -> MatchMark {
        if self.done() {
            return MatchMark::Other;
        }
        let (normalized, normalizing_stops) = self.reader.normalized(definition, pattern);
        let (in_run, matching_stops) =
            isolated(|| in_run_mode(|| self.verdict(definition, &normalized)));
        self.found.stack_stops += normalizing_stops + matching_stops;
        self.found.matched += 1;
        let verdict = in_run.verdict();
        let readings = in_run.readings;
        let state = |term_conjunction| StateMatch {
            depth,
            pattern: normalized.clone(),
            diagnostics: with_readings(diagnostics, &readings),
            term_conjunction,
        };
        match verdict {
            Verdict::Reach { term_conjunction } => {
                if clean(diagnostics) {
                    self.keep_clean(state(term_conjunction));
                } else {
                    self.found.dirty_reaches += 1;
                    if self.found.first_dirty_reach.is_none() {
                        self.found.first_dirty_reach = Some(state(term_conjunction));
                    }
                }
                MatchMark::Reach {
                    term_conjunction,
                    readings,
                }
            }
            Verdict::Refuted => {
                self.found.refuted += 1;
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
    /// unless a clean reach is kept already and this one holds a term-level `\and` too.
    pub(super) fn absorbed(
        &mut self,
        mark: MatchMark,
        depth: u64,
        pattern: &Pattern,
        diagnostics: &PathDiagnostics,
    ) {
        if self.done() {
            return;
        }
        if let MatchMark::Reach {
            term_conjunction,
            readings,
        } = mark
            && clean(diagnostics)
        {
            self.keep_clean(StateMatch {
                depth,
                pattern: pattern.clone(),
                diagnostics: with_readings(diagnostics, &readings),
                term_conjunction,
            });
        }
    }

    /// The summary, with the matcher's undecided solver answers.
    pub(super) fn finish(mut self) -> StateMatches {
        self.found.smt_unknowns = self.reader.solver.undecided();
        self.found
    }

    /// The verdict on `pattern` (module documentation).
    fn verdict(&self, definition: &BackendDefinition, pattern: &Pattern) -> Verdict {
        let attributes = pattern.term.attributes();
        if !pattern.constraints.is_empty() || !attributes.variables.is_empty() {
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

/// Run `action` isolated from the run (module documentation), with the matcher's stops for lack
/// of native stack it met.
fn isolated<T>(action: impl FnOnce() -> T) -> (T, usize) {
    let (counted, _) =
        crate::coverage::isolated_on_the_clock(|| crate::stop::counting_stack_stops(action));
    counted
}

/// A state's verdict as the work of the enclosing run's reading mode gave it ([`in_run_mode`]),
/// with the readings it took and the first point at which it stopped, taking none.
struct InRun {
    verdict: Verdict,
    readings: Vec<ParameterReading>,
    opened: Option<OpenPoint>,
}

impl InRun {
    /// The verdict the run's answer is: a verdict whose work stopped at a point, taking no
    /// reading of it, claims nothing (`undecided-match`, unless it is undecided for a reason of
    /// its own already), since under another reading of that point it may differ.
    fn verdict(&self) -> Verdict {
        match (self.verdict, self.opened) {
            (Verdict::Undecided(reason), _) => Verdict::Undecided(reason),
            (_, Some(_)) => Verdict::Undecided(UndecidedMatchReason::UndecidedMatch),
            (verdict, None) => verdict,
        }
    }
}

/// Run `verdict`, the matching of one reached state, in the reading mode of the run it is
/// inside (module documentation, "Readings"): whether a state the run reached matches is an
/// answer about that run, so it rests on the run's readings. Inside a run's scope (one that
/// stops at the points it takes no reading of) the work answers KCore's parameters in a scope of
/// the run's mode: in default mode it takes the decided readings, which are returned to be
/// recorded with the verdict; in strict mode, or at a point an Explore assignment leaves
/// unassigned, it stops there, and the point is returned. Those stops are the match's, not the
/// run's: the run's record of its stops is given back afterwards (`open_point::withdraw_stops`),
/// so the run goes on as it would without matching. With no scope open, or inside work that
/// withholds, the match withholds too and takes nothing.
fn in_run_mode(verdict: impl FnOnce() -> Verdict) -> InRun {
    match crate::open_point::scope_key() {
        Some((mode, true)) => {
            let mark = crate::open_point::stops();
            let scope = ReadingScope::enter(mode);
            let verdict = verdict();
            let readings = scope.readings();
            let opened = scope.opened();
            drop(scope);
            crate::open_point::withdraw_stops(mark);
            InRun {
                verdict,
                readings,
                opened,
            }
        }
        _ => {
            let _withholding = ReadingScope::withholding();
            InRun {
                verdict: verdict(),
                readings: Vec::new(),
                opened: None,
            }
        }
    }
}

/// The diagnostics `diagnostics` of a matched state's path, followed by the readings its
/// verdict took that the path did not, each once: what the reported match rests on.
fn with_readings(
    diagnostics: &PathDiagnostics,
    readings: &[ParameterReading],
) -> Vec<BackendDiagnostic> {
    let mut all = diagnostics.to_vec();
    for reading in readings {
        let diagnostic = BackendDiagnostic::ParameterReading(*reading);
        if !all.contains(&diagnostic) {
            all.push(diagnostic);
        }
    }
    all
}

impl<'a> StateReader<'a> {
    fn new(proof_agreement: bool, solver: &'a dyn SmtSolver, max_iterations: usize) -> Self {
        Self {
            proof_agreement,
            solver: UndecidedCounting::new(solver),
            options: SimplificationOptions {
                max_iterations,
                ..SimplificationOptions::default()
            },
            max_iterations,
        }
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

    /// The ways `target` matches the decided state `pattern` (no constraint, no variable), keyed
    /// by the values of `carried` (module documentation). In execution mode, and, when proof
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
    /// answer undecided, which claims nothing. It reads KCore's parameters in the scope its
    /// caller opened: the run's mode for the target's matcher ([`in_run_mode`]), a withholding
    /// one for the chain's.
    fn ways_in(
        &self,
        definition: &BackendDefinition,
        target: &Pattern,
        pattern: &Pattern,
        carried: &[Variable],
        mode: EvaluationMode,
    ) -> StateWays {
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
        ),
    })
}

/// Whether `reading` is one KCore's registry decides for its parameter (its default, or a pick
/// of its policy: `Choice::admits`), as a default-mode run takes it, rather than one only an
/// Explore assignment gives.
fn decided_reading(reading: ParameterReading) -> bool {
    crate::open_point::Parameter::named(reading.parameter)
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
        );
        let kept = |matcher: &StateMatcher<'_>| {
            matcher
                .found
                .first_clean_reach
                .as_ref()
                .map(|reach| reach.pattern.clone())
        };
        matcher.keep_clean(reach("a", true));
        assert!(!matcher.done());
        matcher.keep_clean(reach("b", true));
        assert_eq!(kept(&matcher), Some(pattern("a")));
        matcher.keep_clean(reach("c", false));
        assert!(matcher.done());
        assert_eq!(kept(&matcher), Some(pattern("c")));
    }

    /// A path whose steps took the registry's decided reading of `hookless-token-literal`
    /// (`distinct-elements`, what a default-mode run takes) is clean: that reading is KCore's
    /// answer at the step. The contrast is `unconstrained`, a reading of the same entry the
    /// registry does not decide, which only an Explore assignment gives: under another reading
    /// the path may differ, so it is not clean.
    #[test]
    fn a_decided_reading_leaves_a_path_clean_and_an_explored_one_does_not() {
        let path = |reading: &'static str| {
            let mut path = PathDiagnostics::new_request();
            path.extend(&[BackendDiagnostic::ParameterReading(ParameterReading {
                parameter: OpenPoint::HOOKLESS_TOKEN_LITERAL.parameter,
                reading,
            })]);
            path
        };
        assert!(clean(&PathDiagnostics::new_request()));
        assert!(clean(&path(crate::open_point::DISTINCT_ELEMENTS)));
        assert!(!clean(&path("unconstrained")));
    }

    /// A map of an unhooked `SortId`, whose literals are hookless (`crate::hookless`), in a
    /// constructor cell.
    fn hookless_map_definition() -> BackendDefinition {
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortId{} [hasDomainValues{}()]
                sort SortV{} []
                sort SortCfg{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortId{}, SortV{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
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

    /// A state match inside a run answers in the run's reading mode. The state
    /// `cfg(x |-> v  y |-> v)`, `x` and `y` literals of the hookless `SortId`, matches the
    /// target `cfg(x |-> V  R)`, but its map exists only if its keys are apart, which only the
    /// reading that literals of different texts denote distinct elements (`distinct-elements` of
    /// `hookless-token-literal`) gives. In a default-mode run the match takes that reading: the
    /// state reaches, and the reach records the reading. In a strict run the match stops there,
    /// taking no reading: the state is undecided (`not-ceil-free`, its existence owed), the
    /// match's stop is the hookless point, and the run's own record of stops is unchanged. With
    /// no run scope the match withholds: undecided for the same reason, and nothing stopped.
    #[test]
    fn a_state_match_inside_a_run_takes_the_runs_readings() {
        use crate::open_point::{DISTINCT_ELEMENTS, ReadingMode};

        let definition = hookless_map_definition();
        let key = |name: &str| format!(r#"\dv{{SortId{{}}}}("{name}")"#);
        let state = decided(
            &definition,
            &format!(
                "cfg{{}}(mapConcat{{}}(mapItem{{}}({}, v{{}}()), mapItem{{}}({}, v{{}}())))",
                key("x"),
                key("y")
            ),
        );
        let target = decided(
            &definition,
            &format!(
                "cfg{{}}(mapConcat{{}}(mapItem{{}}({}, V:SortV{{}}), R:SortMap{{}}))",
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
        let distinct = ParameterReading {
            parameter: OpenPoint::HOOKLESS_TOKEN_LITERAL.parameter,
            reading: DISTINCT_ELEMENTS,
        };

        // The match's own answer, in each mode: the verdict, its readings, its stop.
        for (mode, verdict, readings, opened) in [
            (
                Some(ReadingMode::Default),
                Verdict::Reach {
                    term_conjunction: false,
                },
                vec![distinct],
                None,
            ),
            (
                Some(ReadingMode::Strict),
                Verdict::Undecided(UndecidedMatchReason::NotCeilFree),
                Vec::new(),
                Some(OpenPoint::HOOKLESS_TOKEN_LITERAL),
            ),
            (
                None,
                Verdict::Undecided(UndecidedMatchReason::NotCeilFree),
                Vec::new(),
                None,
            ),
        ] {
            let run = mode.map(ReadingScope::enter);
            let matcher = StateMatcher::new(options(), &solver, 10);
            let in_run = in_run_mode(|| matcher.verdict(&definition, &state));
            assert_eq!(in_run.verdict(), verdict, "{mode:?}");
            assert_eq!(in_run.readings, readings, "{mode:?}");
            assert_eq!(in_run.opened, opened, "{mode:?}");
            // The match's stop is not the run's.
            assert_eq!(run.as_ref().and_then(ReadingScope::opened), None, "{mode:?}");
        }

        // Reported through the run's matcher: the default reach carries its reading.
        let default = {
            let _run = ReadingScope::enter(ReadingMode::Default);
            let mut matcher = StateMatcher::new(options(), &solver, 10);
            let mark = matcher.observe(&definition, 1, &state, &path);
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
        assert_eq!(
            crate::diagnostic::parameter_readings(&reach.diagnostics),
            vec![distinct]
        );
        assert!(default.undecided.is_empty(), "{:?}", default.undecided);

        let strict = {
            let _run = ReadingScope::enter(ReadingMode::Strict);
            let mut matcher = StateMatcher::new(options(), &solver, 10);
            assert_eq!(
                matcher.observe(&definition, 1, &state, &path),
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
        assert_eq!(
            crate::diagnostic::parameter_readings(&undecided.first.diagnostics),
            Vec::new()
        );
    }
}
