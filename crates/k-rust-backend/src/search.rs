//! ```toml algorithm
//! id = "backend.search.configurations"
//! name = "breadth-first search over configurations"
//! sites = ["search_graph_using", "search_graph_collecting", "materialize_search_state", "SearchFrontier::floor", "forget_depths_below", "RetainedTrace::extend"]
//! variable = "n = distinct (depth, pattern, is_rewritable) keys at one depth; r = results retained"
//! counters = ["SearchStatesVisited", "SearchStatesDeduplicated"]
//! span = "per problem"
//! consumes = [{ type = "k_rust_backend::rewrite::RewriteResult", role = "rewrite result" }]
//!
//! [[cost]]
//! mode = "one depth"
//! bound = "O(n) rewrite steps plus O(r) pattern comparisons per retained result"
//!
//! [[cost]]
//! mode = "result or pattern bound reached"
//! bound = "one extra rewrite step in state_may_expand"
//!
//! [[cost]]
//! mode = "deduplication memory"
//! bound = "the keys of the depths not below the lowest depth queued or being expanded (forget_depths_below): the depths the frontier spans, two unless remainders are queued behind deeper successors, rather than every depth visited; a Final search holds one key per distinct state expanded at any depth (ExpandedStates::AnyDepth), which is what ends its cycles"
//!
//! [[cost]]
//! mode = "trace storage"
//! bound = "O(1) per fork and per appended entry: a queued state shares its path's trace with the states it forked from (rewrite::path_trace); O(entries) per reported state to materialise its trace; nothing when retain_trace is false (RetainedTrace drops every entry)"
//! ```
//!
//! ```toml algorithm
//! id = "backend.search.paths"
//! name = "breadth-first enumeration of simple rewrite paths"
//! sites = ["search_paths_using", "search_paths_collecting"]
//! variable = "d = path depth; b = branching factor"
//! counters = ["SearchStatesVisited"]
//! span = "per problem"
//! consumes = [{ type = "k_rust_backend::rewrite::RewriteResult", role = "rewrite result" }]
//!
//! [[cost]]
//! mode = "simple paths"
//! bound = "exponential in b and d, plus O(1) visited-set work per pop, O(1) per fork and O(d) to copy a branch's visited set at its first state after the fork, and O(KORE text bytes) per transition for the returned path identity; digest memory is O(printer traversal stack)"
//! ```
//!
//! ```toml algorithm
//! id = "backend.search.patterns"
//! name = "pattern search over rewrite results"
//! sites = ["search_pattern_using", "search_pattern_paths_using", "match_pattern_with_variables", "match_disjunction_using"]
//! variable = "m = result patterns examined; k = matches retained"
//! counters = []
//! no_counter = "pattern search has no dedicated counter"
//! span = "per problem"
//! consumes = [{ type = "k_rust_backend::matching::MatchResult", role = "match result" }]
//!
//! [[cost]]
//! mode = "result-set search"
//! bound = """\
//! O(m) matches, each followed by one predicate simplification and at most one is_sat, plus \
//! O(k) comparisons per retained match, plus the selected rewrite-search strategy; a match \
//! whose subject or target has a term that is not ceil_free also computes the subject's \
//! pattern_knowledge (condition_definedness of its constraints and ceil_term of its term) and \
//! condition_definedness of the instantiated target constraints, and the knowledge members not \
//! among the subject's constraints are simplified once on their own (a member simplified to \
//! bottom ends the match with no match) before they join the simplification and the is_sat \
//! query as known facts, while a ceil_free subject and target cost one stored-attribute read \
//! per term"""
//! ```
//!
//! ```toml algorithm
//! id = "backend.substitution.extract_output"
//! name = "output-restricted substitution extraction"
//! sites = ["normalize_match_condition"]
//! variable = """\
//! c = constraints; t = term size; f = the subject's knowledge facts decided with the condition"""
//! counters = []
//! no_counter = "output-restricted extraction has no dedicated counter"
//! span = "per call"
//! variant_of = "backend.substitution.extract"
//!
//! [[cost]]
//! mode = "search result normalization"
//! bound = """\
//! O(c^2 x t), plus for each solved binding whose value is not ceil_free one ceil_term walk of \
//! the value and O((c + f) x t) membership comparisons per obligation it yields, and, when f > \
//! 0, O(f x t) per solved binding to eliminate it from the facts (a binding from the subject's \
//! own constraints) or to move the facts it rewrites into the constraints (any other binding, \
//! which also reads the variable sets of the c constraints)"""
//! ```
//!
//! Breadth-first search over configurations with `(depth, pattern, is_rewritable)`
//! deduplication, the pattern compared up to the names of the variables the request did not
//! name (`RequestNames::state_key`, a canonical numbering per state), O(distinct states per
//! depth) rewrite steps, `Counter::SearchStatesDeduplicated`; a `Final` search deduplicates
//! `(pattern, is_rewritable)` across depths, a state expanded at a depth no deeper than its own
//! standing for it, O(distinct states) rewrite steps; breadth-first enumeration of
//! simple paths with a per-path visited set of the same keys (numbered per search), exponential
//! in branching plus O(1) per pop; both count the states they take from their frontier
//! (`Counter::SearchStatesVisited`); pattern search over the result set. A state result, and a
//! pattern search's solution (`RequestNames::solution_key`), is retained once up to the same
//! renaming, one key per result. `normalize_match_condition` is the
//! output-restricted variant of substitution extraction, O(c^2 x t) for c constraints plus the
//! definedness of each solved value that is not `ceil_free`, no counter.

#![deny(clippy::wildcard_enum_match_arm)]

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque, btree_map::Entry},
    rc::Rc,
    sync::Arc,
};

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    builtin::{BuiltinEffect, ChosenValue},
    condition::{eliminate_bindings, instantiate_constraints},
    definedness::{
        FactsVerdict, UndecidedFacts, knowledge_facts, pattern_knowledge, stated_pattern_knowledge,
    },
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic, PathDiagnostics, extend_distinct},
    evaluation::{EvaluationMode, EvaluationScope, with_evaluation},
    fresh::{FreshCounter, RequestNames},
    matching::{
        CollectionWays, MAX_LIST_PLACEMENTS, MatchMode, MatchResult,
        match_collection_ways_in_definition, match_terms_in_definition,
    },
    open_point::OpenPoint,
    rewrite::{
        AppliedRule, IndeterminateReason, InitialDefinedness, Pattern, RemainderBranch,
        RewriteResult, SearchPhases, SuccessorNormalization, TraceEntry, TraceKind, Truth,
        UndecidedStep, conjoins_bottom, initial_definedness, note_undefined_result,
        path_trace::PathTrace, polled_phase, predicates_truth, restricted_to,
        rewrite_step_restricted, rewrite_step_with_options, simplify_result_pattern_holding, stuck,
    },
    rule::Predicate,
    simplify::{
        DEFAULT_MAX_SIMPLIFICATION_ITERATIONS, SimplificationError, SimplificationOptions,
        refuse_uncomputed_applications, simplify_predicates_with_solver, simplify_with_solver,
    },
    smt::{NoSolver, Satisfiability, SmtError, SmtSolver, Validity},
    stop::{self, Stop, StopCause, Stoppable},
    substitution::{Substitution, compose, substitute},
    transition::{ObservationEvent, ObservationHead, ObservationLog, ObservationOptions},
};

mod retention;

pub use retention::{BreadthExceeded, Exhausted, FurtherResult, Truncation, UnexploredWork};
use retention::{
    Remaining, StateRetention, WitnessRetention, breadth_exceeded, depth_bound_entry,
    pop_or_exhausted, remaining, retain_pattern_match, retain_state_result, retain_witness,
    union_path_facts,
};

pub use crate::transition::{PatternDigest, TransitionId};

/// Which nodes in the execution tree are returned by a search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SearchType {
    /// Configurations reached in exactly one semantic rewrite step.
    One,
    /// The normal forms of the search's transition system: configurations whose `Stuck` step
    /// has no successor for any ground instance satisfying the state's constraints.
    ///
    /// A depth bound `N` is part of that system: a configuration reached at depth `N` takes no
    /// step, so it is a normal form of the bounded search and is reported as a result, without
    /// a rewrite attempt. It is also reported as an [`IncompleteSearch::DepthBound`] entry,
    /// since it may still have successors without the bound, so the result is not complete
    /// (where the count its path owes stops a strict search, as an `Indeterminate` entry alone,
    /// `retention::depth_bound_entry`).
    Final,
    /// Every reachable configuration, including the initial configuration.
    Star,
    /// Every configuration reached in at least one semantic rewrite step.
    Plus,
}

/// Whether a result denotes unique states or distinct execution paths.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultModality {
    StateSet,
    PathSet,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SearchOptions {
    pub search_type: SearchType,
    pub max_depth: u64,
    pub max_breadth: Option<usize>,
    pub max_results: Option<usize>,
    pub max_simplification_iterations: usize,
    /// Further names of the request: the spellings of its patterns as the caller received them
    /// (`RequestNames::of_received`), which unfolding their aliases may have dropped from the
    /// internalized patterns. The search mints no name spelled like one of them, nor like a
    /// variable of its initial patterns or target (`fresh::FreshCounter`).
    pub request_names: RequestNames,
    /// Whether the search explores the runs of a program (`Execution`), which list the items of
    /// `keys_list`, `values` and `Set2List` in k-rust's documented order, or states a proof may
    /// read (`Proof`, the default), where such a listing of two or more items stays unevaluated,
    /// as a defined value the definition does not determine ([`crate::evaluation`]). Every
    /// evaluation of the search sees it, the conditions of rules and equations and the matching
    /// of the target included.
    pub evaluation: EvaluationMode,
    /// The machine-integer literals of the request whose width cannot hold them
    /// (mint-literal-out-of-range), as written (`definition::Admitted::for_execution`): in
    /// default mode every state of the search records the reading `residue`, and in strict mode
    /// each initial state stops, taking no reading of them (empty by default).
    pub request_literals: Vec<std::sync::Arc<str>>,
    /// The readings the initial states' own content rests on, as
    /// [`crate::rewrite::ExecutionOptions::start_readings`] says: in default mode every state of
    /// the search records them, and in strict mode each initial state stops at
    /// `open(<parameter>)`, taking no reading of them (empty by default).
    pub start_readings: Vec<crate::open_point::ParameterReading>,
    /// Whether every state the configuration search reports carries its path's trace
    /// (`SearchState::trace`), as by default. A caller that reads no trace passes `false`: the
    /// search then records no entry, and every state it reports has an empty trace. Nothing the
    /// search decides reads a trace, so its states, results and every other field of what it
    /// reports are the same either way. The path search keeps every witness's trace whatever
    /// this says.
    pub retain_trace: bool,
    /// How the search reads the parameters of KCore's registry (`crate::open_point`), as
    /// [`crate::rewrite::ExecutionOptions::reading_mode`] says: in default mode each state,
    /// witness and match records the readings its path took (`crate::diagnostic::parameter_readings`).
    pub reading_mode: crate::open_point::ReadingMode,
    /// The named readings the search runs under (`crate::open_point::NamedReadings`): at a
    /// point they name it takes their reading, in either mode, and every path records them
    /// whole. Empty by default.
    pub named_readings: crate::open_point::NamedReadings,
}

impl Default for SearchOptions {
    fn default() -> Self {
        Self {
            search_type: SearchType::Final,
            max_depth: u64::MAX,
            max_breadth: None,
            max_results: None,
            max_simplification_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            request_names: RequestNames::default(),
            evaluation: EvaluationMode::Proof,
            request_literals: Vec::new(),
            start_readings: Vec::new(),
            retain_trace: true,
            reading_mode: crate::open_point::ReadingMode::Default,
            named_readings: crate::open_point::NamedReadings::default(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SearchState {
    pub pattern: Pattern,
    pub depth: u64,
    /// One valid path to this pattern; when paths converge, which witness survives is unspecified.
    pub trace: Vec<TraceEntry>,
    /// Stable semantic path prefix when structured observation was enabled.
    pub branch: Vec<TransitionId>,
    /// Ordered structured events retained for this search path.
    pub observations: Vec<ObservationEvent>,
    /// The backend diagnostics of the work the path in `trace` went through, in the order the
    /// path first met them, each distinct diagnostic once: the simplification of every state on
    /// the path, the rewrite-step work each successor was derived from
    /// (`AppliedRule::diagnostics`, `RemainderBranch::diagnostics`), and for a reported state its
    /// externalisation; for a state reported because its step halted (`Stuck` in a `Final`
    /// search, an indeterminate or failed step, a cancellation), that step's work. A state
    /// reported before its step runs (`Star`/`Plus` results) does not carry that step's work:
    /// when the step emits and returns `Stuck`, no entry derives from it. When converging paths
    /// are deduplicated, the recorded path's list is kept, like its trace. A non-empty list means
    /// the state may not be the normal form a larger budget would reach, or that a condition on
    /// its path was left undecided; a caller collecting with `diagnostic::collect` around the
    /// search still receives every diagnostic.
    pub diagnostics: Vec<BackendDiagnostic>,
    /// What the steps of the path knew of the matches they left undecided, beside the residuals
    /// `pattern` holds for them, oldest first: the taken matches of the steps that produced the
    /// path's states, and the untaken matches of the remainders it went through
    /// (`crate::end_writer`). A reported state is written by them
    /// ([`crate::end_writer::written_end`]) where they still apply.
    pub written: Vec<Arc<crate::end_writer::WrittenCondition>>,
}

impl SearchState {
    /// The readings of open parameters the steps of this state's path took (default mode,
    /// `crate::open_point`), sorted, each once ([`crate::diagnostic::parameter_readings`]).
    pub fn readings(&self) -> Vec<crate::open_point::ParameterReading> {
        crate::diagnostic::parameter_readings(&self.diagnostics)
    }
}

/// A state, or a frontier, whose exploration the search did not finish.
///
/// Every entry concerns the states it lists; why the whole search stopped is the result's
/// [`SearchEnd`].
///
/// A stop of a state's simplification is not one of its failures: it arrives on the outer layer
/// of the simplifier's result, so recording it as the state's failure does not compile:
///
/// ```compile_fail,E0308
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::Predicate,
///     search::{IncompleteSearch, SearchState},
///     simplify::{SimplificationOptions, simplify_predicates_with_solver},
///     smt::NoSolver,
/// };
///
/// fn constraints(
///     definition: &BackendDefinition,
///     state: SearchState,
/// ) -> Result<Vec<Predicate>, IncompleteSearch> {
///     let options = SimplificationOptions::default();
///     let predicates = state.pattern.constraints.clone();
///     Ok(match simplify_predicates_with_solver(definition, &predicates, &[], options, &NoSolver) {
///         Ok(Ok(constraints)) => constraints,
///         Ok(Err(error)) => return Err(IncompleteSearch::Simplification { state, error }),
///         Err(error) => return Err(IncompleteSearch::Simplification { state, error }),
///     })
/// }
/// ```
///
/// It is the state's `Stopped` entry, with its cause:
///
/// ```
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::Predicate,
///     search::{IncompleteSearch, SearchState},
///     simplify::{SimplificationOptions, simplify_predicates_with_solver},
///     smt::NoSolver,
/// };
///
/// fn constraints(
///     definition: &BackendDefinition,
///     state: SearchState,
/// ) -> Result<Vec<Predicate>, IncompleteSearch> {
///     let options = SimplificationOptions::default();
///     let predicates = state.pattern.constraints.clone();
///     Ok(match simplify_predicates_with_solver(definition, &predicates, &[], options, &NoSolver) {
///         Ok(Ok(constraints)) => constraints,
///         Ok(Err(error)) => return Err(IncompleteSearch::Simplification { state, error }),
///         Err(stop) => return Err(IncompleteSearch::Stopped { state, cause: stop.into_cause() }),
///     })
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IncompleteSearch {
    /// A state the depth bound stopped, a limit the user asked for. The entry reports the term
    /// the state reached, so it claims that after its depth's steps the configuration is that
    /// term's elements, which rests on the count of kk:t400-ctor-functional its path owes
    /// (`rewrite::OwedCount`). `open` is the open point a strict search with no named reading
    /// stopped that claim at, `None` where it rests on none open (ruling a8, 2026-12-02: the
    /// entry stays the user's limit, carrying the open point, never a failure of its own).
    DepthBound {
        state: SearchState,
        open: Option<IndeterminateReason>,
    },
    /// The frontier a breadth bound left unexplored. Each state reports the term it reached and
    /// asks the count its path owes as a depth-bound entry does: `open` lists, by their index in
    /// `states`, those whose claim a strict search stopped at an open point (ruling a8,
    /// 2026-12-02).
    BreadthBound {
        states: Vec<SearchState>,
        open: Vec<(usize, IndeterminateReason)>,
    },
    Indeterminate {
        state: SearchState,
        reason: IndeterminateReason,
    },
    /// The state's exploration stopped before it produced its answer. A cancelled request or a
    /// failed solver prelude ends the search: the state whose exploration observed it is listed
    /// here, and the search ends with [`SearchEnd::Stopped`]. When a target-pattern match
    /// observed it, the matched state is listed here and the search ends at the next state's
    /// poll with [`SearchEnd::Stopped`] or, when no state remains, with
    /// [`SearchEnd::Exhausted`]. An exhausted stack (or a step deadline a caller armed around the
    /// search) ends this state only. A result whose exploration returned before the stop is
    /// published: no answer in it is missing.
    Stopped {
        state: SearchState,
        cause: StopCause,
    },
    Simplification {
        state: SearchState,
        error: SimplificationError,
    },
    Match {
        state: SearchState,
        substitution: Substitution,
        remainder: Vec<(crate::term::Term, crate::term::Term)>,
    },
    /// The target's match against the state placed a list pattern with two or more parts on the
    /// state's list and stopped at `bound` placements tried ([`MAX_LIST_PLACEMENTS`]), so some
    /// ways of the match are not known. The ways it decided are matches of their own.
    PlacementBound {
        state: SearchState,
        bound: usize,
    },
    Smt {
        state: SearchState,
        error: SmtError,
    },
}

impl IncompleteSearch {
    /// The states the entry reports.
    fn states_mut(&mut self) -> Vec<&mut SearchState> {
        match self {
            Self::BreadthBound { states, .. } => states.iter_mut().collect(),
            Self::DepthBound { state, .. }
            | Self::Indeterminate { state, .. }
            | Self::Stopped { state, .. }
            | Self::Simplification { state, .. }
            | Self::Match { state, .. }
            | Self::PlacementBound { state, .. }
            | Self::Smt { state, .. } => vec![state],
        }
    }
}

/// Why a search's exploration ended. `E` is what a result bound states about the results beyond
/// the retained ones.
///
/// The ends that claim something about the work left behind need evidence only the search can
/// mint: a completeness claim needs an [`Exhausted`] token, a result bound its evidence `E`, a
/// breadth bound a [`BreadthExceeded`] token. Outside this crate such an end can be read but
/// not built. A completeness claim does not compile:
///
/// ```compile_fail
/// use k_rust_backend::search::{Exhausted, SearchEnd, UnexploredWork};
///
/// fn exhausted(end: &SearchEnd<UnexploredWork>) -> bool {
///     *end == SearchEnd::<UnexploredWork>::Exhausted(Exhausted(()))
/// }
/// ```
///
/// while reading one does:
///
/// ```
/// use k_rust_backend::search::{SearchEnd, UnexploredWork};
///
/// fn exhausted(end: &SearchEnd<UnexploredWork>) -> bool {
///     matches!(end, SearchEnd::Exhausted(_))
/// }
/// ```
///
/// Likewise a result bound's evidence does not compile:
///
/// ```compile_fail
/// use k_rust_backend::search::{SearchEnd, UnexploredWork};
///
/// fn result_bound(end: &SearchEnd<UnexploredWork>) -> bool {
///     *end == SearchEnd::ResultBound(UnexploredWork(()))
/// }
/// ```
///
/// while reading it does:
///
/// ```
/// use k_rust_backend::search::{SearchEnd, UnexploredWork};
///
/// fn result_bound(end: &SearchEnd<UnexploredWork>) -> bool {
///     matches!(end, SearchEnd::ResultBound(_))
/// }
/// ```
#[must_use]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SearchEnd<E> {
    /// Nothing remained: every state reached within the bounds was explored or is listed among
    /// the result's incomplete entries.
    Exhausted(Exhausted),
    /// The search stopped with its result bound reached, and `E` states what lies beyond.
    ResultBound(E),
    /// The frontier exceeded `max_breadth`; it is the result's
    /// [`IncompleteSearch::BreadthBound`] entry.
    BreadthBound(BreadthExceeded),
    /// The search stopped before exploring what remained, for the cause given; the state being
    /// explored is listed as an [`IncompleteSearch::Stopped`] entry with the same cause.
    Stopped(StopCause),
}

/// A state-set search's results.
///
/// A result states why its search ended; a literal without an [`end`](Self::end) does not
/// compile:
///
/// ```compile_fail
/// use k_rust_backend::search::SearchResult;
///
/// let result = SearchResult { states: vec![], effects: vec![], incomplete: vec![],
/// initial_bottom: false, implementation_chosen_values: vec![], contradicted_claims: vec![],
/// allowance_refusals: vec![], unsupported_hooks: vec![],
/// short_circuit_readings: vec![], readings: vec![] };
/// ```
///
/// ```
/// use k_rust_backend::{search::{SearchEnd, SearchResult}, stop::StopCause};
///
/// let result = SearchResult { states: vec![], effects: vec![], incomplete: vec![], end:
/// SearchEnd::Stopped(StopCause::Cancelled), initial_bottom: false,
/// implementation_chosen_values: vec![], contradicted_claims: vec![], allowance_refusals: vec![],
/// unsupported_hooks: vec![], short_circuit_readings: vec![], readings: vec![] };
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SearchResult {
    pub states: Vec<SearchState>,
    pub effects: Vec<BuiltinEffect>,
    /// The states whose exploration was not finished.
    pub incomplete: Vec<IncompleteSearch>,
    pub end: SearchEnd<UnexploredWork>,
    /// Whether every initial state was found to have no instance before any step: its
    /// constraints simplified to `\bottom`, a fact of its knowledge refuted, or the definedness
    /// obligations of its term refuted under its constraints. The search then started from no
    /// configuration, which an empty result alone does not distinguish from one that reached no
    /// result. False when an initial state was left undecided (a bound, a stop, an incomplete
    /// entry).
    pub initial_bottom: bool,
    /// Every distinct value the definition leaves open that the search read, in the order it
    /// first noted it (`builtin::chosen_value`, `crate::path_facts`), as for
    /// [`crate::rewrite::ExecutionResult::implementation_chosen_values`]: those on the paths of
    /// its results and entries (`BackendDiagnostic::ImplementationChosenValue`), and those of
    /// work on no reported path, such as a candidate that vanished, the step that decided
    /// whether a state at the result bound may expand, or a match. Empty exactly when no
    /// evaluation of the search took such a value: then every model of the definition that
    /// agrees with the request's inputs and k-rust's order of console effects gives the same
    /// results, entries and end.
    pub implementation_chosen_values: Vec<ChosenValue>,
    /// Every distinct contradicted claim the search observed and those the load of its
    /// definition observed, first, in first-observed order, as for
    /// [`crate::rewrite::ExecutionResult::contradicted_claims`]: those on the paths of its results
    /// and entries (`BackendDiagnostic::ContradictedClaim`), and those of work on no reported
    /// path. It is complete for contradictions found by evaluation on ground arguments.
    pub contradicted_claims: Vec<crate::path_facts::ContradictedClaim>,
    /// Every distinct `Bytes` result the memory allowance refused in the search or in the load of
    /// its definition, whatever became of the work that met it, as for
    /// [`crate::rewrite::ExecutionResult::allowance_refusals`]: when it is empty, the search gives
    /// the same results under every allowance of at least as many bytes.
    pub allowance_refusals: Vec<crate::path_facts::UnevaluatedHook>,
    /// Every distinct application the search, or the load of its definition, left unevaluated as
    /// an unsupported hook other than an allowance refusal, whatever became of the work that met
    /// it, as for [`crate::rewrite::ExecutionResult::unsupported_hooks`].
    pub unsupported_hooks: Vec<crate::path_facts::UnevaluatedHook>,
    /// Every distinct place where the search, or the load of its definition (its undefined
    /// readings only), used the strict definedness of an operand a short-circuiting reading
    /// skips and did not find it defined, as for
    /// [`crate::rewrite::ExecutionResult::short_circuit_readings`].
    pub short_circuit_readings: Vec<crate::path_facts::ShortCircuitReading>,
    /// Every reading of an open parameter the search took (default reading mode,
    /// `crate::open_point`), sorted, each once: those on the reported states' paths and those of
    /// work on no result's path, the step that decided whether further results may exist
    /// included, so that [`Self::end`] holds under them.
    pub readings: Vec<crate::open_point::ParameterReading>,
}

impl SearchResult {
    pub const fn modality(&self) -> ResultModality {
        ResultModality::StateSet
    }

    /// Whether `states` is every result within the bounds: nothing remained and no state's
    /// exploration was left unfinished.
    pub fn is_complete(&self) -> bool {
        is_complete(&self.end, &self.incomplete)
    }
}

fn is_complete<E>(end: &SearchEnd<E>, incomplete: &[IncompleteSearch]) -> bool {
    matches!(end, SearchEnd::Exhausted(_)) && incomplete.is_empty()
}

/// One acyclic execution path selected by a path-sensitive search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathWitness {
    /// Ordered semantic transition identities from the initial state to `pattern`.
    pub id: Vec<TransitionId>,
    pub pattern: Pattern,
    pub depth: u64,
    /// The path's rewrite, remainder, and arrival-local simplification trace entries.
    pub trace: Vec<TraceEntry>,
    /// Ordered structured events retained for this witness.
    pub observations: Vec<ObservationEvent>,
    /// The backend diagnostics of the work this path went through, as for
    /// [`SearchState::diagnostics`]; each witness carries its own path's list.
    pub diagnostics: Vec<BackendDiagnostic>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathSearchResult {
    pub witnesses: Vec<PathWitness>,
    pub effects: Vec<BuiltinEffect>,
    /// The states whose exploration was not finished.
    pub incomplete: Vec<IncompleteSearch>,
    pub end: SearchEnd<Truncation>,
    /// Whether every initial state had no instance, as for [`SearchResult::initial_bottom`].
    pub initial_bottom: bool,
    /// As for [`SearchResult::implementation_chosen_values`].
    pub implementation_chosen_values: Vec<ChosenValue>,
    /// As for [`SearchResult::contradicted_claims`].
    pub contradicted_claims: Vec<crate::path_facts::ContradictedClaim>,
    /// As for [`SearchResult::allowance_refusals`].
    pub allowance_refusals: Vec<crate::path_facts::UnevaluatedHook>,
    /// As for [`SearchResult::unsupported_hooks`].
    pub unsupported_hooks: Vec<crate::path_facts::UnevaluatedHook>,
    /// As for [`SearchResult::short_circuit_readings`].
    pub short_circuit_readings: Vec<crate::path_facts::ShortCircuitReading>,
    /// As for [`SearchResult::readings`].
    pub readings: Vec<crate::open_point::ParameterReading>,
}

impl PathSearchResult {
    pub const fn modality(&self) -> ResultModality {
        ResultModality::PathSet
    }

    /// Whether `witnesses` is every result within the bounds: nothing remained and no state's
    /// exploration was left unfinished.
    pub fn is_complete(&self) -> bool {
        is_complete(&self.end, &self.incomplete)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SearchMatch {
    pub substitution: Substitution,
    /// With `substitution`, the condition under which an instance of `state` is an instance of
    /// the target, followed by the facts of `state`'s knowledge (the definedness of its term and
    /// of its constraints' atoms) that the match left undecided. Empty, with `diagnostics` empty,
    /// it says `state` has an instance (docs/compatibility.md, "Search results").
    pub constraints: Vec<Predicate>,
    pub state: SearchState,
    /// The backend diagnostics of matching `state` against the target pattern (the match
    /// condition's simplification), each distinct diagnostic once, in emission order. They are
    /// facts about this match, kept apart from the diagnostics of the state's path
    /// (`state.diagnostics`).
    pub diagnostics: Vec<BackendDiagnostic>,
}

/// The condition under which a subject is an instance of a search pattern.
///
/// Its condition is relative to the subject's instances: the subject's undecided facts are
/// assumed, not stated (a search match states them).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternMatch {
    pub substitution: Substitution,
    pub constraints: Vec<Predicate>,
}

/// A pattern match which could not be decided by the available simplifier and solver.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PatternMatchError {
    Indeterminate {
        substitution: Substitution,
        remainder: Vec<(crate::term::Term, crate::term::Term)>,
    },
    /// A list pattern with two or more parts was placed on the subject's items, and the scan
    /// stopped at `bound` ([`MAX_LIST_PLACEMENTS`]) placements tried: the ways beyond them are
    /// not known.
    PlacementBound {
        bound: usize,
    },
    Simplification(SimplificationError),
    Smt(SmtError),
}

/// The ways a subject matches a target that a matching decided, and why some way was left
/// undecided, if one was. Each match is a way the subject is an instance of the target by itself
/// (under its condition), whatever the undecided ways turn out to be; `undecided` is `None`
/// exactly when the matches are every way.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternMatches {
    pub matches: Vec<PatternMatch>,
    pub undecided: Option<PatternMatchError>,
}

/// Which ways of a target's match a caller asks for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Ways {
    /// Every way, or none: an undecided way stops the matching and is the answer
    /// ([`match_disjunction`]).
    Every,
    /// Every way that is decided, and the first cause of an undecided one (a search target: each
    /// decided way is a solution of its own, and an undecided one an incomplete entry).
    Decided,
    /// The decided ways up to the first whose condition is empty, which answers an existential
    /// question by itself (the state matcher).
    UntilUnconditional,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternSearchResult {
    pub matches: Vec<SearchMatch>,
    pub effects: Vec<BuiltinEffect>,
    /// The states whose exploration was not finished.
    pub incomplete: Vec<IncompleteSearch>,
    pub end: SearchEnd<UnexploredWork>,
    /// Whether every initial state had no instance, as for [`SearchResult::initial_bottom`].
    pub initial_bottom: bool,
    /// As for [`SearchResult::implementation_chosen_values`].
    pub implementation_chosen_values: Vec<ChosenValue>,
    /// As for [`SearchResult::contradicted_claims`].
    pub contradicted_claims: Vec<crate::path_facts::ContradictedClaim>,
    /// As for [`SearchResult::allowance_refusals`].
    pub allowance_refusals: Vec<crate::path_facts::UnevaluatedHook>,
    /// As for [`SearchResult::unsupported_hooks`].
    pub unsupported_hooks: Vec<crate::path_facts::UnevaluatedHook>,
    /// As for [`SearchResult::short_circuit_readings`].
    pub short_circuit_readings: Vec<crate::path_facts::ShortCircuitReading>,
    /// As for [`SearchResult::readings`].
    pub readings: Vec<crate::open_point::ParameterReading>,
}

impl PatternSearchResult {
    pub const fn modality(&self) -> ResultModality {
        ResultModality::StateSet
    }

    /// Whether `matches` is every result within the bounds: nothing remained and no state's
    /// exploration was left unfinished.
    pub fn is_complete(&self) -> bool {
        is_complete(&self.end, &self.incomplete)
    }
}

/// One target's outcome from [`search_patterns_with_solver`], with its own count of undecided
/// solver answers (`crate::smt::UndecidedCounting`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternSearchItem {
    pub result: PatternSearchResult,
    pub smt_unknowns: usize,
}

/// Outcome of [`search_patterns_with_solver`]: one [`PatternSearchItem`] per requested target
/// in input order, and the shared graph traversal's own end.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SearchPatternsOutput {
    pub items: Vec<PatternSearchItem>,
    pub graph_end: SearchEnd<UnexploredWork>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathSearchMatch {
    pub substitution: Substitution,
    /// As for [`SearchMatch::constraints`], of `witness`.
    pub constraints: Vec<Predicate>,
    pub witness: PathWitness,
    /// The backend diagnostics of matching the witness against the target pattern, kept apart
    /// from the witness path's own (`witness.diagnostics`), as for [`SearchMatch::diagnostics`].
    pub diagnostics: Vec<BackendDiagnostic>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatternPathSearchResult {
    pub matches: Vec<PathSearchMatch>,
    pub effects: Vec<BuiltinEffect>,
    /// The states whose exploration was not finished.
    pub incomplete: Vec<IncompleteSearch>,
    pub end: SearchEnd<Truncation>,
    /// Whether every initial state had no instance, as for [`SearchResult::initial_bottom`].
    pub initial_bottom: bool,
    /// As for [`SearchResult::implementation_chosen_values`].
    pub implementation_chosen_values: Vec<ChosenValue>,
    /// As for [`SearchResult::contradicted_claims`].
    pub contradicted_claims: Vec<crate::path_facts::ContradictedClaim>,
    /// As for [`SearchResult::allowance_refusals`].
    pub allowance_refusals: Vec<crate::path_facts::UnevaluatedHook>,
    /// As for [`SearchResult::unsupported_hooks`].
    pub unsupported_hooks: Vec<crate::path_facts::UnevaluatedHook>,
    /// As for [`SearchResult::short_circuit_readings`].
    pub short_circuit_readings: Vec<crate::path_facts::ShortCircuitReading>,
    /// As for [`SearchResult::readings`].
    pub readings: Vec<crate::open_point::ParameterReading>,
}

impl PatternPathSearchResult {
    pub const fn modality(&self) -> ResultModality {
        ResultModality::PathSet
    }

    /// Whether `matches` is every result within the bounds: nothing remained and no state's
    /// exploration was left unfinished.
    pub fn is_complete(&self) -> bool {
        is_complete(&self.end, &self.incomplete)
    }
}

/// Match a constrained pattern against each alternative in a disjunction.
///
/// An alternative with no instance by its own definedness (a partial subterm of its term, or an
/// obligation of its constraints, that is false) has no match. Its condition is relative to the
/// subject's instances: the subject's undecided facts are assumed, not stated (a search match
/// states them).
///
/// The result has two layers: the outer `Err` is a [`Stop`], for which no match was decided; the
/// inner result is the matches, or why one of them could not be decided.
pub fn match_disjunction(
    definition: &BackendDefinition,
    target: &Pattern,
    subjects: &[Pattern],
) -> Stoppable<Result<Vec<PatternMatch>, PatternMatchError>> {
    match_disjunction_using(
        definition,
        target,
        subjects,
        SimplificationOptions::default(),
        &NoSolver,
        true,
    )
}

/// Match a constrained pattern against each alternative using the supplied SMT solver, with the
/// two layers of [`match_disjunction`].
pub fn match_disjunction_with_solver(
    definition: &BackendDefinition,
    target: &Pattern,
    subjects: &[Pattern],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Vec<PatternMatch>, PatternMatchError>> {
    match_disjunction_using(definition, target, subjects, options, solver, false)
}

fn match_disjunction_using(
    definition: &BackendDefinition,
    target: &Pattern,
    subjects: &[Pattern],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    retain_unknown: bool,
) -> Stoppable<Result<Vec<PatternMatch>, PatternMatchError>> {
    let found = match_disjunction_ways(
        definition,
        target,
        subjects,
        options,
        solver,
        retain_unknown,
        Ways::Every,
    )?;
    Ok(match found.undecided {
        Some(error) => Err(error),
        None => Ok(found.matches),
    })
}

/// Match a constrained pattern against each alternative using the supplied SMT solver, for an
/// existential question: does some alternative have an instance that is an instance of the
/// pattern? The matches are decided ways, up to the first whose condition is empty, which
/// answers the question by itself; an undecided way of the pattern (an alternative of its
/// collection matching, or a condition) is reported beside them, and does not stop the matching
/// of the other ways. So the answer is yes when some match has an empty condition, whatever
/// `undecided` says, no only when there is no match and `undecided` is `None`, and undecided
/// otherwise. The conditions are relative to the subjects' instances, as for
/// [`match_disjunction`].
pub fn match_disjunction_existential_with_solver(
    definition: &BackendDefinition,
    target: &Pattern,
    subjects: &[Pattern],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<PatternMatches> {
    match_disjunction_ways(
        definition,
        target,
        subjects,
        options,
        solver,
        false,
        Ways::UntilUnconditional,
    )
}

/// Match a constrained pattern against each alternative using the supplied SMT solver, for a
/// question about the values the pattern's variables take: every way the matching decides, each
/// with its own condition, and the first cause of a way it left undecided, which does not stop
/// the matching of the other ways. The matches are every way exactly when `undecided` is `None`.
/// The conditions are relative to the subjects' instances, as for [`match_disjunction`].
pub(crate) fn match_disjunction_decided_with_solver(
    definition: &BackendDefinition,
    target: &Pattern,
    subjects: &[Pattern],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<PatternMatches> {
    match_disjunction_ways(
        definition,
        target,
        subjects,
        options,
        solver,
        false,
        Ways::Decided,
    )
}

fn match_disjunction_ways(
    definition: &BackendDefinition,
    target: &Pattern,
    subjects: &[Pattern],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    retain_unknown: bool,
    ways: Ways,
) -> Stoppable<PatternMatches> {
    let _span = measure::algorithm_span(Algorithm::BackendSearchPatterns);
    let output_variables = pattern_variables(target);
    let mut matches = Vec::new();
    let mut undecided = None;
    for subject in subjects {
        let found = match_pattern_with_variables(
            definition,
            target,
            subject,
            &output_variables,
            options,
            solver,
            retain_unknown,
            SubjectFacts::Assumed,
            ways,
        )?;
        for found in found.matches {
            if !matches.contains(&found) {
                matches.push(found);
            }
        }
        if undecided.is_none() {
            undecided = found.undecided;
        }
        let answered = match ways {
            Ways::Every => undecided.is_some(),
            Ways::Decided => false,
            Ways::UntilUnconditional => matches.iter().any(|found| found.constraints.is_empty()),
        };
        if answered {
            break;
        }
    }
    if ways == Ways::Every && undecided.is_some() {
        matches.clear();
    }
    Ok(PatternMatches { matches, undecided })
}

pub fn search_graph(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
) -> SearchResult {
    search_graph_with_solver(definition, initial, options, &NoSolver)
}

pub fn search_graph_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> SearchResult {
    search_graph_with_solver_and_observer(definition, initial, options, solver, |_| {})
}

/// Search with branch-local structured transition observation enabled.
pub fn search_graph_observed(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    observation: &ObservationOptions,
) -> SearchResult {
    search_graph_observed_with_solver(definition, initial, options, &NoSolver, observation)
}

/// Search with structured observation and the supplied SMT solver.
pub fn search_graph_observed_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: &ObservationOptions,
) -> SearchResult {
    search_graph_using(
        definition,
        vec![initial],
        options,
        solver,
        Some(observation),
        |_| {},
    )
}

pub fn search_graph_with_solver_and_observer(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    mut observe: impl FnMut(&BuiltinEffect),
) -> SearchResult {
    search_graph_using(
        definition,
        vec![initial],
        options,
        solver,
        None,
        &mut observe,
    )
}

pub fn search_graph_disjunction_with_solver_and_observer(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    mut observe: impl FnMut(&BuiltinEffect),
) -> SearchResult {
    search_graph_using(definition, initial, options, solver, None, &mut observe)
}

fn search_graph_using(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    mut observe: impl FnMut(&BuiltinEffect),
) -> SearchResult {
    // A point the start's own decisions stopped at is held to the end ([`DeferredStartStop`]):
    // where every result keeps the start's definedness, no claim rests on it, and the run
    // stands with the withdrawal named on its paths. Otherwise the run is done again with the
    // start's stops raised, as though none had been held; the held run's effects are observed
    // only where it stands, and the stops it recorded are given back first.
    let mark = crate::open_point::stops();
    let mut deferred = Vec::new();
    let mut held_effects = Vec::new();
    let (held, held_facts) = crate::path_facts::run(|| {
        search_graph_collecting(
            definition,
            initial.clone(),
            RequestNames::default(),
            options.clone(),
            solver,
            observation,
            |effect: &BuiltinEffect| held_effects.push(effect.clone()),
            |_| false,
            Some(&mut deferred),
        )
    });
    let (mut result, facts) = if deferred.is_empty() || start_stops_withdrawn(&held, &deferred) {
        held_effects.iter().for_each(&mut observe);
        (held, held_facts)
    } else {
        crate::open_point::withdraw_stops(mark);
        crate::path_facts::run(|| {
            search_graph_collecting(
                definition,
                initial,
                RequestNames::default(),
                options,
                solver,
                observation,
                observe,
                |_| false,
                None,
            )
        })
    };
    result.implementation_chosen_values = chosen_values(&facts);
    let record = run_record(definition, &facts);
    result.contradicted_claims = record.contradicted_claims;
    result.allowance_refusals = record.allowance_refusals;
    result.unsupported_hooks = record.unsupported_hooks;
    result.short_circuit_readings = record.short_circuit_readings;
    result.readings = record.readings;
    result
}

/// The reading of a request's own out-of-range literals (`SearchOptions::request_literals`,
/// `crate::literal`), noted for the run's record, as the diagnostics every initial state starts
/// with: every path reads them. `None` in strict mode, where every initial state answers
/// `open(mint-literal-out-of-range)` instead ([`open_initial_state`]). The readings `definition`'s
/// load rests on (`BackendDefinition::load_readings`) are noted with them, so every path carries
/// those too; a strict search takes none of them here and still explores, stopping only at a
/// step that rests on one (`open_point::rests_on_load_reading`), except one the load's verdicts
/// rest on unasked by any step, where it answers `Err` with its point
/// (`open_point::unread_load_verdict_reading`). So are the readings the start's own content
/// rests on (`SearchOptions::start_readings`), where a strict search answers `Err` with the first
/// one's point.
fn request_literal_readings(
    definition: &BackendDefinition,
    options: &SearchOptions,
) -> Result<Vec<crate::diagnostic::BackendDiagnostic>, OpenPoint> {
    let (unread, facts) = crate::path_facts::collect(|| {
        crate::open_point::note_load_readings(definition.load_readings());
        if let Some(point) =
            crate::open_point::unread_load_verdict_reading(definition.load_readings())
        {
            return Some(point);
        }
        if !crate::literal::note_request_literals(&options.request_literals) {
            return Some(OpenPoint::MINT_LITERAL_OUT_OF_RANGE);
        }
        crate::open_point::unread_start_reading(&options.start_readings)
    });
    match unread {
        None => Ok(crate::path_facts::diagnostics(&facts.all())),
        Some(point) => Err(point),
    }
}

/// The entry of an initial state a strict search does not explore: its request holds an
/// out-of-range literal, or its start's content rests on a reading, so the state stops at
/// `point`, taking no reading of it (the `open(<parameter>)` halt).
fn open_initial_state(state: SearchState, point: OpenPoint) -> IncompleteSearch {
    let error = crate::simplify::SimplificationError::OpenPoint {
        points: point.into(),
        term: state.pattern.term.clone(),
    };
    IncompleteSearch::Simplification { state, error }
}

/// The chosen values among a search's run record (`crate::path_facts::run`).
fn chosen_values(facts: &[crate::path_facts::PathFact]) -> Vec<ChosenValue> {
    facts
        .iter()
        .filter_map(crate::path_facts::PathFact::chosen_value)
        .cloned()
        .collect()
}

/// The run-level lists of a search's run record, after its definition's load record, as an
/// execution's (`crate::rewrite::ExecutionResult::contradicted_claims`).
fn run_record(
    definition: &BackendDefinition,
    facts: &[crate::path_facts::PathFact],
) -> crate::path_facts::RunRecord {
    crate::path_facts::RunRecord::of(definition.load_record().iter().chain(facts))
}

/// Result of a mid-search isolated `state_may_expand` probe: whether the state may expand, its
/// isolated `path_facts` delta, and its local count of undecided solver answers.
struct ProbeMayExpandOutcome {
    may_expand: bool,
    delta: crate::path_facts::BranchDelta,
    smt_unknowns: usize,
}

/// State offered to a pattern-search collector as it is retained in the graph's result list.
struct OfferedState<'a> {
    state: &'a SearchState,
    result_index: usize,
    prior_states: &'a [SearchState],
    effects_len: usize,
    incomplete: &'a [IncompleteSearch],
    pending_is_empty: bool,
    probe_may_expand: &'a mut dyn FnMut() -> ProbeMayExpandOutcome,
}

/// Name-isolation tracking recorded by one shared graph traversal.
struct GraphRunTracking {
    /// Whether the traversal minted at least one fresh variable (`fresh_counter.next_index() > 0`).
    minted_any: bool,
    /// Whether any admitted or retained state held a variable outside `fresh_counter.request()`.
    any_non_initial_state_var: bool,
}

#[allow(clippy::too_many_arguments)]
fn search_graph_collecting(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    request: RequestNames,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    observe: impl FnMut(&BuiltinEffect),
    mut pattern_bound_reached: impl FnMut(&SearchState) -> bool,
    deferred: Option<&mut Vec<DeferredStartStop>>,
) -> SearchResult {
    search_graph_collecting_with_hook(
        definition,
        initial,
        request,
        options,
        solver,
        solver,
        observation,
        observe,
        |offered| pattern_bound_reached(offered.state),
        deferred,
    )
    .0
}

#[allow(clippy::too_many_arguments)]
fn search_graph_collecting_with_hook(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    request: RequestNames,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    probe_solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    mut observe: impl FnMut(&BuiltinEffect),
    mut pattern_bound_reached: impl FnMut(OfferedState<'_>) -> bool,
    mut deferred: Option<&mut Vec<DeferredStartStop>>,
) -> (SearchResult, GraphRunTracking) {
    let _evaluation = EvaluationScope::enter(options.evaluation);
    let _readings = crate::open_point::ReadingScope::enter_named(
        options.reading_mode,
        options.named_readings.clone(),
    );
    let _span = measure::algorithm_span(Algorithm::BackendSearchConfigurations);
    let mut observation_log = ObservationLog::default();
    let request_diagnostics = PathDiagnostics::new_request();
    let mut states = Vec::new();
    // The `RequestNames::state_key` of every state in `states`, with its index there.
    let mut retained = HashMap::new();
    let mut effects = Vec::new();
    let mut incomplete = Vec::new();
    let mut any_non_initial_state_var = false;
    // One request: every name the search mints is apart from every variable of the initial
    // patterns and of the target it matches them against.
    let mut fresh_counter = {
        let mut names = RequestNames::of(&initial.iter().collect::<Vec<_>>());
        names.extend(&request);
        names.extend(&options.request_names);
        FreshCounter::for_request_names(names)
    };
    // The search is over states, not over paths. Two work states at one depth whose simplified
    // patterns are equal up to the names of the variables the request did not name (their
    // `RequestNames::state_key`s are equal) denote the same configurations and have the same
    // successors up to that renaming, so the second is dropped here, which bounds the work per
    // step by the number of distinct states rather than by the number of interleavings that
    // reach them. Comparing the patterns by name instead would keep two branches that each
    // introduced a variable apart, since the request's counter names the two variables apart.
    // A `Final` search also drops a state whose key was expanded at a depth no deeper than its
    // own ([`ExpandedStates::AnyDepth`]): that is how a cycle ends. Other searches hold their
    // keys per depth: a key is only ever compared with keys of its own depth, and the depths
    // below every state still to be popped are dropped (`forget_depths_below`).
    // Each key holds the state kept for it ([`KeptState`]), which the duplicates dropped for it
    // give their path facts.
    let mut expanded = ExpandedStates::for_search(options.search_type);
    // The state being explored, once kept, with the index of its first entry in `incomplete`.
    let mut current: Option<(Rc<KeptState>, usize)> = None;

    // The initial states, and those of them found to have no instance before any step.
    let initial_count = initial.len();
    let mut initial_without_instance = 0;
    let mut pending = SearchFrontier::with_capacity(initial.len());
    let request_readings = request_literal_readings(definition, &options);
    // Invariant: `pending` holds, in input order, the initial states without a surviving macro or
    // alias symbol, and `incomplete` one entry per other initial state.
    for pattern in initial {
        let mut work = SearchWorkState {
            state: SearchState {
                pattern,
                depth: 0,
                trace: Vec::new(),
                branch: Vec::new(),
                observations: Vec::new(),
                diagnostics: Vec::new(),
                written: Vec::new(),
            },
            trace: PathTrace::default(),
            observation: None,
            diagnostics: request_diagnostics.empty_like(),
            kind: QueuedStateKind::Rewritable,
            rule: None,
            normalization: None,
            owed: OwedState::default(),
            parent: None,
        };
        let request_readings = match &request_readings {
            Ok(readings) => readings,
            Err(point) => {
                incomplete.push(open_initial_state(
                    work.materialize(&observation_log),
                    *point,
                ));
                continue;
            }
        };
        work.diagnostics.extend(request_readings);
        if let Some(symbol) = work.state.pattern.macro_or_alias_symbol() {
            incomplete.push(IncompleteSearch::Indeterminate {
                state: work.materialize(&observation_log),
                reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
            });
        } else {
            pending.push_back(work);
        }
    }

    // A zero breadth bound is exceeded by any initial state; a zero result bound stops before
    // the first state, leaving the initial states unexplored.
    if options.max_breadth == Some(0)
        && let Some(exceeded) =
            pending.breadth_exceeded(&mut incomplete, options.max_breadth, |work| {
                work.materialize_unexplored(definition, &observation_log)
            })
    {
        return (
            SearchResult {
                states,
                effects,
                incomplete,
                end: SearchEnd::BreadthBound(exceeded),
                initial_bottom: false,
                implementation_chosen_values: Vec::new(),
                contradicted_claims: Vec::new(),
                allowance_refusals: Vec::new(),
                unsupported_hooks: Vec::new(),
                short_circuit_readings: Vec::new(),
                readings: Vec::new(),
            },
            GraphRunTracking {
                minted_any: fresh_counter.next_index() > 0,
                any_non_initial_state_var,
            },
        );
    }
    if options.max_results == Some(0) {
        return (
            SearchResult {
                states,
                effects,
                incomplete,
                end: remaining(&pending, || false).result_bound(|unexplored| unexplored),
                initial_bottom: false,
                implementation_chosen_values: Vec::new(),
                contradicted_claims: Vec::new(),
                allowance_refusals: Vec::new(),
                unsupported_hooks: Vec::new(),
                short_circuit_readings: Vec::new(),
                readings: Vec::new(),
            },
            GraphRunTracking {
                minted_any: fresh_counter.next_index() > 0,
                any_non_initial_state_var,
            },
        );
    }

    // `expanded` holds the key of every `(depth, simplified pattern)` expanded so far at a depth
    // a state still to be popped can have, so a state is expanded once per depth; in a `Final`
    // search, the key of every simplified pattern expanded so far, with the depth of the state
    // kept for it, so a state is expanded again only at a lower depth (or to carry a path fact
    // the kept state's derived states can no longer take, `ExpandedStates::admit`).
    // Invariant: `pending` holds unexpanded states no deeper than `max_depth`; `states` only grows.
    let end = loop {
        // The previous state's entries are all in `incomplete`.
        if let Some((kept, from)) = current.take() {
            kept.incomplete.set((from, incomplete.len()));
        }
        let mut work = match pending.pop_front() {
            Ok(work) => work,
            Err(exhausted) => break SearchEnd::Exhausted(exhausted),
        };
        work.inherit();
        measure::bump(Counter::SearchStatesVisited);
        expanded.forget_depths_below(pending.floor(work.state.depth));
        // Publish a stop of the state's exploration as its `Stopped` entry; the search ends when
        // the stop ends every remaining state ([`stop_ends_search`]). Never falls through.
        macro_rules! publish_stop {
            ($state:expr, $stop:expr) => {{
                let cause = Stop::into_cause($stop);
                incomplete.push(IncompleteSearch::Stopped {
                    state: $state,
                    cause: cause.clone(),
                });
                if stop_ends_search(&cause) {
                    break SearchEnd::Stopped(cause);
                }
                continue;
            }};
        }
        if let Err(stop) = stop::check() {
            publish_stop!(work.materialize(&observation_log), stop);
        }
        let SearchWorkState {
            mut state,
            mut trace,
            observation: mut observation_head,
            mut diagnostics,
            kind,
            rule,
            normalization: step_normalization,
            owed,
            // Taken by `inherit` above.
            parent: _,
        } = work;
        let is_rewritable = matches!(kind, QueuedStateKind::Rewritable);
        if let Some(symbol) = state.pattern.macro_or_alias_symbol() {
            incomplete.push(IncompleteSearch::Indeterminate {
                state: materialize_search_state(
                    with_trace(state, trace),
                    observation_head,
                    &diagnostics,
                    &observation_log,
                ),
                reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
            });
            continue;
        }
        // The state's own constraint and term simplification is on its path: every result,
        // incomplete entry and successor derived from this state carries it. It is the work of
        // the rule that produced the state: a contradicted claim it observes names that rule.
        // One normalization in two phases: what a record the term phase observes rests on is
        // asked from the constraints' phase on (`crate::path_facts::observed_from`). Where the
        // step that produced the state normalized it already, the state takes those phases, as
        // an execution's successor does, instead of doing the work twice ([`step_phases`]); a
        // step's normalization that stopped at a point holds nothing (`SuccessorCheck::opened`),
        // so a taken one has no stop to poll.
        // A point either phase of the state's own stopped at without raising it is polled
        // (`polled_phase`): the state's normal form may differ between the readings, so the
        // state stops there unless the phase refutes it, which holds in every reading.
        let mut phases = step_phases(step_normalization.as_deref(), &state.pattern, definition);
        // A start's own normalization, where the run may hold its stops to the end
        // ([`HeldStartNormalization`]): a point it stopped at is held, not raised, until both
        // phases have given their result.
        let mut held_start =
            (deferred.is_some() && state.depth == 0 && is_rewritable && phases.is_none())
                .then(|| HeldStartNormalization::before(&state.pattern));
        let normalization = crate::path_facts::marker();
        let (simplified_constraints, emitted) = match phases.as_mut() {
            Some(phases) => step_constraint_phase(phases),
            None => crate::path_facts::collect_with_diagnostics(|| {
                crate::path_facts::observed_by(
                    || rule.clone(),
                    || {
                        start_or_polled_phase(
                            held_start.as_mut(),
                            &state.pattern.term,
                            || {
                                simplify_predicates_with_solver(
                                    definition,
                                    &state.pattern.constraints,
                                    &[],
                                    SimplificationOptions::keep_partial(
                                        options.max_simplification_iterations,
                                    ),
                                    solver,
                                )
                            },
                            |constraints| predicates_truth(constraints) == Truth::False,
                        )
                    },
                )
            }),
        };
        diagnostics.extend(&emitted);
        match simplified_constraints {
            Ok(Ok(constraints)) => state.pattern.constraints = constraints,
            Ok(Err(error)) => {
                incomplete.push(IncompleteSearch::Simplification {
                    state: materialize_search_state(
                        with_trace(state, trace),
                        observation_head,
                        &diagnostics,
                        &observation_log,
                    ),
                    error,
                });
                continue;
            }
            Err(stop) => publish_stop!(
                materialize_search_state(
                    with_trace(state, trace),
                    observation_head,
                    &diagnostics,
                    &observation_log
                ),
                stop
            ),
        }
        let pattern_before_simplification = state.pattern.clone();
        let (simplified_term, emitted) = match phases.and_then(|phases| phases.term) {
            Some((simplified, emitted)) => (Ok(Ok(simplified)), emitted),
            None => crate::path_facts::collect_with_diagnostics(|| {
                crate::path_facts::observed_from(
                    normalization,
                    || rule.clone(),
                    || {
                        start_or_polled_phase(
                            held_start.as_mut(),
                            &state.pattern.term,
                            || {
                                let simplified = simplify_with_solver(
                                    definition,
                                    &state.pattern.term,
                                    &state.pattern.constraints,
                                    SimplificationOptions::keep_partial(
                                        options.max_simplification_iterations,
                                    ),
                                    solver,
                                );
                                // A successor's term is the result term its step built.
                                if let Ok(Ok(simplified)) = &simplified {
                                    note_undefined_result(
                                        &state.pattern.term,
                                        &state.pattern.constraints,
                                        simplified,
                                    );
                                }
                                simplified
                            },
                            conjoins_bottom,
                        )
                    },
                )
            }),
        };
        diagnostics.extend(&emitted);
        match simplified_term {
            Ok(Ok(simplified)) => {
                let simplified = simplified.into_parts();
                if let Some(held) = held_start.take()
                    && let Some(point) = held.point
                {
                    match held.carried(&state.pattern.constraints, &simplified.term) {
                        Some(start) => {
                            crate::open_point::withdraw_stops(held.mark);
                            if let Some(deferred) = deferred.as_deref_mut() {
                                deferred.push(DeferredStartStop {
                                    term: start.term,
                                    definedness: simplified.conditions.as_slice().to_vec(),
                                    carried: start.constraints,
                                });
                            }
                            diagnostics
                                .extend(&[BackendDiagnostic::WithdrawnStartStop { points: point }]);
                        }
                        None => {
                            incomplete.push(IncompleteSearch::Simplification {
                                state: materialize_search_state(
                                    with_trace(state, trace),
                                    observation_head,
                                    &diagnostics,
                                    &observation_log,
                                ),
                                error: SimplificationError::OpenPoint {
                                    points: point,
                                    term: pattern_before_simplification.term,
                                },
                            });
                            continue;
                        }
                    }
                }
                state.pattern.term = simplified.term;
                state.pattern.constraints.extend(simplified.conditions);
                observation_head = observation_log.append_simplification(
                    observation_head,
                    definition,
                    pattern_before_simplification,
                    &state.pattern,
                    &simplified.applied_rules,
                    &simplified.effects,
                    observation,
                );
                record_effects(
                    &mut effects,
                    simplified.effects.iter().cloned(),
                    &mut observe,
                );
                RetainedTrace::new(&mut trace, options.retain_trace).extend(
                    simplified
                        .applied_rules
                        .into_iter()
                        .map(|unique_id| TraceEntry {
                            depth: state.depth,
                            kind: TraceKind::Simplification,
                            label: None,
                            unique_id,
                        }),
                );
            }
            Ok(Err(error)) => {
                incomplete.push(IncompleteSearch::Simplification {
                    state: materialize_search_state(
                        with_trace(state, trace),
                        observation_head,
                        &diagnostics,
                        &observation_log,
                    ),
                    error,
                });
                continue;
            }
            Err(stop) => publish_stop!(
                materialize_search_state(
                    with_trace(state, trace),
                    observation_head,
                    &diagnostics,
                    &observation_log
                ),
                stop
            ),
        }

        // A configuration whose constraint is false denotes no state: it has no instance to
        // report and none to rewrite, so it is neither a result nor a node to expand. The test
        // ends the state's normalization and is on its path ([`constraints_false`]).
        let (refuted, emitted) =
            constraints_false(&state.pattern.constraints, normalization, &rule);
        diagnostics.extend(&emitted);
        if refuted {
            if state.depth == 0 && is_rewritable {
                initial_without_instance += 1;
            }
            continue;
        }
        // A state the caller's watch holds of ends its path here, neither a result nor a node to
        // expand: the caller refuses the run (`rewrite::state_watch`).
        if crate::rewrite::state_watch::holds(&state.pattern) {
            continue;
        }
        // The state's normalization settled its term: what it owes is read beside it.
        let owed = owed.settle(definition, rule.as_ref(), &state.pattern);
        // An initial state whose own definedness is refuted is skipped for the same reason: it
        // has no instance either. Otherwise its decided definedness restricts its step.
        let defined_where = match initial_state_definedness(
            definition,
            &state,
            is_rewritable,
            options.max_simplification_iterations,
            solver,
            &mut diagnostics,
            deferred.as_deref_mut(),
        ) {
            Ok(Ok(None)) => {
                initial_without_instance += 1;
                continue;
            }
            Ok(Ok(Some(defined_where))) => defined_where,
            Ok(Err(error)) => {
                incomplete.push(IncompleteSearch::Simplification {
                    state: materialize_search_state(
                        with_trace(state, trace),
                        observation_head,
                        &diagnostics,
                        &observation_log,
                    ),
                    error,
                });
                continue;
            }
            Err(stop) => publish_stop!(
                materialize_search_state(
                    with_trace(state, trace),
                    observation_head,
                    &diagnostics,
                    &observation_log
                ),
                stop
            ),
        };
        // A duplicate takes its own path's diagnostics with it: the state kept for this key
        // reports the path recorded first, like its trace. Its path facts are not dropped: the
        // state kept for its key, its reports and every state derived from it carry them too
        // ([`KeptState`]).
        if !any_non_initial_state_var
            && fresh_counter
                .request()
                .has_non_request_variable(&state.pattern)
        {
            any_non_initial_state_var = true;
        }
        let kept = match expanded.admit(
            state.depth,
            (
                fresh_counter.request().state_key(&state.pattern),
                is_rewritable,
            ),
            &diagnostics,
        ) {
            Admission::Duplicate(kept) => {
                measure::bump(Counter::SearchStatesDeduplicated);
                if diagnostics.has_facts() {
                    kept.absorb(&diagnostics, &mut states, &mut incomplete);
                }
                continue;
            }
            Admission::Expand(kept) => kept,
        };
        current = Some((Rc::clone(&kept), incomplete.len()));
        let at_depth_bound = state.depth >= options.max_depth;
        // A state the bound cuts before its step is an end, shown on its instances where it is
        // defined: a start whose definedness the run left open carries those obligations
        // (`defined_where`), as a stuck start does (`stuck_subject`), since showing it bare would
        // claim that every instance denotes a configuration, which the run has not shown. Every
        // other state's definedness was discharged by the step that produced it.
        if at_depth_bound && !defined_where.is_empty() {
            state.pattern = restricted_to(&state.pattern, &defined_where);
        }
        // A result only the depth bound selects claims what its depth-bound entry claims.
        let by_bound = !selects_reachable_state(options.search_type, state.depth)
            && options.search_type == SearchType::Final
            && at_depth_bound;
        let is_result = selects_reachable_state(options.search_type, state.depth) || by_bound;
        let retention = if is_result {
            match externalise_result(
                definition,
                with_trace(state.clone(), trace.clone()),
                observation_head,
                diagnostics.clone(),
                options.max_simplification_iterations,
                options.retain_trace,
                solver,
                &mut effects,
                &mut observe,
                &mut incomplete,
                &mut observation_log,
                observation,
                // A start selected as a result before its step: not held, its stop stands.
                None,
            ) {
                Ok(Some(result)) => {
                    if !any_non_initial_state_var
                        && fresh_counter
                            .request()
                            .has_non_request_variable(&result.pattern)
                    {
                        any_non_initial_state_var = true;
                    }
                    let effects_len = effects.len();
                    let pending_is_empty = pending.pending.is_empty();
                    let mut probe_may_expand = || -> ProbeMayExpandOutcome {
                        if options.search_type == SearchType::Final {
                            return ProbeMayExpandOutcome {
                                may_expand: false,
                                delta: crate::path_facts::BranchDelta::default(),
                                smt_unknowns: 0,
                            };
                        }
                        let mut probe_counter = fresh_counter.clone();
                        let probe_counting = crate::smt::UndecidedCounting::local(probe_solver);
                        let (may_expand, delta) = crate::path_facts::run_isolated_branch(&[], || {
                            crate::open_point::describing(|| {
                                state_may_expand(
                                    definition,
                                    &state,
                                    is_rewritable,
                                    &options,
                                    &mut probe_counter,
                                    &probe_counting,
                                )
                            })
                        });
                        ProbeMayExpandOutcome {
                            may_expand,
                            delta,
                            smt_unknowns: probe_counting.undecided(),
                        }
                    };
                    let mut on_retained = |offered: &SearchState,
                                           result_index: usize,
                                           prior_states: &[SearchState],
                                           incomplete_so_far: &[IncompleteSearch]| {
                        pattern_bound_reached(OfferedState {
                            state: offered,
                            result_index,
                            prior_states,
                            effects_len,
                            incomplete: incomplete_so_far,
                            pending_is_empty,
                            probe_may_expand: &mut probe_may_expand,
                        })
                    };
                    let (retention, held_by) = retain_state_result(
                        &mut states,
                        &mut retained,
                        &mut incomplete,
                        fresh_counter.request(),
                        result,
                        owed.as_ref(),
                        by_bound,
                        options.max_results,
                        &mut on_retained,
                    );
                    kept.results.borrow_mut().extend(held_by);
                    retention
                }
                Ok(None) => StateRetention::Continue,
                Err(cause) if stop_ends_search(&cause) => break SearchEnd::Stopped(cause),
                // The state's result is not known, but its successors can still be explored.
                Err(_) => StateRetention::Continue,
            }
        } else {
            StateRetention::Continue
        };
        // A `Final` search selects this state before its step only at the depth bound, where
        // the state has no successor within the bounds; any other selected state may still have
        // successors.
        let may_expand = |fresh_counter: &mut FreshCounter| {
            options.search_type != SearchType::Final
                && state_may_expand(
                    definition,
                    &state,
                    is_rewritable,
                    &options,
                    fresh_counter,
                    solver,
                )
        };
        match retention {
            StateRetention::ResultBound => {
                break remaining(&pending, || may_expand(&mut fresh_counter))
                    .result_bound(|unexplored| unexplored);
            }
            StateRetention::PatternBound => {
                match remaining(&pending, || may_expand(&mut fresh_counter)) {
                    Remaining::Unexplored(unexplored) => break SearchEnd::ResultBound(unexplored),
                    // The state continues through the loop body; the loop head observes the
                    // empty frontier.
                    Remaining::Exhausted(_) => {}
                }
            }
            StateRetention::Continue => {}
        }
        if options.search_type == SearchType::One && state.depth == 1 {
            continue;
        }
        if at_depth_bound {
            incomplete.push(depth_bound_entry(
                materialize_search_state(
                    with_trace(state, trace),
                    observation_head,
                    &diagnostics,
                    &observation_log,
                ),
                owed.as_ref(),
            ));
            continue;
        }

        let (rewrite, step_diagnostics, step_facts) = step_search_state(
            definition,
            &state.pattern,
            &defined_where,
            kind,
            &mut fresh_counter,
            &options,
            solver,
        );
        diagnostics.extend(&step_facts);
        // A stopped step has no successor set: the state's entry carries the step's work.
        let rewrite = match rewrite {
            Ok(rewrite) => rewrite,
            Err(stop) => {
                diagnostics.extend(&step_diagnostics);
                publish_stop!(
                    materialize_search_state(
                        with_trace(state, trace),
                        observation_head,
                        &diagnostics,
                        &observation_log
                    ),
                    stop
                );
            }
        };
        if halts(&rewrite) {
            diagnostics.extend(&step_diagnostics);
        }
        match rewrite {
            RewriteResult::Stuck(pattern) => {
                if options.search_type != SearchType::Final {
                    continue;
                }
                state.pattern = pattern;
                let start = state.depth == 0 && is_rewritable;
                let retention = match externalise_result(
                    definition,
                    with_trace(state, trace),
                    observation_head,
                    diagnostics,
                    options.max_simplification_iterations,
                    options.retain_trace,
                    solver,
                    &mut effects,
                    &mut observe,
                    &mut incomplete,
                    &mut observation_log,
                    observation,
                    deferred.as_deref_mut().filter(|_| start),
                ) {
                    Ok(Some(result)) => {
                        if !any_non_initial_state_var
                            && fresh_counter
                                .request()
                                .has_non_request_variable(&result.pattern)
                        {
                            any_non_initial_state_var = true;
                        }
                        let effects_len = effects.len();
                        let pending_is_empty = pending.pending.is_empty();
                        let mut probe_may_expand = || ProbeMayExpandOutcome {
                            may_expand: false,
                            delta: crate::path_facts::BranchDelta::default(),
                            smt_unknowns: 0,
                        };
                        let mut on_retained = |offered: &SearchState,
                                               result_index: usize,
                                               prior_states: &[SearchState],
                                               incomplete_so_far: &[IncompleteSearch]| {
                            pattern_bound_reached(OfferedState {
                                state: offered,
                                result_index,
                                prior_states,
                                effects_len,
                                incomplete: incomplete_so_far,
                                pending_is_empty,
                                probe_may_expand: &mut probe_may_expand,
                            })
                        };
                        let (retention, held_by) = retain_state_result(
                            &mut states,
                            &mut retained,
                            &mut incomplete,
                            fresh_counter.request(),
                            result,
                            owed.as_ref(),
                            false,
                            options.max_results,
                            &mut on_retained,
                        );
                        kept.results.borrow_mut().extend(held_by);
                        retention
                    }
                    Ok(None) => StateRetention::Continue,
                    Err(cause) if stop_ends_search(&cause) => break SearchEnd::Stopped(cause),
                    Err(_) => StateRetention::Continue,
                };
                // A stuck state has no successor: only the frontier can remain.
                match retention {
                    StateRetention::ResultBound => {
                        break remaining(&pending, || false).result_bound(|unexplored| unexplored);
                    }
                    StateRetention::PatternBound => match remaining(&pending, || false) {
                        Remaining::Unexplored(unexplored) => {
                            break SearchEnd::ResultBound(unexplored);
                        }
                        Remaining::Exhausted(_) => {}
                    },
                    StateRetention::Continue => {}
                }
            }
            RewriteResult::Trivial(_, _) | RewriteResult::Vacuous(_) => {}
            RewriteResult::Indeterminate { pattern, reason } => {
                state.pattern = pattern;
                incomplete.push(IncompleteSearch::Indeterminate {
                    state: materialize_search_state(
                        with_trace(state, trace),
                        observation_head,
                        &diagnostics,
                        &observation_log,
                    ),
                    reason,
                });
            }
            RewriteResult::Simplification { pattern, error } => {
                state.pattern = pattern;
                incomplete.push(IncompleteSearch::Simplification {
                    state: materialize_search_state(
                        with_trace(state, trace),
                        observation_head,
                        &diagnostics,
                        &observation_log,
                    ),
                    error,
                });
            }
            RewriteResult::Finished(applied) => {
                record_applied_effects(&mut effects, &applied, &mut observe);
                pending.push_back(SearchWorkState {
                    parent: Some(kept),
                    ..next_search_work_state(
                        definition,
                        state.depth,
                        trace,
                        options.retain_trace,
                        observation_head,
                        diagnostics,
                        state.written,
                        owed,
                        applied,
                        &mut observation_log,
                        observation,
                    )
                });
                if let Some(exceeded) =
                    pending.breadth_exceeded(&mut incomplete, options.max_breadth, |work| {
                        work.materialize_unexplored(definition, &observation_log)
                    })
                {
                    break SearchEnd::BreadthBound(exceeded);
                }
            }
            RewriteResult::Branch {
                branches,
                remainder,
                ..
            } => {
                for applied in branches {
                    record_applied_effects(&mut effects, &applied, &mut observe);
                    pending.push_back(SearchWorkState {
                        parent: Some(Rc::clone(&kept)),
                        ..next_search_work_state(
                            definition,
                            state.depth,
                            trace.clone(),
                            options.retain_trace,
                            observation_head,
                            diagnostics.clone(),
                            state.written.clone(),
                            owed.clone(),
                            applied,
                            &mut observation_log,
                            observation,
                        )
                    });
                }
                if let Some(remainder) = remainder {
                    record_effects(
                        &mut effects,
                        remainder.effects.iter().cloned(),
                        &mut observe,
                    );
                    let remaining = remaining_search_work_state(
                        definition,
                        state.depth,
                        trace,
                        options.retain_trace,
                        observation_head,
                        diagnostics,
                        state.written,
                        owed,
                        state.pattern,
                        remainder,
                        &mut observation_log,
                        observation,
                    );
                    pending.push_back(SearchWorkState {
                        parent: Some(kept),
                        ..remaining
                    });
                }
                if let Some(exceeded) =
                    pending.breadth_exceeded(&mut incomplete, options.max_breadth, |work| {
                        work.materialize_unexplored(definition, &observation_log)
                    })
                {
                    break SearchEnd::BreadthBound(exceeded);
                }
            }
        }
    };

    let tracking = GraphRunTracking {
        minted_any: fresh_counter.next_index() > 0,
        any_non_initial_state_var,
    };
    (
        SearchResult {
            states,
            effects,
            incomplete,
            end,
            initial_bottom: initial_count != 0 && initial_without_instance == initial_count,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            readings: Vec::new(),
        },
        tracking,
    )
}

/// The configuration search's frontier: its queued work states in FIFO order, with the number
/// of them queued at each depth.
struct SearchFrontier {
    pending: VecDeque<SearchWorkState>,
    /// How many states of `pending` have each depth; a depth none has is absent.
    depths: BTreeMap<u64, usize>,
}

impl SearchFrontier {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            pending: VecDeque::with_capacity(capacity),
            depths: BTreeMap::new(),
        }
    }

    fn push_back(&mut self, work: SearchWorkState) {
        *self.depths.entry(work.state.depth).or_default() += 1;
        self.pending.push_back(work);
    }

    fn pop_front(&mut self) -> Result<SearchWorkState, Exhausted> {
        let work = pop_or_exhausted(&mut self.pending)?;
        if let Entry::Occupied(mut queued) = self.depths.entry(work.state.depth) {
            *queued.get_mut() -= 1;
            if *queued.get() == 0 {
                queued.remove();
            }
        }
        Ok(work)
    }

    /// The lowest depth a state popped from now on can have, while a state of depth `expanding`
    /// is being expanded: no lower than `expanding` nor than any queued state's depth, since a
    /// step queues its state's successors one deeper (`next_state`) and its remainder at its own
    /// depth (`remaining_state`), so every state popped later is queued now, or descends from a
    /// queued state or from the one being expanded, and is no shallower than it.
    ///
    /// The popped depths themselves are not monotone: a remainder is queued behind the
    /// successors, one deeper, of the states popped before it.
    fn floor(&self, expanding: u64) -> u64 {
        self.depths
            .first_key_value()
            .map_or(expanding, |(&queued, _)| queued.min(expanding))
    }

    /// [`breadth_exceeded`] over the queued states; a drained frontier has no depths either.
    fn breadth_exceeded(
        &mut self,
        incomplete: &mut Vec<IncompleteSearch>,
        max_breadth: Option<usize>,
        materialize: impl FnMut(SearchWorkState) -> (SearchState, Option<crate::rewrite::OwedCount>),
    ) -> Option<BreadthExceeded> {
        let exceeded = breadth_exceeded(&mut self.pending, incomplete, max_breadth, materialize);
        if exceeded.is_some() {
            self.depths.clear();
        }
        exceeded
    }
}

impl retention::Frontier for SearchFrontier {
    fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }
}

/// A state's deduplication key: its pattern's `RequestNames::state_key` and whether it was
/// queued rewritable.
type StateKey = (Pattern, bool);

/// The keys of the states the configuration search expanded, each with the state kept for it.
enum ExpandedStates {
    /// The keys of each depth, for a search that selects states before their step (`One` and
    /// `Plus` by their depth, `Star` every one): a key is compared only with the keys of its
    /// own depth.
    PerDepth(BTreeMap<u64, HashMap<StateKey, Rc<KeptState>>>),
    /// The keys of every depth, each with the depth of the state kept for it, for a `Final`
    /// search.
    ///
    /// A `Final` search selects the states reached within the depth bound that no rule
    /// rewrites, and the states at the bound. What is reachable from a state, and in how many
    /// steps, is a function of its pattern up to the renaming its key forgets, not of the path
    /// that reached it: only the depth left before the bound depends on where it was met. So a
    /// state whose key was expanded at a depth no deeper than its own selects nothing that
    /// expansion does not: every state reachable from it within the bound is reachable from the
    /// expanded one within the bound. Dropping it ends a cycle, a step that re-derives a state
    /// it came from, where it closes instead of at the depth bound. A state met at a lower depth
    /// than its key's has more depth left, so it is expanded again.
    AnyDepth(HashMap<StateKey, (u64, Rc<KeptState>)>),
}

/// What [`ExpandedStates::admit`] decides of a state.
enum Admission {
    /// The state is a duplicate of the state kept for its key: its exploration is that state's.
    Duplicate(Rc<KeptState>),
    /// The state is expanded, kept for its key.
    Expand(Rc<KeptState>),
}

impl ExpandedStates {
    fn for_search(search_type: SearchType) -> Self {
        match search_type {
            SearchType::Final => Self::AnyDepth(HashMap::new()),
            SearchType::One | SearchType::Star | SearchType::Plus => {
                Self::PerDepth(BTreeMap::new())
            }
        }
    }

    /// Drop the keys no state still to be popped will be compared with ([`forget_depths_below`]);
    /// an [`Self::AnyDepth`] key may be compared with a state of any depth, so it is kept.
    fn forget_depths_below(&mut self, floor: u64) {
        match self {
            Self::PerDepth(expanded) => forget_depths_below(expanded, floor),
            Self::AnyDepth(_) => {}
        }
    }

    /// Decide whether the state of `key` popped at `depth`, whose path's diagnostics are
    /// `diagnostics`, is expanded or is a duplicate of the state kept for `key`.
    ///
    /// A duplicate hands its path facts to the state kept for it ([`KeptState::absorb`]), which
    /// passes them to the states derived from it, so it is a duplicate only while those states
    /// can still take them: while none was popped yet, or when its facts are already the kept
    /// state's. A state re-derived by a cycle descends from the state kept for it; when its path
    /// took a fact the kept state's did not, it is expanded, so that the fact reaches every report
    /// derived from it, and kept for its key in place of the earlier state.
    fn admit(&mut self, depth: u64, key: StateKey, diagnostics: &PathDiagnostics) -> Admission {
        let expand = || Rc::new(KeptState::new(diagnostics));
        match self {
            Self::PerDepth(expanded) => match expanded.entry(depth).or_default().entry(key) {
                std::collections::hash_map::Entry::Occupied(kept) => {
                    Admission::Duplicate(Rc::clone(kept.get()))
                }
                std::collections::hash_map::Entry::Vacant(slot) => {
                    Admission::Expand(Rc::clone(slot.insert(expand())))
                }
            },
            Self::AnyDepth(expanded) => match expanded.entry(key) {
                std::collections::hash_map::Entry::Occupied(mut kept) => {
                    let (kept_depth, state) = kept.get();
                    if *kept_depth <= depth && state.takes_facts_of(diagnostics) {
                        Admission::Duplicate(Rc::clone(state))
                    } else {
                        let state = expand();
                        kept.insert((depth, Rc::clone(&state)));
                        Admission::Expand(state)
                    }
                }
                std::collections::hash_map::Entry::Vacant(slot) => {
                    let state = expand();
                    slot.insert((depth, Rc::clone(&state)));
                    Admission::Expand(state)
                }
            },
        }
    }
}

/// Drop the deduplication keys of every depth below `floor`, the lowest depth a state still to
/// be popped can have ([`SearchFrontier::floor`]). A key is only compared with the keys of its
/// own depth, so no state will be compared with a dropped key: every deduplication decision,
/// hence every state expanded and every result, is the one the search makes keeping every key,
/// while the keys held are those of the depths the frontier spans rather than of every depth.
fn forget_depths_below<K>(expanded: &mut BTreeMap<u64, K>, floor: u64) {
    while let Some(lowest) = expanded.first_entry()
        && *lowest.key() < floor
    {
        lowest.remove();
    }
}

#[derive(Clone)]
struct SearchWorkState {
    /// The state, whose `trace` stays empty while it is queued: its path's trace is `trace`.
    state: SearchState,
    /// The path's trace, shared with the paths it forked from, so a fork costs a handle copy
    /// rather than a copy of every entry of the path.
    trace: PathTrace,
    observation: ObservationHead,
    /// The diagnostics of this state's path so far, shared with the paths it forks into;
    /// materialised into `SearchState::diagnostics` when the state is reported.
    diagnostics: PathDiagnostics,
    kind: QueuedStateKind,
    /// The rule whose step produced this state, `None` for an initial state and a remainder: the
    /// state's normalization is that rule's work, so a contradicted claim it observes names it
    /// (`crate::path_facts::observed_by`).
    rule: Option<crate::path_facts::ObservingRule>,
    /// The normalization the step that produced this state did of it
    /// (`AppliedRule::normalized`), which the state's own normalization takes where it stands
    /// for it (`SuccessorNormalization::search_phases`); `None` for an initial state and a
    /// remainder, and where the step did none.
    normalization: Option<Arc<SuccessorNormalization>>,
    /// What the state owes on kk:t400-ctor-functional's count, carried from its path's steps
    /// ([`OwedState`]).
    owed: OwedState,
    /// The state this one was derived from by a step, as the deduplication kept it
    /// ([`KeptState`]): the path facts of the duplicates dropped for it are on this state's path
    /// too. `None` for an initial state.
    parent: Option<Rc<KeptState>>,
}

/// A state the deduplication kept (`expanded` in [`search_graph_collecting`]), with the path
/// facts (`crate::path_facts`) of the duplicates dropped for it. A dropped duplicate has the
/// kept state's successors, so the decisions its path rests on are theirs too: the kept state's
/// own reports (its result and its incomplete entries) and every state derived from it carry
/// its duplicates' facts.
///
/// A duplicate of a state at its own depth is popped before any state derived from it: the
/// rewritable states are popped breadth-first, so every state of the duplicate's depth is
/// queued before the kept state's step queues its successors, and the remainder the step queues
/// at the kept state's own depth comes after them. So the facts are complete when a derived
/// state is popped ([`SearchWorkState::inherit`]). A duplicate at a deeper depth
/// ([`ExpandedStates::AnyDepth`]) may be popped later, and is dropped then only when its facts
/// are already the kept state's ([`Self::takes_facts_of`]).
struct KeptState {
    /// This state's path's diagnostics when it was kept, with the facts of the duplicates
    /// dropped for it since: every report derived from it carries their path facts.
    known: RefCell<PathDiagnostics>,
    /// The path facts of the duplicates dropped for this state, as diagnostics.
    facts: RefCell<Vec<BackendDiagnostic>>,
    /// The indices in the search's `states` of the results that hold this state's path: its own
    /// result, or the earlier result it was found a duplicate of.
    results: RefCell<Vec<usize>>,
    /// The indices in the search's `incomplete` of this state's own entries.
    incomplete: Cell<(usize, usize)>,
    /// Whether a state derived from this one has taken its facts.
    inherited: Cell<bool>,
}

impl KeptState {
    /// The state kept for a key, whose path's diagnostics are `diagnostics`.
    fn new(diagnostics: &PathDiagnostics) -> Self {
        Self {
            known: RefCell::new(diagnostics.clone()),
            facts: RefCell::default(),
            results: RefCell::default(),
            incomplete: Cell::default(),
            inherited: Cell::default(),
        }
    }

    /// Whether a duplicate whose path's diagnostics are `diagnostics` can hand its path facts
    /// to every report derived from this state ([`Self::absorb`]): no derived state took this
    /// state's facts yet, or the duplicate's facts are already this state's.
    fn takes_facts_of(&self, diagnostics: &PathDiagnostics) -> bool {
        !self.inherited.get() || diagnostics.facts_are_subset_of(&self.known.borrow())
    }

    /// Hand the path facts of `diagnostics`, a dropped duplicate's path, to this state's
    /// reports and to the states derived from it; the facts already this state's are on them.
    fn absorb(
        &self,
        diagnostics: &PathDiagnostics,
        states: &mut [SearchState],
        incomplete: &mut [IncompleteSearch],
    ) {
        if diagnostics.facts_are_subset_of(&self.known.borrow()) {
            return;
        }
        let facts = diagnostics
            .to_vec()
            .into_iter()
            .filter(BackendDiagnostic::is_path_fact)
            .collect::<Vec<_>>();
        debug_assert!(
            !self.inherited.get(),
            "a duplicate is popped after a state derived from the state kept for it"
        );
        self.known.borrow_mut().extend(&facts);
        extend_distinct(&mut self.facts.borrow_mut(), &facts);
        for &index in self.results.borrow().iter() {
            extend_distinct(&mut states[index].diagnostics, &facts);
        }
        let (from, to) = self.incomplete.get();
        for entry in &mut incomplete[from..to] {
            for state in entry.states_mut() {
                extend_distinct(&mut state.diagnostics, &facts);
            }
        }
    }
}

#[derive(Clone)]
enum QueuedStateKind {
    Rewritable,
    Remaining(Option<UndecidedStep>),
}

/// What a queued state owes on kk:t400-ctor-functional's `constructor-term-value-count`
/// (`rewrite::OwedCount`), as an execution's state does: what its path owed before the step that
/// built it, and that step's rule's right side as written with its match, read beside the
/// state's term once its normalization settles it ([`Self::settle`]). A remainder carries its
/// state's term, so it owes what its state owed; an initial state owes nothing.
///
/// A step owes nothing on the count: its successors lie among the elements of the term it built
/// under `one-value` and `at-least-one` alike. A search's result claims that the reached states
/// that match are its pattern's elements, `=>*`, `=>+` and `=>1` results as much as `=>!` ones,
/// and its result bound counts them as states: those claims rest on the count, and it is asked
/// there (`retention::retain_state_result`, `retention::retain_witness`; ruling a8, which sites
/// ask t400). A depth-bound entry reports the term its state reached, the claim a result makes,
/// and asks too (`retention::depth_bound_entry`).
#[derive(Clone, Default)]
struct OwedState {
    owed: Option<crate::rewrite::OwedCount>,
    written: Option<crate::rewrite::WrittenSuccessor>,
}

impl OwedState {
    /// What the successor `applied` builds from a state owing `owed` owes, before its
    /// normalization.
    fn after_step(owed: Option<crate::rewrite::OwedCount>, applied: &AppliedRule) -> Self {
        Self {
            owed,
            written: crate::rewrite::written_successor(applied),
        }
    }

    /// What a remainder of a state owing `owed` owes: the state's own term, no step's.
    const fn remainder(owed: Option<crate::rewrite::OwedCount>) -> Self {
        Self {
            owed,
            written: None,
        }
    }

    /// What the state whose normalization settled `pattern` owes, `rule` the rule whose step
    /// built it (`None` for an initial state and a remainder, which no step built)
    /// (`rewrite::carry_owed_count`).
    fn settle(
        self,
        definition: &BackendDefinition,
        rule: Option<&crate::path_facts::ObservingRule>,
        pattern: &Pattern,
    ) -> Option<crate::rewrite::OwedCount> {
        match rule {
            Some(rule) => crate::rewrite::carry_owed_count(
                definition,
                self.owed,
                pattern,
                self.written.as_ref(),
                &rule.unique_id,
            ),
            None => self.owed,
        }
    }
}

/// What a queued state a breadth bound leaves unexplored owes, read beside its term as the
/// bound's entry reports it, which no normalization of the state settled
/// (`retention::breadth_exceeded`).
fn unexplored_owed(
    definition: &BackendDefinition,
    owed: OwedState,
    rule: Option<&crate::path_facts::ObservingRule>,
    pattern: &Pattern,
) -> Option<crate::rewrite::OwedCount> {
    owed.settle(definition, rule, pattern)
}

impl SearchWorkState {
    /// [`Self::materialize`] with the count its path owes ([`unexplored_owed`]), for a breadth
    /// bound's entry.
    fn materialize_unexplored(
        mut self,
        definition: &BackendDefinition,
        observation_log: &ObservationLog,
    ) -> (SearchState, Option<crate::rewrite::OwedCount>) {
        let owed = unexplored_owed(
            definition,
            std::mem::take(&mut self.owed),
            self.rule.as_ref(),
            &self.state.pattern,
        );
        (self.materialize(observation_log), owed)
    }

    /// Take the path facts of the duplicates dropped for the state this one was derived from
    /// ([`KeptState`]) onto this state's path.
    fn inherit(&mut self) {
        if let Some(parent) = self.parent.take() {
            parent.inherited.set(true);
            self.diagnostics.extend(&parent.facts.borrow());
        }
    }

    fn materialize(mut self, observation_log: &ObservationLog) -> SearchState {
        self.inherit();
        materialize_search_state(
            with_trace(self.state, self.trace),
            self.observation,
            &self.diagnostics,
            observation_log,
        )
    }
}

/// The decided definedness of `state`, popped as `is_rewritable`, which restricts what its step
/// leaves over, or `None` for an initial state with no instance by its own definedness (I7');
/// the decisions' diagnostics join `diagnostics`.
///
/// A pattern `t ∧ φ` denotes `⌈t⌉ ∧ t ∧ φ`. An initial state is the caller's pattern, whose
/// facts (the members of its knowledge that are not among its constraints) nothing has decided,
/// so a refuted fact means it has no instance, exactly as constraints simplified to `\bottom` do.
/// Otherwise the obligations of `t` that `φ` leaves open ([`initial_definedness`]) are where it
/// is defined: its instances where they fail are no states, so its step offers no lower
/// priority, remainder or stuck result any of them, and a
/// [`BackendDiagnostic::UndefinedInitialInstances`] on its path names them. A successor needs no
/// decision (none is returned): the step that produced it decided its right-hand side's
/// definedness, and term simplification conjoins its own obligations. The initial states are
/// exactly the rewritable states at depth 0, since a successor is queued at its step's depth + 1
/// and a step's remainder, which carries its state's term, at the step's depth as `Remaining`.
///
/// With `deferred`, a point either decision stopped at where the start is not refuted is held
/// there ([`DeferredStartStop`]) instead of halting the start, and the start runs on; the run
/// decides at its end whether any result rests on it ([`start_stops_withdrawn`]).
fn initial_state_definedness(
    definition: &BackendDefinition,
    state: &SearchState,
    is_rewritable: bool,
    max_simplification_iterations: usize,
    solver: &dyn SmtSolver,
    diagnostics: &mut PathDiagnostics,
    deferred: Option<&mut Vec<DeferredStartStop>>,
) -> Stoppable<Result<Option<Vec<Predicate>>, SimplificationError>> {
    if state.depth != 0 || !is_rewritable {
        return Ok(Ok(Some(Vec::new())));
    }
    let options = SimplificationOptions {
        max_iterations: max_simplification_iterations,
        ..SimplificationOptions::default()
    };
    // A point the facts' decision stopped at without raising it is polled: whether a fact is
    // refuted may differ between the readings, so the start stops there
    // (`open_point::polled`), unless the stop is deferred. The definedness below polls its own.
    let mark = crate::open_point::stops();
    let ((verdict, stopped), emitted) = crate::path_facts::collect_with_diagnostics(|| {
        crate::open_point::polled(
            || {
                UndecidedFacts::of_pattern(definition, &state.pattern)
                    .decide(definition, options, solver)
            },
            |verdict| matches!(verdict, Ok(FactsVerdict::Refuted)),
        )
    });
    diagnostics.extend(&emitted);
    if let FactsVerdict::Refuted = verdict? {
        return Ok(Ok(None));
    }
    let Some(deferred) = deferred else {
        if let Some(points) = stopped {
            return Ok(Err(SimplificationError::OpenPoint {
                points,
                term: state.pattern.term.clone(),
            }));
        }
        let (definedness, emitted) = crate::path_facts::collect_with_diagnostics(|| {
            initial_definedness(definition, &state.pattern, options, solver)
        });
        diagnostics.extend(&emitted);
        return Ok(decided_start_definedness(definedness?, diagnostics));
    };
    let (definedness, emitted) = crate::path_facts::collect_with_diagnostics(|| {
        crate::rewrite::initial_definedness_deferrable(definition, &state.pattern, options, solver)
    });
    diagnostics.extend(&emitted);
    let (definedness, definedness_stopped, unasked) = definedness?;
    if let (InitialDefinedness::Where(open), Some(point)) =
        (&definedness, definedness_stopped.or(stopped))
    {
        // Held, not recorded: the run's end raises it again where a result rests on it, by
        // doing the run again undeferred ([`start_stops_withdrawn`]). Obligations whose
        // decision raised the point restrict no step (`unasked`): a result keeps them only by
        // keeping the start's term.
        crate::open_point::withdraw_stops(mark);
        deferred.push(DeferredStartStop {
            term: state.pattern.term.clone(),
            definedness: if unasked.is_empty() {
                open.clone()
            } else {
                unasked
            },
            carried: Vec::new(),
        });
        diagnostics.extend(&[BackendDiagnostic::WithdrawnStartStop { points: point }]);
    } else if let (InitialDefinedness::Unsupported(_), Some(point)) = (&definedness, stopped) {
        // The facts' stop with no definedness to run on: the start's halt, as undeferred.
        return Ok(Err(SimplificationError::OpenPoint {
            points: point,
            term: state.pattern.term.clone(),
        }));
    }
    Ok(decided_start_definedness(definedness, diagnostics))
}

/// The start's decided `definedness` as [`initial_state_definedness`] gives it, its open
/// obligations named on the start's path (`diagnostics`).
fn decided_start_definedness(
    definedness: InitialDefinedness,
    diagnostics: &mut PathDiagnostics,
) -> Result<Option<Vec<Predicate>>, SimplificationError> {
    match definedness {
        InitialDefinedness::Undefined => Ok(None),
        InitialDefinedness::Where(definedness) => {
            if !definedness.is_empty() {
                diagnostics.extend(&[BackendDiagnostic::UndefinedInitialInstances {
                    definedness: definedness.clone(),
                }]);
            }
            Ok(Some(definedness))
        }
        InitialDefinedness::Unsupported(error) => Err(error),
    }
}

/// A point a search's start stopped at while its own facts or definedness were decided
/// ([`initial_state_definedness`]), held until the run's end instead of halting the start.
///
/// That decision only refutes: a refuted start has no instance, in every reading where the
/// refutation holds, and a start not refuted is run on the instances where its decided
/// definedness holds. Where the decision met a point, whether the start is defined may differ
/// between the point's readings; a claim rests on the point only where a result can denote a
/// state where the start denotes nothing. A result whose term is the start's denotes nothing
/// wherever the start's term does, at each valuation, since an application denotes nothing
/// where an argument denotes nothing; a result that carries the start's decided definedness as
/// a condition denotes nothing where it fails. So where every result keeps the definedness one of
/// these ways, each denotes nothing wherever the start does, in every model under every reading,
/// and the stop is withdrawn ([`start_stops_withdrawn`]); otherwise it stands.
/// The held point itself is named on the start's path (`BackendDiagnostic::WithdrawnStartStop`).
#[derive(Clone, Debug)]
pub(crate) struct DeferredStartStop {
    /// The start's term, as its own simplification left it.
    term: crate::term::Term,
    /// The start's decided definedness (`InitialDefinedness::Where`), which its step's results
    /// carry as their condition (`rewrite::SubjectDefinedness::Where`).
    definedness: Vec<Predicate>,
    /// The start's own constraints, where its normalization stopped and left them as written
    /// ([`HeldStartNormalization`]): where one fails the start denotes nothing, whatever its
    /// term, so every result must carry each of them.
    carried: Vec<Predicate>,
}

impl DeferredStartStop {
    /// Whether `pattern`, a result of the run, keeps the start's definedness.
    fn kept_by(&self, pattern: &Pattern) -> bool {
        self.carried
            .iter()
            .all(|constraint| pattern.constraints.contains(constraint))
            && (pattern.term == self.term
                || (!self.definedness.is_empty()
                    && self
                        .definedness
                        .iter()
                        .all(|obligation| pattern.constraints.contains(obligation))))
    }
}

/// A search start's own normalization (its constraints' phase, then its term's) where the run
/// may hold the start's stops to its end ([`DeferredStartStop`]), as a8 ruled for the start's
/// normalization (2026-12-02, STOPPOLL-5 item 6): a point either phase stopped at without
/// raising it is held, and decided once both have given their result
/// ([`HeldStartNormalization::carried`]).
///
/// Where the normalization only carried the start (its term as written, and each of its
/// constraints kept), its result rests on nothing the stopped work decided: every route that
/// met the point read the stop as no information and wrote nothing from it, so the normalized
/// start is the start itself, with at most conditions conjoined, and denotes nothing wherever the
/// start does, in every reading. The stop is then held like a start-phase one, and withdrawn
/// only where every result keeps the start ([`start_stops_withdrawn`]). Where the normalization
/// rewrote the term or a constraint, which rewrite rests on the point is not recorded, so the
/// stop stands, at depth 0, as the undeferred poll raises it (`polled_phase`).
struct HeldStartNormalization {
    /// The start as written, before either phase.
    start: Pattern,
    /// The stops before the normalization, given back where the stop is held.
    mark: crate::open_point::StopMark,
    /// The first stop a phase met, unraised: one point, or several together.
    point: Option<crate::open_point::OpenPoints>,
}

impl HeldStartNormalization {
    fn before(start: &Pattern) -> Self {
        Self {
            start: start.clone(),
            mark: crate::open_point::stops(),
            point: None,
        }
    }

    /// The start, where its normalization carried it: `term` is its term as written and
    /// `constraints` keeps each of its constraints. `None` where the normalization rewrote it.
    fn carried(&self, constraints: &[Predicate], term: &crate::term::Term) -> Option<Pattern> {
        (*term == self.start.term
            && self
                .start
                .constraints
                .iter()
                .all(|constraint| constraints.contains(constraint)))
        .then(|| self.start.clone())
    }
}

/// A phase of a state's normalization, polled (`polled_phase`), or where `held` is given (a
/// search start's own normalization, [`HeldStartNormalization`]) with a point it stopped at held
/// there instead of raised: a refutation withdraws its stops as there, and a raised point or a
/// failure stands as the phase's value.
fn start_or_polled_phase<T>(
    held: Option<&mut HeldStartNormalization>,
    term: &crate::term::Term,
    work: impl FnOnce() -> Stoppable<Result<T, SimplificationError>>,
    refuted: impl FnOnce(&T) -> bool,
) -> Stoppable<Result<T, SimplificationError>> {
    let Some(held) = held else {
        return polled_phase(term, work, refuted);
    };
    let (value, stopped) = crate::open_point::polled(
        work,
        |value| matches!(value, Ok(Ok(value)) if refuted(value)),
    );
    if let (Ok(Ok(_)), Some(point)) = (&value, stopped) {
        held.point.get_or_insert(point);
    }
    value
}

/// Whether the start stops `deferred` of a run that gave `result` are withdrawn: the run is
/// complete (no state left unexplored or stopped elsewhere, so `result.states` is every result)
/// and every result keeps each start's definedness ([`DeferredStartStop`]). Where not, the
/// stops stand, and the run is done again with its start stops raised.
fn start_stops_withdrawn(result: &SearchResult, deferred: &[DeferredStartStop]) -> bool {
    result.is_complete()
        && result
            .states
            .iter()
            .all(|state| deferred.iter().all(|stop| stop.kept_by(&state.pattern)))
}

fn materialize_search_state(
    mut state: SearchState,
    observation: ObservationHead,
    diagnostics: &PathDiagnostics,
    observation_log: &ObservationLog,
) -> SearchState {
    (state.branch, state.observations) = observation_log.materialize(observation);
    state.diagnostics = diagnostics.to_vec();
    state
}

/// One rewrite step of a work state, with the diagnostics it emitted: a `Finished` or `Branch`
/// step has already attributed them to its candidates (`AppliedRule::diagnostics`,
/// `RemainderBranch::diagnostics`), so the collection is for a step that ends the state's
/// exploration ([`halts`]) or that stopped, whose entry carries the whole step.
///
/// The third list is the path facts the step noted outside its candidates' own right-hand sides
/// (`crate::path_facts`), which are on the state's path whatever the step's answer: the caller
/// adds them to it before deriving its successors. The candidates' own facts travel with their
/// diagnostics, and the first list holds them too, for a step that halts or stopped; their
/// parameter readings are in the third list as well, since the step's successor set rests on
/// them (`path_facts::State::close`).
fn step_search_state(
    definition: &BackendDefinition,
    pattern: &Pattern,
    defined_where: &[Predicate],
    kind: QueuedStateKind,
    fresh_counter: &mut FreshCounter,
    options: &SearchOptions,
    solver: &dyn SmtSolver,
) -> (
    Stoppable<RewriteResult>,
    Vec<BackendDiagnostic>,
    Vec<BackendDiagnostic>,
) {
    let ((rewrite, mut step_diagnostics), facts) = crate::path_facts::collect(|| {
        step_search_diagnostics(
            definition,
            pattern,
            defined_where,
            kind,
            fresh_counter,
            options,
            solver,
        )
    });
    extend_distinct(
        &mut step_diagnostics,
        &crate::path_facts::diagnostics(&facts.owned),
    );
    (
        rewrite,
        step_diagnostics,
        crate::path_facts::diagnostics(&facts.shared),
    )
}

/// [`step_search_state`] without its path facts.
fn step_search_diagnostics(
    definition: &BackendDefinition,
    pattern: &Pattern,
    defined_where: &[Predicate],
    kind: QueuedStateKind,
    fresh_counter: &mut FreshCounter,
    options: &SearchOptions,
    solver: &dyn SmtSolver,
) -> (Stoppable<RewriteResult>, Vec<BackendDiagnostic>) {
    diagnostic::collect(|| match kind {
        QueuedStateKind::Rewritable => rewrite_step_restricted(
            definition,
            pattern,
            fresh_counter,
            SimplificationOptions::keep_partial(options.max_simplification_iterations),
            solver,
            defined_where,
            // Search reads a variable-free configuration as one state, as execution does.
            true,
        ),
        QueuedStateKind::Remaining(None) => stuck(definition, pattern),
        QueuedStateKind::Remaining(Some(undecided)) => Ok(undecided.into_result(pattern.clone())),
    })
}

/// Whether a step result ends the state's exploration without a successor, so that the step's
/// work belongs to the state's own path.
const fn halts(rewrite: &RewriteResult) -> bool {
    !matches!(
        rewrite,
        RewriteResult::Finished(_) | RewriteResult::Branch { .. }
    )
}

/// Externalise a search result in the simplifier's normal form
/// (`rewrite::simplify_leaf_pattern`), materializing its observations. The simplification's
/// trace entries join the result's trace when `retain_trace` holds.
///
/// The work state that continues the search keeps its loop-head constraints as path knowledge;
/// only the reported copy is simplified. `Ok(None)` is a result whose constraints simplify to
/// `\bottom`: an empty state is no result, as it is none at the loop head. A failed
/// simplification reports the unsimplified state in `incomplete` instead of a result.
///
/// A result is published only from a simplification that returned its answer. A stopped one
/// (a constraint that refutes the state may not have been decided) reports the state's
/// `Stopped` entry in `incomplete` instead, and `Err` returns its cause, so that the loop ends
/// when the stop ends the search ([`stop_ends_search`]).
///
/// The externalisation's diagnostics are on the reported entry only (the result, or the
/// incomplete entry that replaces it), not on `diagnostics`' path, which the work state that
/// continues the search keeps: its successors are not derived from the reported copy.
///
/// `start` is given for the start's own result (depth 0) in a run that holds the start's stops
/// to its end: the externalisation is the start's normalization again, which a8's ruling for
/// the start's normalization (2026-12-02, STOPPOLL-5 item 6 (1)) covers. A point it stopped at
/// without raising it is held there ([`DeferredStartStop`], named `WithdrawnStartStop`) and the
/// result is the state as written (`rewrite::simplify_leaf_pattern_holding`): it carries the
/// start's normalized pattern and rests on nothing the stopped work decided, so the stop stands
/// only where some result of the run does not keep it ([`start_stops_withdrawn`]).
#[allow(clippy::too_many_arguments)]
fn externalise_result(
    definition: &BackendDefinition,
    mut state: SearchState,
    mut observation: ObservationHead,
    mut diagnostics: PathDiagnostics,
    max_iterations: usize,
    retain_trace: bool,
    solver: &dyn SmtSolver,
    effects: &mut Vec<BuiltinEffect>,
    observe: &mut impl FnMut(&BuiltinEffect),
    incomplete: &mut Vec<IncompleteSearch>,
    observation_log: &mut ObservationLog,
    observation_options: Option<&ObservationOptions>,
    start: Option<&mut Vec<DeferredStartStop>>,
) -> Result<Option<SearchState>, StopCause> {
    let mut held = None;
    let holds = start.is_some();
    // Whether the simplified constraints are false is the externalisation's last test: it
    // decides whether the state is reported at all, so what it notes (a reading under which the
    // constraints hold or fail, kk:t407-overload-uncovered's `overload-equal` at a remainder's
    // negated condition) is on the reported entry's path, as the simplification's is.
    let ((simplified, refuted), emitted) = crate::path_facts::collect_with_diagnostics(|| {
        let simplified = simplify_result_pattern_holding(
            definition,
            &state.pattern,
            max_iterations,
            solver,
            state.depth,
            &mut RetainedTrace::new(&mut state.trace, retain_trace),
            Some(&mut observation),
            observation_log,
            observation_options,
            holds.then_some(&mut held),
        );
        let refuted = matches!(
            &simplified,
            Ok(Ok(simplified))
                if predicates_truth(&simplified.pattern.constraints) == Truth::False
        );
        (simplified, refuted)
    });
    diagnostics.extend(&emitted);
    if let (Some(points), Some(deferred)) = (held, start) {
        deferred.push(DeferredStartStop {
            term: state.pattern.term.clone(),
            definedness: Vec::new(),
            carried: state.pattern.constraints.clone(),
        });
        diagnostics.extend(&[BackendDiagnostic::WithdrawnStartStop { points }]);
    }
    match simplified {
        Ok(Ok(simplified)) if refuted => {
            record_effects(effects, simplified.effects, observe);
            Ok(None)
        }
        Ok(Ok(simplified)) => {
            record_effects(effects, simplified.effects, observe);
            state.pattern = simplified.pattern;
            Ok(Some(materialize_search_state(
                state,
                observation,
                &diagnostics,
                observation_log,
            )))
        }
        Ok(Err(error)) => {
            incomplete.push(IncompleteSearch::Simplification {
                state: materialize_search_state(state, observation, &diagnostics, observation_log),
                error,
            });
            Ok(None)
        }
        Err(stop) => {
            let cause = stop.into_cause();
            incomplete.push(IncompleteSearch::Stopped {
                state: materialize_search_state(state, observation, &diagnostics, observation_log),
                cause: cause.clone(),
            });
            Err(cause)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn next_search_work_state(
    definition: &BackendDefinition,
    depth: u64,
    mut trace: PathTrace,
    retain_trace: bool,
    observation: ObservationHead,
    mut diagnostics: PathDiagnostics,
    written: Vec<Arc<crate::end_writer::WrittenCondition>>,
    owed: Option<crate::rewrite::OwedCount>,
    applied: AppliedRule,
    observation_log: &mut ObservationLog,
    observation_options: Option<&ObservationOptions>,
) -> SearchWorkState {
    diagnostics.extend(&applied.diagnostics);
    let owed = OwedState::after_step(owed, &applied);
    let mut observation = observation;
    for simplification in &applied.remainder_simplifications {
        observation = observation_log.append_simplification(
            observation,
            definition,
            simplification.before.clone(),
            &simplification.after,
            &simplification.applied_rules,
            &simplification.effects,
            observation_options,
        );
    }
    let observation = observation_log.append_applied(observation, &applied, observation_options);
    let rule = Some(applied.observing_rule());
    let normalization = applied.normalized.0.clone();
    let state = next_state(
        depth,
        &mut RetainedTrace::new(&mut trace, retain_trace),
        written,
        applied,
    );
    SearchWorkState {
        state,
        trace,
        observation,
        diagnostics,
        kind: QueuedStateKind::Rewritable,
        rule,
        normalization,
        owed,
        parent: None,
    }
}

/// The phases of the normalization `normalization`, the one the step that produced a state did
/// of it (`AppliedRule::normalized`), that the state's own normalization in a search takes
/// instead of doing them again: the step's work stands for the state's where it ran on the input
/// the state's would (`SuccessorNormalization::search_phases`), as an execution's successor
/// takes it (`Producer::normalization`). Its diagnostics are the state's, emitted once, by the
/// step, as an execution's successor's are; so is a contradicted claim it observed, under the
/// rule that produced the state (the step's normalization is that rule's work, as the state's
/// is). `None` where the step did none, or one of another pattern.
fn step_phases(
    normalization: Option<&SuccessorNormalization>,
    pattern: &Pattern,
    definition: &BackendDefinition,
) -> Option<SearchPhases> {
    normalization?.search_phases(pattern, definition.sort_graph())
}

/// The constraint phase of `phases`, in the form a search's own constraint simplification
/// returns it, leaving its term phase.
fn step_constraint_phase(
    phases: &mut SearchPhases,
) -> (
    Stoppable<Result<Vec<Predicate>, SimplificationError>>,
    Vec<BackendDiagnostic>,
) {
    (
        Ok(Ok(std::mem::take(&mut phases.constraints))),
        std::mem::take(&mut phases.constraint_diagnostics),
    )
}

/// Whether `constraints`, a state's normalized constraints, are false, so that the state
/// denotes no state, with the diagnostics of the test.
///
/// The test is the last part of the state's normalization: it decides whether the normal form
/// the phases gave has an instance, which the phases' simplification may leave to it (an
/// equality of two applications that the simplifier keeps and the apartness walk refutes). So
/// it runs in a phase of its own, on the state's path and as the work of the rule that produced
/// the state, from the normalization's start on ([`crate::path_facts::observed_from`]), as the
/// term phase does. What it notes is a fact of that path: a reading it takes
/// (kk:t407-overload-uncovered's `overload-equal`, under which two applications of one overload
/// member at apart arguments share no element) is what the state's having an instance, or
/// none, rests on. Where it refutes the state, the state ends there and the run record keeps the
/// reading, as it keeps one the constraint phase took to refute it; a remainder that holds the
/// negated condition reads it again in its own normalization.
fn constraints_false(
    constraints: &[Predicate],
    normalization: crate::path_facts::Marker,
    rule: &Option<crate::path_facts::ObservingRule>,
) -> (bool, Vec<BackendDiagnostic>) {
    crate::path_facts::collect_with_diagnostics(|| {
        crate::path_facts::observed_from(
            normalization,
            || rule.clone(),
            || predicates_truth(constraints) == Truth::False,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn remaining_search_work_state(
    definition: &BackendDefinition,
    depth: u64,
    mut trace: PathTrace,
    retain_trace: bool,
    observation: ObservationHead,
    mut diagnostics: PathDiagnostics,
    written: Vec<Arc<crate::end_writer::WrittenCondition>>,
    owed: Option<crate::rewrite::OwedCount>,
    before: Pattern,
    remainder: RemainderBranch,
    observation_log: &mut ObservationLog,
    observation_options: Option<&ObservationOptions>,
) -> SearchWorkState {
    diagnostics.extend(&remainder.diagnostics);
    let (observation, kind) = replay_search_remainder(
        definition,
        observation,
        before,
        &remainder,
        observation_log,
        observation_options,
    );
    let state = remaining_state(
        depth,
        &mut RetainedTrace::new(&mut trace, retain_trace),
        written,
        remainder,
    );
    SearchWorkState {
        state,
        trace,
        observation,
        diagnostics,
        kind,
        rule: None,
        normalization: None,
        owed: OwedState::remainder(owed),
        parent: None,
    }
}

/// A path's trace that takes the entries appended to it only when the search retains traces
/// (`SearchOptions::retain_trace`); otherwise it drops them unread, so a search whose caller reads
/// no trace stores none.
struct RetainedTrace<'t, T> {
    trace: &'t mut T,
    retain: bool,
}

impl<'t, T> RetainedTrace<'t, T> {
    const fn new(trace: &'t mut T, retain: bool) -> Self {
        Self { trace, retain }
    }
}

impl<T: Extend<TraceEntry>> Extend<TraceEntry> for RetainedTrace<'_, T> {
    fn extend<I: IntoIterator<Item = TraceEntry>>(&mut self, entries: I) {
        if self.retain {
            self.trace.extend(entries);
        }
    }
}

/// `state`, whose own `trace` is empty while it is queued, with `trace`, its path's trace,
/// materialised as its entries, oldest first: every state the configuration search reports
/// leaves it through here.
fn with_trace(mut state: SearchState, trace: PathTrace) -> SearchState {
    debug_assert!(state.trace.is_empty());
    state.trace = trace.into_vec();
    state
}

/// Search for one witness per distinct acyclic semantic path.
///
/// Unlike [`search_graph`], this modality does not deduplicate converging result patterns.
/// `max_results` therefore counts witnesses rather than unique states.
pub fn search_paths(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
) -> PathSearchResult {
    search_paths_with_solver(definition, initial, options, &NoSolver)
}

/// Search for acyclic path witnesses using the supplied SMT solver.
pub fn search_paths_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> PathSearchResult {
    search_paths_using(definition, initial, options, solver, None)
}

/// Search for observed acyclic path witnesses.
pub fn search_paths_observed(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    observation: &ObservationOptions,
) -> PathSearchResult {
    search_paths_observed_with_solver(definition, initial, options, &NoSolver, observation)
}

/// Search for observed acyclic path witnesses using the supplied SMT solver.
pub fn search_paths_observed_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: &ObservationOptions,
) -> PathSearchResult {
    search_paths_using(definition, initial, options, solver, Some(observation))
}

fn search_paths_using(
    definition: &BackendDefinition,
    initial: Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
) -> PathSearchResult {
    let _evaluation = EvaluationScope::enter(options.evaluation);
    let _readings = crate::open_point::ReadingScope::enter_named(
        options.reading_mode,
        options.named_readings.clone(),
    );
    let (mut result, facts) = crate::path_facts::run(|| {
        search_paths_collecting(
            definition,
            initial,
            RequestNames::default(),
            options,
            solver,
            observation,
            |_| false,
        )
    });
    result.implementation_chosen_values = chosen_values(&facts);
    let record = run_record(definition, &facts);
    result.contradicted_claims = record.contradicted_claims;
    result.allowance_refusals = record.allowance_refusals;
    result.unsupported_hooks = record.unsupported_hooks;
    result.short_circuit_readings = record.short_circuit_readings;
    result.readings = record.readings;
    result
}

fn search_paths_collecting(
    definition: &BackendDefinition,
    initial: Pattern,
    request: RequestNames,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
    mut pattern_bound_reached: impl FnMut(&PathWitness) -> bool,
) -> PathSearchResult {
    let _span = measure::algorithm_span(Algorithm::BackendSearchPaths);
    let mut observation_log = ObservationLog::default();
    let mut witnesses = Vec::new();
    let mut effects = Vec::new();
    let mut incomplete = Vec::new();
    // One request: every name the search mints is apart from every variable of the initial
    // pattern and of the target it matches it against.
    let mut fresh_counter = {
        let mut names = RequestNames::of(&[&initial]);
        names.extend(&request);
        names.extend(&options.request_names);
        FreshCounter::for_request_names(names)
    };

    // The state keys this search has met, numbered: a path's `visited` holds the numbers.
    let mut state_keys = StateKeyIds::default();
    let request_readings = request_literal_readings(definition, &options);
    let mut initial = PathSearchState {
        state: SearchState {
            pattern: initial,
            depth: 0,
            trace: Vec::new(),
            branch: Vec::new(),
            observations: Vec::new(),
            diagnostics: Vec::new(),
            written: Vec::new(),
        },
        trace: PathTrace::default(),
        id: PathIds::default(),
        visited: VisitedStates::default(),
        observation: None,
        diagnostics: PathDiagnostics::new_request(),
        kind: QueuedStateKind::Rewritable,
        rule: None,
        normalization: None,
        owed: OwedState::default(),
    };
    let mut pending = VecDeque::with_capacity(1);
    // `pending` holds the initial path unless its state has a surviving macro or alias symbol,
    // or, in a strict search, an out-of-range literal or a start whose content rests on a
    // reading, in which case `incomplete` reports it.
    if let Ok(request_readings) = &request_readings {
        initial.diagnostics.extend(request_readings);
    }
    if let Err(point) = request_readings {
        incomplete.push(open_initial_state(
            initial.materialize_state(&observation_log),
            point,
        ));
    } else if let Some(symbol) = initial.state.pattern.macro_or_alias_symbol() {
        incomplete.push(IncompleteSearch::Indeterminate {
            state: initial.materialize_state(&observation_log),
            reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
        });
    } else {
        pending.push_back(initial);
    }

    // A zero breadth bound is exceeded by the initial path; a zero result bound stops before it,
    // leaving it unexplored.
    if options.max_breadth == Some(0)
        && let Some(exceeded) =
            breadth_exceeded(&mut pending, &mut incomplete, options.max_breadth, |path| {
                path.materialize_unexplored(definition, &observation_log)
            })
    {
        return PathSearchResult {
            witnesses,
            effects,
            incomplete,
            end: SearchEnd::BreadthBound(exceeded),
            initial_bottom: false,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            readings: Vec::new(),
        };
    }
    if options.max_results == Some(0) {
        return PathSearchResult {
            witnesses,
            effects,
            incomplete,
            end: remaining(&pending, || false).result_bound(Truncation::UnexploredWork),
            initial_bottom: false,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            readings: Vec::new(),
        };
    }

    // Whether the one initial state was found to have no instance before any step.
    let mut initial_bottom = false;
    // Invariant: a queued path's `visited` is exactly its own patterns, so paths stay simple.
    let end = loop {
        let mut path = match pop_or_exhausted(&mut pending) {
            Ok(path) => path,
            Err(exhausted) => break SearchEnd::Exhausted(exhausted),
        };
        measure::bump(Counter::SearchStatesVisited);
        // Publish a stop of the path's exploration as its `Stopped` entry; the search ends when
        // the stop ends every remaining path ([`stop_ends_search`]). Never falls through.
        macro_rules! publish_stop {
            ($stop:expr) => {{
                let cause = Stop::into_cause($stop);
                incomplete.push(IncompleteSearch::Stopped {
                    state: path.materialize_state(&observation_log),
                    cause: cause.clone(),
                });
                if stop_ends_search(&cause) {
                    break SearchEnd::Stopped(cause);
                }
                continue;
            }};
        }
        if let Err(stop) = stop::check() {
            publish_stop!(stop);
        }
        let is_rewritable = matches!(path.kind, QueuedStateKind::Rewritable);
        if let Some(symbol) = path.state.pattern.macro_or_alias_symbol() {
            incomplete.push(IncompleteSearch::Indeterminate {
                state: path.materialize_state(&observation_log),
                reason: IndeterminateReason::SurvivingMacroOrAlias { symbol },
            });
            continue;
        }
        // The path's own simplification of this state is on the path: every witness, incomplete
        // entry and extension derived from it carries it. It is the work of the rule that
        // produced the state, as in the state-set search.
        let rule = path.rule.clone();
        // One normalization in two phases: what a record the term phase observes rests on is
        // asked from the constraints' phase on (`crate::path_facts::observed_from`). The step's
        // normalization of the state stands for it where it can, as in the state-set search;
        // the phases the path runs itself have their stops polled, as there (`polled_phase`).
        let mut phases = step_phases(
            path.normalization.take().as_deref(),
            &path.state.pattern,
            definition,
        );
        let normalization = crate::path_facts::marker();
        let (simplified_constraints, emitted) = match phases.as_mut() {
            Some(phases) => step_constraint_phase(phases),
            None => crate::path_facts::collect_with_diagnostics(|| {
                crate::path_facts::observed_by(
                    || rule.clone(),
                    || {
                        polled_phase(
                            &path.state.pattern.term,
                            || {
                                simplify_predicates_with_solver(
                                    definition,
                                    &path.state.pattern.constraints,
                                    &[],
                                    SimplificationOptions::keep_partial(
                                        options.max_simplification_iterations,
                                    ),
                                    solver,
                                )
                            },
                            |constraints| predicates_truth(constraints) == Truth::False,
                        )
                    },
                )
            }),
        };
        path.diagnostics.extend(&emitted);
        match simplified_constraints {
            Ok(Ok(constraints)) => path.state.pattern.constraints = constraints,
            Ok(Err(error)) => {
                incomplete.push(IncompleteSearch::Simplification {
                    state: path.materialize_state(&observation_log),
                    error,
                });
                continue;
            }
            Err(stop) => publish_stop!(stop),
        }
        let pattern_before_simplification = path.state.pattern.clone();
        let (simplified_term, emitted) = match phases.and_then(|phases| phases.term) {
            Some((simplified, emitted)) => (Ok(Ok(simplified)), emitted),
            None => crate::path_facts::collect_with_diagnostics(|| {
                crate::path_facts::observed_from(
                    normalization,
                    || rule.clone(),
                    || {
                        polled_phase(
                            &path.state.pattern.term,
                            || {
                                let simplified = simplify_with_solver(
                                    definition,
                                    &path.state.pattern.term,
                                    &path.state.pattern.constraints,
                                    SimplificationOptions::keep_partial(
                                        options.max_simplification_iterations,
                                    ),
                                    solver,
                                );
                                // A successor's term is the result term its step built.
                                if let Ok(Ok(simplified)) = &simplified {
                                    note_undefined_result(
                                        &path.state.pattern.term,
                                        &path.state.pattern.constraints,
                                        simplified,
                                    );
                                }
                                simplified
                            },
                            conjoins_bottom,
                        )
                    },
                )
            }),
        };
        path.diagnostics.extend(&emitted);
        match simplified_term {
            Ok(Ok(simplified)) => {
                let simplified = simplified.into_parts();
                path.state.pattern.term = simplified.term;
                path.state.pattern.constraints.extend(simplified.conditions);
                path.observation = observation_log.append_simplification(
                    path.observation,
                    definition,
                    pattern_before_simplification,
                    &path.state.pattern,
                    &simplified.applied_rules,
                    &simplified.effects,
                    observation,
                );
                effects.extend(simplified.effects.iter().cloned());
                let depth = path.state.depth;
                path.trace
                    .extend(
                        simplified
                            .applied_rules
                            .into_iter()
                            .map(|unique_id| TraceEntry {
                                depth,
                                kind: TraceKind::Simplification,
                                label: None,
                                unique_id,
                            }),
                    );
            }
            Ok(Err(error)) => {
                incomplete.push(IncompleteSearch::Simplification {
                    state: path.materialize_state(&observation_log),
                    error,
                });
                continue;
            }
            Err(stop) => publish_stop!(stop),
        }

        // A path ends at a state with no instance: one whose constraints are false, or an
        // initial state whose own definedness is refuted. The test ends the state's
        // normalization and is on its path ([`constraints_false`]).
        let (refuted, emitted) =
            constraints_false(&path.state.pattern.constraints, normalization, &rule);
        path.diagnostics.extend(&emitted);
        if refuted {
            if path.state.depth == 0 && is_rewritable {
                initial_bottom = true;
            }
            continue;
        }
        // A state the caller's watch holds of ends its path here, neither a witness nor a state
        // to extend: the caller refuses the run (`rewrite::state_watch`).
        if crate::rewrite::state_watch::holds(&path.state.pattern) {
            continue;
        }
        // The state's normalization settled its term: what it owes is read beside it.
        let owed =
            std::mem::take(&mut path.owed).settle(definition, rule.as_ref(), &path.state.pattern);
        path.owed = OwedState::remainder(owed);
        let defined_where = match initial_state_definedness(
            definition,
            &path.state,
            is_rewritable,
            options.max_simplification_iterations,
            solver,
            &mut path.diagnostics,
            // follow-up: a path search raises its start stops; deferring them needs its own
            // end check over its witnesses.
            None,
        ) {
            Ok(Ok(None)) => {
                initial_bottom = true;
                continue;
            }
            Ok(Ok(Some(defined_where))) => defined_where,
            Ok(Err(error)) => {
                incomplete.push(IncompleteSearch::Simplification {
                    state: path.materialize_state(&observation_log),
                    error,
                });
                continue;
            }
            Err(stop) => publish_stop!(stop),
        };
        // A path that reaches a state it already visited, up to the names of the variables the
        // request did not name, is a cycle: the state's continuations are those of the earlier
        // visit, renamed.
        let key = state_keys.id((
            fresh_counter.request().state_key(&path.state.pattern),
            is_rewritable,
        ));
        if !path.visited.insert(key) {
            continue;
        }

        let at_depth_bound = path.state.depth >= options.max_depth;
        // A state the bound cuts before its step carries the obligations its start's definedness
        // left open, as in the graph search's loop ([`search_graph_collecting`]).
        if at_depth_bound && !defined_where.is_empty() {
            path.state.pattern = restricted_to(&path.state.pattern, &defined_where);
        }
        // A witness only the depth bound selects claims what its depth-bound entry claims.
        let by_bound = !selects_reachable_state(options.search_type, path.state.depth)
            && options.search_type == SearchType::Final
            && at_depth_bound;
        let is_result = selects_reachable_state(options.search_type, path.state.depth) || by_bound;
        let retention = is_result.then(|| {
            retain_witness(
                definition,
                &mut witnesses,
                &path,
                by_bound,
                &options,
                solver,
                &mut effects,
                &mut incomplete,
                &mut observation_log,
                observation,
                &mut pattern_bound_reached,
            )
        });
        match retention {
            Some(WitnessRetention::Further(further)) => {
                break SearchEnd::ResultBound(Truncation::FurtherResult(further));
            }
            Some(WitnessRetention::Stopped(cause)) if stop_ends_search(&cause) => {
                break SearchEnd::Stopped(cause);
            }
            // The path's witness is not known, but its extensions can still be explored.
            Some(WitnessRetention::Stopped(_)) => {}
            // The unexplored work after the collector's bound may hold no further result; see
            // `Truncation`.
            Some(WitnessRetention::PatternBound) => {
                let may_expand = || {
                    options.search_type != SearchType::Final
                        && state_may_expand(
                            definition,
                            &path.state,
                            is_rewritable,
                            &options,
                            &mut fresh_counter,
                            solver,
                        )
                };
                match remaining(&pending, may_expand) {
                    Remaining::Unexplored(unexplored) => {
                        break SearchEnd::ResultBound(Truncation::UnexploredWork(unexplored));
                    }
                    // The path continues through the loop body; the loop head observes the
                    // empty frontier.
                    Remaining::Exhausted(_) => {}
                }
            }
            // The witness's open claim is reported; the path's extensions can still be explored.
            Some(WitnessRetention::Continue | WitnessRetention::Open) | None => {}
        }
        if options.search_type == SearchType::One && path.state.depth == 1 {
            continue;
        }
        if at_depth_bound {
            let owed = path.owed.owed.clone();
            incomplete.push(depth_bound_entry(
                path.materialize_state(&observation_log),
                owed.as_ref(),
            ));
            continue;
        }

        let (rewrite, step_diagnostics, step_facts) = step_search_state(
            definition,
            &path.state.pattern,
            &defined_where,
            path.kind.clone(),
            &mut fresh_counter,
            &options,
            solver,
        );
        path.diagnostics.extend(&step_facts);
        // A stopped step has no successor set: the path's entry carries the step's work.
        let rewrite = match rewrite {
            Ok(rewrite) => rewrite,
            Err(stop) => {
                path.diagnostics.extend(&step_diagnostics);
                publish_stop!(stop);
            }
        };
        if halts(&rewrite) {
            path.diagnostics.extend(&step_diagnostics);
        }
        match rewrite {
            RewriteResult::Stuck(pattern) => {
                path.state.pattern = pattern;
                let retention = (options.search_type == SearchType::Final).then(|| {
                    retain_witness(
                        definition,
                        &mut witnesses,
                        &path,
                        false,
                        &options,
                        solver,
                        &mut effects,
                        &mut incomplete,
                        &mut observation_log,
                        observation,
                        &mut pattern_bound_reached,
                    )
                });
                match retention {
                    Some(WitnessRetention::Further(further)) => {
                        break SearchEnd::ResultBound(Truncation::FurtherResult(further));
                    }
                    Some(WitnessRetention::Stopped(cause)) if stop_ends_search(&cause) => {
                        break SearchEnd::Stopped(cause);
                    }
                    Some(WitnessRetention::Stopped(_)) => {}
                    // A stuck state has no successor: only the frontier can remain.
                    Some(WitnessRetention::PatternBound) => match remaining(&pending, || false) {
                        Remaining::Unexplored(unexplored) => {
                            break SearchEnd::ResultBound(Truncation::UnexploredWork(unexplored));
                        }
                        Remaining::Exhausted(_) => {}
                    },
                    Some(WitnessRetention::Continue | WitnessRetention::Open) | None => {}
                }
            }
            RewriteResult::Trivial(_, _) | RewriteResult::Vacuous(_) => {}
            RewriteResult::Indeterminate { pattern, reason } => {
                path.state.pattern = pattern;
                incomplete.push(IncompleteSearch::Indeterminate {
                    state: path.materialize_state(&observation_log),
                    reason,
                });
            }
            RewriteResult::Simplification { pattern, error } => {
                path.state.pattern = pattern;
                incomplete.push(IncompleteSearch::Simplification {
                    state: path.materialize_state(&observation_log),
                    error,
                });
            }
            RewriteResult::Finished(applied) => {
                effects.extend(
                    applied
                        .remainder_simplifications
                        .iter()
                        .flat_map(|simplification| simplification.effects.iter().cloned()),
                );
                effects.extend(applied.effects.iter().cloned());
                pending.push_back(next_path_state(
                    definition,
                    path,
                    applied,
                    &mut observation_log,
                    observation,
                ));
                if let Some(exceeded) =
                    breadth_exceeded(&mut pending, &mut incomplete, options.max_breadth, |path| {
                        path.materialize_unexplored(definition, &observation_log)
                    })
                {
                    break SearchEnd::BreadthBound(exceeded);
                }
            }
            RewriteResult::Branch {
                branches,
                remainder,
                ..
            } => {
                for applied in branches {
                    effects.extend(
                        applied
                            .remainder_simplifications
                            .iter()
                            .flat_map(|simplification| simplification.effects.iter().cloned()),
                    );
                    effects.extend(applied.effects.iter().cloned());
                    pending.push_back(next_path_state(
                        definition,
                        path.clone(),
                        applied,
                        &mut observation_log,
                        observation,
                    ));
                }
                if let Some(remainder) = remainder {
                    effects.extend(remainder.effects.iter().cloned());
                    let remaining = remaining_path_state(
                        definition,
                        path,
                        remainder,
                        &mut observation_log,
                        observation,
                    );
                    pending.push_back(remaining);
                }
                if let Some(exceeded) =
                    breadth_exceeded(&mut pending, &mut incomplete, options.max_breadth, |path| {
                        path.materialize_unexplored(definition, &observation_log)
                    })
                {
                    break SearchEnd::BreadthBound(exceeded);
                }
            }
        }
    };

    PathSearchResult {
        witnesses,
        effects,
        incomplete,
        end,
        initial_bottom,
        implementation_chosen_values: Vec::new(),
        contradicted_claims: Vec::new(),
        allowance_refusals: Vec::new(),
        unsupported_hooks: Vec::new(),
        short_circuit_readings: Vec::new(),
        readings: Vec::new(),
    }
}

#[derive(Clone)]
struct PathSearchState {
    /// The path's last state; its own `trace` stays empty while the path is queued.
    state: SearchState,
    /// The path's trace, shared with the paths it forked from.
    trace: PathTrace,
    /// The path's transition identities, shared with the paths it forked from.
    id: PathIds,
    /// The `RequestNames::state_key` of every state on the path, with its rewritability, as
    /// numbered by the search's [`StateKeyIds`].
    visited: VisitedStates,
    observation: ObservationHead,
    /// The diagnostics of this path so far, shared with the paths that extend it.
    diagnostics: PathDiagnostics,
    kind: QueuedStateKind,
    /// The rule whose step produced this state, as for `SearchWorkState::rule`.
    rule: Option<crate::path_facts::ObservingRule>,
    /// The step's normalization of this state, as for `SearchWorkState::normalization`.
    normalization: Option<Arc<SuccessorNormalization>>,
    /// What the path's state owes, as for `SearchWorkState::owed`.
    owed: OwedState,
}

impl PathSearchState {
    /// [`Self::materialize_state`] with the count its path owes ([`unexplored_owed`]), for a
    /// breadth bound's entry.
    fn materialize_unexplored(
        mut self,
        definition: &BackendDefinition,
        observation_log: &ObservationLog,
    ) -> (SearchState, Option<crate::rewrite::OwedCount>) {
        let owed = unexplored_owed(
            definition,
            std::mem::take(&mut self.owed),
            self.rule.as_ref(),
            &self.state.pattern,
        );
        (self.materialize_state(observation_log), owed)
    }

    fn materialize_state(self, observation_log: &ObservationLog) -> SearchState {
        materialize_search_state(
            with_trace(self.state, self.trace),
            self.observation,
            &self.diagnostics,
            observation_log,
        )
    }
}

fn next_path_state(
    definition: &BackendDefinition,
    mut path: PathSearchState,
    applied: AppliedRule,
    observation_log: &mut ObservationLog,
    observation_options: Option<&ObservationOptions>,
) -> PathSearchState {
    path.diagnostics.extend(&applied.diagnostics);
    path.id.push(TransitionId {
        rule: applied.unique_id.clone(),
        target: PatternDigest::of(&applied.pattern),
    });
    for simplification in &applied.remainder_simplifications {
        path.observation = observation_log.append_simplification(
            path.observation,
            definition,
            simplification.before.clone(),
            &simplification.after,
            &simplification.applied_rules,
            &simplification.effects,
            observation_options,
        );
    }
    path.observation =
        observation_log.append_applied(path.observation, &applied, observation_options);
    path.rule = Some(applied.observing_rule());
    path.normalization = applied.normalized.0.clone();
    path.owed = OwedState::after_step(path.owed.owed.take(), &applied);
    let written = std::mem::take(&mut path.state.written);
    path.state = next_state(path.state.depth, &mut path.trace, written, applied);
    path.kind = QueuedStateKind::Rewritable;
    path
}

fn remaining_path_state(
    definition: &BackendDefinition,
    mut path: PathSearchState,
    remainder: RemainderBranch,
    observation_log: &mut ObservationLog,
    observation_options: Option<&ObservationOptions>,
) -> PathSearchState {
    path.diagnostics.extend(&remainder.diagnostics);
    path.id.push(TransitionId {
        rule: format!("remainder:{}", remainder.rule_ids.join(",")),
        target: PatternDigest::of(&remainder.pattern),
    });
    let (observation, kind) = replay_search_remainder(
        definition,
        path.observation,
        path.state.pattern.clone(),
        &remainder,
        observation_log,
        observation_options,
    );
    path.observation = observation;
    let written = std::mem::take(&mut path.state.written);
    path.state = remaining_state(path.state.depth, &mut path.trace, written, remainder);
    path.kind = kind;
    path.rule = None;
    path.normalization = None;
    path.owed = OwedState::remainder(path.owed.owed.take());
    path
}

/// The state keys a path search has met, each numbered in the order it was first met: two keys
/// have the same number exactly when they are equal.
#[derive(Default)]
struct StateKeyIds(rustc_hash::FxHashMap<(Pattern, bool), u32>);

impl StateKeyIds {
    fn id(&mut self, key: (Pattern, bool)) -> u32 {
        let next = u32::try_from(self.0.len()).expect("a search meets fewer than 2^32 states");
        *self.0.entry(key).or_insert(next)
    }
}

/// The numbered state keys of one path's states. Paths that forked from one another share the
/// set until one of them adds a key, which copies it for that path alone, so a fork costs a
/// handle, a lookup and an addition to an unshared set are constant time, and a path's first
/// addition after a fork copies its numbers once.
#[derive(Clone, Default)]
struct VisitedStates(Rc<rustc_hash::FxHashSet<u32>>);

impl VisitedStates {
    /// Adds `key` to the path's states; whether it was not among them.
    fn insert(&mut self, key: u32) -> bool {
        !self.0.contains(&key) && Rc::make_mut(&mut self.0).insert(key)
    }
}

/// One path's transition identities, oldest first, as a persistent list whose nodes point at their
/// predecessor: a fork clones a handle to the newest node, and an identity appended by one path
/// is seen by that path only.
#[derive(Clone, Default)]
struct PathIds {
    newest: Option<Rc<PathIdNode>>,
    len: usize,
}

struct PathIdNode {
    id: TransitionId,
    parent: Option<Rc<PathIdNode>>,
}

impl PathIds {
    fn push(&mut self, id: TransitionId) {
        self.newest = Some(Rc::new(PathIdNode {
            id,
            parent: self.newest.take(),
        }));
        self.len += 1;
    }

    /// The path's identities, oldest first.
    fn to_vec(&self) -> Vec<TransitionId> {
        let mut ids = Vec::with_capacity(self.len);
        let mut node = self.newest.as_deref();
        while let Some(current) = node {
            ids.push(current.id.clone());
            node = current.parent.as_deref();
        }
        ids.reverse();
        ids
    }
}

impl Drop for PathIdNode {
    /// Unlink a long unshared list iteratively rather than by recursive drops.
    fn drop(&mut self) {
        let mut parent = self.parent.take();
        while let Some(node) = parent {
            match Rc::try_unwrap(node) {
                Ok(mut node) => parent = node.parent.take(),
                Err(_) => break,
            }
        }
    }
}

/// Search the selected execution states for instances of `target`.
pub fn search_pattern(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
) -> PatternSearchResult {
    search_pattern_with_solver(definition, initial, target, options, &NoSolver)
}

pub fn search_pattern_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> PatternSearchResult {
    search_pattern_using(definition, vec![initial], target, options, solver, None)
}

pub fn search_pattern_disjunction_with_solver(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> PatternSearchResult {
    search_pattern_using(definition, initial, target, options, solver, None)
}

/// Search selected states for a pattern with structured transition observation enabled.
pub fn search_pattern_observed(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    observation: &ObservationOptions,
) -> PatternSearchResult {
    search_pattern_observed_with_solver(
        definition,
        initial,
        target,
        options,
        &NoSolver,
        observation,
    )
}

/// Search selected states for a pattern with observation and the supplied SMT solver.
pub fn search_pattern_observed_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: &ObservationOptions,
) -> PatternSearchResult {
    search_pattern_using(
        definition,
        vec![initial],
        target,
        options,
        solver,
        Some(observation),
    )
}

/// `--bound` promises at most N results, selected from this engine's own BFS
/// match list. Structural ordering is applied only when the CLI externalizes those selected
/// results, so truncation remains a subset of the unbounded BFS list.
/// See docs/compatibility.md#search-results.
fn search_pattern_using(
    definition: &BackendDefinition,
    initial: Vec<Pattern>,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
) -> PatternSearchResult {
    let _evaluation = EvaluationScope::enter(options.evaluation);
    let _readings = crate::open_point::ReadingScope::enter_named(
        options.reading_mode,
        options.named_readings.clone(),
    );
    let _span = measure::algorithm_span(Algorithm::BackendSearchPatterns);
    let requested_bound = options.max_results;
    // A zero result bound stops before the first initial state, leaving every one unexplored.
    if requested_bound == Some(0) {
        return PatternSearchResult {
            matches: Vec::new(),
            effects: Vec::new(),
            incomplete: Vec::new(),
            end: remaining(initial.as_slice(), || false).result_bound(|unexplored| unexplored),
            initial_bottom: false,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            readings: Vec::new(),
        };
    }
    let graph_options = SearchOptions {
        max_results: None,
        ..options.clone()
    };
    let mut matches = Vec::new();
    // For each match of `matches`, the indices in the graph's `states` of the results it holds
    // the path of: its own, and those of the matches dropped as the same solution.
    let mut held: Vec<Vec<usize>> = Vec::new();
    // The `RequestNames::solution_key` of every match in `matches`, over the names of the
    // request: the initial patterns' and the target's, with its index there.
    let mut retained = HashMap::new();
    // The index in the graph's `states` of the next result offered: the collector sees each
    // result as it is retained, once.
    let mut next_result = 0;
    let request = {
        let mut names = RequestNames::of(&[target]);
        names.extend(&RequestNames::of(&initial.iter().collect::<Vec<_>>()));
        names.extend(&options.request_names);
        names
    };
    let mut match_incomplete = Vec::new();
    let output_variables = pattern_variables(target);
    let mut collect_match = |state: &SearchState| {
        let result_index = next_result;
        next_result += 1;
        let (found, diagnostics) = match_search_result(
            definition,
            target,
            &state.pattern,
            &output_variables,
            &options,
            solver,
        );
        let found = match found {
            Ok(found) => found,
            // The next state's poll ends the search when the stop ends every remaining state.
            Err(stop) => {
                match_incomplete.push(IncompleteSearch::Stopped {
                    state: undecided_match_state(state.clone(), &diagnostics),
                    cause: stop.into_cause(),
                });
                return false;
            }
        };

        // A way left undecided leaves the state's matches incomplete, not the decided ways
        // unmatched: each of those is a solution by itself.
        if let Some(error) = found.undecided {
            match_incomplete.push(pattern_match_incomplete(
                undecided_match_state(state.clone(), &diagnostics),
                error,
            ));
        }
        // Each way the state matches is a solution of its own; the match's diagnostics concern
        // every one of them.
        found.matches.into_iter().any(|found| {
            let (bound_reached, index) = retain_pattern_match(
                &mut matches,
                &mut retained,
                &request,
                SearchMatch {
                    substitution: found.substitution,
                    constraints: found.constraints,
                    state: state.clone(),
                    diagnostics: diagnostics.clone(),
                },
                requested_bound,
            );
            if index == held.len() {
                held.push(Vec::new());
            }
            if !held[index].contains(&result_index) {
                held[index].push(result_index);
            }
            bound_reached
        })
    };
    let (graph, facts) = crate::path_facts::run(|| {
        search_graph_collecting(
            definition,
            initial,
            request.clone(),
            graph_options,
            solver,
            observation,
            |_| {},
            &mut collect_match,
            // follow-up: a pattern search raises its start stops; its matches are collected as
            // they are found, so holding them needs the end check to drop them too.
            None,
        )
    });
    // A result's path facts may grow after its match was taken: a duplicate dropped later for
    // the state kept for it, or a later result dropped as its duplicate, gives the result its
    // facts ([`KeptState`]). Each match takes those of every result it holds.
    for (found, results) in matches.iter_mut().zip(&held) {
        for &result in results {
            union_path_facts(
                &mut found.state.diagnostics,
                &graph.states[result].diagnostics,
            );
        }
    }
    let incomplete = merge_pattern_incomplete(graph.incomplete, match_incomplete);
    let record = run_record(definition, &facts);

    PatternSearchResult {
        matches,
        effects: graph.effects,
        incomplete,
        end: graph.end,
        initial_bottom: graph.initial_bottom,
        implementation_chosen_values: chosen_values(&facts),
        contradicted_claims: record.contradicted_claims,
        allowance_refusals: record.allowance_refusals,
        unsupported_hooks: record.unsupported_hooks,
        short_circuit_readings: record.short_circuit_readings,
        readings: record.readings,
    }
}

/// Search selected states against multiple target patterns in a single shared graph traversal,
/// producing per-target results bit-for-bit equivalent to individual [`search_pattern_with_solver`]
/// calls (with isolated `path_facts` and per-target `UndecidedCounting` counts).
pub fn search_patterns_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    targets: &[Pattern],
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> SearchPatternsOutput {
    search_patterns_with_target_names_and_solver(definition, initial, targets, &[], options, solver)
}

/// Like [`search_patterns_with_solver`], with per-target received variable names
/// (`RequestNames::of_received(&[target_syntax])`) so alias-dropped spellings in each target are
/// respected identically to [`search_pattern_with_solver`].
///
/// `options.request_names` must hold only the initial state's received variable names.
pub fn search_patterns_with_target_names_and_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    targets: &[Pattern],
    target_request_names: &[RequestNames],
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> SearchPatternsOutput {
    let _evaluation = EvaluationScope::enter(options.evaluation);
    let _readings = crate::open_point::ReadingScope::enter_named(
        options.reading_mode,
        options.named_readings.clone(),
    );
    let _span = measure::algorithm_span(Algorithm::BackendSearchPatterns);
    if targets.is_empty() {
        let empty: &[Pattern] = &[];
        return SearchPatternsOutput {
            items: Vec::new(),
            graph_end: remaining(empty, || false).result_bound(|unexplored| unexplored),
        };
    }
    let requested_bound = options.max_results;
    if requested_bound == Some(0) {
        let initial_slice = [initial];
        let end = remaining(initial_slice.as_slice(), || false).result_bound(|unexplored| unexplored);
        let items = targets
            .iter()
            .map(|_| PatternSearchItem {
                result: PatternSearchResult {
                    matches: Vec::new(),
                    effects: Vec::new(),
                    incomplete: Vec::new(),
                    end: end.clone(),
                    initial_bottom: false,
                    implementation_chosen_values: Vec::new(),
                    contradicted_claims: Vec::new(),
                    allowance_refusals: Vec::new(),
                    unsupported_hooks: Vec::new(),
                    short_circuit_readings: Vec::new(),
                    readings: Vec::new(),
                },
                smt_unknowns: 0,
            })
            .collect();
        return SearchPatternsOutput {
            items,
            graph_end: end,
        };
    }

    let initial_names = {
        let mut names = RequestNames::of(&[&initial]);
        names.extend(&options.request_names);
        names
    };

    struct EarlyStopSnapshot {
        end: SearchEnd<UnexploredWork>,
        effects_len: usize,
        incomplete: Vec<IncompleteSearch>,
        graph_unknowns: usize,
    }

    enum TargetStatus {
        Active,
        StoppedEarly(EarlyStopSnapshot),
        BoundExhausted,
    }

    struct TargetState {
        request: RequestNames,
        output_variables: BTreeSet<crate::term::Variable>,
        matches: Vec<SearchMatch>,
        held: Vec<Vec<usize>>,
        retained: HashMap<crate::fresh::SolutionKey, usize>,
        match_incomplete: Vec<IncompleteSearch>,
        branch_facts: crate::path_facts::BranchFacts,
        status: TargetStatus,
    }

    let mut target_states: Vec<TargetState> = targets
        .iter()
        .enumerate()
        .map(|(i, target)| {
            let mut request = RequestNames::of(&[target]);
            request.extend(&initial_names);
            if let Some(extra_received) = target_request_names.get(i) {
                request.extend(extra_received);
            }
            TargetState {
                request,
                output_variables: pattern_variables(target),
                matches: Vec::new(),
                held: Vec::new(),
                retained: HashMap::new(),
                match_incomplete: Vec::new(),
                branch_facts: crate::path_facts::BranchFacts::default(),
                status: TargetStatus::Active,
            }
        })
        .collect();

    let graph_options = SearchOptions {
        max_results: None,
        ..options.clone()
    };
    let graph_solver = crate::smt::UndecidedCounting::new(solver);
    let match_solvers: Vec<_> = (0..targets.len())
        .map(|_| crate::smt::UndecidedCounting::new(solver))
        .collect();
    let mut active_count = targets.len();
    let mut prev_graph_snapshot = crate::path_facts::GraphFactsSnapshot::default();

    let mut collect_matches = |offered: OfferedState<'_>| {
        // Sync newly accumulated graph traversal facts, supports, and established atoms into
        // every still-active target.
        let current_snapshot = crate::path_facts::graph_snapshot();
        for state in &mut target_states {
            if matches!(state.status, TargetStatus::Active) {
                state
                    .branch_facts
                    .sync_from_graph(&prev_graph_snapshot, &current_snapshot);
            }
        }
        prev_graph_snapshot = current_snapshot;

        let mut newly_bound = Vec::new();
        for (i, (target, state)) in targets.iter().zip(target_states.iter_mut()).enumerate() {
            if !matches!(state.status, TargetStatus::Active) {
                continue;
            }
            let ((found, diagnostics), delta) = crate::path_facts::run_isolated_branch(
                state.branch_facts.established(),
                || {
                    match_search_result(
                        definition,
                        target,
                        &offered.state.pattern,
                        &state.output_variables,
                        &options,
                        &match_solvers[i],
                    )
                },
            );
            state.branch_facts.merge_delta(&delta);
            let found = match found {
                Ok(found) => found,
                Err(stop) => {
                    state.match_incomplete.push(IncompleteSearch::Stopped {
                        state: undecided_match_state(offered.state.clone(), &diagnostics),
                        cause: stop.into_cause(),
                    });
                    continue;
                }
            };
            if let Some(error) = found.undecided {
                state.match_incomplete.push(pattern_match_incomplete(
                    undecided_match_state(offered.state.clone(), &diagnostics),
                    error,
                ));
            }
            let bound_reached = found.matches.into_iter().any(|found| {
                let (bound_reached, index) = retain_pattern_match(
                    &mut state.matches,
                    &mut state.retained,
                    &state.request,
                    SearchMatch {
                        substitution: found.substitution,
                        constraints: found.constraints,
                        state: offered.state.clone(),
                        diagnostics: diagnostics.clone(),
                    },
                    requested_bound,
                );
                if index == state.held.len() {
                    state.held.push(Vec::new());
                }
                if !state.held[index].contains(&offered.result_index) {
                    state.held[index].push(offered.result_index);
                }
                bound_reached
            });
            if bound_reached {
                newly_bound.push(i);
            }
        }

        if newly_bound.is_empty() {
            return false;
        }
        active_count -= newly_bound.len();
        if active_count == 0 {
            for i in newly_bound {
                target_states[i].status = TargetStatus::BoundExhausted;
            }
            // All targets have reached their bound: let the shared graph handle PatternBound.
            return true;
        }

        // At least one target remains active: probe whether work remains without mutating
        // `fresh_counter`, `path_facts`, `open_point` stops, `graph_solver`, or the enclosing
        // `OperationRecord`, and attribute any probe facts/unknowns only to `newly_bound`.
        let empty: &[()] = &[];
        let non_empty: &[()] = &[()];
        let mut probe_delta = crate::path_facts::BranchDelta::default();
        let mut probe_unknowns = 0;
        match remaining(
            if offered.pending_is_empty {
                empty
            } else {
                non_empty
            },
            || {
                let outcome = (offered.probe_may_expand)();
                probe_delta = outcome.delta;
                probe_unknowns = outcome.smt_unknowns;
                outcome.may_expand
            },
        ) {
            Remaining::Unexplored(unexplored) => {
                let graph_unknowns = graph_solver.undecided() + probe_unknowns;
                for i in newly_bound {
                    let state = &mut target_states[i];
                    state.branch_facts.merge_delta(&probe_delta);
                    for (found, results) in state.matches.iter_mut().zip(&state.held) {
                        for &result in results {
                            let source = if result == offered.result_index {
                                &offered.state.diagnostics
                            } else {
                                &offered.prior_states[result].diagnostics
                            };
                            union_path_facts(&mut found.state.diagnostics, source);
                        }
                    }
                    state.status = TargetStatus::StoppedEarly(EarlyStopSnapshot {
                        end: SearchEnd::ResultBound(unexplored),
                        effects_len: offered.effects_len,
                        incomplete: offered.incomplete.to_vec(),
                        graph_unknowns,
                    });
                }
            }
            Remaining::Exhausted(_) => {
                for i in newly_bound {
                    target_states[i].status = TargetStatus::BoundExhausted;
                }
            }
        }
        false
    };

    let ((graph, tracking, final_graph_snapshot), _final_graph_facts) =
        crate::path_facts::run(|| {
            let (graph, tracking) = search_graph_collecting_with_hook(
                definition,
                vec![initial.clone()],
                initial_names.clone(),
                graph_options,
                &graph_solver,
                solver,
                None,
                |_| {},
                &mut collect_matches,
                None,
            );
            let final_graph_snapshot = crate::path_facts::graph_snapshot();
            (graph, tracking, final_graph_snapshot)
        });

    let final_graph_unknowns = graph_solver.undecided();
    let graph_end = graph.end.clone();
    let mut items: Vec<PatternSearchItem> = target_states
        .into_iter()
        .enumerate()
        .map(|(i, mut state)| {
            let (end, effects, traversal_incomplete, graph_unknowns) = match state.status {
                TargetStatus::StoppedEarly(snapshot) => (
                    snapshot.end,
                    graph.effects[..snapshot.effects_len].to_vec(),
                    snapshot.incomplete,
                    snapshot.graph_unknowns,
                ),
                TargetStatus::Active | TargetStatus::BoundExhausted => {
                    state
                        .branch_facts
                        .sync_from_graph(&prev_graph_snapshot, &final_graph_snapshot);
                    for (found, results) in state.matches.iter_mut().zip(&state.held) {
                        for &result in results {
                            union_path_facts(
                                &mut found.state.diagnostics,
                                &graph.states[result].diagnostics,
                            );
                        }
                    }
                    (
                        graph.end.clone(),
                        graph.effects.clone(),
                        graph.incomplete.clone(),
                        final_graph_unknowns,
                    )
                }
            };
            let facts = state.branch_facts.into_facts();
            let incomplete = merge_pattern_incomplete(traversal_incomplete, state.match_incomplete);
            let record = run_record(definition, &facts);
            let result = PatternSearchResult {
                matches: state.matches,
                effects,
                incomplete,
                end,
                initial_bottom: graph.initial_bottom,
                implementation_chosen_values: chosen_values(&facts),
                contradicted_claims: record.contradicted_claims,
                allowance_refusals: record.allowance_refusals,
                unsupported_hooks: record.unsupported_hooks,
                short_circuit_readings: record.short_circuit_readings,
                readings: record.readings,
            };
            PatternSearchItem {
                result,
                smt_unknowns: graph_unknowns + match_solvers[i].undecided(),
            }
        })
        .collect();

    // If the shared traversal minted any fresh variable or encountered a state holding a variable
    // outside `initial_names`, re-run individually for any target introducing extra variable names
    // so `FreshCounter` and `RequestNames::state_key` match individual `search_pattern_with_solver`
    // bit-for-bit. Skip fallback re-runs if the shared traversal itself stopped early.
    if !matches!(graph_end, SearchEnd::Stopped(_))
        && (tracking.minted_any || tracking.any_non_initial_state_var)
    {
        for (i, item) in items.iter_mut().enumerate() {
            let mut request = RequestNames::of(&[&targets[i]]);
            if let Some(extra_received) = target_request_names.get(i) {
                request.extend(extra_received);
            }
            if request.has_extra_names_beyond(&initial_names) {
                let mut individual_options = options.clone();
                if let Some(extra_received) = target_request_names.get(i) {
                    individual_options.request_names.extend(extra_received);
                }
                let counting = crate::smt::UndecidedCounting::new(solver);
                let result = search_pattern_using(
                    definition,
                    vec![initial.clone()],
                    &targets[i],
                    individual_options,
                    &counting,
                    None,
                );
                *item = PatternSearchItem {
                    result,
                    smt_unknowns: counting.undecided(),
                };
            }
        }
    }

    SearchPatternsOutput { items, graph_end }
}

/// Search selected path witnesses for instances of `target` without collapsing equal matches.
pub fn search_pattern_paths(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
) -> PatternPathSearchResult {
    search_pattern_paths_with_solver(definition, initial, target, options, &NoSolver)
}

/// Search selected path witnesses for instances using the supplied SMT solver.
pub fn search_pattern_paths_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
) -> PatternPathSearchResult {
    search_pattern_paths_using(definition, initial, target, options, solver, None)
}

/// Search selected path witnesses for a pattern with structured observation enabled.
pub fn search_pattern_paths_observed(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    observation: &ObservationOptions,
) -> PatternPathSearchResult {
    search_pattern_paths_observed_with_solver(
        definition,
        initial,
        target,
        options,
        &NoSolver,
        observation,
    )
}

/// Search observed path witnesses for a pattern using the supplied SMT solver.
pub fn search_pattern_paths_observed_with_solver(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: &ObservationOptions,
) -> PatternPathSearchResult {
    search_pattern_paths_using(
        definition,
        initial,
        target,
        options,
        solver,
        Some(observation),
    )
}

fn search_pattern_paths_using(
    definition: &BackendDefinition,
    initial: Pattern,
    target: &Pattern,
    options: SearchOptions,
    solver: &dyn SmtSolver,
    observation: Option<&ObservationOptions>,
) -> PatternPathSearchResult {
    let _evaluation = EvaluationScope::enter(options.evaluation);
    let _readings = crate::open_point::ReadingScope::enter_named(
        options.reading_mode,
        options.named_readings.clone(),
    );
    let _span = measure::algorithm_span(Algorithm::BackendSearchPatterns);
    let requested_bound = options.max_results;
    // A zero result bound stops before the initial state, leaving it unexplored: the frontier
    // is the one initial state, so work always remains.
    if requested_bound == Some(0) {
        return PatternPathSearchResult {
            matches: Vec::new(),
            effects: Vec::new(),
            incomplete: Vec::new(),
            end: remaining(std::slice::from_ref(&initial), || false)
                .result_bound(Truncation::UnexploredWork),
            initial_bottom: false,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            readings: Vec::new(),
        };
    }
    let graph_options = SearchOptions {
        max_results: None,
        ..options.clone()
    };
    let mut matches = Vec::new();
    let mut match_incomplete = Vec::new();
    let output_variables = pattern_variables(target);
    let mut collect_match = |witness: &PathWitness| {
        let (found, diagnostics) = match_search_result(
            definition,
            target,
            &witness.pattern,
            &output_variables,
            &options,
            solver,
        );
        let found = match found {
            Ok(found) => found,
            // The next path's poll ends the search when the stop ends every remaining path.
            Err(stop) => {
                match_incomplete.push(IncompleteSearch::Stopped {
                    state: undecided_match_state(
                        witness_search_state(witness.clone()),
                        &diagnostics,
                    ),
                    cause: stop.into_cause(),
                });
                return false;
            }
        };
        // As for a state search: an undecided way is an incomplete entry, and each decided way
        // a match of its own.
        if let Some(error) = found.undecided {
            match_incomplete.push(pattern_match_incomplete(
                undecided_match_state(witness_search_state(witness.clone()), &diagnostics),
                error,
            ));
        }
        found.matches.into_iter().any(|found| {
            matches.push(PathSearchMatch {
                substitution: found.substitution,
                constraints: found.constraints,
                witness: witness.clone(),
                diagnostics: diagnostics.clone(),
            });
            requested_bound.is_some_and(|bound| matches.len() >= bound)
        })
    };
    let (graph, facts) = crate::path_facts::run(|| {
        search_paths_collecting(
            definition,
            initial,
            RequestNames::of(&[target]),
            graph_options,
            solver,
            observation,
            &mut collect_match,
        )
    });
    let incomplete = merge_pattern_incomplete(graph.incomplete, match_incomplete);
    let record = run_record(definition, &facts);

    PatternPathSearchResult {
        matches,
        effects: graph.effects,
        incomplete,
        end: graph.end,
        initial_bottom: graph.initial_bottom,
        implementation_chosen_values: chosen_values(&facts),
        contradicted_claims: record.contradicted_claims,
        allowance_refusals: record.allowance_refusals,
        unsupported_hooks: record.unsupported_hooks,
        short_circuit_readings: record.short_circuit_readings,
        readings: record.readings,
    }
}

/// Match one search result against the target pattern, with the diagnostics the match emitted
/// (each distinct diagnostic once, in emission order). They concern the match, not the result's
/// path: a match entry records them apart from its state's or witness's list.
fn match_search_result(
    definition: &BackendDefinition,
    target: &Pattern,
    subject: &Pattern,
    output_variables: &BTreeSet<crate::term::Variable>,
    options: &SearchOptions,
    solver: &dyn SmtSolver,
) -> (Stoppable<PatternMatches>, Vec<BackendDiagnostic>) {
    // The match runs in the search's own scope, so a point its work stopped at without raising
    // it (`open_point::polled`) is polled here: which ways match may differ between the
    // readings, so the state's match states no solution and is left undecided at the point.
    // No way matching, reached all the same, holds in every reading.
    //
    // Each way's own condition is polled on its own (`way_polled`): a way that rests on a stop is
    // undecided at its point, and the other ways stand. What is polled here is left of the work
    // that decides which ways there are (the term match, the collection placements): every way
    // rests on it, so a stop there leaves the whole match undecided.
    let ((found, stopped), emitted) = crate::path_facts::collect_with_diagnostics(|| {
        crate::open_point::polled(
            || {
                match_pattern_with_variables(
                    definition,
                    target,
                    subject,
                    output_variables,
                    simplification_options(options),
                    solver,
                    false,
                    SubjectFacts::Reported,
                    Ways::Decided,
                )
            },
            |found| matches!(found, Ok(PatternMatches { matches, undecided: None }) if matches.is_empty()),
        )
    });
    let found = match (found, stopped) {
        (Ok(_), Some(point)) => Ok(PatternMatches {
            matches: Vec::new(),
            undecided: Some(PatternMatchError::Simplification(
                SimplificationError::OpenPoint {
                    points: point,
                    term: subject.term.clone(),
                },
            )),
        }),
        (found, _) => found,
    };
    let mut diagnostics = Vec::new();
    extend_distinct(&mut diagnostics, &emitted);
    (found, diagnostics)
}

/// The state an undecided match reports: its path's diagnostics followed by those of the
/// match that could not be decided. An incomplete entry has no match entry of its own, and the
/// undecided match is the work that entry reports, so its diagnostics travel with the entry.
fn undecided_match_state(mut state: SearchState, diagnostics: &[BackendDiagnostic]) -> SearchState {
    extend_distinct(&mut state.diagnostics, diagnostics);
    state
}

fn witness_search_state(witness: PathWitness) -> SearchState {
    SearchState {
        pattern: witness.pattern,
        depth: witness.depth,
        trace: witness.trace,
        branch: witness.id,
        observations: witness.observations,
        diagnostics: witness.diagnostics,
        // A path search's witness keeps the backend's spelling of its conditions.
        written: Vec::new(),
    }
}

/// Whether a stop published as a state's `Stopped` entry ends the search. A cancelled request or
/// a failed solver prelude leaves no answer for any remaining state, so the search ends; a passed
/// step deadline (only a caller that arms one around the search can raise it), an exhausted
/// stack or a hook module's exhausted resource ends the exploration of the state it stopped
/// only. A spent bound of polls ends it as a
/// cancellation does; only an execution counts one (`stop::counting_run_polls`), so a search
/// meets one only inside a run's own work.
#[deny(clippy::wildcard_enum_match_arm)]
fn stop_ends_search(cause: &StopCause) -> bool {
    match cause {
        StopCause::Cancelled | StopCause::PollBound(_) | StopCause::SolverPrelude(_) => true,
        StopCause::Deadline(_) | StopCause::StackExhausted(_) | StopCause::HookExhausted { .. } => {
            false
        }
    }
}

/// The traversal's entries, then the entries of the matches it could not decide.
fn merge_pattern_incomplete(
    mut traversal: Vec<IncompleteSearch>,
    mut matching: Vec<IncompleteSearch>,
) -> Vec<IncompleteSearch> {
    traversal.append(&mut matching);
    traversal
}

/// The entry of a target-pattern check that could not decide whether `state` matches.
#[deny(clippy::wildcard_enum_match_arm)]
fn pattern_match_incomplete(state: SearchState, error: PatternMatchError) -> IncompleteSearch {
    match error {
        PatternMatchError::Simplification(error) => {
            IncompleteSearch::Simplification { state, error }
        }
        PatternMatchError::Indeterminate {
            substitution,
            remainder,
        } => IncompleteSearch::Match {
            state,
            substitution,
            remainder,
        },
        PatternMatchError::PlacementBound { bound } => {
            IncompleteSearch::PlacementBound { state, bound }
        }
        PatternMatchError::Smt(error) => IncompleteSearch::Smt { state, error },
    }
}

fn pattern_variables(pattern: &Pattern) -> BTreeSet<crate::term::Variable> {
    pattern
        .term
        .attributes()
        .variables
        .iter()
        .cloned()
        .chain(
            pattern
                .constraints
                .iter()
                .flat_map(Predicate::free_variables),
        )
        .collect()
}

/// The ways `subject` is an instance of `target` that `ways` asks for, each with its match
/// condition.
///
/// A target whose map or set pattern takes the subject's entries in several ways (a key,
/// element or cell instance the rest of the pattern does not fix), or whose list pattern with
/// two or more parts places its items on the subject's list in several ways, denotes the
/// disjunction of those ways: an instance of the subject is an instance of the target exactly
/// when it is one under one of the substitutions. Each way is a match of its own, in the
/// collection solver's stable order.
///
/// A way the matching does not decide (an alternative of the collection matching, or a way's
/// condition) says nothing of the other ways, which hold or fail by themselves. Under
/// [`Ways::Every`] it stops the matching and is the answer, with no match, as a caller that reads
/// the matches as every way needs. Otherwise it is kept as the `undecided` cause (the solver's
/// first, then the first way's) and the other ways are matched: a decided way with an empty
/// condition shows the subject has an instance of the target whatever the undecided ones turn
/// out to be, and a decided failure of one way refutes only that way, so `undecided` stays set
/// when no way matches. Where every way is decided (`undecided` is `None`), the matches are the
/// ones [`Ways::Every`] gives: the solver's solutions do not depend on whether it keeps the
/// decided ones past an undecided alternative.
#[allow(clippy::too_many_arguments)]
fn match_pattern_with_variables(
    definition: &BackendDefinition,
    target: &Pattern,
    subject: &Pattern,
    output_variables: &BTreeSet<crate::term::Variable>,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    retain_unknown: bool,
    subject_facts: SubjectFacts,
    ways: Ways,
) -> Stoppable<PatternMatches> {
    let none = |undecided| {
        Ok(PatternMatches {
            matches: Vec::new(),
            undecided,
        })
    };
    let mut undecided = None;
    let substitutions = match match_terms_in_definition(
        MatchMode::Implies,
        definition,
        &target.term,
        &subject.term,
    ) {
        MatchResult::Success(substitution) => vec![substitution],
        MatchResult::Failed(_) => return none(None),
        // A question the matcher does not answer: the target may hold, so the match is
        // undecided, never "no match".
        MatchResult::Undecided(_) => {
            return none(Some(PatternMatchError::Indeterminate {
                substitution: Substitution::new(),
                remainder: vec![(target.term.clone(), subject.term.clone())],
            }));
        }
        // The collection pairs the match deferred are solved for every way they hold; without
        // narrowing, the solver places no pattern entry in an opaque part of the subject, so
        // where it leaves no alternative undecided the solutions it returns are every way there
        // is. Implication reads every solution as a witness, which a sufficient one is.
        MatchResult::Indeterminate {
            substitution,
            remainder,
        } => {
            let CollectionWays {
                solutions,
                complete,
                bounded,
            } = match_collection_ways_in_definition(definition, substitution.clone(), &remainder);
            if crate::stop::check_cancelled() {
                crate::stop::check()?;
            }
            if !complete {
                undecided = Some(if bounded {
                    PatternMatchError::PlacementBound {
                        bound: MAX_LIST_PLACEMENTS,
                    }
                } else {
                    PatternMatchError::Indeterminate {
                        substitution,
                        remainder,
                    }
                });
                if ways == Ways::Every {
                    return none(undecided);
                }
            }
            solutions
        }
    };
    let mut matches = Vec::with_capacity(substitutions.len());
    for substitution in substitutions {
        // Where each decided way stands by itself (`Ways::Decided`), each way's stops are
        // polled on their own (`way_polled`), so a way decided apart from a stop is kept.
        let mark = (ways == Ways::Decided).then(crate::open_point::stops);
        let condition = match_condition(
            definition,
            target,
            subject,
            substitution,
            output_variables,
            options,
            solver,
            retain_unknown,
            subject_facts,
        )?;
        let condition = match mark {
            Some(mark) => way_polled(condition, mark, subject),
            None => condition,
        };
        match condition {
            Ok(Some(found)) => {
                let unconditional = found.constraints.is_empty();
                matches.push(found);
                if unconditional && ways == Ways::UntilUnconditional {
                    break;
                }
            }
            Ok(None) => {}
            Err(error) if ways == Ways::Every => return none(Some(error)),
            Err(error) => {
                undecided.get_or_insert(error);
            }
        }
    }
    Ok(PatternMatches { matches, undecided })
}

/// The outcome of one way of a match, `condition`, with the stops its work recorded since
/// `mark` polled: a way whose condition the work decided while a point it met was read as
/// undecided (a definedness fold, a solver's domain, an apartness not taken) may hold or fail
/// differently between the point's readings, so it is undecided at the point, an
/// `open(<parameter>)` cause naming `subject`'s term, and is no match. A way refuted all the
/// same (no instance) is refuted in every reading, as a rule attempt's refutation is. Either way
/// the way's stops are withdrawn: the cause carries the point, and the other ways, whose own
/// work met none, rest on nothing it decided.
fn way_polled(
    condition: Result<Option<PatternMatch>, PatternMatchError>,
    mark: crate::open_point::StopMark,
    subject: &Pattern,
) -> Result<Option<PatternMatch>, PatternMatchError> {
    match (condition, crate::open_point::stopped_since(&mark)) {
        (condition, None) => condition,
        (Ok(None), Some(_)) => {
            crate::open_point::withdraw_stops(mark);
            Ok(None)
        }
        (_, Some(points)) => {
            crate::open_point::withdraw_stops(mark);
            Err(PatternMatchError::Simplification(
                SimplificationError::OpenPoint {
                    points,
                    term: subject.term.clone(),
                },
            ))
        }
    }
}

/// What a match condition says of the facts of its subject: the definedness of the subject's
/// term and the obligations of its constraints' atoms, which hold on every instance of the
/// subject (I7).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SubjectFacts {
    /// The condition is relative to the subject's instances: the facts the match leaves
    /// undecided are assumed, not stated (`match_disjunction`).
    Assumed,
    /// The facts the match leaves undecided are also conjoined to the reported condition (a
    /// search match), so an empty condition says the subject has an instance
    /// ([`SearchMatch::constraints`]). A fact that an equality of the target's constraints
    /// instantiates is decided with the condition instead, so it says no more than that.
    Reported,
}

/// The condition under which `subject` is an instance of `target` under `substitution`, or
/// `None` when no instance is.
#[allow(clippy::too_many_arguments)]
fn match_condition(
    definition: &BackendDefinition,
    target: &Pattern,
    subject: &Pattern,
    substitution: Substitution,
    output_variables: &BTreeSet<crate::term::Variable>,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    retain_unknown: bool,
    subject_facts: SubjectFacts,
) -> Stoppable<Result<Option<PatternMatch>, PatternMatchError>> {
    // Every instance of the subject satisfies its knowledge (I7): the definedness of its term
    // and the obligations its own constraints state. The target's constraints are instantiated
    // with the definedness of their atoms stated (I1), except where that knowledge already
    // holds it, so the match condition excludes the instances on which a target atom denotes
    // `\bottom`: the solver reads a partial function as a total one and would give it a value.
    // A reported condition cannot leave a fact of the term out, so a term whose definedness
    // cannot be stated leaves the match undecided. A search normalizes each state before it
    // matches it, and that simplification already stops with this outcome on the states tried
    // (`a_state_whose_definedness_rests_on_an_impure_application_is_no_solution`); the arm keeps
    // any state it misses from being reported as a solution.
    let subject_knowledge = match subject_facts {
        SubjectFacts::Assumed => pattern_knowledge(definition, subject),
        SubjectFacts::Reported => match stated_pattern_knowledge(definition, subject) {
            Ok(knowledge) => knowledge,
            Err(outcome) => return Ok(Err(PatternMatchError::Simplification(outcome.into()))),
        },
    };
    let mut constraints = subject.constraints.clone();
    match instantiate_constraints(&target.constraints, &substitution)
        .with_definedness(definition, &subject_knowledge)
    {
        Ok(instance) => constraints.extend(instance),
        Err(outcome) => return Ok(Err(PatternMatchError::Simplification(outcome.into()))),
    }
    // The knowledge the subject's constraints do not already carry is decided with the match
    // condition: it holds on every instance of the subject, which the match's state carries.
    // What the decision leaves of it is assumed, and stated too under `SubjectFacts::Reported`.
    // The subject's constraints themselves travel in the condition, and so does a fact that an
    // equation of the target rewrites (`normalize_match_condition`).
    let facts = knowledge_facts(subject_knowledge, &subject.constraints);
    let (substitution, constraints, facts) = match normalize_match_condition(
        definition,
        substitution,
        constraints,
        subject.constraints.len(),
        facts,
        output_variables,
    ) {
        Ok(normalized) => normalized,
        Err(outcome) => return Ok(Err(PatternMatchError::Simplification(outcome.into()))),
    };
    // The facts are decided before they are taken as known (I7'): a refuted fact means the
    // subject has no instance, so none of its instances matches. Only the decided residual is
    // assumed: `F' ∧ simplify(C | F')` is `F' ∧ C` on the subject's instances. A search match
    // also states it (`SubjectFacts::Reported`): the subject denotes nothing where a fact fails,
    // so `state ∧ F' ∧ C` is `state ∧ C`, and an empty condition then says an instance exists
    // (a variable an equality of `C` was solved for takes its solved value, so not every
    // valuation of the subject need be one). `match_disjunction` only assumes it.
    let facts = match facts.decide(definition, options, solver)? {
        FactsVerdict::Refuted => return Ok(Ok(None)),
        FactsVerdict::NotRefuted(facts) => facts,
    };
    // The decisions below (truth, satisfiability, refusal) read the constraints alone; the
    // residual is stated, not decided, so a residual over an uncomputed application is not
    // refused.
    let reported = |constraints: Vec<Predicate>| match subject_facts {
        SubjectFacts::Assumed => constraints,
        SubjectFacts::Reported => stated_condition(constraints, facts.as_known()),
    };
    let constraints = match simplify_predicates_with_solver(
        definition,
        &constraints,
        facts.as_known(),
        options,
        solver,
    )? {
        Ok(constraints) => constraints,
        Err(error) => return Ok(Err(PatternMatchError::Simplification(error))),
    };
    match predicates_truth(&constraints) {
        Truth::False => return Ok(Ok(None)),
        Truth::True => {}
        Truth::Unknown => {
            // A stop leaves the match without an answer; it is returned, never read as a match.
            //
            // An unknown satisfiability answer is held rather than returned while the
            // constraints hold an application above a result size bound. A model of `facts ∧ C`
            // gives that application a value, so the solver can decline to build one for the
            // reason the backend declined to compute it (Z3 5.3.3 answers "power is too large
            // to compute" for `2 ^Int 16777217 >Int 0`), although the atom has one truth value
            // on the subject and that value does not depend on the digits: a power of a
            // positive base is positive. Whether the match exists is the question below, whether
            // the refused constraints hold on every instance of the rest or on none, and a
            // refutation of either side needs no model of the value. The held answer is the
            // match's error only where that question is not decided either.
            let mut undecided_satisfiability = None;
            if !retain_unknown {
                match is_sat_with_facts(solver, facts.as_known(), &constraints, &substitution)? {
                    Ok(Satisfiability::Unsat) => return Ok(Ok(None)),
                    Ok(Satisfiability::Sat) => {}
                    Ok(Satisfiability::Unknown(reason)) => {
                        undecided_satisfiability =
                            Some(PatternMatchError::Smt(SmtError::Unknown(reason)));
                    }
                    Err(error) => return Ok(Err(PatternMatchError::Smt(error))),
                }
            }
            // The match would be reported under a condition neither the simplifier nor the
            // solver decided. Over an application whose value the backend does not compute that
            // report rests on the solver reading the hook as an arbitrary function, as a rule
            // condition would (`simplify::refuse_uncomputed_applications`): the match is
            // the unsupported-hook error instead, unless the solver proves the constraints that
            // hold one on every instance. A refutation above is sound and still gives no match;
            // the substitution may bind such an application, which decides nothing.
            if let Err(error) = refuse_uncomputed_applications(definition, None, &constraints)? {
                let rest = match decide_refused_constraints(
                    definition,
                    solver,
                    facts.as_known(),
                    constraints,
                    &substitution,
                )? {
                    RefusedConstraints::Valid(rest) => rest,
                    RefusedConstraints::Refuted => return Ok(Ok(None)),
                    // Where the solver gave a reason it is the one reported: it read the hook
                    // through an interpreted encoding and did not decide, which is not the
                    // arbitrary-function reading the unsupported-hook error names.
                    RefusedConstraints::Undecided => {
                        return Ok(Err(undecided_satisfiability
                            .unwrap_or(PatternMatchError::Simplification(error))));
                    }
                };
                // On the subject's instances `C` is now `rest`: every instance of `facts ∧ rest`
                // satisfies the refused constraints. A held answer left `C` without a model, and
                // a validity proof need not show its premises satisfiable, so a nonempty `rest`
                // is asked for one as `C` would have been; it holds no refused application, but
                // the substitution may bind one, and an unknown answer is then the held error.
                // An empty `rest` is `⊤`, the condition a match under a condition simplified to
                // `⊤` reports: the facts alone, stated as they are there.
                if let Some(held) = undecided_satisfiability
                    && !rest.is_empty()
                {
                    match is_sat_with_facts(solver, facts.as_known(), &rest, &substitution)? {
                        Ok(Satisfiability::Sat) => {}
                        Ok(Satisfiability::Unsat) => return Ok(Ok(None)),
                        Ok(Satisfiability::Unknown(_)) => return Ok(Err(held)),
                        Err(error) => return Ok(Err(PatternMatchError::Smt(error))),
                    }
                }
                return Ok(Ok(Some(PatternMatch {
                    substitution,
                    constraints: reported(rest),
                })));
            }
            if let Some(held) = undecided_satisfiability {
                return Ok(Err(held));
            }
        }
    }

    Ok(Ok(Some(PatternMatch {
        substitution,
        constraints: reported(constraints),
    })))
}

/// `constraints` followed by the members of `facts` not already among them, in their order.
fn stated_condition(mut constraints: Vec<Predicate>, facts: &[Predicate]) -> Vec<Predicate> {
    for fact in facts {
        if !constraints.contains(fact) {
            constraints.push(fact.clone());
        }
    }
    constraints
}

/// What the solver decides of the constraints of a match condition that hold an application
/// above a result size bound ([`decide_refused_constraints`]).
enum RefusedConstraints {
    /// They hold on every instance that satisfies the rest: the match condition is the rest.
    Valid(Vec<Predicate>),
    /// They hold on no such instance: there is no match.
    Refuted,
    /// Neither, or the solver did not answer: the match rests on the refused value.
    Undecided,
}

/// Decide the constraints of a match condition that hold an application above a result size
/// bound, under the subject's decided `facts`, the rest of the condition and the match's
/// `substitution`.
///
/// A constraint that the solver proves on every instance of the rest decides nothing about the
/// refused value that the instance does not already establish, so the condition without it is
/// equivalent on the subject's instances, and it holds no refused application. A refuted one
/// leaves the match no instance. Anything else, including a missing solver or an unknown answer,
/// leaves the match resting on the value the backend did not compute.
fn decide_refused_constraints(
    definition: &BackendDefinition,
    solver: &dyn SmtSolver,
    facts: &[Predicate],
    constraints: Vec<Predicate>,
    substitution: &Substitution,
) -> Stoppable<RefusedConstraints> {
    let mut refused = Vec::new();
    let mut rest = Vec::new();
    for constraint in constraints {
        if refuse_uncomputed_applications(definition, None, std::slice::from_ref(&constraint))?
            .is_err()
        {
            refused.push(constraint);
        } else {
            rest.push(constraint);
        }
    }
    let mut known = facts.to_vec();
    known.extend(rest.iter().cloned());
    Ok(
        match solver.check_predicates(&known, substitution, &refused)? {
            Ok(Validity::Valid) => RefusedConstraints::Valid(rest),
            Ok(Validity::Refuted | Validity::InconsistentGroundTruth) => {
                RefusedConstraints::Refuted
            }
            Ok(Validity::Contingent | Validity::Unknown(_)) | Err(_) => {
                RefusedConstraints::Undecided
            }
        },
    )
}

/// Whether `facts ∧ constraints` is satisfiable together with `substitution`.
fn is_sat_with_facts(
    solver: &dyn SmtSolver,
    facts: &[Predicate],
    constraints: &[Predicate],
    substitution: &Substitution,
) -> Stoppable<Result<Satisfiability, SmtError>> {
    if facts.is_empty() {
        return solver.is_sat(constraints, substitution);
    }
    let mut query = facts.to_vec();
    query.extend_from_slice(constraints);
    solver.is_sat(&query, substitution)
}

/// Solve the match condition's equalities `x = t` for a variable `x`, eliminating each binding
/// from the remaining constraints with its definedness kept (I2): an element variable denotes a
/// defined element, so `∃x. (x = t ∧ ψ)` is `⌈t⌉ ∧ ψ[t/x]`.
///
/// The condition is a predicate over the instances of the state; its first `state_constraints`
/// constraints are the state's own, and `facts` are further predicates that hold on every
/// instance of the state. The returned facts are undecided: the caller decides them (I7',
/// [`UndecidedFacts::decide`]) before it takes them as known while it decides the returned
/// constraints, so a predicate stays among them only while it holds on every instance:
///
/// - An equation that holds on every instance (one of the state's own constraints, or one
///   derived from them by such equations) leaves that set unchanged when it is eliminated:
///   there `x = t`, so `F[t/x]` holds wherever `F` does, and so does `⌈t⌉`. The binding is
///   applied to the facts, and its `⌈t⌉` joins them.
/// - Any other equation (one instantiated from the target's constraints, or rewritten by one)
///   holds only on the instances the match selects. On those `F[t/x]` holds, but elsewhere it
///   can be false (`⌈10 /Int X⌉` under `X ↦ 0` is `⌈10 /Int 0⌉`, which is `⊥`), so a fact the
///   binding rewrites is no longer known: it joins the constraints as a conjunct of the match
///   condition, decided and reported like the other obligations. A fact that does not mention
///   `x` is unchanged and stays known, as does every constraint's status that `x` leaves alone.
///
/// An obligation `⌈t⌉` is omitted only where the remaining facts, or the constraints, hold it. An
/// obligation omitted because a fact holds it is a member of the returned facts, so it is decided
/// with that fact.
fn normalize_match_condition(
    definition: &BackendDefinition,
    output: Substitution,
    mut constraints: Vec<Predicate>,
    state_constraints: usize,
    mut facts: Vec<Predicate>,
    output_variables: &BTreeSet<crate::term::Variable>,
) -> Result<(Substitution, Vec<Predicate>, UndecidedFacts), crate::deferred::DeferredOutcome> {
    let _span = measure::algorithm_span(Algorithm::BackendSubstitutionExtractOutput);
    let mut solved = Substitution::new();
    // `on_every_instance[i]`: constraint `i` holds on every instance of the state.
    let mut on_every_instance = (0..constraints.len())
        .map(|index| index < state_constraints)
        .collect::<Vec<_>>();
    // Invariant: each round moves one solvable equality into `solved`; exit when none remains.
    // No variable of `solved` occurs in `constraints` or `facts` after a round: the bound value
    // is read from the substituted constraints, and the binding is eliminated from both (a fact
    // that mentions it is either rewritten in place or moved into the constraints).
    loop {
        let mut binding = None;
        for (index, constraint) in constraints.iter().enumerate() {
            let Predicate::Equals(left, right) = constraint else {
                continue;
            };
            let left = substitute(left, &solved);
            let right = substitute(right, &solved);
            if left == right {
                binding = Some((index, None));
                break;
            }
            let candidate = match (left.kind(), right.kind()) {
                (crate::term::TermKind::Variable(variable), _)
                    if !right.attributes().variables.contains(variable) =>
                {
                    Some((variable.clone(), right))
                }
                (_, crate::term::TermKind::Variable(variable))
                    if !left.attributes().variables.contains(variable) =>
                {
                    Some((variable.clone(), left))
                }
                _ => None,
            };
            if let Some(candidate) = candidate {
                binding = Some((index, Some(candidate)));
                break;
            }
        }
        let Some((index, binding)) = binding else {
            break;
        };
        constraints.remove(index);
        let equation_on_every_instance = on_every_instance.remove(index);
        let Some((variable, value)) = binding else {
            continue;
        };
        let binding = Substitution::from([(variable.clone(), value)]);
        solved = compose(&binding, &solved);
        // No round adds a fact once none remains, so the statuses matter only while some do.
        if !facts.is_empty() {
            if equation_on_every_instance {
                // Fails exactly when the elimination below fails (same walk of the same value).
                facts = eliminate_bindings(definition, &facts, &binding, &[])?;
            } else {
                for (holds, constraint) in on_every_instance.iter_mut().zip(&constraints) {
                    if *holds && mentions_variable(constraint, &variable) {
                        *holds = false;
                    }
                }
                let (rewritten, kept): (Vec<_>, Vec<_>) = facts
                    .into_iter()
                    .partition(|fact| mentions_variable(fact, &variable));
                facts = kept;
                on_every_instance.extend(rewritten.iter().map(|_| false));
                constraints.extend(rewritten);
            }
        }
        // `eliminate_bindings` keeps the order of `constraints` and appends the obligations,
        // which hold wherever the equation does.
        constraints = eliminate_bindings(definition, &constraints, &binding, &facts)?;
        on_every_instance.resize(constraints.len(), equation_on_every_instance);
    }

    let mut output = compose(&solved, &output);
    output.retain(|variable, _| output_variables.contains(variable));
    // Each binding was eliminated from the constraints and the facts with its definedness
    // stated, and the later bindings were eliminated from those obligations too: a composed
    // value is `s[t/x]` for bindings `y ↦ s` and `x ↦ t`, whose definedness `⌈s⌉[t/x] ∧ ⌈t⌉`
    // is among the constraints or the facts. No constraint mentions a solved variable, so
    // `solved` is not applied to them again.
    Ok((output, constraints, UndecidedFacts::new(facts)))
}

/// Whether a term of `predicate` has `variable` free.
fn mentions_variable(predicate: &Predicate, variable: &crate::term::Variable) -> bool {
    let mut found = false;
    predicate.visit_terms(&mut |term| found |= term.attributes().variables.contains(variable));
    found
}

fn simplification_options(options: &SearchOptions) -> SimplificationOptions {
    SimplificationOptions {
        max_iterations: options.max_simplification_iterations,
        ..SimplificationOptions::default()
    }
}

fn selects_reachable_state(search_type: SearchType, depth: u64) -> bool {
    match search_type {
        SearchType::Star => true,
        SearchType::Plus => depth > 0,
        SearchType::One => depth == 1,
        SearchType::Final => false,
    }
}

/// Whether a state that just satisfied the result bound could still contribute unexplored
/// successors. Stopping at the bound is only a truncation when such work remains; a search
/// that is exhausted exactly at the bound is complete.
fn state_may_expand(
    definition: &BackendDefinition,
    state: &SearchState,
    is_rewritable: bool,
    options: &SearchOptions,
    fresh_counter: &mut FreshCounter,
    solver: &dyn SmtSolver,
) -> bool {
    if !is_rewritable {
        return false;
    }
    if options.search_type == SearchType::One && state.depth == 1 {
        return false;
    }
    if state.depth >= options.max_depth {
        // Continuing would have reported a depth bound; the frontier is not exhausted.
        return true;
    }
    // The public step does not read a variable-free state as one state, as search's own step
    // does; a step that halts there instead of narrowing is neither stuck, trivial nor vacuous.
    // The values it reads decide the search's end, on no result's path: they are on the
    // search's list only (`SearchResult::implementation_chosen_values`).
    let (step, _facts) = crate::path_facts::collect(|| {
        rewrite_step_with_options(
            definition,
            &state.pattern,
            fresh_counter,
            simplification_options(options),
            solver,
        )
    });
    match step {
        Ok(rewritten) => !matches!(
            rewritten,
            RewriteResult::Stuck(_) | RewriteResult::Trivial(_, _) | RewriteResult::Vacuous(_)
        ),
        Err(stop) => {
            // Kept outcome: the state may expand, so the search ends at its result bound with
            // work left (`SearchEnd::ResultBound`). That holds whatever the step would have
            // found; the step's answer could only refine it into `Exhausted`.
            stop.forgo_refinement();
            true
        }
    }
}

fn record_effects(
    recorded: &mut Vec<BuiltinEffect>,
    effects: impl IntoIterator<Item = BuiltinEffect>,
    observe: &mut impl FnMut(&BuiltinEffect),
) {
    for effect in effects {
        // An observer is the caller's code, not part of the search: whatever it evaluates is
        // outside the execution, in `Proof` mode.
        with_evaluation(EvaluationMode::Proof, || {
            crate::open_point::reading_free(|| observe(&effect));
        });
        recorded.push(effect);
    }
}

fn record_applied_effects(
    recorded: &mut Vec<BuiltinEffect>,
    applied: &AppliedRule,
    observe: &mut impl FnMut(&BuiltinEffect),
) {
    for simplification in &applied.remainder_simplifications {
        record_effects(
            recorded,
            simplification.effects.iter().cloned(),
            &mut *observe,
        );
    }
    record_effects(recorded, applied.effects.iter().cloned(), observe);
}

/// The successor state `applied` gives a state of depth `depth` whose path knew `written`
/// (`SearchState::written`): its path knows that too, and what the step knew of the match it took.
fn next_state(
    depth: u64,
    trace: &mut impl Extend<TraceEntry>,
    mut written: Vec<Arc<crate::end_writer::WrittenCondition>>,
    applied: AppliedRule,
) -> SearchState {
    written.extend(
        applied
            .written
            .iter()
            .filter(|record| record.is_taken())
            .cloned(),
    );
    for simplification in &applied.remainder_simplifications {
        trace.extend(
            simplification
                .applied_rules
                .iter()
                .cloned()
                .map(|unique_id| TraceEntry {
                    depth,
                    kind: TraceKind::Simplification,
                    label: None,
                    unique_id,
                }),
        );
    }
    trace.extend(std::iter::once(TraceEntry {
        depth: depth + 1,
        kind: TraceKind::Rewrite,
        label: applied.label,
        unique_id: applied.unique_id,
    }));
    SearchState {
        pattern: applied.pattern,
        depth: depth + 1,
        trace: Vec::new(),
        branch: Vec::new(),
        observations: Vec::new(),
        diagnostics: Vec::new(),
        written,
    }
}

/// The remainder state of a step of a state whose path knew `written`, as [`next_state`].
fn remaining_state(
    depth: u64,
    trace: &mut impl Extend<TraceEntry>,
    mut written: Vec<Arc<crate::end_writer::WrittenCondition>>,
    remainder: RemainderBranch,
) -> SearchState {
    written.extend(remainder.written.iter().cloned());
    trace.extend(std::iter::once(TraceEntry {
        depth,
        kind: TraceKind::Remainder,
        label: None,
        unique_id: remainder.rule_ids.join(","),
    }));
    for simplification in &remainder.simplifications {
        trace.extend(
            simplification
                .applied_rules
                .iter()
                .cloned()
                .map(|unique_id| TraceEntry {
                    depth,
                    kind: TraceKind::Simplification,
                    label: None,
                    unique_id,
                }),
        );
    }
    SearchState {
        pattern: remainder.pattern,
        depth,
        trace: Vec::new(),
        branch: Vec::new(),
        observations: Vec::new(),
        diagnostics: Vec::new(),
        written,
    }
}

fn replay_search_remainder(
    definition: &BackendDefinition,
    mut observation: ObservationHead,
    before: Pattern,
    remainder: &RemainderBranch,
    observation_log: &mut ObservationLog,
    observation_options: Option<&ObservationOptions>,
) -> (ObservationHead, QueuedStateKind) {
    let transition_pattern = remainder
        .simplifications
        .first()
        .map_or_else(|| remainder.pattern.clone(), |record| record.before.clone());
    let transition_remainder = RemainderBranch {
        pattern: transition_pattern,
        ..remainder.clone()
    };
    observation = observation_log.append_remainder(
        observation,
        before,
        &transition_remainder,
        observation_options,
    );
    for simplification in &remainder.simplifications {
        observation = observation_log.append_simplification(
            observation,
            definition,
            simplification.before.clone(),
            &simplification.after,
            &simplification.applied_rules,
            &simplification.effects,
            observation_options,
        );
    }
    (
        observation,
        QueuedStateKind::Remaining(remainder.indeterminate.clone()),
    )
}

#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests {
    use std::{collections::BTreeSet, sync::Arc};

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
    use proptest::prelude::*;

    use super::*;
    use crate::transition::{ObservationEvent, ObservationOptions};
    use crate::{
        builtin::BuiltinError,
        diagnostic::{self, BackendDiagnostic},
        simplify::BudgetSubject,
        term::{Sort, Symbol, Term, TermKind, Variable},
    };

    #[test]
    fn cancellation_is_not_reported_as_a_simplifier_failure() {
        let definition = definition();
        let token = crate::stop::CancellationToken::new();
        token.cancel();
        let result = token
            .scope(|| search_graph(&definition, initial(&definition), SearchOptions::default()));

        // Exactly one entry names the stop, with its cause, and the search ends with it.
        assert!(result.states.is_empty());
        let [
            IncompleteSearch::Stopped {
                state,
                cause: StopCause::Cancelled,
            },
        ] = result.incomplete.as_slice()
        else {
            panic!("expected cancellation, found {:?}", result.incomplete);
        };
        assert_eq!(state.depth, 0);
        assert_eq!(result.end, SearchEnd::Stopped(StopCause::Cancelled));
    }

    fn definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH
                sort SortS{} []
                symbol initial{}() : SortS{} [constructor{}()]
                symbol next1{}() : SortS{} [constructor{}()]
                symbol next2{}() : SortS{} [constructor{}()]
                symbol final1{}() : SortS{} [constructor{}()]
                symbol final2{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(initial{}(), \top{SortS{}}()),
                    next1{}()
                ) [label{}("initial-next1")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(initial{}(), \top{SortS{}}()),
                    next2{}()
                ) [label{}("initial-next2")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(next1{}(), \top{SortS{}}()),
                    final1{}()
                ) [label{}("next1-final1")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(next2{}(), \top{SortS{}}()),
                    final2{}()
                ) [label{}("next2-final2")]
            endmodule []"#,
        )
        .expect("search definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH")
            .expect("search definition should internalize")
    }

    fn converging_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH
                sort SortS{} []
                symbol initial{}() : SortS{} [constructor{}()]
                symbol next1{}() : SortS{} [constructor{}()]
                symbol next2{}() : SortS{} [constructor{}()]
                symbol final1{}() : SortS{} [constructor{}()]
                symbol final2{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(initial{}(), \top{SortS{}}()),
                    next1{}()
                ) [label{}("initial-next1")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(initial{}(), \top{SortS{}}()),
                    next2{}()
                ) [label{}("initial-next2")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(next1{}(), \top{SortS{}}()),
                    final1{}()
                ) [label{}("next1-final1")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(next2{}(), \top{SortS{}}()),
                    final1{}()
                ) [label{}("next2-final1")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(next2{}(), \top{SortS{}}()),
                    final2{}()
                ) [label{}("next2-final2")]
            endmodule []"#,
        )
        .expect("converging search definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH")
            .expect("converging search definition should internalize")
    }

    #[cfg(feature = "z3")]
    fn conditional_remainder_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH-REMAINDER
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortS{} []
                symbol initial{}(SortInt{}) : SortS{} [constructor{}()]
                symbol middle{}(SortInt{}) : SortS{} [constructor{}()]
                symbol done{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(initial{}(X:SortInt{}), \top{SortS{}}()),
                    middle{}(X:SortInt{})
                ) [label{}("initial-middle")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        middle{}(X:SortInt{}),
                        \equals{SortInt{}, SortS{}}(
                            X:SortInt{},
                            \dv{SortInt{}}("0")
                        )
                    ),
                    done{}()
                ) [label{}("middle-done")]
            endmodule []"#,
        )
        .expect("conditional-remainder search definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH-REMAINDER")
            .expect("conditional-remainder search definition should internalize")
    }

    /// Two states of depth 1 that differ only in their constraints, `X =/= 0` and `X =/= 1`,
    /// each take one of two conditional rules and leave the same remainder, `X =/= 0` and
    /// `X =/= 1`, at depth 1. Each remainder is queued behind the successor, at depth 2, of its
    /// own state, so the search pops a state of depth 2 between the two remainders.
    #[cfg(feature = "z3")]
    fn rejoining_remainders_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH-REMAINDERS
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortS{} []
                symbol initial{}(SortInt{}) : SortS{} [constructor{}()]
                symbol middle{}(SortInt{}) : SortS{} [constructor{}()]
                symbol done{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        initial{}(X:SortInt{}),
                        \not{SortS{}}(\equals{SortInt{}, SortS{}}(X:SortInt{}, \dv{SortInt{}}("0")))
                    ),
                    middle{}(X:SortInt{})
                ) [label{}("initial-not-zero")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        initial{}(X:SortInt{}),
                        \not{SortS{}}(\equals{SortInt{}, SortS{}}(X:SortInt{}, \dv{SortInt{}}("1")))
                    ),
                    middle{}(X:SortInt{})
                ) [label{}("initial-not-one")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        middle{}(X:SortInt{}),
                        \equals{SortInt{}, SortS{}}(X:SortInt{}, \dv{SortInt{}}("0"))
                    ),
                    done{}()
                ) [label{}("middle-zero")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        middle{}(X:SortInt{}),
                        \equals{SortInt{}, SortS{}}(X:SortInt{}, \dv{SortInt{}}("1"))
                    ),
                    done{}()
                ) [label{}("middle-one")]
            endmodule []"#,
        )
        .expect("rejoining-remainders search definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH-REMAINDERS")
            .expect("rejoining-remainders search definition should internalize")
    }

    fn search_bound_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH-BOUND
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
                symbol d{}() : SortS{} [constructor{}()]
                symbol e{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()), b{}()
                ) [label{}("a-b")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()), c{}()
                ) [label{}("a-c")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(b{}(), \top{SortS{}}()), d{}()
                ) [label{}("b-d")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(d{}(), \top{SortS{}}()), e{}()
                ) [label{}("d-e")]
            endmodule []"#,
        )
        .expect("search-bound definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH-BOUND")
            .expect("search-bound definition should internalize")
    }

    fn infinite_result_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module INFINITE-RESULT
                sort SortNat{} []
                sort SortS{} []
                symbol zero{}() : SortNat{} [constructor{}()]
                symbol successor{}(SortNat{}) : SortNat{} [constructor{}()]
                symbol loop{}(SortNat{}) : SortS{} [constructor{}()]
                symbol done{}(SortNat{}) : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(loop{}(N:SortNat{}), \top{SortS{}}()),
                    done{}(N:SortNat{})
                ) [label{}("emit")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(loop{}(N:SortNat{}), \top{SortS{}}()),
                    loop{}(successor{}(N:SortNat{}))
                ) [label{}("continue")]
            endmodule []"#,
        )
        .expect("infinite-result definition should parse");
        BackendDefinition::internalize(&syntax, "INFINITE-RESULT")
            .expect("infinite-result definition should internalize")
    }

    fn diamond_definition(cyclic: bool) -> BackendDefinition {
        let cycle = if cyclic {
            r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(merged{}(), \top{SortS{}}()),
                    initial{}()
                ) [label{}("merged-initial")]
            "#
        } else {
            ""
        };
        let syntax = parse_definition(&format!(
            r#"[]
            module DIAMOND
                sort SortS{{}} []
                symbol initial{{}}() : SortS{{}} [constructor{{}}()]
                symbol left{{}}() : SortS{{}} [constructor{{}}()]
                symbol right{{}}() : SortS{{}} [constructor{{}}()]
                symbol merged{{}}() : SortS{{}} [constructor{{}}()]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(initial{{}}(), \top{{SortS{{}}}}()),
                    left{{}}()
                ) [label{{}}("initial-left")]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(initial{{}}(), \top{{SortS{{}}}}()),
                    right{{}}()
                ) [label{{}}("initial-right")]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(left{{}}(), \top{{SortS{{}}}}()),
                    merged{{}}()
                ) [label{{}}("left-merged")]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(right{{}}(), \top{{SortS{{}}}}()),
                    merged{{}}()
                ) [label{{}}("right-merged")]
                {cycle}
            endmodule []"#
        ))
        .expect("diamond definition should parse");
        BackendDefinition::internalize(&syntax, "DIAMOND")
            .expect("diamond definition should internalize")
    }

    /// Three threads that each advance a private counter three times, in any interleaving; every
    /// step logs one line. The state graph is the 4 x 4 x 4 lattice of counter values (64
    /// configurations, 144 edges), while the tree of interleavings has 5247 edges.
    fn interleaving_definition() -> BackendDefinition {
        let mut module = String::from(
            r#"[]
            module INTERLEAVING
                sort SortS{} []
                sort SortK{} []
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                symbol state{}(SortS{}, SortS{}, SortS{}) : SortS{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), total{}(), hook{}("IO.logString")]
                symbol tick{}(SortK{}, SortS{}) : SortS{} [function{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortS{}, R}(
                        tick{}(dotk{}(), X:SortS{}),
                        \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                    )
                ) [label{}("tick"), simplification{}()]
"#,
        );
        for thread in ["a", "b", "c"] {
            for step in 0..4 {
                module.push_str(&format!(
                    "symbol {thread}{step}{{}}() : SortS{{}} [constructor{{}}()]\n"
                ));
            }
        }
        for (thread, before, after) in [
            (
                "a",
                "state{}(a0{}(), Y:SortS{}, Z:SortS{})",
                "state{}(NEXT, Y:SortS{}, Z:SortS{})",
            ),
            (
                "b",
                "state{}(X:SortS{}, b0{}(), Z:SortS{})",
                "state{}(X:SortS{}, NEXT, Z:SortS{})",
            ),
            (
                "c",
                "state{}(X:SortS{}, Y:SortS{}, c0{}())",
                "state{}(X:SortS{}, Y:SortS{}, NEXT)",
            ),
        ] {
            for step in 0..3 {
                let from = format!("{thread}{step}{{}}()");
                let next = format!(
                    "tick{{}}(log{{}}(\\dv{{SortString{{}}}}(\"{thread}{step}\")), {thread}{}{{}}())",
                    step + 1
                );
                let left = before.replace(&format!("{thread}0{{}}()"), &from);
                let right = after.replace("NEXT", &next);
                module.push_str(&format!(
                    "axiom{{}} \\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}({left}, \\top{{SortS{{}}}}()), {right}) [label{{}}(\"{thread}{step}\")]\n"
                ));
            }
        }
        module.push_str("endmodule []");
        let syntax = parse_definition(&module).expect("interleaving definition should parse");
        BackendDefinition::internalize(&syntax, "INTERLEAVING")
            .expect("interleaving definition should internalize")
    }

    fn rewrite_simplification_failure_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH
                sort SortS{} []
                symbol initial{}() : SortS{} [constructor{}()]
                symbol done{}() : SortS{} [constructor{}()]
                symbol expand{}(SortS{}) : SortS{} [function{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortS{}, R}(
                        expand{}(X:SortS{}),
                        \and{SortS{}}(
                            expand{}(expand{}(X:SortS{})),
                            \top{SortS{}}()
                        )
                    )
                ) [label{}("expand"), simplification{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        initial{}(),
                        \equals{SortS{}, SortS{}}(
                            expand{}(initial{}()),
                            initial{}()
                        )
                    ),
                    done{}()
                ) [label{}("conditional")]
            endmodule []"#,
        )
        .expect("search definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH")
            .expect("search definition should internalize")
    }

    #[test]
    fn rewrite_budget_exhaustion_is_not_classified_as_simplification_failure() {
        let definition = rewrite_simplification_failure_definition();
        let (result, diagnostics) = diagnostic::collect(|| {
            search_graph(
                &definition,
                pattern(&definition, "initial{}()"),
                SearchOptions {
                    max_simplification_iterations: 1,
                    ..SearchOptions::default()
                },
            )
        });

        assert!(result.incomplete.iter().all(|incomplete| !matches!(
            incomplete,
            IncompleteSearch::Simplification {
                error: SimplificationError::IterationLimit { .. }
                    | SimplificationError::PredicateIterationLimit { .. },
                ..
            }
        )));
        assert!(diagnostics.iter().any(|diagnostic| matches!(
            diagnostic,
            BackendDiagnostic::SimplificationBudgetExhausted {
                limit: 1,
                subject: BudgetSubject::Predicates,
            }
        )));
    }

    #[test]
    fn a_stop_ends_the_search_exactly_when_it_ends_every_remaining_state() {
        let deadline = StopCause::Deadline(crate::timeout::StepTimeoutMode::Manual(
            std::time::Duration::from_millis(1),
        ));
        let prelude = StopCause::SolverPrelude(crate::stop::PreludeFailure::Inconsistent);
        for (cause, ends) in [
            (StopCause::Cancelled, true),
            (prelude, true),
            (deadline, false),
            (
                StopCause::StackExhausted(crate::stop::StackLimit::ThreadBudget(0)),
                false,
            ),
        ] {
            assert_eq!(stop_ends_search(&cause), ends, "{cause:?}");
        }
    }

    /// An undecided match is reported with its own reason, whatever the request's token says: a
    /// stop reaches the search on the outer layer of a result, so no entry is reinterpreted as
    /// stopped because the request is cancelled when it is recorded.
    #[test]
    fn an_entry_keeps_its_reason_under_a_cancelled_request() {
        let definition = definition();
        let state = SearchState {
            pattern: initial(&definition),
            depth: 0,
            trace: Vec::new(),
            branch: Vec::new(),
            observations: Vec::new(),
            diagnostics: Vec::new(),
            written: Vec::new(),
        };
        let unknown = || SmtError::Unknown("timeout".into());
        let failure = SimplificationError::Builtin(BuiltinError::WrongArity {
            hook: "INT.add".into(),
            expected: 2,
            actual: 1,
        });
        let token = crate::stop::CancellationToken::new();
        token.cancel();
        token.scope(|| {
            assert_eq!(
                pattern_match_incomplete(state.clone(), PatternMatchError::Smt(unknown())),
                IncompleteSearch::Smt {
                    state: state.clone(),
                    error: unknown(),
                }
            );
            assert_eq!(
                pattern_match_incomplete(
                    state.clone(),
                    PatternMatchError::Indeterminate {
                        substitution: Substitution::new(),
                        remainder: Vec::new(),
                    },
                ),
                IncompleteSearch::Match {
                    state: state.clone(),
                    substitution: Substitution::new(),
                    remainder: Vec::new(),
                }
            );
            assert_eq!(
                pattern_match_incomplete(
                    state.clone(),
                    PatternMatchError::Simplification(failure.clone()),
                ),
                IncompleteSearch::Simplification {
                    state: state.clone(),
                    error: failure,
                }
            );
        });
    }

    fn initial(definition: &BackendDefinition) -> Pattern {
        pattern(definition, "initial{}()")
    }

    /// Two matches of one solution, found on two states: the second is dropped, and the match
    /// kept for the solution carries the path facts of the dropped one's state (on its state's
    /// path) and of its matching (on its own diagnostics), as a pattern search's retention keeps
    /// them (`retention::retain_pattern_match`). In another model only the dropped one's state
    /// may be reached, which reaches the solution through what it read.
    #[test]
    fn a_match_dropped_as_the_same_solution_gives_its_path_facts_to_the_kept_match() {
        let definition = definition();
        let fact = |hook: &str| BackendDiagnostic::ImplementationChosenValue {
            hook: hook.to_owned(),
            class: crate::builtin::ChosenClass::Order,
        };
        let found = |head: &str, path: Vec<BackendDiagnostic>, matching| SearchMatch {
            substitution: Substitution::default(),
            constraints: Vec::new(),
            state: SearchState {
                pattern: pattern(&definition, head),
                depth: 1,
                trace: Vec::new(),
                branch: Vec::new(),
                observations: Vec::new(),
                diagnostics: path,
                written: Vec::new(),
            },
            diagnostics: matching,
        };
        let mut matches = Vec::new();
        let mut retained = HashMap::new();
        let request = RequestNames::default();
        assert_eq!(
            retain_pattern_match(
                &mut matches,
                &mut retained,
                &request,
                found("next1{}()", Vec::new(), Vec::new()),
                None,
            ),
            (false, 0)
        );
        assert_eq!(
            retain_pattern_match(
                &mut matches,
                &mut retained,
                &request,
                found(
                    "next2{}()",
                    vec![fact("MAP.keys_list")],
                    vec![fact("MAP.values")]
                ),
                None,
            ),
            (false, 0)
        );
        assert_eq!(matches.len(), 1);
        assert_eq!(matches[0].state.pattern, pattern(&definition, "next1{}()"));
        assert_eq!(matches[0].state.diagnostics, [fact("MAP.keys_list")]);
        assert_eq!(matches[0].diagnostics, [fact("MAP.values")]);
    }

    #[test]
    fn pattern_digests_pin_canonical_kore() {
        let definition = definition();

        assert_eq!(
            PatternDigest::of(&initial(&definition)).to_string(),
            "7712dc0593a7e3c45c882dedb8016f1d148662e343ffe9e3b87705f3f15c83b9"
        );
    }

    fn pattern(definition: &BackendDefinition, source: &str) -> Pattern {
        Pattern {
            term: definition
                .internalize_term(
                    &parse_pattern(source).expect("search pattern should parse"),
                    &[],
                )
                .expect("search pattern should internalize"),
            constraints: Vec::new(),
        }
    }

    fn names(result: &SearchResult) -> BTreeSet<String> {
        result
            .states
            .iter()
            .map(|state| match state.pattern.term.kind() {
                TermKind::Application { symbol, .. } => symbol.name.to_string(),
                other => panic!("expected an application, found {other:?}"),
            })
            .collect()
    }

    fn state_name(state: &SearchState) -> String {
        match state.pattern.term.kind() {
            TermKind::Application { symbol, .. } => symbol.name.to_string(),
            other => panic!("expected an application, found {other:?}"),
        }
    }

    fn search_types() -> impl Strategy<Value = SearchType> {
        prop_oneof![
            Just(SearchType::One),
            Just(SearchType::Star),
            Just(SearchType::Plus),
            Just(SearchType::Final),
        ]
    }

    fn result_variable() -> Variable {
        Variable::new("Result", Sort::simple("SortS"))
    }

    fn pattern_result_names(result: &PatternSearchResult, variable: &Variable) -> BTreeSet<String> {
        result
            .matches
            .iter()
            .map(|found| match found.substitution[variable].kind() {
                TermKind::Application { symbol, .. } => symbol.name.to_string(),
                other => panic!("expected an application, found {other:?}"),
            })
            .collect()
    }

    proptest! {
        #[test]
        fn complete_result_bounded_state_search_agrees_with_unbounded_search(
            search_type in search_types(),
            max_depth in 0_u64..=4,
            max_results in 0_usize..=7,
        ) {
            let definition = definition();
            let options = SearchOptions {
                search_type,
                max_depth,
                max_results: Some(max_results),
                ..SearchOptions::default()
            };
            let bounded = search_graph(&definition, initial(&definition), options.clone());
            if bounded.is_complete() {
                let unbounded = search_graph(
                    &definition,
                    initial(&definition),
                    SearchOptions { max_results: None, ..options },
                );
                prop_assert_eq!(names(&bounded), names(&unbounded));
            }
        }

        #[test]
        fn complete_result_bounded_pattern_search_agrees_with_unbounded_search(
            search_type in search_types(),
            max_depth in 0_u64..=4,
            max_results in 0_usize..=7,
        ) {
            let definition = definition();
            let result_variable = result_variable();
            let target = Pattern {
                term: Term::variable(result_variable.clone()),
                constraints: Vec::new(),
            };
            let options = SearchOptions {
                search_type,
                max_depth,
                max_results: Some(max_results),
                ..SearchOptions::default()
            };
            let bounded = search_pattern(&definition, initial(&definition), &target, options.clone());
            if bounded.is_complete() {
                let unbounded = search_pattern(
                    &definition,
                    initial(&definition),
                    &target,
                    SearchOptions { max_results: None, ..options },
                );
                prop_assert_eq!(
                    pattern_result_names(&bounded, &result_variable),
                    pattern_result_names(&unbounded, &result_variable),
                );
            }
        }

        #[test]
        fn bounded_search_incompleteness_never_invents_states(
            search_type in search_types(),
            max_depth in 0_u64..=4,
            max_breadth in 0_usize..=7,
            max_results in 0_usize..=7,
        ) {
            let definition = definition();
            let bounded = search_graph(
                &definition,
                initial(&definition),
                SearchOptions {
                    search_type,
                    max_depth,
                    max_breadth: Some(max_breadth),
                    max_results: Some(max_results),
                    ..SearchOptions::default()
                },
            );
            prop_assume!(!bounded.is_complete());

            let selected = search_graph(
                &definition,
                initial(&definition),
                SearchOptions {
                    search_type,
                    max_depth,
                    ..SearchOptions::default()
                },
            );
            let closure = search_graph(
                &definition,
                initial(&definition),
                SearchOptions { search_type: SearchType::Star, ..SearchOptions::default() },
            );
            let selected_names = names(&selected);
            let closure_names = names(&closure);

            prop_assert!(names(&bounded).is_subset(&selected_names));
            for marker in &bounded.incomplete {
                match marker {
                    IncompleteSearch::DepthBound { state, .. } => {
                        prop_assert!(closure_names.contains(&state_name(state)));
                    }
                    IncompleteSearch::BreadthBound { states, .. } => {
                        for state in states {
                            prop_assert!(closure_names.contains(&state_name(state)));
                        }
                    }
                    other => prop_assert!(false, "unexpected marker for finite fixture: {other:?}"),
                }
            }
        }

        #[test]
        fn bounded_properties_hold_on_the_converging_fixture(
            search_type in search_types(),
            max_depth in 0_u64..=4,
            max_results in 0_usize..=7,
        ) {
            let definition = converging_definition();
            let options = SearchOptions {
                search_type,
                max_depth,
                max_results: Some(max_results),
                ..SearchOptions::default()
            };
            let bounded = search_graph(&definition, initial(&definition), options.clone());
            if bounded.is_complete() {
                let unbounded = search_graph(
                    &definition,
                    initial(&definition),
                    SearchOptions { max_results: None, ..options },
                );
                prop_assert_eq!(names(&bounded), names(&unbounded));
            }
        }

        #[test]
        fn complete_result_bounded_path_search_agrees_with_unbounded_search(
            cyclic in any::<bool>(),
            search_type in search_types(),
            max_depth in 0_u64..=4,
            max_results in 0_usize..=7,
        ) {
            let definition = diamond_definition(cyclic);
            let options = SearchOptions {
                search_type,
                max_depth,
                max_results: Some(max_results),
                ..SearchOptions::default()
            };
            let bounded = search_paths(&definition, initial(&definition), options.clone());
            if bounded.is_complete() {
                let unbounded = search_paths(
                    &definition,
                    initial(&definition),
                    SearchOptions { max_results: None, ..options },
                );
                prop_assert_eq!(
                    bounded
                        .witnesses
                        .into_iter()
                        .map(|witness| witness.id)
                        .collect::<BTreeSet<_>>(),
                    unbounded
                        .witnesses
                        .into_iter()
                        .map(|witness| witness.id)
                        .collect::<BTreeSet<_>>(),
                );
            }
        }
    }

    #[test]
    fn state_search_deduplicates_converging_paths() {
        let definition = converging_definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
        );

        assert_eq!(
            names(&result),
            BTreeSet::from(["final1".into(), "final2".into()])
        );
        assert_eq!(
            result
                .states
                .iter()
                .filter(|state| state_name(state) == "final1")
                .count(),
            1
        );
        assert_eq!(result.modality(), ResultModality::StateSet);
    }

    #[test]
    fn builtin_effect_observer_preserves_state_search_results() {
        let definition = diamond_definition(false);
        let expected = search_graph(&definition, initial(&definition), SearchOptions::default());
        let mut observed = Vec::new();
        let actual = search_graph_with_solver_and_observer(
            &definition,
            initial(&definition),
            SearchOptions::default(),
            &NoSolver,
            |effect| observed.push(effect.clone()),
        );

        assert_eq!(actual, expected);
        assert_eq!(observed, actual.effects);
    }

    #[test]
    fn pattern_bound_stops_effects_and_the_effect_observer() {
        let definition = interleaving_definition();
        let initial = pattern(&definition, "state{}(a0{}(), b0{}(), c0{}())");
        let options = SearchOptions {
            search_type: SearchType::Star,
            ..SearchOptions::default()
        };
        let target = Pattern {
            term: Term::variable(result_variable()),
            constraints: Vec::new(),
        };
        let pattern_result = search_pattern(
            &definition,
            initial.clone(),
            &target,
            SearchOptions {
                max_results: Some(2),
                ..options.clone()
            },
        );

        let mut retained = 0;
        let mut observed = Vec::new();
        let graph_result = search_graph_collecting(
            &definition,
            vec![initial],
            RequestNames::default(),
            options,
            &NoSolver,
            None,
            |effect| observed.push(effect.clone()),
            |_| {
                retained += 1;
                retained == 2
            },
            None,
        );

        assert_eq!(pattern_result.matches.len(), 2);
        // Expanding the initial state commits all three sibling effects. Reaching the bound on
        // the first depth-one result prevents every deeper effect.
        assert_eq!(
            pattern_result.effects,
            [
                BuiltinEffect::UserLog("a0".into()),
                BuiltinEffect::UserLog("b0".into()),
                BuiltinEffect::UserLog("c0".into()),
            ]
        );
        assert_eq!(pattern_result.incomplete, []);
        assert!(
            matches!(pattern_result.end, SearchEnd::ResultBound(_)),
            "{:?}",
            pattern_result.end
        );
        assert_eq!(graph_result.states.len(), 2);
        assert_eq!(observed, graph_result.effects);
        assert_eq!(graph_result.effects, pattern_result.effects);
        assert_eq!(graph_result.incomplete, []);
        assert!(
            matches!(graph_result.end, SearchEnd::ResultBound(_)),
            "{:?}",
            graph_result.end
        );
    }

    #[test]
    fn observed_search_retains_branch_local_transition_streams() {
        let definition = definition();
        let result = search_graph_observed(
            &definition,
            initial(&definition),
            SearchOptions::default(),
            &ObservationOptions::all(),
        );

        assert_eq!(result.states.len(), 2);
        assert_eq!(
            result
                .states
                .iter()
                .map(|state| {
                    state
                        .observations
                        .iter()
                        .filter_map(|event| match event {
                            ObservationEvent::Transition(observation) => {
                                Some(observation.id.rule.as_str())
                            }
                            ObservationEvent::Evaluation(_) => None,
                            ObservationEvent::Uncommitted(_) => {
                                panic!("search cannot retain a rolled-back transition")
                            }
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([
                vec!["initial-next1", "next1-final1"],
                vec!["initial-next2", "next2-final2"],
            ])
        );
        assert!(
            result
                .states
                .iter()
                .all(|state| state.branch.len() == state.depth as usize)
        );
    }

    #[test]
    fn observed_search_preserves_non_observation_outputs() {
        let definition = definition();
        let initial = initial(&definition);
        let expected = search_graph(&definition, initial.clone(), SearchOptions::default());
        let mut actual = search_graph_observed(
            &definition,
            initial,
            SearchOptions::default(),
            &ObservationOptions::all(),
        );

        assert!(
            actual
                .states
                .iter()
                .all(|state| !state.observations.is_empty())
        );
        for state in &mut actual.states {
            state.branch.clear();
            state.observations.clear();
        }
        assert_eq!(actual, expected);
    }

    #[test]
    fn path_search_returns_a_witness_per_distinct_path() {
        let definition = diamond_definition(false);
        let result = search_paths(&definition, initial(&definition), SearchOptions::default());

        assert_eq!(result.modality(), ResultModality::PathSet);
        assert_eq!(result.witnesses.len(), 2);
        assert_eq!(
            result
                .witnesses
                .iter()
                .map(|witness| witness
                    .id
                    .iter()
                    .map(|transition| transition.rule.as_str())
                    .collect::<Vec<_>>())
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([
                vec!["initial-left", "left-merged"],
                vec!["initial-right", "right-merged"],
            ])
        );
    }

    #[test]
    fn observed_path_search_retains_each_witness_stream() {
        let definition = diamond_definition(false);
        let result = search_paths_observed(
            &definition,
            initial(&definition),
            SearchOptions::default(),
            &ObservationOptions::all(),
        );

        assert_eq!(result.witnesses.len(), 2);
        assert!(result.witnesses.iter().all(|witness| {
            witness
                .observations
                .iter()
                .filter_map(|event| match event {
                    ObservationEvent::Transition(observation) => Some(&observation.id),
                    ObservationEvent::Evaluation(_) => None,
                    ObservationEvent::Uncommitted(_) => {
                        panic!("path search cannot retain a rollback")
                    }
                })
                .eq(witness.id.iter())
        }));
    }

    #[test]
    fn observed_path_search_preserves_non_observation_outputs() {
        let definition = diamond_definition(false);
        let initial = initial(&definition);
        let expected = search_paths(&definition, initial.clone(), SearchOptions::default());
        let mut actual = search_paths_observed(
            &definition,
            initial,
            SearchOptions::default(),
            &ObservationOptions::all(),
        );

        assert!(
            actual
                .witnesses
                .iter()
                .all(|witness| !witness.observations.is_empty())
        );
        for witness in &mut actual.witnesses {
            witness.observations.clear();
        }
        assert_eq!(actual, expected);
    }

    #[test]
    fn observed_pattern_path_search_preserves_witness_streams() {
        let definition = diamond_definition(false);
        let target = pattern(&definition, "merged{}()");
        let result = search_pattern_paths_observed(
            &definition,
            initial(&definition),
            &target,
            SearchOptions::default(),
            &ObservationOptions::all(),
        );

        assert_eq!(result.matches.len(), 2);
        assert!(
            result
                .matches
                .iter()
                .all(|found| found.witness.observations.len() == 2)
        );
    }

    #[test]
    fn bounded_observed_pattern_searches_preserve_retained_streams() {
        fn transition_ids(observations: &[ObservationEvent]) -> Vec<&TransitionId> {
            observations
                .iter()
                .filter_map(|event| match event {
                    ObservationEvent::Transition(observation) => Some(&observation.id),
                    ObservationEvent::Evaluation(_) => None,
                    ObservationEvent::Uncommitted(_) => {
                        panic!("search cannot retain a rolled-back transition")
                    }
                })
                .collect()
        }

        let definition = diamond_definition(false);
        let target = pattern(&definition, "merged{}()");
        let options = SearchOptions {
            max_results: Some(1),
            ..SearchOptions::default()
        };
        let states = search_pattern_observed(
            &definition,
            initial(&definition),
            &target,
            options.clone(),
            &ObservationOptions::all(),
        );
        let paths = search_pattern_paths_observed(
            &definition,
            initial(&definition),
            &target,
            options,
            &ObservationOptions::all(),
        );

        assert_eq!(states.matches.len(), 1);
        assert_eq!(states.incomplete, []);
        assert!(
            matches!(states.end, SearchEnd::ResultBound(_)),
            "{:?}",
            states.end
        );
        assert_eq!(states.matches[0].state.branch.len(), 2);
        assert!(
            transition_ids(&states.matches[0].state.observations)
                .into_iter()
                .eq(&states.matches[0].state.branch)
        );

        assert_eq!(paths.matches.len(), 1);
        assert_eq!(paths.incomplete, []);
        assert!(
            matches!(
                paths.end,
                SearchEnd::ResultBound(Truncation::UnexploredWork(_))
            ),
            "{:?}",
            paths.end
        );
        assert_eq!(paths.matches[0].witness.id.len(), 2);
        assert!(
            transition_ids(&paths.matches[0].witness.observations)
                .into_iter()
                .eq(&paths.matches[0].witness.id)
        );
    }

    #[test]
    fn path_witness_identities_are_deterministic_across_replays() {
        let search = || {
            let definition = diamond_definition(false);
            search_paths(&definition, initial(&definition), SearchOptions::default())
                .witnesses
                .into_iter()
                .map(|witness| witness.id)
                .collect::<Vec<_>>()
        };

        assert_eq!(search(), search());
    }

    #[test]
    fn equal_binding_paths_keep_distinct_trace_identities() {
        let definition = diamond_definition(false);
        let result_variable = result_variable();
        let target = Pattern {
            term: Term::variable(result_variable.clone()),
            constraints: Vec::new(),
        };
        let result = search_pattern_paths(
            &definition,
            initial(&definition),
            &target,
            SearchOptions::default(),
        );

        assert_eq!(result.modality(), ResultModality::PathSet);
        assert_eq!(result.matches.len(), 2);
        assert_eq!(
            result
                .matches
                .iter()
                .map(|found| found.substitution[&result_variable].clone())
                .collect::<BTreeSet<_>>()
                .len(),
            1
        );
        assert_eq!(
            result
                .matches
                .iter()
                .map(|found| found.witness.id.clone())
                .collect::<BTreeSet<_>>()
                .len(),
            2
        );
    }

    #[test]
    fn pattern_path_bound_reports_unchecked_later_witnesses() {
        let definition = diamond_definition(false);
        let target = Pattern {
            term: Term::variable(result_variable()),
            constraints: vec![Predicate::Not(Arc::new(Predicate::Equals(
                pattern(&definition, "merged{}()").term,
                Term::variable(result_variable()),
            )))],
        };
        let result = search_pattern_paths(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Plus,
                max_results: Some(2),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 2);
        assert_eq!(result.incomplete, []);
        assert!(
            matches!(
                result.end,
                SearchEnd::ResultBound(Truncation::UnexploredWork(_))
            ),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn nonmatching_path_witnesses_do_not_consume_the_bound() {
        let definition = diamond_definition(false);
        let result = search_pattern_paths(
            &definition,
            initial(&definition),
            &pattern(&definition, "right{}()"),
            SearchOptions {
                search_type: SearchType::Plus,
                max_results: Some(1),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 1);
        assert_eq!(
            state_name(&witness_search_state(result.matches[0].witness.clone())),
            "right"
        );
        assert_eq!(
            result.matches[0]
                .witness
                .id
                .iter()
                .map(|transition| transition.rule.as_str())
                .collect::<Vec<_>>(),
            ["initial-right"]
        );
        assert_eq!(result.incomplete, []);
        assert!(
            matches!(
                result.end,
                SearchEnd::ResultBound(Truncation::UnexploredWork(_))
            ),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn cycle_control_terminates_path_search_without_duplicate_witnesses() {
        let definition = diamond_definition(true);
        let result = search_paths(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Star,
                ..SearchOptions::default()
            },
        );
        let ids = result
            .witnesses
            .iter()
            .map(|witness| witness.id.clone())
            .collect::<BTreeSet<_>>();

        assert_eq!(ids.len(), result.witnesses.len());
        assert_eq!(result.witnesses.len(), 5);
        assert_eq!(
            result.witnesses.iter().map(|witness| witness.depth).max(),
            Some(2)
        );
        assert!(result.incomplete.is_empty());
    }

    /// Paths that forked share their earlier trace and transition identities: each witness still
    /// lists exactly the steps of its own path, in order, in both.
    #[test]
    fn forked_witnesses_list_their_own_steps_in_trace_and_id() {
        let definition = diamond_definition(true);
        let result = search_paths(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Star,
                ..SearchOptions::default()
            },
        );
        assert_eq!(result.witnesses.len(), 5);
        for witness in &result.witnesses {
            let steps = witness
                .trace
                .iter()
                .filter_map(|entry| match entry.kind {
                    TraceKind::Rewrite => Some(entry.unique_id.clone()),
                    TraceKind::Remainder => Some(format!("remainder:{}", entry.unique_id)),
                    TraceKind::Simplification | TraceKind::Claim => None,
                })
                .collect::<Vec<_>>();
            let ids = witness
                .id
                .iter()
                .map(|id| id.rule.clone())
                .collect::<Vec<_>>();
            assert_eq!(ids, steps, "{witness:?}");
            assert_eq!(ids.len(), usize::try_from(witness.depth).unwrap());
        }
    }

    #[test]
    fn result_bound_truncates_witnesses_and_reports_incompleteness() {
        let definition = diamond_definition(false);
        let result = search_paths(
            &definition,
            initial(&definition),
            SearchOptions {
                max_results: Some(1),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.witnesses.len(), 1);
        assert!(
            matches!(
                result.end,
                SearchEnd::ResultBound(Truncation::FurtherResult(_))
            ),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn exact_witness_bound_on_a_cyclic_graph_is_complete() {
        let definition = diamond_definition(true);
        let result = search_paths(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Star,
                max_results: Some(5),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.witnesses.len(), 5);
        assert!(result.is_complete(), "{result:?}");
    }

    #[test]
    fn pattern_path_bound_reports_unchecked_cycle_candidates() {
        let definition = diamond_definition(true);
        let target = Pattern {
            term: Term::variable(result_variable()),
            constraints: Vec::new(),
        };
        let result = search_pattern_paths(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Star,
                max_results: Some(5),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 5);
        // Raw path search can prove that the bound is exact by continuing until its queued
        // cycle candidates are pruned. Pattern search stops at five matches, so those unchecked
        // candidates conservatively make this result incomplete.
        assert_eq!(result.incomplete, []);
        assert!(
            matches!(
                result.end,
                SearchEnd::ResultBound(Truncation::UnexploredWork(_))
            ),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn a_deduplicated_state_keeps_one_valid_trace() {
        let definition = converging_definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
        );
        let final1 = result
            .states
            .iter()
            .find(|state| state_name(state) == "final1")
            .expect("final1 should be reachable");
        let labels = final1
            .trace
            .iter()
            .filter(|entry| entry.kind == TraceKind::Rewrite)
            .map(|entry| entry.label.as_deref().expect("fixture rules have labels"))
            .collect::<Vec<_>>();

        assert!(
            labels == ["initial-next1", "next1-final1"]
                || labels == ["initial-next2", "next2-final1"],
            "unexpected witness: {labels:?}"
        );
    }

    /// A state the configuration search reports carries the trace of the first path that reached
    /// it at its depth, entry for entry and in order, although a queued state shares its path's
    /// entries with the states it forked from: the path search, which keeps each path's trace in
    /// a vector of its own and explores the paths in the same breadth-first order, reports that
    /// path's trace as the first witness of the state at that depth. Every state of the fixture
    /// but the last forks, and up to three paths rejoin at each state.
    #[test]
    fn a_reported_trace_is_the_first_path_to_its_state() {
        let definition = interleaving_definition();
        let initial = pattern(&definition, "state{}(a0{}(), b0{}(), c0{}())");
        for (search_type, max_depth) in [
            (SearchType::Star, u64::MAX),
            (SearchType::Final, u64::MAX),
            (SearchType::Final, 5),
        ] {
            let options = SearchOptions {
                search_type,
                max_depth,
                ..SearchOptions::default()
            };
            let states = search_graph(&definition, initial.clone(), options.clone());
            let paths = search_paths(&definition, initial.clone(), options);
            let reported = states
                .states
                .iter()
                .chain(states.incomplete.iter().filter_map(|entry| match entry {
                    IncompleteSearch::DepthBound { state, .. } => Some(state),
                    _ => None,
                }))
                .collect::<Vec<_>>();
            assert!(!reported.is_empty(), "{search_type:?} at {max_depth}");
            for state in reported {
                let witness = paths
                    .witnesses
                    .iter()
                    .find(|witness| {
                        witness.depth == state.depth && witness.pattern == state.pattern
                    })
                    .unwrap_or_else(|| panic!("no path reaches {state:?}"));
                assert_eq!(
                    state
                        .trace
                        .iter()
                        .filter(|entry| entry.kind == TraceKind::Rewrite)
                        .count(),
                    usize::try_from(state.depth).unwrap(),
                    "one rewrite entry per step: {:?}",
                    state.trace
                );
                assert_eq!(state.trace, witness.trace, "{search_type:?} at {max_depth}");
            }
        }
    }

    /// A search that retains no trace reports what one that retains them reports, with every
    /// trace empty, and does the same work: nothing the search decides reads a trace.
    #[test]
    fn a_search_without_traces_differs_only_in_its_traces() {
        fn clear(state: &mut SearchState) {
            state.trace.clear();
        }
        fn without_traces(mut result: SearchResult) -> SearchResult {
            result.states.iter_mut().for_each(clear);
            for entry in &mut result.incomplete {
                match entry {
                    IncompleteSearch::BreadthBound { states, .. } => {
                        states.iter_mut().for_each(clear)
                    }
                    IncompleteSearch::DepthBound { state, .. }
                    | IncompleteSearch::Indeterminate { state, .. }
                    | IncompleteSearch::Stopped { state, .. }
                    | IncompleteSearch::Simplification { state, .. }
                    | IncompleteSearch::Match { state, .. }
                    | IncompleteSearch::PlacementBound { state, .. }
                    | IncompleteSearch::Smt { state, .. } => clear(state),
                }
            }
            result
        }
        let definition = interleaving_definition();
        let initial = pattern(&definition, "state{}(a0{}(), b0{}(), c0{}())");
        for (search_type, max_depth, max_breadth) in [
            (SearchType::Star, u64::MAX, None),
            (SearchType::Final, u64::MAX, None),
            (SearchType::Final, 5, None),
            (SearchType::Final, u64::MAX, Some(6)),
        ] {
            let options = SearchOptions {
                search_type,
                max_depth,
                max_breadth,
                ..SearchOptions::default()
            };
            let before = measure::snapshot();
            let retained = search_graph(&definition, initial.clone(), options.clone());
            let middle = measure::snapshot();
            let discarded = search_graph(
                &definition,
                initial.clone(),
                SearchOptions {
                    retain_trace: false,
                    ..options
                },
            );
            let after = measure::snapshot();
            // Some reported state, a result or an incomplete entry's, has a trace to drop.
            assert_ne!(
                without_traces(retained.clone()),
                retained,
                "{search_type:?}"
            );
            assert_eq!(
                without_traces(retained.clone()),
                discarded,
                "{search_type:?} at {max_depth}, breadth {max_breadth:?}"
            );
            assert_eq!(middle.delta(&before), after.delta(&middle));
        }
    }

    #[test]
    fn search_traces_are_always_valid_paths() {
        for definition in [definition(), converging_definition()] {
            for search_type in [
                SearchType::One,
                SearchType::Star,
                SearchType::Plus,
                SearchType::Final,
            ] {
                let result = search_graph(
                    &definition,
                    initial(&definition),
                    SearchOptions {
                        search_type,
                        ..SearchOptions::default()
                    },
                );
                for state in result.states {
                    let mut current = "initial";
                    let mut rewrite_count = 0;
                    for entry in &state.trace {
                        if entry.kind != TraceKind::Rewrite {
                            continue;
                        }
                        let label = entry.label.as_deref().expect("fixture rules have labels");
                        current = match (current, label) {
                            ("initial", "initial-next1") => "next1",
                            ("initial", "initial-next2") => "next2",
                            ("next1", "next1-final1") => "final1",
                            ("next2", "next2-final1") => "final1",
                            ("next2", "next2-final2") => "final2",
                            edge => panic!("invalid trace edge {edge:?} in {:?}", state.trace),
                        };
                        rewrite_count += 1;
                    }
                    assert_eq!(rewrite_count, state.depth, "{:?}", state.trace);
                    assert_eq!(current, state_name(&state), "{:?}", state.trace);
                }
            }
        }
    }

    fn search(search_type: SearchType) -> SearchResult {
        let definition = definition();
        search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type,
                ..SearchOptions::default()
            },
        )
    }

    #[test]
    fn one_selects_exactly_one_step() {
        let result = search(SearchType::One);
        assert_eq!(
            names(&result),
            BTreeSet::from(["next1".into(), "next2".into()])
        );
        assert!(result.incomplete.is_empty());
    }

    #[test]
    fn star_selects_the_reflexive_transitive_closure() {
        let result = search(SearchType::Star);
        assert_eq!(
            names(&result),
            BTreeSet::from([
                "initial".into(),
                "next1".into(),
                "next2".into(),
                "final1".into(),
                "final2".into(),
            ])
        );
        assert!(result.incomplete.is_empty());
    }

    #[test]
    fn plus_selects_the_strict_transitive_closure() {
        let result = search(SearchType::Plus);
        assert_eq!(
            names(&result),
            BTreeSet::from([
                "next1".into(),
                "next2".into(),
                "final1".into(),
                "final2".into(),
            ])
        );
        assert!(result.incomplete.is_empty());
    }

    #[test]
    fn final_selects_only_irreducible_configurations() {
        let result = search(SearchType::Final);
        assert_eq!(
            names(&result),
            BTreeSet::from(["final1".into(), "final2".into()])
        );
        assert!(result.incomplete.is_empty());
    }

    #[test]
    #[cfg(feature = "z3")]
    fn queued_remainders_follow_normal_search_selection() {
        let definition = conditional_remainder_definition();
        let initial = pattern(&definition, "initial{}(X:SortInt{})");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        for search_type in [SearchType::Star, SearchType::Plus, SearchType::Final] {
            let options = SearchOptions {
                search_type,
                ..SearchOptions::default()
            };
            let graph =
                search_graph_with_solver(&definition, initial.clone(), options.clone(), &solver);
            assert!(graph.incomplete.is_empty(), "{search_type:?}: {graph:#?}");
            assert_eq!(
                graph
                    .states
                    .iter()
                    .filter(|state| state
                        .trace
                        .iter()
                        .any(|entry| entry.kind == TraceKind::Remainder))
                    .count(),
                1,
                "{search_type:?}: {graph:#?}"
            );

            let paths = search_paths_with_solver(&definition, initial.clone(), options, &solver);
            assert!(paths.incomplete.is_empty(), "{search_type:?}: {paths:#?}");
            assert_eq!(
                paths
                    .witnesses
                    .iter()
                    .filter(|witness| witness
                        .trace
                        .iter()
                        .any(|entry| entry.kind == TraceKind::Remainder))
                    .count(),
                1,
                "{search_type:?}: {paths:#?}"
            );
        }
    }

    /// A remainder is compared with the keys of its own depth after the search has popped a
    /// deeper state, so the keys of a depth are kept while a state of that depth is queued:
    /// the second remainder is dropped as a duplicate of the first and reported once.
    #[test]
    #[cfg(feature = "z3")]
    fn a_remainder_popped_after_a_deeper_state_is_deduplicated() {
        let definition = rejoining_remainders_definition();
        let initial = pattern(&definition, "initial{}(X:SortInt{})");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let before = measure::snapshot();
        let graph = search_graph_with_solver(
            &definition,
            initial,
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
            &solver,
        );
        let counted = measure::snapshot().delta(&before);
        assert!(graph.incomplete.is_empty(), "{graph:#?}");
        let remainders = graph
            .states
            .iter()
            .filter(|state| {
                state
                    .trace
                    .iter()
                    .any(|entry| entry.kind == TraceKind::Remainder)
            })
            .collect::<Vec<_>>();
        assert_eq!(remainders.len(), 1, "{graph:#?}");
        assert_eq!(remainders[0].depth, 1);
        // The initial state, its two successors, their two successors and their two remainders.
        assert_eq!(counted.get(Counter::SearchStatesVisited), 7);
        assert_eq!(counted.get(Counter::SearchStatesDeduplicated), 1);
    }

    /// The floor of a frontier holding a remainder behind deeper successors is the remainder's
    /// depth, whatever the depth of the state being expanded; the keys below the floor go.
    #[test]
    fn the_floor_waits_for_a_remainder_queued_behind_deeper_successors() {
        let definition = definition();
        let work = |depth| SearchWorkState {
            state: SearchState {
                pattern: initial(&definition),
                depth,
                trace: Vec::new(),
                branch: Vec::new(),
                observations: Vec::new(),
                diagnostics: Vec::new(),
                written: Vec::new(),
            },
            trace: PathTrace::default(),
            observation: None,
            diagnostics: PathDiagnostics::new_request(),
            kind: QueuedStateKind::Rewritable,
            rule: None,
            normalization: None,
            owed: OwedState::default(),
            parent: None,
        };
        let mut frontier = SearchFrontier::with_capacity(4);
        for depth in [1, 2, 1, 2] {
            frontier.push_back(work(depth));
        }
        let popped = |frontier: &mut SearchFrontier| {
            let depth = frontier.pop_front().ok().unwrap().state.depth;
            (depth, frontier.floor(depth))
        };
        assert_eq!(popped(&mut frontier), (1, 1));
        assert_eq!(popped(&mut frontier), (2, 1));
        assert_eq!(popped(&mut frontier), (1, 1));
        assert_eq!(popped(&mut frontier), (2, 2));
        assert!(frontier.pop_front().is_err());

        let mut expanded = BTreeMap::<u64, std::collections::HashSet<(Pattern, bool)>>::new();
        for depth in [1, 2, 3] {
            expanded.entry(depth).or_default();
        }
        forget_depths_below(&mut expanded, 2);
        assert_eq!(expanded.keys().copied().collect::<Vec<_>>(), [2, 3]);
    }

    #[test]
    fn result_bound_stops_the_breadth_first_search() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::One,
                max_results: Some(1),
                ..SearchOptions::default()
            },
        );

        assert_eq!(names(&result), BTreeSet::from(["next1".into()]));
        assert_eq!(result.incomplete, []);
        assert!(
            matches!(result.end, SearchEnd::ResultBound(_)),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn exhausting_the_graph_exactly_at_the_result_bound_is_complete() {
        let definition = definition();
        for (search_type, bound, expected) in [
            (SearchType::One, 2, ["next1", "next2"].as_slice()),
            (SearchType::Final, 2, ["final1", "final2"].as_slice()),
            (
                SearchType::Star,
                5,
                ["initial", "next1", "next2", "final1", "final2"].as_slice(),
            ),
        ] {
            let result = search_graph(
                &definition,
                initial(&definition),
                SearchOptions {
                    search_type,
                    max_results: Some(bound),
                    ..SearchOptions::default()
                },
            );
            assert_eq!(
                names(&result),
                expected.iter().map(|name| (*name).to_owned()).collect(),
                "{search_type:?}"
            );
            assert!(result.is_complete(), "{search_type:?}: {result:?}");
        }
    }

    #[test]
    fn result_bound_at_the_depth_bound_still_reports_truncation() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Star,
                max_depth: 1,
                max_results: Some(3),
                ..SearchOptions::default()
            },
        );

        assert_eq!(
            names(&result),
            BTreeSet::from(["initial".into(), "next1".into(), "next2".into()])
        );
        // `next1` was already reported as depth-bound before the result bound fired on `next2`.
        assert!(
            matches!(
                result.incomplete.as_slice(),
                [IncompleteSearch::DepthBound { .. }]
            ),
            "{:?}",
            result.incomplete
        );
        assert!(
            matches!(result.end, SearchEnd::ResultBound(_)),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn zero_result_bounds_are_reported_as_incomplete() {
        let definition = definition();
        let options = SearchOptions {
            search_type: SearchType::Star,
            max_results: Some(0),
            ..SearchOptions::default()
        };
        let graph = search_graph(&definition, initial(&definition), options.clone());
        assert!(graph.states.is_empty());
        assert_eq!(graph.incomplete, []);
        assert!(
            matches!(graph.end, SearchEnd::ResultBound(_)),
            "{:?}",
            graph.end
        );

        let target = Pattern {
            term: Term::variable(Variable::new("Result", Sort::simple("SortS"))),
            constraints: Vec::new(),
        };
        let pattern = search_pattern(&definition, initial(&definition), &target, options.clone());
        assert!(pattern.matches.is_empty());
        assert_eq!(pattern.incomplete, []);
        assert!(
            matches!(pattern.end, SearchEnd::ResultBound(_)),
            "{:?}",
            pattern.end
        );
    }

    #[test]
    fn zero_bounds_on_an_empty_initial_frontier_are_complete() {
        // An initial disjunction without a branch denotes no state, so a search from it has
        // nothing to explore: a zero result bound or a zero breadth bound leaves no work behind,
        // and its empty result set is complete.
        let definition = definition();
        let target = Pattern {
            term: Term::variable(result_variable()),
            constraints: Vec::new(),
        };
        for options in [
            SearchOptions {
                max_results: Some(0),
                ..SearchOptions::default()
            },
            SearchOptions {
                max_breadth: Some(0),
                ..SearchOptions::default()
            },
        ] {
            let graph = search_graph_disjunction_with_solver_and_observer(
                &definition,
                Vec::new(),
                options.clone(),
                &NoSolver,
                |_| {},
            );
            assert!(graph.states.is_empty());
            assert!(graph.is_complete(), "{options:?}: {graph:?}");

            let pattern = search_pattern_disjunction_with_solver(
                &definition,
                Vec::new(),
                &target,
                options.clone(),
                &NoSolver,
            );
            assert!(pattern.matches.is_empty());
            assert!(pattern.is_complete(), "{options:?}: {pattern:?}");
        }
    }

    #[test]
    fn pattern_result_bound_reports_mid_collection_truncation() {
        let definition = definition();
        let target = Pattern {
            term: Term::variable(Variable::new("Result", Sort::simple("SortS"))),
            constraints: Vec::new(),
        };
        let result = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Final,
                max_results: Some(1),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 1);
        assert_eq!(result.incomplete, []);
        assert!(
            matches!(result.end, SearchEnd::ResultBound(_)),
            "{:?}",
            result.end
        );

        let result = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Final,
                max_results: Some(2),
                ..SearchOptions::default()
            },
        );
        assert_eq!(result.matches.len(), 2);
        assert!(result.is_complete(), "{result:?}");
    }

    #[test]
    fn selective_pattern_bound_skips_nonmatches_and_honors_constraints() {
        let definition = definition();
        let result_variable = result_variable();
        let target = Pattern {
            term: Term::variable(result_variable.clone()),
            constraints: vec![Predicate::Not(Arc::new(Predicate::Equals(
                pattern(&definition, "final1{}()").term,
                Term::variable(result_variable.clone()),
            )))],
        };
        let result = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Final,
                max_results: Some(1),
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 1);
        assert_eq!(
            result.matches[0].substitution[&result_variable],
            pattern(&definition, "final2{}()").term
        );
        assert!(result.matches[0].constraints.is_empty());
        assert!(result.is_complete(), "{result:?}");
    }

    #[test]
    fn duplicate_pattern_projections_do_not_consume_the_bound() {
        let definition = definition();
        let initial = |variable: &str| Pattern {
            term: pattern(&definition, "final1{}()").term,
            constraints: vec![Predicate::Equals(
                Term::variable(Variable::new(variable, Sort::simple("SortS"))),
                pattern(&definition, "final2{}()").term,
            )],
        };
        let alternatives = vec![initial("Hidden1"), initial("Hidden2")];
        let graph = search_graph_disjunction_with_solver_and_observer(
            &definition,
            alternatives.clone(),
            SearchOptions::default(),
            &NoSolver,
            |_| {},
        );
        assert_eq!(graph.states.len(), 2);

        let result = search_pattern_disjunction_with_solver(
            &definition,
            alternatives,
            &pattern(&definition, "final1{}()"),
            SearchOptions {
                max_results: Some(2),
                ..SearchOptions::default()
            },
            &NoSolver,
        );

        assert_eq!(result.matches.len(), 1);
        assert!(result.matches[0].substitution.is_empty());
        assert!(result.matches[0].constraints.is_empty());
        assert!(result.is_complete(), "{result:?}");
    }

    #[test]
    fn bounded_pattern_search_stops_on_an_infinite_result_stream() {
        let definition = infinite_result_definition();
        let result_variable = Variable::new("Result", Sort::simple("SortNat"));
        let target = pattern(&definition, "done{}(Result:SortNat{})");
        let expected = [
            "zero{}()",
            "successor{}(zero{}())",
            "successor{}(successor{}(zero{}()))",
            "successor{}(successor{}(successor{}(zero{}())))",
            "successor{}(successor{}(successor{}(successor{}(zero{}()))))",
        ]
        .map(|source| pattern(&definition, source).term);
        let options = SearchOptions {
            search_type: SearchType::Final,
            max_results: Some(5),
            ..SearchOptions::default()
        };

        let states = search_pattern(
            &definition,
            pattern(&definition, "loop{}(zero{}())"),
            &target,
            options.clone(),
        );
        assert_eq!(states.matches.len(), 5);
        assert_eq!(
            states
                .matches
                .iter()
                .map(|found| found.substitution[&result_variable].clone())
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(states.incomplete, []);
        assert!(
            matches!(states.end, SearchEnd::ResultBound(_)),
            "{:?}",
            states.end
        );

        let paths = search_pattern_paths(
            &definition,
            pattern(&definition, "loop{}(zero{}())"),
            &target,
            options.clone(),
        );
        assert_eq!(paths.matches.len(), 5);
        assert_eq!(
            paths
                .matches
                .iter()
                .map(|found| found.substitution[&result_variable].clone())
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(paths.incomplete, []);
        assert!(
            matches!(
                paths.end,
                SearchEnd::ResultBound(Truncation::UnexploredWork(_))
            ),
            "{:?}",
            paths.end
        );
    }

    #[test]
    fn zero_pattern_path_bound_does_not_traverse() {
        let definition = infinite_result_definition();
        let result = search_pattern_paths(
            &definition,
            pattern(&definition, "loop{}(zero{}())"),
            &pattern(&definition, "done{}(Result:SortNat{})"),
            SearchOptions {
                search_type: SearchType::Final,
                max_results: Some(0),
                ..SearchOptions::default()
            },
        );

        assert!(result.matches.is_empty());
        assert!(result.effects.is_empty());
        assert_eq!(result.incomplete, []);
        assert!(
            matches!(
                result.end,
                SearchEnd::ResultBound(Truncation::UnexploredWork(_))
            ),
            "{:?}",
            result.end
        );
    }

    #[test]
    fn breadth_bound_reports_the_live_search_frontier() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                max_breadth: Some(1),
                ..SearchOptions::default()
            },
        );

        assert!(result.states.is_empty());
        let [
            IncompleteSearch::BreadthBound {
                states: frontier, ..
            },
        ] = result.incomplete.as_slice()
        else {
            panic!(
                "expected a breadth-bound frontier, found {:?}",
                result.incomplete
            );
        };
        assert!(
            matches!(result.end, SearchEnd::BreadthBound(_)),
            "{:?}",
            result.end
        );
        assert_eq!(
            frontier
                .iter()
                .map(|state| match state.pattern.term.kind() {
                    TermKind::Application { symbol, .. } => symbol.name.as_ref(),
                    other => panic!("expected an application, found {other:?}"),
                })
                .collect::<Vec<_>>(),
            vec!["next1", "next2"]
        );
    }

    #[test]
    fn zero_breadth_reports_the_initial_search_frontier() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                max_breadth: Some(0),
                ..SearchOptions::default()
            },
        );

        assert!(result.states.is_empty());
        let [
            IncompleteSearch::BreadthBound {
                states: frontier, ..
            },
        ] = result.incomplete.as_slice()
        else {
            panic!(
                "expected a breadth-bound frontier, found {:?}",
                result.incomplete
            );
        };
        assert!(
            matches!(result.end, SearchEnd::BreadthBound(_)),
            "{:?}",
            result.end
        );
        assert_eq!(frontier.len(), 1);
        assert_eq!(frontier[0].depth, 0);
        assert!(matches!(
            frontier[0].pattern.term.kind(),
            TermKind::Application { symbol, .. } if symbol.name.as_ref() == "initial"
        ));
    }

    #[test]
    fn final_search_recognizes_a_normal_form_at_the_depth_bound() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                max_depth: 2,
                ..SearchOptions::default()
            },
        );

        assert_eq!(
            names(&result),
            BTreeSet::from(["final1".into(), "final2".into()])
        );
        assert_eq!(
            result
                .incomplete
                .iter()
                .filter(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
                .count(),
            2
        );
    }

    #[test]
    fn final_search_reports_rewritable_states_at_the_depth_bound() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                max_depth: 1,
                ..SearchOptions::default()
            },
        );

        assert_eq!(
            names(&result),
            BTreeSet::from(["next1".into(), "next2".into()])
        );
        assert_eq!(
            result
                .incomplete
                .iter()
                .filter(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
                .count(),
            2
        );
    }

    #[test]
    fn final_search_at_depth_zero_reports_the_initial_state() {
        let definition = definition();
        let result = search_graph(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                max_depth: 0,
                ..SearchOptions::default()
            },
        );

        assert_eq!(names(&result), BTreeSet::from(["initial".into()]));
        assert!(matches!(
            result.incomplete.as_slice(),
            [IncompleteSearch::DepthBound { state, .. }] if state.depth == 0
        ));
    }

    #[test]
    fn final_search_merges_stuck_and_depth_bound_states() {
        let definition = search_bound_definition();
        for (max_depth, expected) in [
            (2, BTreeSet::from(["c".into(), "d".into()])),
            (3, BTreeSet::from(["c".into(), "e".into()])),
        ] {
            let result = search_graph(
                &definition,
                pattern(&definition, "a{}()"),
                SearchOptions {
                    search_type: SearchType::Final,
                    max_depth,
                    ..SearchOptions::default()
                },
            );

            assert_eq!(names(&result), expected, "depth {max_depth}");
            assert_eq!(
                result
                    .incomplete
                    .iter()
                    .filter(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
                    .count(),
                1,
                "depth {max_depth}"
            );
        }
    }

    #[test]
    fn final_search_does_not_step_at_the_depth_bound() {
        let definition = rewrite_simplification_failure_definition();
        let result = search_graph(
            &definition,
            pattern(&definition, "initial{}()"),
            SearchOptions {
                search_type: SearchType::Final,
                max_depth: 0,
                max_simplification_iterations: 1,
                ..SearchOptions::default()
            },
        );

        assert_eq!(names(&result), BTreeSet::from(["initial".into()]));
        assert!(matches!(
            result.incomplete.as_slice(),
            [IncompleteSearch::DepthBound { .. }]
        ));
    }

    #[test]
    fn vacuous_states_are_never_search_results() {
        let definition = definition();
        let vacuous = Pattern {
            term: initial(&definition).term,
            constraints: vec![Predicate::False],
        };

        for search_type in [
            SearchType::One,
            SearchType::Star,
            SearchType::Plus,
            SearchType::Final,
        ] {
            let result = search_graph(
                &definition,
                vacuous.clone(),
                SearchOptions {
                    search_type,
                    max_depth: 0,
                    ..SearchOptions::default()
                },
            );
            assert!(result.states.is_empty(), "{search_type:?}");
        }
    }

    #[test]
    fn search_frontier_recombines_paths_that_reach_a_configuration_at_the_same_depth() {
        // A search asks for the configurations reachable from the initial one, a set, and the
        // rewrite steps available from a configuration depend on that configuration alone, not
        // on the path that reached it. Paths that reach one configuration at the same depth
        // therefore have the same continuations within the remaining depth bound, so expanding
        // it once per depth loses no result, and the work per step is bounded by the number of
        // distinct configurations, not by the number of interleavings that reach them.
        let definition = interleaving_definition();
        let initial = pattern(&definition, "state{}(a0{}(), b0{}(), c0{}())");

        // Within six steps: 54 configurations, each rule application is one of the 114 edges
        // of the state graph below the cut, and the cut holds each of its ten configurations
        // once (510 interleavings reach them).
        let result = search_graph(
            &definition,
            initial.clone(),
            SearchOptions {
                search_type: SearchType::Star,
                max_depth: 6,
                ..SearchOptions::default()
            },
        );
        assert_eq!(result.states.len(), 54);
        let cut = result
            .incomplete
            .iter()
            .map(|entry| match entry {
                IncompleteSearch::DepthBound { state, .. } => &state.pattern.term,
                other => panic!("expected a depth-bound report, found {other:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(cut.iter().collect::<BTreeSet<_>>().len(), 10);
        assert_eq!(cut.len(), 10);
        assert_eq!(result.effects.len(), 114);

        // The complete final search: one final configuration reached by 144 rule applications,
        // the edges of the lattice, not the 5247 edges of the interleaving tree.
        let result = search_graph(
            &definition,
            initial,
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
        );
        assert_eq!(
            result
                .states
                .iter()
                .map(|state| state.pattern.term.clone())
                .collect::<Vec<_>>(),
            vec![pattern(&definition, "state{}(a3{}(), b3{}(), c3{}())").term]
        );
        assert!(result.incomplete.is_empty(), "{:?}", result.incomplete);
        assert_eq!(result.effects.len(), 144);
    }

    #[test]
    fn final_path_search_reports_witnesses_at_the_depth_bound() {
        let definition = definition();
        let result = search_paths(
            &definition,
            initial(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                max_depth: 1,
                ..SearchOptions::default()
            },
        );

        assert_eq!(
            result
                .witnesses
                .iter()
                .map(|witness| match witness.pattern.term.kind() {
                    TermKind::Application { symbol, .. } => symbol.name.to_string(),
                    other => panic!("expected an application, found {other:?}"),
                })
                .collect::<BTreeSet<_>>(),
            BTreeSet::from(["next1".into(), "next2".into()])
        );
        assert_eq!(
            result
                .incomplete
                .iter()
                .filter(|entry| matches!(entry, IncompleteSearch::DepthBound { .. }))
                .count(),
            2
        );
    }

    #[test]
    fn pattern_search_returns_substitutions_for_matching_states() {
        let definition = definition();
        let result_variable = Variable::new("Result", Sort::simple("SortS"));
        let target = Pattern {
            term: Term::variable(result_variable.clone()),
            constraints: Vec::new(),
        };

        let result = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 2);
        assert_eq!(
            result
                .matches
                .iter()
                .map(|found| match found.substitution[&result_variable].kind() {
                    TermKind::Application { symbol, .. } => symbol.name.to_string(),
                    other => panic!("expected an application, found {other:?}"),
                })
                .collect::<BTreeSet<_>>(),
            BTreeSet::from(["final1".into(), "final2".into()])
        );
        assert!(result.incomplete.is_empty());
    }

    #[test]
    fn matches_each_disjunction_alternative_independently() {
        let definition = definition();
        let result_variable = Variable::new("Result", Sort::simple("SortS"));
        let target = Pattern {
            term: Term::variable(result_variable.clone()),
            constraints: Vec::new(),
        };
        let subjects = [
            pattern(&definition, "final1{}()"),
            pattern(&definition, "final2{}()"),
        ];

        let matches = match_disjunction(&definition, &target, &subjects)
            .expect("no stop is armed")
            .unwrap();

        assert_eq!(matches.len(), 2);
        assert_eq!(
            matches
                .iter()
                .map(|found| match found.substitution[&result_variable].kind() {
                    TermKind::Application { symbol, .. } => symbol.name.to_string(),
                    other => panic!("expected an application, found {other:?}"),
                })
                .collect::<BTreeSet<_>>(),
            BTreeSet::from(["final1".into(), "final2".into()])
        );
        assert!(matches.iter().all(|found| found.constraints.is_empty()));
    }

    /// `initial` is apart from `final1` and `final2` in every reading of
    /// kk:t396-ctor-attribute-alone: no sentence of [`definition`] equates those constructors
    /// (t396 (4)), so the alternatives are refuted reading nothing. The contrast is the cause:
    /// against `cell(final2, final2)`, `cell` carrying `unit{}()`, the default
    /// `constructors-unless-equated` states no no confusion (t396 (11), ruling a8), so the
    /// alternative is left undecided after a default scope records that reading.
    #[test]
    fn disjunction_matching_returns_top_only_for_an_exact_alternative() {
        use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, ReadingMode, ReadingScope};
        let unit_cell = BackendDefinition::internalize(
            &parse_definition(
                r#"[]
                module SEARCH
                    sort SortS{} []
                    symbol initial{}() : SortS{} [constructor{}()]
                    symbol final1{}() : SortS{} [constructor{}()]
                    symbol final2{}() : SortS{} [constructor{}()]
                    symbol cell{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(final1{}())]
                endmodule []"#,
            )
            .expect("definition should parse"),
            "SEARCH",
        )
        .expect("definition should internalize");
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let found = match_disjunction(
                &unit_cell,
                &initial(&unit_cell),
                &[pattern(&unit_cell, "cell{}(final2{}(), final2{}())")],
            )
            .expect("no stop is armed");
            assert!(found.is_err(), "{found:?}");
            assert_eq!(scope.readings(), [CONSTRUCTORS_UNLESS_EQUATED]);
        }
        let definition = definition();
        let scope = ReadingScope::enter(ReadingMode::Default);
        let target = initial(&definition);
        let absent = [
            pattern(&definition, "final1{}()"),
            pattern(&definition, "final2{}()"),
        ];
        let present = [pattern(&definition, "final1{}()"), initial(&definition)];

        assert!(
            match_disjunction(&definition, &target, &absent)
                .expect("no stop is armed")
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            match_disjunction(&definition, &target, &present)
                .expect("no stop is armed")
                .unwrap(),
            vec![PatternMatch {
                substitution: Substitution::new(),
                constraints: Vec::new(),
            }]
        );
        assert!(scope.readings().is_empty(), "{:?}", scope.readings());
    }

    #[test]
    fn disjunction_matching_retains_predicates_without_an_smt_decision() {
        let definition = definition();
        let variable = Term::variable(Variable::new("X", Sort::simple("SortS")));
        let unresolved = Predicate::Not(Arc::new(Predicate::Equals(
            variable,
            pattern(&definition, "final1{}()").term,
        )));
        let subject = Pattern {
            term: initial(&definition).term,
            constraints: vec![unresolved.clone()],
        };

        let matches = match_disjunction(&definition, &initial(&definition), &[subject])
            .expect("no stop is armed")
            .unwrap();

        assert_eq!(
            matches,
            vec![PatternMatch {
                substitution: Substitution::new(),
                constraints: vec![unresolved],
            }]
        );
    }

    #[test]
    fn concrete_pattern_search_reports_reachability() {
        let definition = definition();
        let target = pattern(&definition, "initial{}()");

        let reachable = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Star,
                ..SearchOptions::default()
            },
        );
        let unreachable = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
        );

        assert_eq!(reachable.matches.len(), 1);
        assert!(reachable.matches[0].substitution.is_empty());
        assert!(unreachable.matches.is_empty());
    }

    #[test]
    fn constrained_kore_search_patterns_filter_solutions() {
        let definition = definition();
        let syntax = parse_pattern(
            r#"\and{SortS{}}(
                Result:SortS{},
                \equals{SortS{}, SortS{}}(Result:SortS{}, final1{}())
            )"#,
        )
        .expect("constrained target should parse");
        let target = definition
            .internalize_pattern(&syntax, &[])
            .expect("constrained target should internalize");

        let result = search_pattern(
            &definition,
            initial(&definition),
            &target,
            SearchOptions {
                search_type: SearchType::Final,
                ..SearchOptions::default()
            },
        );

        assert_eq!(result.matches.len(), 1);
        assert!(result.matches[0].constraints.is_empty());
        assert!(result.incomplete.is_empty());
    }

    #[test]
    fn projects_solved_path_equalities_onto_search_variables() {
        let sort = Sort::simple("SortS");
        let result_variable = Variable::new("Result", sort);
        let configuration_variable = Variable::new("Configuration", sort);
        let left = Variable::new("Left", sort);
        let right = Variable::new("Right", sort);
        let value = Term::application(
            Arc::new(Symbol::constructor("arrow", vec![sort, sort], sort)),
            Vec::new(),
            vec![Term::variable(left), Term::variable(right)],
        );

        let (output, constraints, facts) = normalize_match_condition(
            &definition(),
            Substitution::from([(
                result_variable.clone(),
                Term::variable(configuration_variable.clone()),
            )]),
            vec![Predicate::Equals(
                Term::variable(configuration_variable),
                value.clone(),
            )],
            0,
            Vec::new(),
            &BTreeSet::from([result_variable.clone()]),
        )
        .unwrap();

        assert_eq!(output, Substitution::from([(result_variable, value)]));
        assert!(constraints.is_empty());
        assert!(facts.is_empty());
    }

    /// `start() => wrap(f(partial("v")))` with `f(I) => I`: the loop head of the successor
    /// applies the equation and carries `\ceil(partial("v"))`, which `wrap` (a total context)
    /// entails. Every reported result is externalised in the simplifier's normal form, so
    /// neither the state result nor the path witness carries the conjunct. The equation fires
    /// inside the rewrite step's result simplification, and the externalisation applies
    /// nothing, so the trace has no simplification entry.
    fn discarded_operand_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module SEARCH
                sort SortS{} [hasDomainValues{}()]
                sort SortC{} []
                symbol start{}() : SortC{} [constructor{}()]
                symbol wrap{}(SortS{}) : SortC{} [constructor{}()]
                symbol partial{}(SortS{}) : SortS{} [function{}()]
                symbol f{}(SortS{}) : SortS{} [function{}(), total{}()]
                axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    f{}(I:SortS{}), \and{SortS{}}(I:SortS{}, \top{SortS{}}())
                )) [label{}("identity"), simplification{}()]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(start{}(), \top{SortC{}}()),
                    wrap{}(f{}(partial{}(\dv{SortS{}}("v"))))
                ) [label{}("step")]
            endmodule []"#,
        )
        .expect("discarded-operand definition should parse");
        BackendDefinition::internalize(&syntax, "SEARCH")
            .expect("discarded-operand definition should internalize")
    }

    #[test]
    fn final_results_are_externalised_in_the_simplifier_normal_form() {
        let definition = discarded_operand_definition();
        let options = SearchOptions {
            search_type: SearchType::Final,
            ..SearchOptions::default()
        };
        let expected = pattern(&definition, r#"wrap{}(partial{}(\dv{SortS{}}("v")))"#);
        let simplification_ids = |trace: &[TraceEntry]| {
            trace
                .iter()
                .filter(|entry| entry.kind == TraceKind::Simplification)
                .map(|entry| entry.unique_id.clone())
                .collect::<Vec<_>>()
        };

        let graph = search_graph(
            &definition,
            pattern(&definition, "start{}()"),
            options.clone(),
        );
        assert!(graph.incomplete.is_empty(), "{:?}", graph.incomplete);
        let [state] = graph.states.as_slice() else {
            panic!("expected one final state, found {:?}", graph.states);
        };
        assert_eq!(state.pattern, expected, "{state:#?}");
        assert_eq!(simplification_ids(&state.trace), Vec::<String>::new());

        let paths = search_paths(
            &definition,
            pattern(&definition, "start{}()"),
            options.clone(),
        );
        assert!(paths.incomplete.is_empty(), "{:?}", paths.incomplete);
        let [witness] = paths.witnesses.as_slice() else {
            panic!("expected one witness, found {:?}", paths.witnesses);
        };
        assert_eq!(witness.pattern, expected, "{witness:#?}");
        assert_eq!(simplification_ids(&witness.trace), Vec::<String>::new());
    }

    /// The final state `wrap(partial("v"))` denotes `⌈partial("v")⌉ ∧ wrap(partial("v"))`, and
    /// no equation decides that fact. A search match states it in its condition, so the match's
    /// empty condition cannot be read as "the state has an instance"; `match_disjunction` keeps
    /// its condition relative to the subject's instances and assumes it.
    #[test]
    fn a_search_match_states_the_undecided_definedness_of_its_state() {
        let definition = discarded_operand_definition();
        let options = SearchOptions {
            search_type: SearchType::Final,
            ..SearchOptions::default()
        };
        let target = pattern(&definition, "X:SortC{}");
        let undecided = vec![Predicate::Ceil(
            pattern(&definition, r#"partial{}(\dv{SortS{}}("v"))"#).term,
        )];

        let states = search_pattern(
            &definition,
            pattern(&definition, "start{}()"),
            &target,
            options.clone(),
        );
        assert!(states.incomplete.is_empty(), "{:?}", states.incomplete);
        let [found] = states.matches.as_slice() else {
            panic!("expected one match, found {:?}", states.matches);
        };
        assert!(found.state.pattern.constraints.is_empty(), "{found:#?}");
        assert_eq!(found.constraints, undecided, "{found:#?}");

        let paths = search_pattern_paths(
            &definition,
            pattern(&definition, "start{}()"),
            &target,
            options,
        );
        assert!(paths.incomplete.is_empty(), "{:?}", paths.incomplete);
        let [witness] = paths.matches.as_slice() else {
            panic!("expected one match, found {:?}", paths.matches);
        };
        assert_eq!(witness.constraints, undecided, "{witness:#?}");

        let relative = match_disjunction(
            &definition,
            &target,
            std::slice::from_ref(&witness.witness.pattern),
        )
        .unwrap()
        .unwrap();
        let [relative] = relative.as_slice() else {
            panic!("expected one relative match, found {relative:?}");
        };
        assert!(relative.constraints.is_empty(), "{relative:?}");
    }

    /// The target `pair(A, B) ∧ A = 3` instantiates its equality to `X = 3` on the state
    /// `pair(X, 10 /Int X)`, whose fact `⌈10 /Int X⌉` no equation decides. That equality holds
    /// on some instances of the state only, so the condition is solved for `X`: the fact that
    /// mentions `X` becomes a conjunct of the condition, instantiated to `⌈10 /Int 3⌉` and
    /// decided with it (here to `\top`), and `X`, no variable of the target, leaves the bindings.
    /// The condition is then empty although the valuation `X = 0` of the state is no instance:
    /// an empty condition says an instance exists (`X = 3`, which `A ↦ 3` shows), not that every
    /// valuation is one.
    #[test]
    fn a_fact_that_a_target_binding_instantiates_is_decided_with_the_condition() {
        let definition = partial_target_definition();
        let target = Pattern {
            term: pattern(&definition, r#"pair{}(A:SortInt{}, B:SortInt{})"#).term,
            constraints: vec![Predicate::Equals(
                pattern(&definition, "A:SortInt{}").term,
                pattern(&definition, r#"\dv{SortInt{}}("3")"#).term,
            )],
        };
        let initial = pattern(
            &definition,
            r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), X:SortInt{}))"#,
        );
        let found = search_pattern(
            &definition,
            initial,
            &target,
            SearchOptions {
                search_type: SearchType::Star,
                ..SearchOptions::default()
            },
        );
        assert!(found.incomplete.is_empty(), "{:?}", found.incomplete);
        let [m] = found.matches.as_slice() else {
            panic!("expected one match, found {:?}", found.matches);
        };
        assert!(m.constraints.is_empty(), "{m:#?}");
        assert!(m.diagnostics.is_empty(), "{m:#?}");
        let bound = m
            .substitution
            .iter()
            .find(|(variable, _)| variable.name.to_string() == "A")
            .map(|(_, value)| value);
        assert_eq!(
            bound,
            Some(&pattern(&definition, r#"\dv{SortInt{}}("3")"#).term),
            "{m:#?}"
        );
        assert!(
            m.state
                .pattern
                .term
                .attributes()
                .variables
                .iter()
                .any(|v| v.name.to_string() == "X"),
            "{m:#?}"
        );
    }

    /// A term-level `\and` denotes its sides' common value, so its definedness is the equality
    /// of its sides: ground distinct sides leave the state no instance, and otherwise a search
    /// match states the equality. Equal sides owe nothing.
    #[test]
    fn a_search_match_states_the_equality_of_a_term_level_conjunction() {
        let definition = discarded_operand_definition();
        let options = SearchOptions {
            search_type: SearchType::Star,
            ..SearchOptions::default()
        };
        let target = pattern(&definition, "R:SortC{}");
        let term = |source: &str| pattern(&definition, source).term;
        let search = |initial: &str| {
            search_pattern(
                &definition,
                pattern(&definition, initial),
                &target,
                options.clone(),
            )
        };

        let distinct = search(r#"wrap{}(\and{SortS{}}(\dv{SortS{}}("v"), \dv{SortS{}}("w")))"#);
        assert!(distinct.matches.is_empty(), "{distinct:#?}");
        assert!(distinct.initial_bottom, "{distinct:#?}");

        let partial = term(r#"partial{}(\dv{SortS{}}("v"))"#);
        for (initial, condition) in [
            (
                r#"wrap{}(\and{SortS{}}(\dv{SortS{}}("v"), \dv{SortS{}}("v")))"#,
                vec![],
            ),
            (
                r#"wrap{}(\and{SortS{}}(X:SortS{}, \dv{SortS{}}("v")))"#,
                vec![Predicate::Equals(
                    term("X:SortS{}"),
                    term(r#"\dv{SortS{}}("v")"#),
                )],
            ),
            (
                r#"wrap{}(\and{SortS{}}(partial{}(\dv{SortS{}}("v")), \dv{SortS{}}("w")))"#,
                vec![
                    Predicate::Ceil(partial.clone()),
                    Predicate::Equals(partial.clone(), term(r#"\dv{SortS{}}("w")"#)),
                ],
            ),
        ] {
            let found = search(initial);
            assert!(
                found.incomplete.is_empty(),
                "{initial}: {:?}",
                found.incomplete
            );
            let [m] = found.matches.as_slice() else {
                panic!("{initial}: expected one match, found {:?}", found.matches);
            };
            assert!(m.state.pattern.constraints.is_empty(), "{initial}: {m:#?}");
            assert_eq!(m.constraints, condition, "{initial}: {m:#?}");
            assert!(m.diagnostics.is_empty(), "{initial}: {m:#?}");
        }
    }

    /// `hold(#if X ==Int 0 #then 1 #else 1 /Int imp() #fi)`, `imp` impure: the definedness of
    /// the operand the conditional does not evaluate rests on an effect, so no predicate states
    /// it. Such a state is an incomplete entry, never a solution, whether it is the initial
    /// state (with no rule to apply) or a step's result: the state's normalization stops with
    /// the unsupported-hook outcome before any match is tried, so `match_condition`'s own arm for
    /// it is not reached here.
    #[test]
    fn a_state_whose_definedness_rests_on_an_impure_application_is_no_solution() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol tdiv{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                hooked-symbol ite{}(SortBool{}, SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("KEQUAL.ite")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
                symbol imp{}() : SortInt{} [function{}(), total{}(), impure{}()]
                sort SortState{} []
                symbol hold{}(SortInt{}) : SortState{} [constructor{}()]
                symbol start{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(), \top{SortState{}}()),
                    hold{}(ite{}(eqInt{}(Y:SortInt{}, \dv{SortInt{}}("0")), \dv{SortInt{}}("1"), tdiv{}(\dv{SortInt{}}("1"), imp{}())))
                ) [label{}("step")]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let target = pattern(&definition, "R:SortState{}");
        let held = r#"hold{}(ite{}(eqInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortInt{}}("1"), tdiv{}(\dv{SortInt{}}("1"), imp{}())))"#;
        for initial in [held, "start{}()"] {
            let found = search_pattern(
                &definition,
                pattern(&definition, initial),
                &target,
                SearchOptions {
                    search_type: SearchType::Star,
                    ..SearchOptions::default()
                },
            );
            assert!(
                found
                    .matches
                    .iter()
                    .all(|m| m.state.pattern == pattern(&definition, "start{}()")),
                "{initial}: {found:#?}"
            );
            let [
                IncompleteSearch::Simplification {
                    error: SimplificationError::UnsupportedHook { hook, .. },
                    ..
                },
            ] = found.incomplete.as_slice()
            else {
                panic!("{initial}: expected one unsupported-hook entry, found {found:#?}");
            };
            assert_eq!(hook, "imp", "{initial}");
        }
    }

    /// A definition with a partial `divInt` (no `total` attribute, no ceil equation) and a
    /// partial uninterpreted `g` (no `total` attribute, no equation).
    fn partial_target_definition() -> BackendDefinition {
        partial_target_definition_with("")
    }

    /// `partial_target_definition` with `declarations` added to its module.
    fn partial_target_definition_with(declarations: &str) -> BackendDefinition {
        const SENTENCES: &str = r#"
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortState{} []
                symbol pair{}(SortInt{}, SortInt{}) : SortState{} [constructor{}()]
                hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
                hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                symbol g{}(SortInt{}) : SortInt{} [function{}()]"#;
        let syntax = parse_definition(&format!(
            "[]\nmodule MAIN{SENTENCES}\n{declarations}\nendmodule []"
        ))
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// The target `term ∧ (value <=Int value +Int 1)` over `partial_target_definition`.
    #[cfg(feature = "z3")]
    fn target_bounded_by_successor(
        definition: &BackendDefinition,
        term: &str,
        value: &str,
    ) -> Pattern {
        let bounded =
            format!(r#"leInt{{}}({value}, addInt{{}}({value}, \dv{{SortInt{{}}}}("1")))"#);
        Pattern {
            term: pattern(definition, term).term,
            constraints: vec![Predicate::Equals(
                pattern(definition, r#"\dv{SortBool{}}("true")"#).term,
                pattern(definition, &bounded).term,
            )],
        }
    }

    /// A state whose constraints refute `⌈g(X)⌉` has no instance on which the target's
    /// instantiated constraint `g(X) <=Int g(X) +Int 1` holds: that atom denotes `⊥` wherever
    /// `g(X)` is undefined (I1), so the state does not match the target, although the solver
    /// reads `g` as a total function on which the atom is valid.
    #[cfg(feature = "z3")]
    #[test]
    fn a_target_constraint_undefined_on_the_state_does_not_match() {
        let definition = partial_target_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let target = target_bounded_by_successor(
            &definition,
            r#"pair{}(A:SortInt{}, B:SortInt{})"#,
            r#"g{}(A:SortInt{})"#,
        );
        let subject = Pattern {
            term: pattern(&definition, r#"pair{}(X:SortInt{}, \dv{SortInt{}}("1"))"#).term,
            constraints: vec![Predicate::Not(Arc::new(Predicate::Ceil(
                pattern(&definition, r#"g{}(X:SortInt{})"#).term,
            )))],
        };

        let matches = match_disjunction_with_solver(
            &definition,
            &target,
            &[subject],
            SimplificationOptions::default(),
            &solver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided");

        assert!(matches.is_empty(), "{matches:#?}");
    }

    /// The state `pair(X, 10 /Int X)` is empty wherever `10 /Int X` is undefined, so
    /// `⌈10 /Int X⌉` holds on each of its instances (I7) and the target `pair(X, Y)` constrained
    /// by `Y <=Int Y +Int 1` matches it with that constraint alone.
    #[cfg(feature = "z3")]
    #[test]
    fn a_state_whose_term_defines_the_target_constraint_matches() {
        let definition = partial_target_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let target = target_bounded_by_successor(
            &definition,
            r#"pair{}(A:SortInt{}, B:SortInt{})"#,
            r#"B:SortInt{}"#,
        );
        let subject = pattern(
            &definition,
            r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), X:SortInt{}))"#,
        );

        let matches = match_disjunction_with_solver(
            &definition,
            &target,
            &[subject],
            SimplificationOptions::default(),
            &solver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided");

        let [found] = matches.as_slice() else {
            panic!("expected one match, found {matches:#?}");
        };
        let quotient = pattern(
            &definition,
            r#"divInt{}(\dv{SortInt{}}("10"), X:SortInt{})"#,
        )
        .term;
        assert_eq!(
            found
                .substitution
                .get(&Variable::new("B", Sort::simple("SortInt"))),
            Some(&quotient),
            "{found:#?}"
        );
        assert!(
            !found
                .constraints
                .contains(&Predicate::Ceil(quotient.clone())),
            "the state's own definedness is known, not restated: {found:#?}"
        );
    }

    /// The state `pair(X, 10 /Int X)` against the target `pair(X, Y)` constrained by
    /// `Y <=Int Y +Int 1`: the target's variables share the state's names, and the match is the
    /// same as under fresh names, with `Y ↦ 10 /Int X` and no restated `⌈10 /Int X⌉`.
    #[cfg(feature = "z3")]
    #[test]
    fn a_state_whose_term_defines_the_target_constraint_matches_under_shared_names() {
        let definition = partial_target_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let target = target_bounded_by_successor(
            &definition,
            r#"pair{}(X:SortInt{}, Y:SortInt{})"#,
            r#"Y:SortInt{}"#,
        );
        let subject = pattern(
            &definition,
            r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), X:SortInt{}))"#,
        );

        let matches = match_disjunction_with_solver(
            &definition,
            &target,
            &[subject],
            SimplificationOptions::default(),
            &solver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided");

        let [found] = matches.as_slice() else {
            panic!("expected one match, found {matches:#?}");
        };
        let quotient = pattern(
            &definition,
            r#"divInt{}(\dv{SortInt{}}("10"), X:SortInt{})"#,
        )
        .term;
        assert_eq!(
            found
                .substitution
                .get(&Variable::new("Y", Sort::simple("SortInt"))),
            Some(&quotient),
            "{found:#?}"
        );
        assert!(
            !found
                .constraints
                .contains(&Predicate::Ceil(quotient.clone())),
            "the state's own definedness is known, not restated: {found:#?}"
        );
    }

    /// The state `pair(X, Y) ∧ Z = X ∧ Y = 10 /Int Z` (its equalities not yet applied to one
    /// another) and the target `pair(A, B)`, which has no constraints.
    fn unsaturated_partial_subject(definition: &BackendDefinition) -> (Pattern, Pattern) {
        let int = Sort::simple("SortInt");
        let variable = |name: &str| Term::variable(Variable::new(name, int));
        let subject = Pattern {
            term: pattern(definition, r#"pair{}(X:SortInt{}, Y:SortInt{})"#).term,
            constraints: vec![
                Predicate::Equals(variable("Z"), variable("X")),
                Predicate::Equals(
                    variable("Y"),
                    pattern(definition, r#"divInt{}(\dv{SortInt{}}("10"), Z:SortInt{})"#).term,
                ),
            ],
        };
        let target = pattern(definition, r#"pair{}(A:SortInt{}, B:SortInt{})"#);
        (target, subject)
    }

    /// The single match of `unsaturated_partial_subject` is `A ↦ X`, `B ↦ 10 /Int X` with no
    /// constraints: `⌈10 /Int Z⌉` holds on every instance of the state (its constraint
    /// `Y = 10 /Int Z` states it), so eliminating `Z ↦ X` and `Y ↦ 10 /Int X` from the
    /// condition leaves `⌈10 /Int X⌉` known, not an obligation of the match.
    fn assert_unsaturated_partial_subject_matches(
        definition: &BackendDefinition,
        matches: &[PatternMatch],
    ) {
        let [found] = matches else {
            panic!("expected one match, found {matches:#?}");
        };
        let int = Sort::simple("SortInt");
        let expected = Substitution::from([
            (
                Variable::new("A", int),
                Term::variable(Variable::new("X", int)),
            ),
            (
                Variable::new("B", int),
                pattern(definition, r#"divInt{}(\dv{SortInt{}}("10"), X:SortInt{})"#).term,
            ),
        ]);
        assert_eq!(found.substitution, expected, "{found:#?}");
        assert!(found.constraints.is_empty(), "{found:#?}");
    }

    /// Without a solver the match is decided, not left undecided: the state's knowledge follows
    /// the eliminated bindings, so no obligation over them remains for a solver to discharge.
    #[test]
    fn a_state_with_unsaturated_equalities_matches_without_a_solver() {
        let definition = partial_target_definition();
        let (target, subject) = unsaturated_partial_subject(&definition);

        let decided = match_disjunction_with_solver(
            &definition,
            &target,
            std::slice::from_ref(&subject),
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided without a solver");
        assert_unsaturated_partial_subject_matches(&definition, &decided);

        let retained = match_disjunction(&definition, &target, &[subject])
            .expect("no stop is armed")
            .expect("the match should be computed");
        assert_unsaturated_partial_subject_matches(&definition, &retained);
    }

    #[cfg(feature = "z3")]
    #[test]
    fn a_state_with_unsaturated_equalities_matches_with_a_solver() {
        let definition = partial_target_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let (target, subject) = unsaturated_partial_subject(&definition);

        let matches = match_disjunction_with_solver(
            &definition,
            &target,
            &[subject],
            SimplificationOptions::default(),
            &solver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided");
        assert_unsaturated_partial_subject_matches(&definition, &matches);
    }

    /// The state `pair(X, 10 /Int X)` and the target `pair(A, B) ∧ A = 0`, with `⌈B⌉` also
    /// among the target's constraints when `ceil_second` is set.
    fn target_fixing_the_divisor(
        definition: &BackendDefinition,
        ceil_second: bool,
    ) -> (Pattern, Pattern) {
        let int = Sort::simple("SortInt");
        let mut constraints = vec![Predicate::Equals(
            Term::variable(Variable::new("A", int)),
            pattern(definition, r#"\dv{SortInt{}}("0")"#).term,
        )];
        if ceil_second {
            constraints.push(Predicate::Ceil(Term::variable(Variable::new("B", int))));
        }
        let target = Pattern {
            term: pattern(definition, r#"pair{}(A:SortInt{}, B:SortInt{})"#).term,
            constraints,
        };
        let subject = pattern(
            definition,
            r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), X:SortInt{}))"#,
        );
        (target, subject)
    }

    /// `⌈10 /Int X⌉` holds on every instance of the state `pair(X, 10 /Int X)`, so no instance
    /// has `X = 0` and the state matches neither form of `target_fixing_the_divisor`. The
    /// target's equation `A = 0`, instantiated as `X = 0`, holds only on the instances the match
    /// would select; eliminating it rewrites that fact to `⌈10 /Int 0⌉`, which is a conjunct of
    /// the match condition (and `⊥`), not a fact about the state. Taking it as known would
    /// discharge the target's `⌈B⌉` (instantiated as `⌈10 /Int 0⌉`); leaving it out would drop
    /// the only conjunct that refutes the plain target.
    fn assert_the_divisor_cannot_be_zero(
        definition: &BackendDefinition,
        ceil_second: bool,
        solver: Option<&dyn SmtSolver>,
    ) {
        let (target, subject) = target_fixing_the_divisor(definition, ceil_second);
        let matches = match solver {
            Some(solver) => match_disjunction_with_solver(
                definition,
                &target,
                &[subject],
                SimplificationOptions::default(),
                solver,
            )
            .expect("no stop is armed"),
            None => match_disjunction(definition, &target, &[subject]).expect("no stop is armed"),
        }
        .expect("the match should be computed");
        assert!(matches.is_empty(), "{matches:#?}");
    }

    #[test]
    fn a_target_equation_does_not_make_a_rewritten_state_fact_known() {
        let definition = partial_target_definition();
        assert_the_divisor_cannot_be_zero(&definition, true, Some(&NoSolver));
        assert_the_divisor_cannot_be_zero(&definition, true, None);
    }

    #[cfg(feature = "z3")]
    #[test]
    fn a_target_equation_does_not_make_a_rewritten_state_fact_known_with_a_solver() {
        let definition = partial_target_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        assert_the_divisor_cannot_be_zero(&definition, true, Some(&solver));
    }

    #[test]
    fn a_target_equation_refuted_by_the_state_term_definedness_does_not_match() {
        let definition = partial_target_definition();
        assert_the_divisor_cannot_be_zero(&definition, false, Some(&NoSolver));
        assert_the_divisor_cannot_be_zero(&definition, false, None);
    }

    #[cfg(feature = "z3")]
    #[test]
    fn a_target_equation_refuted_by_the_state_term_definedness_does_not_match_with_a_solver() {
        let definition = partial_target_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        assert_the_divisor_cannot_be_zero(&definition, false, Some(&solver));
    }

    /// `partial_target_definition` with `neInt` and the simplification axiom
    /// `⌈divInt(I1, I2)⌉ = (neInt(I2, 0) = true)`: `divInt` is defined exactly where its divisor
    /// is not zero.
    fn ceil_axiom_definition() -> BackendDefinition {
        partial_target_definition_with(
            r#"hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
                axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
                    \ceil{SortInt{}, R}(divInt{}(I1:SortInt{}, I2:SortInt{})),
                    \and{R}(
                        \equals{SortBool{}, R}(
                            neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")),
                        \top{R}())))
                    [label{}("ceil-div"), simplification{}()]"#,
        )
    }

    fn pair_target(definition: &BackendDefinition) -> Pattern {
        pattern(definition, r#"pair{}(A:SortInt{}, B:SortInt{})"#)
    }

    /// The subject `pair(X, X /Int 0)`, which has no instance under `ceil_axiom_definition`.
    fn zero_divisor_subject(definition: &BackendDefinition) -> Pattern {
        pattern(
            definition,
            r#"pair{}(X:SortInt{}, divInt{}(X:SortInt{}, \dv{SortInt{}}("0")))"#,
        )
    }

    /// Matches of `subject` against `target` through `match_disjunction` and through
    /// `match_disjunction_with_solver` without a solver, in that order.
    fn matches_with_and_without_retention(
        definition: &BackendDefinition,
        target: &Pattern,
        subject: &Pattern,
    ) -> [Vec<PatternMatch>; 2] {
        let retained = match_disjunction(definition, target, std::slice::from_ref(subject))
            .expect("no stop is armed")
            .expect("the match should be computed");
        let decided = match_disjunction_with_solver(
            definition,
            target,
            std::slice::from_ref(subject),
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided without a solver");
        [retained, decided]
    }

    /// `pair(X, X /Int 0)` denotes `⌈X /Int 0⌉ ∧ pair(X, X /Int 0)`, and the ceil axiom makes
    /// `⌈X /Int 0⌉` the false `0 =/=Int 0`: the subject has no instance, so none matches (I7').
    #[test]
    fn a_state_empty_by_its_term_definedness_does_not_match() {
        let definition = ceil_axiom_definition();
        let target = pair_target(&definition);
        let subject = zero_divisor_subject(&definition);
        for matches in matches_with_and_without_retention(&definition, &target, &subject) {
            assert!(matches.is_empty(), "{matches:#?}");
        }
    }

    /// `10 /Int 0` evaluates to `\bottom`, so `⌈10 /Int 0⌉` is false without any ceil axiom and
    /// `pair(X, 10 /Int 0)` has no instance to match.
    #[test]
    fn a_ground_undefined_subterm_empties_the_state() {
        let definition = partial_target_definition();
        let target = pair_target(&definition);
        let subject = pattern(
            &definition,
            r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), \dv{SortInt{}}("0")))"#,
        );
        for matches in matches_with_and_without_retention(&definition, &target, &subject) {
            assert!(matches.is_empty(), "{matches:#?}");
        }
    }

    /// The subject `pair(X, X /Int 0) ∧ ⌈X /Int 0⌉`: its term's fact (the ceil axiom's instance,
    /// false) is decided before it is assumed, so it cannot hold the constraint `⌈X /Int 0⌉` that
    /// it refutes, and the subject does not match.
    #[test]
    fn a_refuted_state_fact_is_not_assumed_for_its_constraints() {
        let definition = ceil_axiom_definition();
        let target = pair_target(&definition);
        let mut subject = zero_divisor_subject(&definition);
        subject.constraints.push(Predicate::Ceil(
            pattern(&definition, r#"divInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#).term,
        ));
        let matches = match_disjunction(&definition, &target, &[subject])
            .expect("no stop is armed")
            .expect("the match should be computed");
        assert!(matches.is_empty(), "{matches:#?}");
    }

    /// `pair(X, 10 /Int X)` has the fact `X =/=Int 0`, which neither the simplifier nor an absent
    /// solver refutes: the fact restates the subject and is not a condition of the match, so the
    /// match is decided, with no constraints, as without the fact.
    #[test]
    fn an_undecided_state_fact_keeps_the_match() {
        let definition = ceil_axiom_definition();
        let target = pair_target(&definition);
        let subject = pattern(
            &definition,
            r#"pair{}(X:SortInt{}, divInt{}(\dv{SortInt{}}("10"), X:SortInt{}))"#,
        );
        let matches = match_disjunction_with_solver(
            &definition,
            &target,
            &[subject],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("no stop is armed")
        .expect("the match should be decided without a solver");
        let [found] = matches.as_slice() else {
            panic!("expected one match, found {matches:#?}");
        };
        let int = Sort::simple("SortInt");
        let expected = Substitution::from([
            (
                Variable::new("A", int),
                Term::variable(Variable::new("X", int)),
            ),
            (
                Variable::new("B", int),
                pattern(
                    &definition,
                    r#"divInt{}(\dv{SortInt{}}("10"), X:SortInt{})"#,
                )
                .term,
            ),
        ]);
        assert_eq!(found.substitution, expected, "{found:#?}");
        assert!(found.constraints.is_empty(), "{found:#?}");
    }

    /// An initial state with no instance yields no match, so it does not take the only result
    /// slot of a bounded search, and the search goes on to the state that matches.
    #[test]
    fn an_empty_initial_state_does_not_take_a_result_bound() {
        let definition = ceil_axiom_definition();
        let target = pair_target(&definition);
        let result = search_pattern_disjunction_with_solver(
            &definition,
            vec![
                zero_divisor_subject(&definition),
                pattern(
                    &definition,
                    r#"pair{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))"#,
                ),
            ],
            &target,
            SearchOptions {
                search_type: SearchType::Star,
                max_results: Some(1),
                ..SearchOptions::default()
            },
            &NoSolver,
        );
        let [found] = result.matches.as_slice() else {
            panic!("expected one match, found {:#?}", result.matches);
        };
        let int = Sort::simple("SortInt");
        let expected = Substitution::from([
            (
                Variable::new("A", int),
                pattern(&definition, r#"\dv{SortInt{}}("1")"#).term,
            ),
            (
                Variable::new("B", int),
                pattern(&definition, r#"\dv{SortInt{}}("2")"#).term,
            ),
        ]);
        assert_eq!(found.substitution, expected, "{found:#?}");
    }

    /// `search_patterns_with_solver` isolates per-target `UndecidedCounting` counts: a target
    /// whose match condition triggers `Unknown` from the solver increments only that target's
    /// `smt_unknowns` and never taints sibling targets.
    #[test]
    fn search_patterns_isolates_smt_unknowns_between_graph_and_targets() {
        struct TriggeredUnknownSolver;

        impl crate::smt::SmtSolver for TriggeredUnknownSolver {
            fn is_sat(
                &self,
                predicates: &[Predicate],
                _substitution: &Substitution,
            ) -> Stoppable<Result<crate::smt::Satisfiability, crate::smt::SmtError>> {
                if predicates
                    .iter()
                    .any(|predicate| format!("{predicate:?}").contains("mystery"))
                {
                    Ok(Ok(crate::smt::Satisfiability::Unknown(
                        "triggered unknown".into(),
                    )))
                } else {
                    Ok(Ok(crate::smt::Satisfiability::Sat))
                }
            }

            fn check_predicates(
                &self,
                known: &[Predicate],
                _substitution: &Substitution,
                checked: &[Predicate],
            ) -> Stoppable<Result<crate::smt::Validity, crate::smt::SmtError>> {
                if known
                    .iter()
                    .chain(checked)
                    .any(|predicate| format!("{predicate:?}").contains("mystery"))
                {
                    Ok(Ok(crate::smt::Validity::Unknown(
                        "triggered unknown".into(),
                    )))
                } else {
                    Ok(Ok(crate::smt::Validity::Contingent))
                }
            }
        }

        let syntax = parse_definition(
            r#"[]
            module MAIN
              hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
              sort SortS{} []
              symbol start{}() : SortS{} [constructor{}(), functional{}()]
              symbol done{}(SortInt{}) : SortS{} [constructor{}(), functional{}()]
              symbol mystery{}(SortInt{}) : SortInt{} [function{}(), total{}()]
              axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(start{}(), \top{SortS{}}()),
                done{}(\dv{SortInt{}}("5"))
              ) [label{}("step")]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let initial = pattern(&definition, "start{}()");
        // Target 0 has an opaque constraint `mystery(X) = 5` that asks the solver and receives
        // `Unknown`.
        let unknown_target = definition
            .internalize_pattern(
                &parse_pattern(
                    r#"\and{SortS{}}(done{}(X:SortInt{}), \equals{SortInt{}, SortS{}}(mystery{}(X:SortInt{}), \dv{SortInt{}}("5")))"#,
                )
                .unwrap(),
                &[],
            )
            .unwrap();
        // Target 1 matches `done(Y)` directly without touching the solver.
        let clean_target = pattern(&definition, "done{}(Y:SortInt{})");

        let options = SearchOptions {
            search_type: SearchType::Final,
            max_depth: 5,
            ..SearchOptions::default()
        };
        let solver = TriggeredUnknownSolver;
        let output = search_patterns_with_solver(
            &definition,
            initial.clone(),
            &[unknown_target.clone(), clean_target.clone()],
            options.clone(),
            &solver,
        );
        assert_eq!(output.items.len(), 2);

        let counting_0 = crate::smt::UndecidedCounting::new(&solver);
        let single_0 =
            search_pattern_with_solver(&definition, initial.clone(), &unknown_target, options.clone(), &counting_0);
        let counting_1 = crate::smt::UndecidedCounting::new(&solver);
        let single_1 =
            search_pattern_with_solver(&definition, initial, &clean_target, options, &counting_1);

        assert_eq!(output.items[0].result, single_0);
        assert_eq!(output.items[1].result, single_1);
        assert_eq!(output.items[0].smt_unknowns, counting_0.undecided());
        assert_eq!(output.items[1].smt_unknowns, counting_1.undecided());
        assert!(
            output.items[0].smt_unknowns > 0,
            "target 0 should observe solver unknowns"
        );
        assert_eq!(
            output.items[1].smt_unknowns, 0,
            "target 1 must not be tainted by target 0's solver unknowns"
        );
    }
}
