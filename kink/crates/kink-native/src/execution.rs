//! Time-bounded execution through the public k-rust facade (re-pin lane 1, L1-1).
//!
//! A result run ([`ExecutionAdapter::execute`], [`ExecutionAdapter::execute_result`]) is one
//! unobserved run whose leaves are, by default, k-rust's state set: structurally equal final
//! configurations merged ([`ResultModality::StateSet`]), whatever its leaves (fz26
//! KINK-PATHSET-FALLBACK). A state set's undefined steps (`Trivial`) and `Vacuous` leaves are
//! never merged: the leaf of an undefined step names the rule of the step from its own
//! configuration, which every path to that configuration and depth takes, and every contradicted
//! claim the run met, absorbed arrivals' included, is on its `contradictedClaims` list, which the
//! exclusions read ([`crate::exclusion`]). A stepped run ([`ExecutionAdapter::execute_steps`])
//! stays an observed path set: one leaf per path, each with its own configuration sequence.
//! Every run carries no trace and collects k-rust's run coverage ([`RunCoverage`]), and a
//! cancelled run answers an error, so a timed-out run publishes no leaf. A watchdog cancels
//! execution when the time budget expires, which the time a reader of the run spends at its
//! points off the run's clock does not count against ([`off_the_clock`]); a result run may also
//! carry a work budget (`max_work`), whose `work-bound` leaf makes the run incomplete, and a
//! bound of polls (`max_polls`), whose `poll-bound` leaf does too.
//! Each leaf also records whether its state is shown feasible or infeasible, and an
//! indeterminate leaf its structured cause; the execution records the definition facts the
//! bridge needs to use them ([`crate::feasibility`]).
//! Every run also carries k-rust's run-level facts ([`RunFacts`], re-pin adoption A-1): the lists
//! of open values read, contradicted claims, allowance refusals, unsupported hooks and
//! short-circuit readings, and the count of undecided solver answers, which the exclusions read
//! ([`crate::exclusion`]), with what the adapter knows of the recording ([`RecordedRun`]).
//! A result run may also carry stop rules ([`StopRules`]): its paths then end at a step of a
//! selected rule that is its state's one successor, and its facts list each selected rule it went
//! on past because the step had another successor ([`RunFacts::passed_stops`]). Such a run may
//! also carry an in-process stop condition ([`StopCondition`], k-rust
//! `Backend::execute_kore_with_condition`), which k-rust asks at each arrival at a stop: a path
//! then ends at its `count`th arrival where the condition holds, a leaf where it was left
//! undecided is `stop-undecided`, and a refusal fails the run
//! ([`ExecutionAdapterFailure::StopCondition`]).
//! A result run may also carry an in-process probe ([`RequestProbe`], k-rust
//! `Backend::execute_kore_with_probe`), which k-rust asks at each point, a taken step of a rule
//! the probe selects whose successor is defined, while the run is one path: its `Differs`
//! answer ends the request at the point's observed state as a `probe-difference` leaf, its
//! `Done` answer ends the path there as a `probe-done` leaf, and the adapter records on that
//! leaf the point and the answer ([`AdaptedLeaf::probe`], [`ProbeEnd`]).
//! A result run may also match every state it reaches against a pattern (k-rust `match_states`),
//! which composes with its stop rules, count and condition within the one request: the execution
//! then carries k-rust's summary of the verdicts ([`StateMatches`]), and its count of undecided
//! solver answers sums the run's, the leaves' feasibility questions' and the matcher's
//! ([`AdaptedExecution::undecided_answers`]). A match request may also carry a chain of patterns
//! (k-rust `StateMatchRequest::chain`), which k-rust matches along each path beside the request's
//! own pattern and summarizes apart ([`StateMatches::chain`], [`ChainMatches`]), with its own
//! counts of undecided solver answers and stack stops.

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    num::{NonZeroU64, NonZeroUsize},
    sync::{
        Arc, Condvar, Mutex, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use k_rust::backend::BackendErrorKind;
use k_rust::backend::{
    AxiomGuardOutput, BACKEND_SCHEMA_VERSION, Backend, BackendCapabilities,
    BackendDiagnosticOutput, BackendError, BindingOutput, CancelledResultOutput,
    ChainCompletionOutput, ChainMatchesOutput, ChainStepMatchOutput, ChainUndecidedOutput,
    ChosenValueOutput, ContradictedClaimOutput, ContradictedTotalOutput, CountReadingsOutput,
    EffectOutput, ExecuteRequest, ExecutionStrategy, GuardCollection, HaltReasonOutput, InProcess,
    KoreExecutionLeaf, KoreExecutionMark, KoreExecutionResult, MarkFactsOutput,
    ObservationEventOutput, ObservedInOutput, ObservedRequest, OpenPointNames, PassedStopOutput,
    ResultModalityOutput, RunCoverageOutput, SearchFailureOutput, ShortCircuitReadingOutput,
    StateMatchOutput, StateMatchesOutput, TraceEntry, TransitionClassOutput, TransitionIdOutput,
    UndecidedStateMatchesOutput, UnevaluatedHookOutput,
};
pub use k_rust::backend::{
    BinderSelection, BindingCollection, BindingsOutput, CellHandle, ChainPartOutput, ChainRequest,
    ChainStepRequest, Probe, ProbeArrival, ProbeCycle, ProbeDecision, ProbeLeaf, ProbeMark,
    ProbePath, ProbeRules, ProbeState, ReadingModeArg, ReadingOutput, StartReadingArg,
    StateMatchRequest, StopArrival, StopCondition, StopDecision, StopSide,
    UndecidedMatchReasonOutput, UnlessRequest,
};
pub use k_rust::backend::{CollectionRoleOutput, UnwritableOutput};
use k_rust::kore::ast::Pattern;
use k_rust_backend::stop::{CancellationToken, StopCause, StopPhase, in_phase, with_poll_budget};
use k_rust_backend::timeout::StepTimeoutMode;
use kink_pattern::ExecutionBounds;

use crate::feasibility::{Inhabitation, LeafFeasibility, leaf_feasibility, uninhabited_variable};
use crate::observation::AdaptedBranch;

/// The closed halt reasons of an execution leaf.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum HaltClass {
    Stuck,
    Trivial,
    Vacuous,
    Branch,
    CutPoint,
    TerminalRule,
    DepthBound,
    BreadthBound,
    Indeterminate,
    UnsupportedHook,
    SimplificationError,
    Timeout,
    Cancelled,
    /// k-rust's `work-bound` halt (`max_work` reached): the state as taken from the worklist,
    /// unexpanded and unnormalised, and the pending states dropped. The adapter admits it only
    /// for a request that set `max_work` ([`HaltClass::admitted_by`]); it never completes a run.
    WorkBound,
    /// k-rust's `poll-bound` halt (`max_polls` reached): the state as it stood when the bound
    /// stopped its expansion, and the pending states dropped. The bound counts every poll of the
    /// run, inside its steps included, so a ground function evaluation that never ends is stopped
    /// by it, not by a clock, and where it stops the run is a function of the request and the
    /// definition (k-rust `docs/compatibility.md`, "Poll budget"). The adapter admits it only for
    /// a request that set `max_polls` ([`HaltClass::admitted_by`]); it never completes a run.
    PollBound,
    /// k-rust's `stop-undecided` halt: a stop condition was left undecided at an arrival, and
    /// the path ends there, its state the arrival's stop state. Only an in-process request with
    /// a stop condition has it ([`ExecutionAdapter::execute_result_counted`]): the adapter admits
    /// it exactly for such a request ([`Requested::admits`]), never by [`HaltClass::admitted_by`],
    /// which judges the wire request alone. It never completes a run.
    StopUndecided,
    /// k-rust's `probe-difference` halt: an in-process probe found a difference at a point and
    /// the request ended there, the leaf's state the point's observed state (or, where the probe
    /// answered at a return of the path to an earlier state, that state). Only a request with
    /// a probe has it ([`ExecutionAdapter::execute_result_probed`]): the adapter admits it
    /// exactly for such a request ([`Requested::admits`]), never by [`HaltClass::admitted_by`],
    /// and records the point and the reason on the leaf ([`AdaptedLeaf::probe`]). It is no end
    /// of the system and never completes a run.
    ProbeDifference,
    /// k-rust's `probe-done` halt: an in-process probe needed nothing more of the path at a
    /// point and the path ended there, the leaf's state the point's observed state. Admitted and
    /// recorded as [`Self::ProbeDifference`] is. It is the probe's own end of the path, no end
    /// of the system, and never completes a run.
    ProbeDone,
    /// k-rust's `probe-mark` halt: the halt of a mark an in-process probe's latch made (k-rust
    /// `ProbeDecision::Latch`, `ExecutionResult::marks`), the leaf a `probe-difference` would
    /// have made at the point while the path went on. It is never a leaf's halt, so the adapter
    /// admits no leaf with it, and it is no probe halt in [`Self::is_probe`]'s sense; the adapter
    /// reads it only on a mark's own leaf ([`AdaptedMark::leaf`]), which carries the point and
    /// the answer as a probe's leaf does.
    ProbeMark,
}

impl HaltClass {
    pub const ALL: [Self; 19] = [
        Self::Stuck,
        Self::Trivial,
        Self::Vacuous,
        Self::Branch,
        Self::CutPoint,
        Self::TerminalRule,
        Self::DepthBound,
        Self::BreadthBound,
        Self::Indeterminate,
        Self::UnsupportedHook,
        Self::SimplificationError,
        Self::Timeout,
        Self::Cancelled,
        Self::WorkBound,
        Self::PollBound,
        Self::StopUndecided,
        Self::ProbeDifference,
        Self::ProbeDone,
        Self::ProbeMark,
    ];

    /// Whether the adapter's request can yield this halt under `budget`, for a request without
    /// a work budget, a bound of polls or stop rules (every stepped run, and a result run without
    /// `max_work`, `max_polls` or a [`StopRules`]).
    #[must_use]
    pub const fn adapter_admits(self, budget: &ExecutionBudget) -> bool {
        self.admitted_by(budget, RunBounds::NONE, &NO_STOP_RULES)
    }

    /// Whether the adapter's request can yield this halt under `budget`, `bounds` and `stop`.
    /// A `Cancelled` leaf never: every request answers a cancellation with an error
    /// (`cancelled_result: error`, re-pin finding A-03). A `Branch` leaf never: the request does
    /// not stop at a branch. A `work-bound` leaf exactly when the request set `max_work`, a
    /// `poll-bound` leaf exactly when it set `max_polls`; a `cut-point` leaf exactly when `stop`
    /// names a rule to stop before (`cut_point_rules`), and a `terminal` leaf exactly when it
    /// names one to stop after (`terminal_rules`): k-rust stops a path at no other rule.
    #[must_use]
    pub const fn admitted_by(
        self,
        budget: &ExecutionBudget,
        bounds: RunBounds,
        stop: &StopRules,
    ) -> bool {
        match self {
            Self::Stuck
            | Self::Trivial
            | Self::Vacuous
            | Self::Indeterminate
            | Self::UnsupportedHook
            | Self::SimplificationError => true,
            Self::DepthBound => budget.max_depth.is_some(),
            Self::BreadthBound => budget.max_breadth.is_some(),
            Self::WorkBound => bounds.max_work.is_some(),
            Self::PollBound => bounds.max_polls.is_some(),
            Self::CutPoint => !stop.before.is_empty(),
            Self::TerminalRule => !stop.after.is_empty(),
            Self::Branch
            | Self::Timeout
            | Self::Cancelled
            | Self::StopUndecided
            | Self::ProbeDifference
            | Self::ProbeDone
            | Self::ProbeMark => false,
        }
    }

    /// Whether this is one of a probe's halts ([`Self::ProbeDifference`], [`Self::ProbeDone`]):
    /// the halts only a request with a probe has, each a leaf the probe's answer made. A mark's
    /// halt ([`Self::ProbeMark`]) is not one: it is never a leaf's, so a leaf that has it is
    /// outside the contract wherever a leaf is read, and a mark is read on its own
    /// ([`AdaptedMark`], `crate::bridge::mark_paths`).
    #[must_use]
    pub const fn is_probe(self) -> bool {
        matches!(self, Self::ProbeDifference | Self::ProbeDone)
    }

    /// Whether a leaf of this halt, a stop the request asked for, may carry an open point in its
    /// `cause` ([`AdaptedLeaf::open_point`]): the point at which a strict run stopped the claim
    /// that the leaf's state is the configurations its term writes, the leaf keeping the user's
    /// halt (e1's T400-END, ruling a8: that claim rests on the count of kk:t400-ctor-functional
    /// the leaf's path owes). Since INTEG9 (T400-END (C), `at: end` on the wire) every end site
    /// does: a depth-bound, terminal, cut-point or branch leaf and a probe's difference or done
    /// leaf, whose wire cause names the point (k-rust `wire.rs`, a leaf's `cause`). A probe's
    /// mark is one as well (a8 2026-12-03: a latch stands for the `Differs` leaf, e1's LATCHEND);
    /// until k-rust gives it a cause it carries none. Every other halt with a cause, an
    /// `Indeterminate` step or a failed simplification, is no end and is read by its halt.
    #[must_use]
    pub const fn carries_open_point(self) -> bool {
        matches!(
            self,
            Self::DepthBound
                | Self::TerminalRule
                | Self::CutPoint
                | Self::Branch
                | Self::ProbeDifference
                | Self::ProbeDone
                | Self::ProbeMark
        )
    }

    /// Convert the public backend enum exhaustively.
    #[must_use]
    pub const fn from_output(reason: HaltReasonOutput) -> Self {
        match reason {
            HaltReasonOutput::Stuck => Self::Stuck,
            HaltReasonOutput::Trivial => Self::Trivial,
            HaltReasonOutput::Vacuous => Self::Vacuous,
            HaltReasonOutput::Branch => Self::Branch,
            HaltReasonOutput::CutPoint => Self::CutPoint,
            HaltReasonOutput::Terminal => Self::TerminalRule,
            HaltReasonOutput::DepthBound => Self::DepthBound,
            HaltReasonOutput::BreadthBound => Self::BreadthBound,
            HaltReasonOutput::Indeterminate => Self::Indeterminate,
            HaltReasonOutput::UnsupportedHook => Self::UnsupportedHook,
            HaltReasonOutput::SimplificationError => Self::SimplificationError,
            HaltReasonOutput::Timeout => Self::Timeout,
            HaltReasonOutput::Cancelled => Self::Cancelled,
            HaltReasonOutput::PollBound => Self::PollBound,
            HaltReasonOutput::WorkBound => Self::WorkBound,
            HaltReasonOutput::StopUndecided => Self::StopUndecided,
            HaltReasonOutput::ProbeDifference => Self::ProbeDifference,
            HaltReasonOutput::ProbeDone => Self::ProbeDone,
            HaltReasonOutput::ProbeMark => Self::ProbeMark,
        }
    }
}

// One build is one profile only while this crate's `z3` feature and k-rust's `z3-inference` are
// on together. The `z3` feature forwards to `z3-inference`, but nothing forwards the other way:
// `--features k-rust/z3-inference` on a kink package without `z3`, or another workspace member
// that enables k-rust's default features, gives a k-rust that consults Z3 (its backend takes
// `Z3Solver`, `k_rust::backend::z3_version` is `Some`) under a kink that names the no-Z3 profile,
// so keys and locks would not name the solver that made their answers. Both facts are constants
// of the build, so the build fails rather than any run refusing; the `z3-inference` side is
// `k_rust::Z3_INFERENCE`, which the test `build_profile_agrees_with_k_rust_solver` ties to
// `z3_version`.
const _: () = assert!(
    cfg!(feature = "z3") == k_rust::Z3_INFERENCE,
    "kink-native's `z3` feature must be on exactly when k-rust's `z3-inference` is"
);

/// The solver profile of a backend. k-rust chooses its solver at compile time, so one build is
/// one profile: `NoZ3` without the `z3` feature of this crate, `Z3` with it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SolverProfile {
    /// k-rust's `NoSolver`: every SMT query is unavailable. The qualified profile.
    NoZ3,
    /// k-rust built with `z3-inference`.
    Z3,
}

impl SolverProfile {
    /// The profile this build of kink-native selects: `Z3` exactly when its `z3` feature is
    /// on, which the build requires to coincide with k-rust's `z3-inference` (the assertion
    /// above), so a backend of this build runs in this profile.
    pub const BUILD: Self = if cfg!(feature = "z3") {
        Self::Z3
    } else {
        Self::NoZ3
    };

    /// The profile whose backend reports `smt` capability `smt`.
    #[must_use]
    pub const fn from_smt(smt: bool) -> Self {
        if smt { Self::Z3 } else { Self::NoZ3 }
    }

    /// The profile `backend` actually runs in.
    #[must_use]
    pub fn of(backend: &Backend) -> Self {
        Self::from_smt(backend.capabilities().smt)
    }

    /// The report name: `"no-z3"` or `"z3"`.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::NoZ3 => "no-z3",
            Self::Z3 => "z3",
        }
    }
}

/// Limits of one execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionBudget {
    /// Wall-clock budget of one run (the watchdog's).
    pub time: Duration,
    /// Simplifier iterations per rewrite step. Exhaustion is a backend diagnostic.
    pub max_simplification_iterations: usize,
    /// Maximum rewrite depth of each path.
    pub max_depth: Option<u64>,
    /// Maximum pending-frontier width.
    pub max_breadth: Option<NonZeroUsize>,
}

impl ExecutionBudget {
    /// Pattern bounds. `branches` is k-rust's pending-frontier width, not a total branch count.
    #[must_use]
    pub fn bounds(&self) -> ExecutionBounds {
        ExecutionBounds {
            depth: self.max_depth,
            time_ms: Some(u64::try_from(self.time.as_millis()).unwrap_or(u64::MAX)),
            branches: self.max_breadth.map(|breadth| breadth.get() as u64),
            results: None,
        }
    }
}

/// The result modality of a result run (k-rust `result_modality`).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ResultModality {
    /// One leaf per explored path.
    PathSet,
    /// Structurally equal final configurations merged, each distinct state of a depth expanded
    /// once (k-rust's default). Its complete results have exactly the distinct final
    /// configurations of the path set of the same request, diagnostics included (re-pin
    /// decision 3: k-rust executes the definition correctly, its merge included). It has fewer
    /// leaves where paths converge, and it can be complete where the path set of the same
    /// bounds is not: an earlier stuck leaf absorbs a later depth-bound or indeterminate leaf of
    /// its configuration (k-rust `docs/backend-port.md`, "Final search depth cuts"; re-pin
    /// L1-1-fix-1).
    #[default]
    StateSet,
}

impl ResultModality {
    const fn output(self) -> ResultModalityOutput {
        match self {
            Self::PathSet => ResultModalityOutput::PathSet,
            Self::StateSet => ResultModalityOutput::StateSet,
        }
    }

    /// The report name: `"path-set"` or `"state-set"`.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::PathSet => "path-set",
            Self::StateSet => "state-set",
        }
    }
}

/// How a result run is requested besides its [`ExecutionBudget`]: its modality, its work
/// budget (k-rust `max_work`: the most states the run may visit across all its paths), its bound
/// of polls (k-rust `max_polls`: the most polls the run may count, inside its steps included,
/// [`AdaptedExecution::polls`]), whether
/// its coverage collects guard outcomes (`guards`), and whether it collects the bindings of its
/// fired instances (`bindings`). The default is a state set without a work budget, a bound of
/// polls, guard outcomes or bindings.
///
/// With `guards`, the request names every rewrite rule and function equation of the definition
/// whose `requires` is not empty (k-rust `collect_guards`), and the run's coverage carries their
/// guard outcomes ([`RunCoverage::guards`]): at each function application, those of every
/// equation of the deciding priority group whose left-hand side matches, tried or not. On a
/// backend that does not state that rule (k-rust `coverage_guards_untried`) such a run is
/// refused before anything runs. With `bindings`, the request sends the binding collection of
/// the run's [`DefinitionTables`] ([`DefinitionTables::with_bindings`], the front end's authored
/// symbols and template binders; k-rust `collect_bindings`), and the run's coverage carries what
/// its fired instances bound ([`RunCoverage::bindings`]); tables without a collection send
/// none. k-rust states that asking for either changes no other field of the
/// result (docs/compatibility.md, "Run coverage"), so no leaf, list, set, verdict or schedule
/// differs from a run without it.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct ResultRun {
    pub modality: ResultModality,
    pub max_work: Option<u64>,
    pub max_polls: Option<u64>,
    pub guards: bool,
    pub bindings: bool,
}

impl ResultRun {
    /// The run's two counted bounds, the halts they admit ([`HaltClass::admitted_by`]).
    #[must_use]
    pub const fn bounds(&self) -> RunBounds {
        RunBounds {
            max_work: self.max_work,
            max_polls: self.max_polls,
        }
    }
}

/// The counted bounds of a request (k-rust `max_work` and `max_polls`), which decide whether it
/// can yield a `work-bound` or a `poll-bound` leaf ([`HaltClass::admitted_by`]).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct RunBounds {
    pub max_work: Option<u64>,
    pub max_polls: Option<u64>,
}

impl RunBounds {
    /// Neither bound: a request that yields neither leaf.
    pub const NONE: Self = Self {
        max_work: None,
        max_polls: None,
    };

    /// A work budget alone.
    #[must_use]
    pub const fn work(max_work: Option<u64>) -> Self {
        Self {
            max_work,
            max_polls: None,
        }
    }
}

/// The stop rules of a result run (k-rust `cut_point_rules` and `terminal_rules`), each rule
/// named as k-rust selects it: by its label or its `UNIQUE_ID`. The names are passed as given;
/// that each selects a rewrite rule of the definition run is the caller's to check.
///
/// A selected rule stops a path only where its step is the state's one successor
/// (k-rust `docs/compatibility.md`, "Passed stops"):
/// - a rule of `before` ends the path at the state the step leaves, as a `cut-point` leaf that
///   proposes the step's successor without taking it ([`AdaptedLeaf::proposal`]);
/// - a rule of `after` ends the path at the step's successor, as a `terminal` leaf.
///
/// Each such leaf is a final configuration of the truncated system, the system that ends a path
/// at every step of a selected rule: a cut-point leaf's one successor is by a rule of `before`,
/// and a terminal leaf was reached by a step of a rule of `after`. Neither is a fact of the
/// order in which the run explored its states, so the bridge reads both as it reads a stuck leaf
/// ([`crate::bridge::halt_stop`]). A step of a selected rule that has another successor stops
/// nothing, and k-rust lists the rule ([`RunFacts::passed_stops`]); the run's leaves are then not
/// the truncated system's final configurations, and the run is excluded
/// ([`crate::exclusion::Exclusion::PassedStop`]).
///
/// The default names no rule: the run ends where its paths end, as before stop rules existed.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StopRules {
    /// The rules a path stops before (`cut_point_rules`).
    pub before: Vec<String>,
    /// The rules a path stops after (`terminal_rules`).
    pub after: Vec<String>,
}

impl StopRules {
    /// No stop rule: the run ends where its paths end.
    pub const NONE: Self = Self {
        before: Vec::new(),
        after: Vec::new(),
    };

    /// Whether this names no rule.
    #[must_use]
    pub const fn is_none(&self) -> bool {
        self.before.is_empty() && self.after.is_empty()
    }
}

/// No stop rule ([`StopRules::NONE`]), for a request that selects none.
static NO_STOP_RULES: StopRules = StopRules::NONE;

/// What one request asks for besides its [`ExecutionBudget`]: `run`'s modality and work budget,
/// the stop rules `stop`, the arrival at a stop at which a path ends, `count`, whether an
/// in-process stop condition is asked at the arrivals (`conditioned`), and whether an in-process
/// probe is asked at the points of some selected rule or keeps states to be told of a return of
/// its path (`probed`). The request is built from it
/// ([`request`]; neither the condition nor the probe is a field of it), and the halts its result
/// may hold and the arrivals each leaf reports are read from it ([`Self::admits`],
/// [`Self::admits_arrivals`]).
#[derive(Clone, Copy, Debug)]
struct Requested<'a> {
    run: ResultRun,
    stop: &'a StopRules,
    count: NonZeroU64,
    conditioned: bool,
    probed: bool,
    /// The axioms whose guard outcomes the request collects, when `run.guards` asks for them.
    guards: Option<&'a BTreeSet<String>>,
    /// The bindings the request collects, when `run.bindings` asks for them and the tables hold
    /// a collection ([`DefinitionTables::with_bindings`]).
    bindings: Option<&'a BindingCollection>,
    /// The depth up to which the request collects rule windows (k-rust `collect_windows`) and the
    /// syntax paths of its fired instances (the collection's `depth`), when `run.bindings` asks
    /// for the fired instances' records and the tables hold a depth above 1
    /// ([`DefinitionTables::with_depth`]).
    depth: Option<NonZeroUsize>,
    /// The pattern the request matches every reached state against (k-rust `match_states`),
    /// when the caller asks for state matches ([`ExecutionAdapter::execute_result_probed`]).
    matching: Option<&'a StateMatchRequest>,
    /// Additional patterns matched on the same execution (k-rust `extra_match_states`), when
    /// `matching` is `Some` ([`ExecutionAdapter::execute_result_marked_many`]).
    extra_matching: &'a [StateMatchRequest],
    /// Whether the request collects agreement pruning's telemetry (k-rust
    /// `collect_prune_telemetry`): every run of an adapter that asks for it
    /// ([`ExecutionAdapter::with_prune_telemetry`]).
    prune_telemetry: bool,
}

impl Requested<'static> {
    /// `run` without stop rules.
    const fn unstopped(run: ResultRun) -> Self {
        Self {
            run,
            stop: &NO_STOP_RULES,
            count: NonZeroU64::MIN,
            conditioned: false,
            probed: false,
            guards: None,
            bindings: None,
            depth: None,
            matching: None,
            extra_matching: &[],
            prune_telemetry: false,
        }
    }
}

impl Requested<'_> {
    /// The count the request sends (k-rust `stop_count`): `count` when it is past the first
    /// arrival and some rule is selected, `None` otherwise. A path ends at its first arrival
    /// without a count, and has no arrival without a selected rule, so leaving the count out
    /// there asks for exactly the run it names, with the request of a run without a count.
    fn stop_count(self) -> Option<NonZeroU64> {
        (self.count > NonZeroU64::MIN && !self.stop.is_none()).then_some(self.count)
    }

    /// Whether the request can yield a leaf of halt `halt` under `budget`: as
    /// [`HaltClass::admitted_by`] judges the wire request, a `stop-undecided` leaf exactly when a
    /// stop condition was asked, which only that halt reveals, and a `probe-difference` or
    /// `probe-done` leaf exactly when a probe was asked at some selected rule's points or keeps
    /// states to be told of a return of its path (k-rust `Probe::cycle_states`), the only places
    /// its answer can end a path.
    const fn admits(self, halt: HaltClass, budget: &ExecutionBudget) -> bool {
        match halt {
            HaltClass::StopUndecided => self.conditioned && !self.stop.is_none(),
            HaltClass::ProbeDifference | HaltClass::ProbeDone => self.probed,
            _ => halt.admitted_by(budget, self.run.bounds(), self.stop),
        }
    }

    /// Whether a leaf of halt `halt` that reports `stops` arrivals at a stop (k-rust
    /// `ExecutionLeaf::stops`) is one the request can yield. Without a count k-rust reports
    /// none. With one, a `cut-point` or `terminal` leaf ends its path at the count's arrival, so
    /// it reports the count, and any other leaf ended its path before it, so it reports fewer.
    /// A stop leaf short of the count would otherwise be read as an end of the truncated system
    /// that its path has not reached.
    ///
    /// With a stop condition k-rust reports each leaf's events (`stops`) whatever the count,
    /// the first included, and every arrival its path passed (`ExecutionLeaf::arrivals`),
    /// whatever the condition answered there; a leaf that reports arrivals where no condition was
    /// asked, or none where one was, is not the answer to this request. A `stop-undecided` leaf
    /// ends its path at an arrival that is no event, so it reports fewer events than the count,
    /// as any other leaf that is not a stop leaf.
    fn admits_arrivals(self, halt: HaltClass, stops: Option<u64>, arrivals: Option<u64>) -> bool {
        if arrivals.is_some() != self.conditioned {
            return false;
        }
        let counted = self
            .stop_count()
            .or_else(|| (self.conditioned && !self.stop.is_none()).then_some(self.count));
        match (counted, stops) {
            (None, None) => true,
            (None, Some(_)) | (Some(_), None) => false,
            (Some(count), Some(stops)) => match halt {
                HaltClass::CutPoint | HaltClass::TerminalRule => stops == count.get(),
                _ => stops < count.get(),
            },
        }
    }
}

/// k-rust's run coverage of one run (`collect_coverage`, `RunCoverageOutput`), by `UNIQUE_ID`:
/// every rule and equation the run applied, every one whose condition it began to decide
/// (`matched`, a superset; the two are what kink schedules by, [`crate::coverage::TestCoverage`]),
/// the rewrite rules among `applied`: those for which a step built a successor or found the step
/// undefined, which a stepped path set's branch identities also name (the L1-1 differential
/// compares them), and the rewrite rules whose successor the run committed to (`committed`,
/// `collect_committed`, a subset of `applied`): a step built a successor of the rule that its own
/// normalization showed defined, so some explored path takes the rule's step. A candidate rolled
/// back because its successor was undefined and an undefined step's rule are in `applied` only:
/// no path takes them. It covers every state the run explored, including leaves a state set
/// merges away. Coverage is a scheduling and report input only.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunCoverage {
    pub applied: BTreeSet<String>,
    pub matched: BTreeSet<String>,
    pub applied_rewrites: BTreeSet<String>,
    /// Empty when the run's coverage did not report it (every run [`request`] builds asks).
    pub committed: BTreeSet<String>,
    /// The guard outcomes of the axioms the request named ([`ResultRun::guards`]), by id;
    /// empty when the run did not collect them.
    pub guards: Vec<AxiomGuardOutput<Pattern>>,
    /// What the run's fired instances bound ([`ResultRun::bindings`]): per axiom by
    /// `UNIQUE_ID`, the collection's symbols that were the head of an operand, the values of
    /// the selected binders, and, at a depth above 1, the syntax paths the instances touched;
    /// `None` when the run did not collect them.
    pub bindings: Option<BindingsOutput>,
    /// The depth the request asked for ([`DefinitionTables::with_depth`]), which k-rust's result
    /// does not repeat: the longest rule window and syntax path collected; 1 when it asked for
    /// none.
    pub depth: NonZeroUsize,
    /// The rule windows the run took at a depth above 1: every sequence of at most `depth`
    /// rewrite rules, by `UNIQUE_ID`, that some path committed to as consecutive steps, each in
    /// step order (k-rust `coverage.windows`); `None` when the run did not ask.
    pub windows: Option<Vec<Vec<String>>>,
    /// The equation edges of the run (k-rust `coverage.equationEdges`): each pair `(parent,
    /// child)` of equations, by `UNIQUE_ID`, where the run reported `child` applied while it
    /// evaluated the `requires` or the right-hand side of an instance of `parent`, each once.
    /// Every run that collects coverage reports them, whatever its depth; empty where it holds
    /// none. Defined by the reports the run made, so it can miss an edge and never invents one.
    pub equation_edges: BTreeSet<(String, String)>,
    /// Axioms matched or applied inside speculative same-priority tie checks (`note_tie`) or
    /// SMT summaries, kept apart from `matched`/`applied`.
    pub tie_matched: BTreeSet<String>,
    /// Non-constructor symbols whose `total`/`functional` definedness/one-value claim the run
    /// relied on (or that appeared irreducible in final leaves).
    pub definedness_trusted: BTreeSet<String>,
    /// Whether the run collected agreement pruning's telemetry and it is complete (k-rust
    /// `coverage.pruneTelemetry`): only then do `tie_matched` and `definedness_trusted` say what
    /// the run relied on.
    pub prune_telemetry: bool,
}

impl RunCoverage {
    /// The coverage of `output`, whose request asked for windows and syntax paths up to `depth`.
    fn of(
        output: RunCoverageOutput<Pattern>,
        rewrites: &BTreeSet<String>,
        depth: Option<NonZeroUsize>,
    ) -> Self {
        let applied = output.applied.into_iter().collect::<BTreeSet<_>>();
        let applied_rewrites = applied.intersection(rewrites).cloned().collect();
        Self {
            applied,
            matched: output.matched.into_iter().collect(),
            applied_rewrites,
            committed: output.committed.into_iter().flatten().collect(),
            guards: output.guards.unwrap_or_default(),
            bindings: output.bindings,
            depth: depth.unwrap_or(NonZeroUsize::MIN),
            windows: depth.and(output.windows),
            equation_edges: output
                .equation_edges
                .into_iter()
                .map(|edge| (edge.parent, edge.child))
                .collect(),
            tie_matched: output.tie_matched.into_iter().collect(),
            definedness_trusted: output.definedness_trusted.into_iter().collect(),
            prune_telemetry: output.prune_telemetry,
        }
    }
}

/// The run-level facts of one run (re-pin adoption A-1):
/// the lists and the count k-rust 58720d2e5 added to `ExecutionResult` (KINK-17/1, KINK-18/2,
/// KINK-19/1), as k-rust answers them, for every run kink judges: a result run, a stepped run and
/// an unobserved run. Each list holds what the run's leaves
/// carry and also what no leaf carries (k-rust `docs/compatibility.md` at 0068938b1, lines 92,
/// 1659 and 1913): work that ended on no reported leaf (a candidate a defined sibling covered, a
/// state a state-set merge absorbed), an attempt undone or an equation passed over, and the load of
/// the definition (`observedIn: load`). kink reads the lists, not the leaves' marks, for every
/// exclusion ([`crate::exclusion::DefinitionExclusions::run_exclusion`]). A timed-out run has none:
/// it is a timeout before it is anything else.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RunFacts {
    /// The undecided answers the solver gave the run's decisions (`smtUnknowns`); always 0 in a
    /// build without a solver. Reported, never an exclusion (decision D-7 (a1): kink re-decides
    /// every leaf's feasibility itself, so an undecided answer can make a comparison unknown,
    /// never a kill).
    pub smt_unknowns: usize,
    /// kink's own count beside k-rust's: the undecided answers the solver gave the questions the
    /// adapter asked about the run's leaves (their feasibility, `crate::feasibility`, "Undecided
    /// answers"), outside the run's request; 0 in a build without a solver, for a timed-out run
    /// and for a result adapted from outside ([`ExecutionAdapter::adapt_result`]) unless its
    /// caller states the count ([`AdaptedExecution::with_decider_smt_unknowns`]). Reported,
    /// never an exclusion, for the reason `smt_unknowns` is not one.
    pub decider_smt_unknowns: usize,
    /// Every distinct value the definition leaves open that the run read
    /// (`implementationChosenValues`): its hook and class.
    pub implementation_chosen_values: Vec<ChosenValueOutput>,
    /// Every distinct contradicted claim the run or its definition's load observed
    /// (`contradictedClaims`), ground or not.
    pub contradicted_claims: Vec<ContradictedClaimOutput<Pattern>>,
    /// Every distinct `Bytes` result the memory allowance refused in the run or its load
    /// (`allowanceRefusals`), kept or dropped work alike.
    pub allowance_refusals: Vec<UnevaluatedHookOutput>,
    /// Every other application the run or its load left unevaluated as an unsupported hook
    /// (`unsupportedHooks`), whatever became of the work that met it.
    pub unsupported_hooks: Vec<UnevaluatedHookOutput>,
    /// Every distinct place where the run, or the load of its definition, used the strict
    /// definedness of an operand that a short-circuiting reading skips and did not find it
    /// defined (`shortCircuitReadings`, k-rust `docs/compatibility.md`, "Short-circuit
    /// readings"): each is a reading of the operand after the deciding one of `#if`,
    /// `andThenBool`, `orElseBool`, `andBool`, `orBool` or `impliesBool`, with the rewrite rule
    /// whose work used it. `None` when the backend that recorded the run does not list them
    /// (its `short_circuit_readings` capability is off): the result's absent field is then no
    /// list, and a run that listed nothing cannot be told from one that was never asked
    /// ([`RecordedRun`]).
    pub short_circuit_readings: Option<Vec<ShortCircuitReadingOutput<Pattern>>>,
    /// Every selected stop rule the run went on past at a step where the rule was not its
    /// state's one successor, each once with the shallowest depth at which it did
    /// (`passedStops`, k-rust `docs/compatibility.md`, "Passed stops"), in order of depth and
    /// name. Empty for a run without stop rules ([`StopRules`]). Any entry excludes the run
    /// ([`crate::exclusion::Exclusion::PassedStop`]); the entries name the step.
    pub passed_stops: Vec<PassedStopOutput>,
    /// Whether the run started from a state without free variables ([`RecordedRun::ground`]).
    pub ground: bool,
}

/// What kink knows of how a run was recorded, beside what its result says: the facts
/// [`RunFacts`] takes from the recording, not from the result. The adapter knows both for every
/// run it makes; a client that adapts a result it holds ([`ExecutionAdapter::adapt_result`])
/// states them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RecordedRun {
    /// The `short_circuit_readings` capability of the backend that recorded the result
    /// (`BackendCapabilities::short_circuit_readings`): whether its result lists the run's
    /// short-circuit readings. The list's wire field is omitted when empty, so a result recorded
    /// without the capability reads back as an empty list; only the capability tells a run that
    /// listed nothing from one whose backend never listed anything.
    pub short_circuit_readings: bool,
    /// Whether the run's initial state has no free variables.
    pub ground: bool,
}

impl RecordedRun {
    /// A run `backend` makes from `state`.
    #[must_use]
    pub fn of(backend: &Backend, state: &Pattern) -> Self {
        Self {
            short_circuit_readings: backend.capabilities().short_circuit_readings,
            ground: state.free_variables().is_empty(),
        }
    }
}

impl RunFacts {
    /// The facts of `result`, taken out of it, as `recorded` was recorded.
    fn take(result: &mut KoreExecutionResult, recorded: RecordedRun) -> Self {
        let short_circuit_readings = std::mem::take(&mut result.short_circuit_readings);
        Self {
            smt_unknowns: result.smt_unknowns,
            decider_smt_unknowns: 0,
            implementation_chosen_values: std::mem::take(&mut result.implementation_chosen_values),
            contradicted_claims: std::mem::take(&mut result.contradicted_claims),
            allowance_refusals: std::mem::take(&mut result.allowance_refusals),
            unsupported_hooks: std::mem::take(&mut result.unsupported_hooks),
            short_circuit_readings: recorded
                .short_circuit_readings
                .then_some(short_circuit_readings),
            passed_stops: std::mem::take(&mut result.passed_stops),
            ground: recorded.ground,
        }
    }

    /// The facts a mark carries (k-rust `MarkFactsOutput`), as `recorded` was recorded, and the
    /// count of stack stops, which [`RunFacts`] does not hold: each list as the run's result
    /// would have held it had the run ended at the mark's point, read as [`Self::take`] reads
    /// the result's.
    fn of_mark(facts: MarkFactsOutput<Pattern>, recorded: RecordedRun) -> (Self, usize) {
        let MarkFactsOutput {
            stack_stops,
            smt_unknowns,
            implementation_chosen_values,
            contradicted_claims,
            allowance_refusals,
            unsupported_hooks,
            short_circuit_readings,
            passed_stops,
        } = facts;
        let facts = Self {
            smt_unknowns,
            decider_smt_unknowns: 0,
            implementation_chosen_values,
            contradicted_claims,
            allowance_refusals,
            unsupported_hooks,
            short_circuit_readings: recorded
                .short_circuit_readings
                .then_some(short_circuit_readings),
            passed_stops,
            ground: recorded.ground,
        };
        (facts, stack_stops)
    }

    /// The contradicted-claim records the definition's load observed (`observedIn: load`): facts
    /// about the definition, on every run's list (decision D-6).
    pub fn load_records(&self) -> impl Iterator<Item = &ContradictedClaimOutput<Pattern>> {
        self.contradicted_claims
            .iter()
            .filter(|record| record.observed_in == ObservedInOutput::Load)
    }
}

/// Whether any of `records` bears on a verdict: a record whose claim is withheld
/// (`withheld_claim`, a `simplification` ceil equation at a hooked head no row decides) is a
/// claim no step applied, so no step of the run rests on it, and by kk:t217 it is no sentence of
/// the theory, so its falsity says nothing of whether the text has a model (a8 ruling A,
/// 2026-12-04). Such a record is a specification diagnostic, reported with the rest, and never a
/// `contradicted-claim` exclusion; every other record is one.
pub fn contradicts_a_claim(records: &[ContradictedClaimOutput<Pattern>]) -> bool {
    records.iter().any(|record| !record.withheld_claim)
}

/// Whether a backend diagnostic bears on the leaf or match it is on: every one does but a
/// withheld claim's contradicted record ([`contradicts_a_claim`]), which k-rust also lists on the
/// leaf whose path observed it. No step of the path rests on that claim, so the leaf's state is
/// the normal form and its conditions are decided as if the record were absent; the record is a
/// specification diagnostic of the run, never a reason to leave the leaf undecided.
pub fn bears_on_its_leaf(diagnostic: &BackendDiagnosticOutput<Pattern>) -> bool {
    !matches!(diagnostic, BackendDiagnosticOutput::ContradictedClaim(record) if record.withheld_claim)
}

/// Whether any of `diagnostics` bears on its leaf ([`bears_on_its_leaf`]).
pub fn any_bearing(diagnostics: &[BackendDiagnosticOutput<Pattern>]) -> bool {
    diagnostics.iter().any(bears_on_its_leaf)
}

/// One execution leaf with its typed halt class, diagnostics, adapted branch, and state
/// feasibility.
///
/// A `Stuck` halt says that no instance of the state under its constraints has a rewrite
/// successor, in both profiles; it does not say that the state has an instance, which is what
/// `feasibility` records.
#[derive(Clone, Debug, PartialEq)]
pub struct AdaptedLeaf {
    pub halt: HaltClass,
    pub branch: AdaptedBranch,
    /// `Unknown` for every leaf of a timed-out run, whose states are not read.
    pub feasibility: LeafFeasibility,
    /// Why the step stopped, for an `Indeterminate` halt; for a halt that carries an open point
    /// ([`HaltClass::carries_open_point`]), the point its state's claim stopped at, where it did
    /// ([`Self::open_point`]).
    pub cause: Option<SearchFailureOutput<Pattern>>,
    pub diagnostics: Vec<BackendDiagnosticOutput<Pattern>>,
    pub candidate_diagnostics: Vec<Vec<BackendDiagnosticOutput<Pattern>>>,
    pub remainder_diagnostics: Vec<BackendDiagnosticOutput<Pattern>>,
    /// The rule responsible for the undefined step of a `Trivial` leaf, when k-rust names one;
    /// `None` for every other halt.
    pub undefined_rule: Option<UndefinedStepRule>,
    /// The `total` (or `functional`) claim this leaf's undefined step contradicts, when k-rust
    /// names one (`contradictedTotal`, a `Trivial` or `Vacuous` leaf): the definition is
    /// inconsistent there, so the run is no evidence (re-pin decision 2, finding A-13;
    /// [`crate::exclusion::Exclusion::ContradictedClaim`]).
    pub contradicted_total: Option<ContradictedTotalOutput<Pattern>>,
    /// The step a `CutPoint` leaf stopped before, exactly for that halt ([`StopRules::before`]).
    pub proposal: Option<StopProposal>,
    /// The point and answer of the probe that ended a `ProbeDifference` or `ProbeDone` leaf,
    /// exactly for those halts ([`ExecutionAdapter::execute_result_probed`]), and of the latch
    /// that made a mark, on the mark's own leaf of halt `ProbeMark` ([`AdaptedMark::leaf`]); the
    /// leaf's state is the point's observed state.
    pub probe: Option<ProbeEnd>,
    /// The ids of the readings of KCore's open parameters the leaf's path took
    /// ([`reading_id`]), as k-rust's leaf lists them (`readings`: sorted, each once): the leaf
    /// is those readings' answer. kink's requests read in default mode ([`READING_MODE`]), so a
    /// path that steps on a decided parameter lists the reading it took, and an empty list says
    /// the path took none, so the leaf holds under every reading. Every reading listed here is
    /// decided ([`reading_decided`]): a leaf of k-rust's that lists another is adapted as an
    /// open-point leaf (`AdaptedLeaf::of`), whose `readings` stays the list k-rust gave. It is
    /// carried from the result, not assumed, so a reader that states what a definition's end
    /// rests on (kink-flow `compare`) reads it from the run. A run from an admitted start also
    /// lists, on every leaf, the readings the start's content rests on ([`admitted_start`]):
    /// kk:t439-kompiled-start's `initializer-value` where the start writes `<generatedCounter>`.
    pub readings: Vec<String>,
    /// k-rust's `unwritable` mark of the leaf's state (k-rust `ExecutionLeaf::unwritable`), or
    /// `None`: where present, `branch.state` is not the state ([`unwritable_reason`]), so no
    /// reader judges, compares or prints it as one. Its feasibility is `Unknown`, unasked.
    pub unwritable: Option<UnwritableOutput>,
}

/// Why a state k-rust marks `unwritable` is not its KORE: the state holds a value of the
/// collection sort `mark.sort` whose writing needs a role of the sort (`mark.role`) that no symbol
/// of the signature plays, since a symbol plays a collection role only by the role's hook (the
/// mark's entry, kk:t794-collection-sort-keys). The KORE writes that value with the plain symbol
/// the sort's key names for the role, an application that states another value, so a match, a
/// comparison, a feasibility question or a print of that KORE is of the other value. A state
/// without the mark is its KORE. The reason names `unwritable` and the entry.
#[must_use]
pub fn unwritable_reason(mark: &UnwritableOutput) -> String {
    let role = match mark.role {
        CollectionRoleOutput::Unit => "unit",
        CollectionRoleOutput::Element => "element",
        CollectionRoleOutput::Concat => "concatenation",
    };
    format!(
        "the state holds a value of the collection sort {} whose writing needs the sort's {role}, \
         which no symbol of the signature plays (unwritable: {}, a symbol plays a role only by \
         the role's hook), so its KORE writes that value with a plain symbol that states another \
         value and is not the state",
        mark.sort, mark.entry
    )
}

/// The reading mode of every request kink sends for a run it judges or stores: k-rust's default
/// mode, in which a step on a decided parameter of KCore's registry takes the parameter's
/// registry default or its policy's pick there and records it on the path
/// (`ParameterReading{parameter, reading}`, a leaf's `readings`), and a step on an undecided one
/// stops, taking no reading of it (an `open-point` cause), as in strict mode. A verdict then
/// holds under the decided readings its leaves recorded (kink `trust.md`, "What every verdict
/// holds under"). Baseline and mutant are run by adapters made alike
/// ([`ExecutionAdapter::with_profile`]), so both sides of a comparison read in this one mode;
/// [`EXECUTION_REQUEST_VERSION`] names it, so a store made in another mode misses.
pub const READING_MODE: ReadingModeArg = ReadingModeArg::Default;

/// Whether `reading` is decided: the registry row of its parameter has a choice that takes it,
/// its `default`, or one of its policy's `picks` (k-rust-backend `Choice::admits`). This is the
/// one test k-rust's default mode applies before it takes and records a reading
/// (`open_point::answer`), so a default-mode run records no other; k-rust's build generates
/// `PARAMETERS` from `kcore/open-points.toml` row by row, so the answer is the registry's. The
/// row is found as a reading list carries it (k-rust-backend `Parameter::listed`): a backend
/// parameter, or a frontend row whose reading a parse took and a start or an axiom lists
/// (`literal-own-prec-in-rule-view`, where a program a macro expands rests on the macro rule's
/// parse), which a run takes as a listed reading. A parameter neither holds is not decided.
#[must_use]
pub fn reading_decided(reading: &ReadingOutput) -> bool {
    k_rust_backend::open_point::Parameter::listed(&reading.parameter)
        .is_some_and(|parameter| parameter.choice.admits(&reading.reading))
}

/// `work`, a request that is no run (a relation, a definedness question), read in k-rust's
/// default mode as kink's runs are (`open_point::read_request`, with no literal of its own):
/// its value where every reading it took, and every reading `definition`'s load rests on, is
/// decided (its registry row's choice admits it), and `None` where one is not (a krust pick at a
/// row decided `rest`, an undecided parameter's) or where the work met a point it takes no
/// reading of. Outside a scope k-rust takes no reading and withholds every step that would read
/// one, so an answer of this is no less decided than a verdict of a kink run.
pub fn under_decided_readings<T>(
    definition: &k_rust_backend::definition::BackendDefinition,
    work: impl FnOnce() -> T,
) -> Option<T> {
    under_decided_readings_taking(definition, work).map(|(value, _)| value)
}

/// [`under_decided_readings`], with the readings the work took (those `definition`'s load rests
/// on among them), sorted, each once: for a caller that withholds an answer resting on one of
/// them.
pub fn under_decided_readings_taking<T>(
    definition: &k_rust_backend::definition::BackendDefinition,
    work: impl FnOnce() -> T,
) -> Option<(T, Vec<k_rust_backend::open_point::ParameterReading>)> {
    use k_rust_backend::open_point::{Parameter, ReadingMode, RequestAnswer, read_request};
    match read_request(ReadingMode::Default, definition, &[], work) {
        RequestAnswer::Answered { value, readings }
            if readings.iter().all(|taken| {
                Parameter::listed(taken.parameter)
                    .is_some_and(|parameter| parameter.choice.admits(taken.reading))
            }) =>
        {
            Some((value, readings))
        }
        RequestAnswer::Answered { .. } | RequestAnswer::Open(_) => None,
    }
}

/// The first reading of `readings` that is not decided ([`reading_decided`]), if any.
#[must_use]
pub fn undecided_reading(readings: &[ReadingOutput]) -> Option<&ReadingOutput> {
    readings.iter().find(|reading| !reading_decided(reading))
}

/// The points of every reading of `readings` that is not decided ([`reading_decided`]), each
/// once and in the registry's row order, as a set (`open_point::OpenPoints`), or `None` where
/// every reading is decided. A reading of a parameter no registry row holds names no point and
/// is left out: [`reading_id`] refuses the result that carries it before. The set is joint
/// (`OpenPoints::joint`): the path took every one of the readings, so its end is reached under
/// all of them together, and a reading of one alone does not give it.
fn undecided_points(readings: &[ReadingOutput]) -> Option<k_rust_backend::open_point::OpenPoints> {
    k_rust_backend::open_point::OpenPoints::joint(
        readings
            .iter()
            .filter(|reading| !reading_decided(reading))
            .filter_map(|reading| {
                k_rust_backend::open_point::OpenPoint::of_listed(&reading.parameter)
            }),
    )
}

/// The id of a reading of a parameter of KCore's registry as a reader cites one,
/// `<entry>#<reading>`: the catalogue entry that rules on the parameter (its registry `entry`,
/// `kk:t440-hookless-token-dv`) and the entry's reading the step took (`distinct-elements`);
/// for a parameter that decides one point of an entry of several, `<entry>/<point>#<reading>`
/// (`open_point::Parameter::reading_id`). A frontend row a reading list carries has an id too
/// (`Parameter::listed`, [`reading_decided`]).
///
/// # Errors
///
/// Why it has none: the result names a parameter this build's registry does not hold, so the
/// result is not of this build's backend.
pub fn reading_id(reading: &ReadingOutput) -> Result<String, String> {
    k_rust_backend::open_point::Parameter::listed(&reading.parameter)
        .map(|parameter| parameter.reading_id(&reading.reading))
        .ok_or_else(|| {
            format!(
                "a leaf took the reading `{}` of the parameter `{}`, which KCore's registry does \
                 not hold",
                reading.reading, reading.parameter
            )
        })
}

/// The registry parameters an open-point stop names, in the registry's row order, and, at a stop
/// at several, how they bear (k-rust's `points_kind`): `a, b (alternatives)` where a reading of
/// any one suffices, `(joint)` where the step needs a reading of every one, `(conditional)` where
/// it needs some outright and the others only under a point's other reading. The names alone
/// would leave a reader to guess which, and an alternatives stop is unblocked by one ruling where
/// a joint one needs all of them.
#[must_use]
pub fn open_point_names(
    parameter: Option<&String>,
    parameters: Option<&Vec<String>>,
    kind: Option<k_rust::backend::OpenPointsKindOutput>,
) -> String {
    let names = k_rust::backend::OpenPointNames::read(parameter, parameters).join(", ");
    match kind {
        Some(kind) => format!("{names} ({})", kind.name()),
        None => names,
    }
}

/// An open point in plain words: the registry parameters a run took no reading of
/// ([`open_point_names`]), or, for any other cause, that k-rust could not decide there.
#[must_use]
pub fn open_point_cause(cause: &SearchFailureOutput<Pattern>) -> String {
    match cause {
        SearchFailureOutput::OpenPoint {
            parameter,
            parameters,
            points_kind,
            ..
        } => format!(
            "{}, taking no reading of it (open-point)",
            open_point_names(parameter.as_ref(), parameters.as_ref(), *points_kind)
        ),
        _ => "a point k-rust could not decide (indeterminate)".to_owned(),
    }
}

impl AdaptedLeaf {
    /// The open point the leaf's halt carries, or `None`: a stop the request asked for whose
    /// state's claim, that it is the configurations its term writes, a strict run stopped at a
    /// point it took no reading of ([`HaltClass::carries_open_point`]). Such a leaf keeps the
    /// user's halt, but its state is not shown to be what the run reached: a leaf read as an end,
    /// or its state read as a reached configuration, is undecided where it has one, as an
    /// `Indeterminate` leaf at that point is.
    #[must_use]
    pub fn open_point(&self) -> Option<&SearchFailureOutput<Pattern>> {
        self.cause
            .as_ref()
            .filter(|_| self.halt.carries_open_point())
    }

    /// `leaf`, a leaf of halt `halt` the request admits, with `feasibility`. A probe's leaf
    /// gets its point from the probe's own answer ([`attach_probe_ends`], [`adapt_marks`]); the
    /// result does not carry it.
    fn of(
        leaf: KoreExecutionLeaf,
        halt: HaltClass,
        feasibility: LeafFeasibility,
    ) -> Result<Self, ExecutionAdapterFailure> {
        let readings = leaf
            .readings
            .iter()
            .map(reading_id)
            .collect::<Result<_, _>>()
            .map_err(ExecutionAdapterFailure::Backend)?;
        // A leaf whose path took a reading no registry choice takes is not compared: its end is
        // an end under a reading that is not decided, a kore.k mutant's, not the definition's.
        // It is open, as a stop at that parameter is: never a kill and never a survivor, and,
        // beside settled leaves, a path whose end under the decided readings is unknown, which
        // can only add ends. k-rust's default mode records such a reading where it takes krust's
        // own pick at a row decided `rest` (`Parameter::krust_pick`, since k-rust `c440d33d52`),
        // which no row's choice admits; any other is a result of another mode or build. A probe's leaf and a mark's are no
        // end of a path, so none is read as one either way, and each keeps its halt.
        let probe = matches!(
            halt,
            HaltClass::ProbeMark | HaltClass::ProbeDifference | HaltClass::ProbeDone
        );
        // Where the path took several readings that are not decided, of different parameters,
        // it took every one of them along the same path to reach its end, so the end needs a
        // reading of each (a joint stop): the cause names every one of their points, in the
        // set's listing order; a leaf of one such parameter is written as before.
        let (halt, cause) = match undecided_points(&leaf.readings).filter(|_| !probe) {
            Some(points) => {
                let (parameter, parameters) = OpenPointNames::of(points).fields();
                (
                    HaltClass::Indeterminate,
                    Some(SearchFailureOutput::OpenPoint {
                        parameter,
                        parameters,
                        points_kind: k_rust::backend::OpenPointsKindOutput::of(points),
                        rule: None,
                        term: None,
                        at: None,
                    }),
                )
            }
            None => (halt, leaf.cause),
        };
        let proposal = StopProposal::of(halt, leaf.candidates.as_deref())?;
        // A marked state's KORE is not the state, so nothing judged of it, its feasibility
        // included, is of the state ([`unwritable_reason`]).
        let feasibility = if leaf.unwritable.is_some() {
            LeafFeasibility::Unknown
        } else {
            feasibility
        };
        Ok(Self {
            halt,
            feasibility,
            unwritable: leaf.unwritable,
            proposal,
            probe: None,
            readings,
            undefined_rule: UndefinedStepRule::of(halt, leaf.rule_id, leaf.rule_label),
            contradicted_total: leaf.contradicted_total,
            cause,
            diagnostics: leaf.diagnostics,
            candidate_diagnostics: leaf
                .candidates
                .unwrap_or_default()
                .into_iter()
                .map(|candidate| candidate.diagnostics)
                .collect(),
            remainder_diagnostics: leaf
                .remainder
                .map_or_else(Vec::new, |remainder| remainder.diagnostics),
            branch: AdaptedBranch {
                identity: leaf.branch,
                state: leaf.state,
                depth: leaf.depth,
                trace: leaf.trace,
            },
        })
    }
}

/// The point at which a probe's answer ended a path ([`AdaptedLeaf::probe`]), as the probe was
/// asked about it and answered: the rule, by the name the request selected it by, its side, and,
/// for a `probe-difference` leaf, the reason the probe gave. The leaf's state is the point's
/// observed state (the state before the step for a before point, the normalized successor for an
/// after point) and its depth the point's depth.
///
/// Where the probe answered at a return of the path to an earlier state of itself (k-rust
/// `Probe::cycled`), the rule is the one whose step reached the state, by its label or else its
/// `UNIQUE_ID`, the side is after, the leaf's state is the state of the return, and `cycle` is
/// the depth of the earlier equal state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbeEnd {
    /// The rule of the point, by the name the request selected it by.
    pub rule: String,
    /// Whether the observed state is before the rule's step or its normalized successor.
    pub side: StopSide,
    /// The probe's reason for a difference: present exactly on a `probe-difference` leaf and on
    /// a mark's leaf (`probe-mark`), whose latch gave the reason a difference would have.
    pub reason: Option<String>,
    /// The depth of the earlier state the path returned to, where the probe answered at a return.
    pub cycle: Option<u64>,
}

/// A mark of a run's in-process probe (k-rust `ProbeDecision::Latch`, `ProbeMark`), adapted as
/// the leaf a `Differs` answer would have made at its point is adapted
/// ([`ExecutionAdapter::execute_result_marked`]).
///
/// k-rust builds a mark's leaf by the code that builds that `Differs` leaf, halt aside, and gives
/// it the diagnostics that leaf would carry (k-rust `rewrite::probe`, "Marks"). So whatever is
/// read of the `Differs` leaf is read of the mark's: its feasibility is the adapter's question
/// about its state (`crate::feasibility::leaf_feasibility`), asked whatever became of the
/// request, since the state is one the run reached before anything that ended it; its point and
/// answer are the latch's, with the latch's reason ([`AdaptedLeaf::probe`]); and the bridge reads
/// it as it reads a probe's leaf, a path the probe cut ([`crate::bridge::mark_paths`]). Its halt
/// ([`HaltClass::ProbeMark`]) is never a leaf's, so nothing reads the mark as an end of the
/// request or of its path.
#[derive(Clone, Debug, PartialEq)]
pub struct AdaptedMark {
    /// The mark's position among the run's marks: the `index`th `Latch` answer made it.
    pub index: usize,
    /// The leaf a `Differs` answer would have made at the point, of halt
    /// [`HaltClass::ProbeMark`], with its feasibility and the latch's point and reason.
    pub leaf: AdaptedLeaf,
    /// The run's facts as they stood at the point (k-rust `MarkFacts`), in the form a run's are
    /// ([`RunFacts`], recorded as the run was): the facts of a step met up to the point, and the
    /// contradicted claims the load and the run had observed by then, the definition's facts
    /// known at the point. Its `decider_smt_unknowns` are the undecided answers the solver gave
    /// the question of the mark's own feasibility. A kill at the mark rests on these facts, the
    /// facts known at its point; the claims known when the request ended
    /// ([`MarkedExecution::facts_at`]) tell a caller whether a later claim denies its premise.
    pub facts: RunFacts,
    /// k-rust's count of the stops for lack of native stack the run had met by the point.
    pub stack_stops: usize,
    /// The execution the request a `Differs` answer at the point ends would have returned, as
    /// k-rust lists its leaves at the mark (k-rust `ProbeMark::leaves`) and adapted as that
    /// request's result would be: every leaf admitted and its feasibility asked, each probe leaf
    /// before the point paired with the probe's answer that made it, the mark's own leaf last
    /// as that request's `probe-difference` leaf with the latch's point and reason, and the facts
    /// known at the point ([`Self::facts`], undecided answers those of its leaves' feasibility).
    /// It never timed out, holds no coverage, effects or state matches, and counts no work or
    /// polls: none is known at the point. A caller judges a kill at the mark on it as on that
    /// request's execution; [`Self::execution_given`] is the same with the claims known when the
    /// request ended.
    pub execution: AdaptedExecution,
    /// What cut the analysis of the mark's own leaves (their feasibility), made in the mark's
    /// scope ([`AnalysisScope::for_mark`]); `None` where it finished, or was made outside any
    /// scope. A cut mark is undecided: its feasibility need not be its own answer.
    pub analysis_cut: Option<AnalysisCut>,
}

/// A request with an in-process probe that may latch, and the marks its probe made
/// ([`ExecutionAdapter::execute_result_marked`]): the adapted execution or the failure, as
/// [`ExecutionAdapter::execute_result_probed`] answers it, and beside it, whatever that is, every
/// mark the probe was told of, in order.
///
/// A mark is a fact of a prefix of one path of the run, so it holds whatever became of the
/// request after its point: a request that failed after the latch (a refused stop condition, an
/// infrastructure failure) or timed out still has its marks. Whether the request *completed*
/// ([`Self::completed`]) says which facts of the definition are known when it ended: those of
/// the whole run where it did, those known at each mark's point where it did not
/// ([`Self::facts_at`]).
#[derive(Clone, Debug, PartialEq)]
pub struct MarkedExecution {
    /// The adapted execution, or why there is none.
    pub execution: Result<AdaptedExecution, ExecutionAdapterFailure>,
    /// The marks the probe was told of, in the order of the `Latch` answers; empty when it
    /// answered none, and when the marks could not be read (a mark k-rust's facade cannot
    /// convert, a mark the probe's answers do not account for, or a failure of the question of
    /// a mark's feasibility), in which case `execution` is a failure.
    pub marks: Vec<AdaptedMark>,
}

impl MarkedExecution {
    /// Whether the request completed: the adapter returned an execution that did not time out,
    /// so its facts are the whole run's ([`AdaptedExecution::facts`]). A request that failed,
    /// and one whose execution timed out (a timed-out execution has no facts), did not, even
    /// where k-rust returned a result before kink discarded it.
    #[must_use]
    pub fn completed(&self) -> bool {
        matches!(&self.execution, Ok(execution) if !execution.timed_out())
    }

    /// The mark's facts of a step, with the contradicted claims known when the request ended.
    ///
    /// A contradicted claim is a fact of the definition: it bears on every step that may have
    /// used it, the mark's prefix included, whichever step revealed it. Where the request
    /// completed, the whole run is known, and the run's claims, which hold the mark's, are
    /// read. Where it did not, nothing past the failure is known, and the claims seen up to the
    /// point, the mark's own, are what is known. A verdict decided at the mark reads the facts
    /// known at its point ([`AdaptedMark::facts`]), so that it does not depend on how far the
    /// request went; a caller reads these to report a later claim that denies its premise.
    #[must_use]
    pub fn facts_at(&self, mark: &AdaptedMark) -> RunFacts {
        mark.facts_given(&self.execution)
    }
}

impl AdaptedMark {
    /// [`Self::execution`] with the claims known where its request ended with `execution`
    /// ([`Self::facts_given`]): the request's contradicted claims where it completed, the claims
    /// seen up to the point otherwise.
    #[must_use]
    pub fn execution_given(
        &self,
        execution: &Result<AdaptedExecution, ExecutionAdapterFailure>,
    ) -> AdaptedExecution {
        let mut at = self.execution.clone();
        let undecided = at.facts.decider_smt_unknowns;
        at.facts = RunFacts {
            decider_smt_unknowns: undecided,
            ..self.facts_given(execution)
        };
        at
    }

    /// The mark's facts with the claims known where the request that made it ended with
    /// `execution` ([`MarkedExecution::facts_at`], which reads it of its own execution): for a
    /// caller that keeps the execution and the marks apart.
    #[must_use]
    pub fn facts_given(
        &self,
        execution: &Result<AdaptedExecution, ExecutionAdapterFailure>,
    ) -> RunFacts {
        match execution {
            Ok(execution) if !execution.timed_out() => RunFacts {
                contradicted_claims: execution.facts.contradicted_claims.clone(),
                ..self.facts.clone()
            },
            _ => self.facts.clone(),
        }
    }
}

/// An in-process probe a result run carries ([`ExecutionAdapter::execute_result_probed`]): the
/// rules whose points it observes, by label or `UNIQUE_ID` on each side of the step, and the
/// probe k-rust asks at each point (k-rust `Backend::execute_kore_with_probe`).
pub struct RequestProbe<'a> {
    /// The rules whose steps are points, and on which side.
    pub rules: ProbeRules,
    /// The probe asked at each point, told where the path splits or ends.
    pub probe: &'a mut dyn Probe,
}

impl std::fmt::Debug for RequestProbe<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RequestProbe")
            .field("rules", &self.rules)
            .finish_non_exhaustive()
    }
}

/// What a run's probe answered that ended a path, recorded beside the probe as it is asked
/// ([`Recording`]): the point's rule, side and depth, and the reason of a difference.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ProbeAnswer {
    halt: HaltClass,
    depth: u64,
    end: ProbeEnd,
}

/// The caller's probe, asked through this wrapper so that the adapter learns which answer ended a
/// path: k-rust's leaf names the halt and the observed state, and the point and the reason are
/// the probe's own answer, which the wrapper keeps. Every question is passed on unchanged and
/// every answer returned unchanged, so the run is the run the caller's probe alone would give.
///
/// It also keeps the run's marks (k-rust `ProbeDecision::Latch`, `Probe::latched`): the point of
/// each `Latch` answer, and each mark as k-rust tells it, converted as the result converts its
/// marks (`ExecutionMark::of` with the request's `counted` and `asked`, the flags k-rust's
/// facade converts the result with). A request that ends without a result (a refused stop
/// condition, a cancellation answered with an error) has told the probe of every mark it made,
/// and the result is then gone, so these are the only copy
/// ([`ExecutionAdapter::execute_result_marked`]).
struct Recording<'p> {
    probe: &'p mut dyn Probe,
    answers: Vec<ProbeAnswer>,
    /// The point of each `Latch` answer, in the order given: the `n`th made mark `n`.
    latches: Vec<ProbeAnswer>,
    /// For each `Latch` answer, how many answers that end a path the probe had given before it:
    /// those of the probe leaves the request a `Differs` answer there ends would list.
    answered: Vec<usize>,
    /// The marks told, in order, or the failure to convert one, after which none is kept.
    marks: Result<Vec<KoreExecutionMark>, BackendError>,
    /// Whether the request counts arrivals at a stop (it sends `stop_count` or has a stop
    /// condition), as k-rust's facade reads it.
    counted: bool,
    /// Whether the request has a stop condition.
    asked: bool,
}

impl<'p> Recording<'p> {
    fn new(probe: &'p mut dyn Probe, counted: bool, asked: bool) -> Self {
        Self {
            probe,
            answers: Vec::new(),
            latches: Vec::new(),
            answered: Vec::new(),
            marks: Ok(Vec::new()),
            counted,
            asked,
        }
    }

    /// Keep what `decision`, the probe's answer at a point of `rule` on `side` at `depth`, says
    /// of the run: an answer that ends a path, or a latch, with the depth of the earlier state of
    /// a return (`cycle`).
    fn record(
        &mut self,
        decision: &ProbeDecision,
        rule: &str,
        side: StopSide,
        depth: u64,
        cycle: Option<u64>,
    ) {
        let (halt, reason) = match decision {
            ProbeDecision::Continue => return,
            ProbeDecision::Differs(reason) => (HaltClass::ProbeDifference, Some(reason)),
            ProbeDecision::Done => (HaltClass::ProbeDone, None),
            ProbeDecision::Latch(reason) => (HaltClass::ProbeMark, Some(reason)),
        };
        let answer = ProbeAnswer {
            halt,
            depth,
            end: ProbeEnd {
                rule: rule.to_owned(),
                side,
                reason: reason.cloned(),
                cycle,
            },
        };
        // A latch ends nothing: the run tells the probe of its mark (`Probe::latched`).
        if halt == HaltClass::ProbeMark {
            self.answered.push(self.answers.len());
            self.latches.push(answer);
        } else {
            self.answers.push(answer);
        }
    }
}

impl Probe for Recording<'_> {
    fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
        let decision = self.probe.observe(point);
        self.record(&decision, point.rule(), point.side(), point.depth(), None);
        decision
    }

    fn cycle_states(&self) -> usize {
        self.probe.cycle_states()
    }

    fn read_cells(&self) -> Vec<Vec<String>> {
        self.probe.read_cells()
    }

    fn progress(&self) -> u64 {
        self.probe.progress()
    }

    fn cycled(&mut self, cycle: &ProbeCycle<'_>) -> ProbeDecision {
        let decision = self.probe.cycled(cycle);
        self.record(
            &decision,
            cycle.rule(),
            StopSide::After,
            cycle.depth(),
            Some(cycle.first()),
        );
        decision
    }

    fn branched(&mut self, depth: u64) {
        self.probe.branched(depth);
    }

    fn ended(&mut self, leaf: &ProbeLeaf<'_>) {
        self.probe.ended(leaf);
    }

    fn follows_paths(&self) -> bool {
        self.probe.follows_paths()
    }

    fn fork(&mut self, from: ProbePath, into: ProbePath) {
        self.probe.fork(from, into);
    }

    fn split(&mut self, path: ProbePath, depth: u64, into: &[ProbePath]) {
        self.probe.split(path, depth, into);
    }

    fn merged(&mut self, path: ProbePath, depth: u64) {
        self.probe.merged(path, depth);
    }

    fn history(&self, path: ProbePath) -> [u8; 32] {
        self.probe.history(path)
    }

    fn latched(&mut self, mark: &ProbeMark) {
        if let Ok(marks) = &mut self.marks {
            match KoreExecutionMark::of(mark, self.counted, self.asked) {
                Ok(converted) => marks.push(converted),
                Err(error) => self.marks = Err(error),
            }
        }
        self.probe.latched(mark);
    }
}

/// The step a `cut-point` leaf stopped before: its one successor, by a rule the request selected
/// to stop before. The successor is normalized and defined, as every successor a step keeps, but
/// the run did not take the step: no path commits it, so the rule is applied but not committed in
/// the run's coverage ([`RunCoverage`]). A run to a later arrival at a stop takes the step there
/// ([`ExecutionAdapter::execute_result_counted`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StopProposal {
    /// The successor the step would reach.
    pub successor: Pattern,
    /// The rule's `UNIQUE_ID`.
    pub rule_id: String,
    /// The rule's label, when it has one.
    pub label: Option<String>,
    /// k-rust's `unwritable` mark of the successor (k-rust `ExecutionCandidateOutput::unwritable`),
    /// or `None`: where present, `successor` is not the successor ([`unwritable_reason`]), so no
    /// reader takes it for one ([`Self::unwritable_successor`]).
    pub unwritable: Option<UnwritableOutput>,
}

impl StopProposal {
    /// Why the successor's KORE is not the successor ([`unwritable_reason`]), or `None`.
    #[must_use]
    pub fn unwritable_successor(&self) -> Option<String> {
        self.unwritable.as_ref().map(unwritable_reason)
    }

    /// The proposal of a leaf of halt `halt` whose step candidates are `candidates`: `None` for
    /// every halt but `CutPoint`, whose one candidate it is. A cut-point leaf with another number
    /// of candidates is outside k-rust's contract (a cut point is a step with one successor).
    fn of(
        halt: HaltClass,
        candidates: Option<&[k_rust::backend::ExecutionCandidateOutput<Pattern>]>,
    ) -> Result<Option<Self>, ExecutionAdapterFailure> {
        if halt != HaltClass::CutPoint {
            return Ok(None);
        }
        match candidates {
            Some([candidate]) => Ok(Some(Self {
                successor: candidate.state.clone(),
                rule_id: candidate.unique_id.clone(),
                label: candidate.label.clone(),
                unwritable: candidate.unwritable.clone(),
            })),
            _ => Err(ExecutionAdapterFailure::ContractViolation(halt)),
        }
    }
}

/// The rule whose application a `Trivial` leaf's undefined step is: it applies to every
/// instance of the pre-step state under the leaf's predicate, and its result is `\bottom` there.
/// The step commits no transition, so this is the only place the rule is named.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedStepRule {
    /// k-rust's compiled rule identity, the one `Backend::rule_catalog` and a committed
    /// transition's `TransitionIdOutput::rule` use.
    pub id: String,
    /// The compiled qualified label (`MODULE.label`), when the rule has one.
    pub label: Option<String>,
}

impl UndefinedStepRule {
    /// The rule a facade leaf names, kept only for a `Trivial` halt: the facade gives
    /// `rule_id`/`rule_label` exactly for the rule of an undefined step.
    fn of(halt: HaltClass, rule_id: Option<String>, rule_label: Option<String>) -> Option<Self> {
        (halt == HaltClass::Trivial)
            .then_some(())
            .and(rule_id)
            .map(|id| Self {
                id,
                label: rule_label,
            })
    }
}

/// k-rust's summary of a run's state matches (`stateMatches`; docs/compatibility.md, "State
/// matches"), for a run that asked for them ([`ExecutionAdapter::execute_result_probed`]), in the
/// run's depth-first order.
///
/// The states matched are the states the run reached in normal form and did not merge into a
/// recorded state of its depth: the initial configuration, every state it stepped or a bound
/// stopped, and every successor a terminal rule ended. A cut-point rule's proposed successor is
/// not reached, and a path takes no step past its stop, so under stop rules ([`StopRules`]) the
/// states matched are the states of the truncated system the run explored. A state *reaches*
/// when it is decided (no constraint, no variable), shown to exist (k-rust `ground_defined`) and
/// matched with empty constraints, in execution mode and, under proof agreement, in proof mode
/// too; it is *refuted* when the matcher refutes it in every mode the request required
/// ([`StateMatches::proof_agreement`]); otherwise its verdict is undecided, for one of k-rust's
/// reasons. A reach is *clean* when the diagnostics of
/// its path up to the state carry nothing the path's existence may rest on undecided
/// ([`MatchedState::diagnostics`] holds them for a reach that is not). Matching stops after the
/// first clean reach whose term holds no term-level `\and`; the run goes on.
#[derive(Clone, Debug, PartialEq)]
pub struct StateMatches {
    /// The first clean reach whose term holds no term-level `\and`, where one exists, and
    /// otherwise the first clean reach.
    pub first_clean_reach: Option<MatchedState>,
    /// The first reach on a path whose diagnostics up to it are not clean.
    pub first_dirty_reach: Option<MatchedState>,
    /// How many matched states reached on a path that is not clean.
    pub dirty_reaches: u64,
    /// For each reason a matched state's verdict was undecided, the first such state and the
    /// count, in k-rust's order of the reasons.
    pub undecided: Vec<UndecidedMatches>,
    /// The states matched.
    pub matched: u64,
    /// The states the matcher refuted.
    pub refuted: u64,
    /// The readings that the matches of the states each count counts took, where those states
    /// have no entry of their own (k-rust `countReadings`): what `refuted`, `dirty_reaches` and
    /// `matched` rest on beyond the entries. An undecided state has none, since it is no answer.
    /// Empty under the strict reading mode, in which a count that needs a reading leaves its
    /// state undecided instead; so a strict run's [`Self::all_refuted`] rests on no reading.
    pub count_readings: CountReadings,
    /// The undecided answers the solver gave the matcher, which [`RunFacts::smt_unknowns`] leaves
    /// out.
    pub smt_unknowns: usize,
    /// The matcher's stops for lack of native stack (each leaves its match undecided), which
    /// [`AdaptedExecution::stack_stops`] leaves out.
    pub stack_stops: usize,
    /// Whether the request required each verdict to hold in proof mode too (k-rust
    /// `proof_agreement`), where a value the definition leaves to the implementation stays
    /// unevaluated. Without it a state is refuted in execution mode alone, where the matcher may
    /// read such a value without the run recording it, so a refutation holds of k-rust's choice
    /// of the value, not of every model of the definition.
    pub proof_agreement: bool,
    /// The summary of the chain's matching, for a run whose request asked for a chain (k-rust
    /// `StateMatchRequest::chain`); `None` for every other run. The fields above are those of
    /// the request's own pattern, matched apart from the chain.
    pub chain: Option<ChainMatches>,
}

/// k-rust's summary of a run's chain matching (`stateMatches.chain`; docs/compatibility.md,
/// "Chains"), in the run's depth-first order.
///
/// A chain `P1, [U2] P2, …, [Un] Pn` holds on a path of the run when the path has states
/// `s1`, …, `sn`, each at or after the previous one, that match the steps under one assignment
/// of the variables the steps share, with no state strictly between `s(i-1)` and `si` matching
/// `Ui`. A step matches a state as a [`StateMatches`] state reaches its pattern (decided, shown to
/// exist, matched with empty constraints in every required mode), with the values earlier steps
/// bound substituted for its imports; an `unless` matches without the existence check. A
/// *completion* is such a chain on one path, *clean* when the path's diagnostics up to the last
/// step's state are. The run keeps, per path, the partial occurrences the later steps can still
/// complete, at most the request's `partial_cap` of them. Matching stops after the first clean
/// completion no step state of which holds a term-level `\and`; the run goes on.
#[derive(Clone, Debug, PartialEq)]
pub struct ChainMatches {
    /// The first clean completion with no term-level `\and` in a step state, where one exists,
    /// and otherwise the first clean completion.
    pub first_clean_completion: Option<ChainCompletion>,
    /// The first completion on a path whose diagnostics up to its last step's state are not
    /// clean.
    pub first_dirty_completion: Option<ChainCompletion>,
    /// How many completions were on paths that are not clean.
    pub dirty_completions: u64,
    /// For each part and reason, in k-rust's order, the matches left undecided. An undecided
    /// step extends its partial occurrence only by the ways that were decided; an undecided
    /// `unless` drops it. Either way a completion may have been missed.
    pub undecided: Vec<ChainUndecided>,
    /// The paths on which a partial occurrence was evicted beyond the request's `partial_cap`:
    /// a completion may have been missed on them. An eviction never creates a completion.
    pub overflowed_paths: u64,
    /// The most partial occurrences one path kept.
    pub peak_partials: u64,
    /// The states the chain matcher processed.
    pub states: u64,
    /// The step and `unless` matches it made.
    pub evaluations: u64,
    /// The undecided answers the solver gave the chain matcher, which [`RunFacts::smt_unknowns`]
    /// and [`StateMatches::smt_unknowns`] leave out.
    pub smt_unknowns: usize,
    /// The chain matcher's stops for lack of native stack (each leaves its match undecided),
    /// which [`AdaptedExecution::stack_stops`] and [`StateMatches::stack_stops`] leave out.
    pub stack_stops: usize,
}

/// A completed chain of a [`ChainMatches`]: each step's match in step order, the diagnostics of
/// the path up to the last step's state, the readings the path took, and whether a step state's
/// term holds a term-level `\and`.
#[derive(Clone, Debug, PartialEq)]
pub struct ChainCompletion {
    pub steps: Vec<ChainStepMatch>,
    pub diagnostics: Vec<BackendDiagnosticOutput<Pattern>>,
    /// The readings of KCore's open parameters the path's steps took up to the last step's
    /// state, and those counting the last step's state as one reached state took, as k-rust
    /// lists them (sorted, each once; the chain's parts, each step's and `unless`'s match, take
    /// none): the completion exists under those readings, so a hit read from it holds only where
    /// each is decided ([`reading_decided`]). A strict run takes no count reading, and leaves a
    /// completion whose count rests on one undecided instead of listing it. A run from an
    /// admitted start does not list the start's readings here ([`admitted_start`]); its leaves
    /// list them.
    pub readings: Vec<ReadingOutput>,
    pub term_conjunction: bool,
}

/// One step of a [`ChainCompletion`]: the step (from 1), its state's depth, the state, and the
/// values the step's own variables took (its imports are the earlier steps' values).
#[derive(Clone, Debug, PartialEq)]
pub struct ChainStepMatch {
    pub step: usize,
    pub depth: u64,
    pub state: Pattern,
    pub bindings: Vec<ChainBinding>,
    /// k-rust's `unwritable` mark of the step's state (k-rust `ChainStepMatchOutput::unwritable`),
    /// or `None`: where present, `state` is not the state ([`unwritable_reason`]).
    pub unwritable: Option<UnwritableOutput>,
    /// k-rust's mark of the first of `bindings`' values that has no writing (k-rust
    /// `ChainStepMatchOutput::bindings_unwritable`), or `None`: where present, that binding's
    /// `value` is not the value. A match may bind a value its state does not hold as such (a
    /// list's rest), so the state's mark does not cover it.
    pub bindings_unwritable: Option<UnwritableOutput>,
}

impl ChainStepMatch {
    /// Why the step's state, or one of its bindings, is not its KORE ([`unwritable_reason`]),
    /// naming which; `None` where k-rust marks neither.
    #[must_use]
    pub fn unwritable_step(&self) -> Option<String> {
        let step = self.step;
        self.unwritable
            .as_ref()
            .map(|mark| format!("the state of step {step}: {}", unwritable_reason(mark)))
            .or_else(|| {
                self.bindings_unwritable
                    .as_ref()
                    .map(|mark| format!("a binding of step {step}: {}", unwritable_reason(mark)))
            })
    }
}

/// A variable of a chain part and the value a match gave it.
#[derive(Clone, Debug, PartialEq)]
pub struct ChainBinding {
    pub variable: Pattern,
    pub value: Pattern,
}

/// The undecided matches of one part of a chain for one reason: the part, the step (from 1) it
/// is or whose `unless` it is, k-rust's reason, how many, the first state, and the values of the
/// imported variables that first match was made with.
#[derive(Clone, Debug, PartialEq)]
pub struct ChainUndecided {
    pub part: ChainPartOutput,
    pub step: usize,
    pub reason: UndecidedMatchReasonOutput,
    pub count: u64,
    pub first: MatchedState,
    pub bindings: Vec<ChainBinding>,
    /// k-rust's mark of the first of `bindings`' values that has no writing (k-rust
    /// `ChainUndecidedOutput::bindings_unwritable`), or `None`: as
    /// [`ChainStepMatch::bindings_unwritable`]. `first`'s own mark does not cover them: they are
    /// values earlier steps bound.
    pub bindings_unwritable: Option<UnwritableOutput>,
}

/// One matched state of a [`StateMatches`]: its depth, the state, the diagnostics of the path
/// that reached it up to it, the readings its verdict holds under, and whether its term holds a
/// term-level `\and`.
#[derive(Clone, Debug, PartialEq)]
pub struct MatchedState {
    pub depth: u64,
    pub state: Pattern,
    pub diagnostics: Vec<BackendDiagnosticOutput<Pattern>>,
    /// The readings of KCore's open parameters the state's verdict holds under, as k-rust lists
    /// them (sorted, each once): those the path's steps took up to the state and those the
    /// state's own match took (a chain step's match takes none). A reach exists and matches
    /// under those readings, so a hit read from it holds only where each is decided
    /// ([`reading_decided`]). A run from an admitted start does not list the start's readings
    /// here ([`admitted_start`]); its leaves list them.
    pub readings: Vec<ReadingOutput>,
    pub term_conjunction: bool,
    /// k-rust's `unwritable` mark of the state (k-rust `StateMatchOutput::unwritable`), or
    /// `None`: where present, `state` is not the state ([`unwritable_reason`]), so it is neither
    /// printed nor matched again as the state ([`Self::unwritable_state`]).
    pub unwritable: Option<UnwritableOutput>,
}

impl MatchedState {
    /// Why the state's KORE is not the state ([`unwritable_reason`]), naming its depth; `None`
    /// where k-rust does not mark it.
    #[must_use]
    pub fn unwritable_state(&self) -> Option<String> {
        self.unwritable.as_ref().map(|mark| {
            format!(
                "the matched state at depth {}: {}",
                self.depth,
                unwritable_reason(mark)
            )
        })
    }
}

/// The readings the counts of a [`StateMatches`] rest on beyond its entries (k-rust
/// `CountReadingsOutput`), each list sorted with each reading once. The keys overlap: each lists
/// what its own count rests on.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CountReadings {
    /// Those of the refuted states ([`StateMatches::refuted`]).
    pub refuted: Vec<ReadingOutput>,
    /// Those of the dirty reaches after the first ([`StateMatches::dirty_reaches`]).
    pub dirty_reaches: Vec<ReadingOutput>,
    /// Those of every state counted in [`StateMatches::matched`] without an entry of its own.
    pub matched: Vec<ReadingOutput>,
}

impl CountReadings {
    /// The lists k-rust reported. Every field is destructured, so a field k-rust adds does not
    /// compile until it is read here.
    fn of(output: CountReadingsOutput) -> Self {
        let CountReadingsOutput {
            refuted,
            dirty_reaches,
            matched,
        } = output;
        Self {
            refuted,
            dirty_reaches,
            matched,
        }
    }

    /// No count rests on a reading.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.refuted.is_empty() && self.dirty_reaches.is_empty() && self.matched.is_empty()
    }
}

/// The first matched state whose verdict was undecided for `reason`, and how many were.
#[derive(Clone, Debug, PartialEq)]
pub struct UndecidedMatches {
    pub reason: UndecidedMatchReasonOutput,
    pub count: u64,
    pub first: MatchedState,
}

impl StateMatches {
    /// The summary k-rust reported for a request whose proof agreement is `proof_agreement`.
    /// Every field is destructured, so a field k-rust adds does not compile until it is read
    /// here.
    fn of(output: StateMatchesOutput<Pattern>, proof_agreement: bool) -> Self {
        let StateMatchesOutput {
            first_clean_reach,
            first_dirty_reach,
            dirty_reaches,
            undecided,
            matched,
            refuted,
            count_readings,
            smt_unknowns,
            stack_stops,
            chain,
        } = output;
        Self {
            first_clean_reach: first_clean_reach.map(MatchedState::of),
            first_dirty_reach: first_dirty_reach.map(MatchedState::of),
            dirty_reaches,
            undecided: undecided
                .into_iter()
                .map(
                    |UndecidedStateMatchesOutput {
                         reason,
                         count,
                         first,
                     }| UndecidedMatches {
                        reason,
                        count,
                        first: MatchedState::of(first),
                    },
                )
                .collect(),
            matched,
            refuted,
            count_readings: CountReadings::of(count_readings),
            smt_unknowns,
            stack_stops,
            proof_agreement,
            chain: chain.map(ChainMatches::of),
        }
    }

    /// Whether every state matched was refuted: no reach, clean or not, and no undecided verdict.
    #[must_use]
    pub fn all_refuted(&self) -> bool {
        self.first_clean_reach.is_none()
            && self.first_dirty_reach.is_none()
            && self.dirty_reaches == 0
            && self.undecided.is_empty()
            && self.matched == self.refuted
    }
}

impl ChainMatches {
    /// The summary k-rust reported. Every field is destructured, so a field k-rust adds does
    /// not compile until it is read here.
    fn of(output: ChainMatchesOutput<Pattern>) -> Self {
        let ChainMatchesOutput {
            first_clean_completion,
            first_dirty_completion,
            dirty_completions,
            undecided,
            overflowed_paths,
            peak_partials,
            states,
            evaluations,
            smt_unknowns,
            stack_stops,
        } = output;
        Self {
            first_clean_completion: first_clean_completion.map(ChainCompletion::of),
            first_dirty_completion: first_dirty_completion.map(ChainCompletion::of),
            dirty_completions,
            undecided: undecided.into_iter().map(ChainUndecided::of).collect(),
            overflowed_paths,
            peak_partials,
            states,
            evaluations,
            smt_unknowns,
            stack_stops,
        }
    }

    /// Whether the chain matcher decided that no path completes the chain: no completion, clean
    /// or not, no undecided match, and no path whose partial occurrences overflowed the cap.
    #[must_use]
    pub fn none_completes(&self) -> bool {
        self.first_clean_completion.is_none()
            && self.first_dirty_completion.is_none()
            && self.dirty_completions == 0
            && self.undecided.is_empty()
            && self.overflowed_paths == 0
    }
}

impl ChainCompletion {
    fn of(output: ChainCompletionOutput<Pattern>) -> Self {
        let ChainCompletionOutput {
            steps,
            diagnostics,
            readings,
            term_conjunction,
        } = output;
        Self {
            steps: steps.into_iter().map(ChainStepMatch::of).collect(),
            diagnostics,
            readings,
            term_conjunction,
        }
    }
}

impl ChainStepMatch {
    fn of(output: ChainStepMatchOutput<Pattern>) -> Self {
        let ChainStepMatchOutput {
            step,
            depth,
            state,
            bindings,
            unwritable,
            bindings_unwritable,
        } = output;
        Self {
            step,
            depth,
            state,
            bindings: bindings.into_iter().map(ChainBinding::of).collect(),
            unwritable,
            bindings_unwritable,
        }
    }
}

impl ChainBinding {
    fn of(output: BindingOutput<Pattern>) -> Self {
        let BindingOutput { variable, value } = output;
        Self { variable, value }
    }
}

impl ChainUndecided {
    fn of(output: ChainUndecidedOutput<Pattern>) -> Self {
        let ChainUndecidedOutput {
            part,
            step,
            reason,
            count,
            first,
            bindings,
            bindings_unwritable,
        } = output;
        Self {
            part,
            step,
            reason,
            count,
            first: MatchedState::of(first),
            bindings: bindings.into_iter().map(ChainBinding::of).collect(),
            bindings_unwritable,
        }
    }
}

impl MatchedState {
    fn of(output: StateMatchOutput<Pattern>) -> Self {
        let StateMatchOutput {
            depth,
            state,
            diagnostics,
            readings,
            term_conjunction,
            unwritable,
        } = output;
        Self {
            depth,
            state,
            diagnostics,
            readings,
            term_conjunction,
            unwritable,
        }
    }
}

/// The adapted leaves of one execution. Built only by [`ExecutionAdapter::execute`] and its
/// siblings.
#[derive(Clone, Debug, PartialEq)]
pub struct AdaptedExecution {
    pub(crate) leaves: Vec<AdaptedLeaf>,
    pub(crate) effects: Vec<EffectOutput>,
    pub(crate) timed_out: bool,
    /// Coarse backend phase active when `timed_out` fired (diagnostic only; `None` when not timed
    /// out or when no phase was active).
    pub(crate) timeout_phase: Option<&'static str>,
    /// k-rust's count of the stops for lack of native stack the run met (`stackStops`), whether
    /// or not a site dismissed them (re-pin finding A-06).
    pub(crate) stack_stops: usize,
    /// The modality of `leaves`: the request's.
    pub(crate) modality: ResultModality,
    /// k-rust's count of the states the run visited (`work`, the unit `max_work` bounds); 0 for
    /// a timed-out run, which reports no result.
    pub(crate) work: u64,
    /// k-rust's count of the polls the run counted (`polls`, the unit `max_polls` bounds); 0 for
    /// a timed-out run, which reports no result.
    pub(crate) polls: u64,
    /// k-rust's run coverage; `None` for a timed-out run.
    pub(crate) coverage: Option<RunCoverage>,
    /// k-rust's run-level facts (re-pin adoption A-1); empty for a timed-out run.
    pub(crate) facts: RunFacts,
    /// k-rust's summary of the run's state matches, for a run that asked for them; `None` for
    /// every other run and for a timed-out one.
    pub(crate) state_matches: Option<StateMatches>,
    /// Summaries for `extra_match_states`, in request order; empty when none were requested or
    /// when the run timed out.
    pub(crate) extra_state_matches: Vec<StateMatches>,
}

/// An observation-layer failure of a stepped run. The execution itself can still be used
/// through an event-free run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepRunFailure {
    AmbiguousRule(String),
    Unobservable,
}

/// One observed run's leaves and configuration sequence for each leaf.
#[derive(Clone, Debug, PartialEq)]
pub struct SteppedExecution {
    pub adapted: AdaptedExecution,
    pub states: Vec<Vec<Pattern>>,
    /// k-rust's `unwritable` mark of each of `states`, in the same shape ([`step_states`]), or
    /// `None` where it marks none: where present, that state's KORE is not the state
    /// ([`unwritable_reason`]), so no step that state begins or ends is judged on it.
    pub unwritable: Vec<Vec<Option<UnwritableOutput>>>,
}

impl SteppedExecution {
    /// Why the `index`th state of the leaf `leaf`'s sequence is not its KORE
    /// ([`unwritable_reason`]); `None` where k-rust does not mark it, or where `unwritable` holds
    /// no entry for it.
    #[must_use]
    pub fn unwritable_state(&self, leaf: usize, index: usize) -> Option<String> {
        self.unwritable
            .get(leaf)?
            .get(index)?
            .as_ref()
            .map(unwritable_reason)
    }
}

/// The leaves of one run without observation rules ([`ExecutionAdapter::execute_unobserved`]).
#[derive(Clone, Debug, PartialEq)]
pub struct UnobservedExecution {
    pub leaves: Vec<BaselineLeaf>,
    /// The watchdog fired before the run ended, as [`AdaptedExecution::timed_out`]: the run is a
    /// timeout and `leaves` is not its path set, whether the backend then returned leaves or an
    /// error (which leaves none).
    pub timed_out: bool,
    /// k-rust's count of the run's stops for lack of native stack, as
    /// [`AdaptedExecution::stack_stops`].
    pub stack_stops: usize,
    /// k-rust's run coverage, as [`AdaptedExecution::coverage`].
    pub coverage: Option<RunCoverage>,
    /// k-rust's run-level facts, as [`AdaptedExecution::facts`].
    pub facts: RunFacts,
}

/// A path-set leaf after observation state is erased: every field of the backend leaf that
/// observation does not produce, and its branch identity.
#[derive(Clone, Debug, PartialEq)]
pub struct BaselineLeaf {
    pub halt: HaltClass,
    pub state: Pattern,
    pub depth: u64,
    pub trace: Vec<TraceEntry>,
    pub cause: Option<SearchFailureOutput<Pattern>>,
    pub diagnostics: Vec<BackendDiagnosticOutput<Pattern>>,
    pub candidate_diagnostics: Vec<Vec<BackendDiagnosticOutput<Pattern>>>,
    pub remainder_diagnostics: Vec<BackendDiagnosticOutput<Pattern>>,
    /// The transition identities of the branch. Empty for an unobserved leaf: k-rust's
    /// unobserved execution does not compute them.
    pub branch: Vec<TransitionIdOutput>,
    pub undefined_rule: Option<UndefinedStepRule>,
    pub contradicted_total: Option<ContradictedTotalOutput<Pattern>>,
    /// As [`AdaptedLeaf::unwritable`]: where present, `state` is not the state.
    pub unwritable: Option<UnwritableOutput>,
}

impl AdaptedExecution {
    /// The execution of a request of `modality` the clock stopped before k-rust returned anything:
    /// timed out, with no leaf, effect, work, poll, coverage, fact or state match, as the adapter
    /// makes of a cancellation k-rust answers with an error. kink-campaign gives it to a chain of
    /// requests the clock stopped past the end of the last one it completed (its
    /// `Runtime::run_keeping`).
    #[must_use]
    pub fn stopped_by_clock(modality: ResultModality) -> Self {
        Self {
            leaves: Vec::new(),
            effects: Vec::new(),
            timed_out: true,
            timeout_phase: None,
            stack_stops: 0,
            modality,
            work: 0,
            polls: 0,
            coverage: None,
            facts: RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        }
    }

    /// Erases observations from every leaf while retaining its backend result.
    #[must_use]
    pub fn erased(&self) -> Vec<BaselineLeaf> {
        self.leaves
            .iter()
            .map(|leaf| {
                let branch = leaf.branch.erase_observations();
                BaselineLeaf {
                    halt: leaf.halt,
                    state: branch.state,
                    depth: branch.depth,
                    trace: branch.trace,
                    cause: leaf.cause.clone(),
                    diagnostics: leaf.diagnostics.clone(),
                    candidate_diagnostics: leaf.candidate_diagnostics.clone(),
                    remainder_diagnostics: leaf.remainder_diagnostics.clone(),
                    branch: branch.identity,
                    undefined_rule: leaf.undefined_rule.clone(),
                    contradicted_total: leaf.contradicted_total.clone(),
                    unwritable: leaf.unwritable.clone(),
                }
            })
            .collect()
    }

    #[must_use]
    pub fn leaves(&self) -> &[AdaptedLeaf] {
        &self.leaves
    }

    #[must_use]
    pub fn effects(&self) -> &[EffectOutput] {
        &self.effects
    }

    /// The run timed out: the watchdog fired, or k-rust reports the run cancelled (an error whose
    /// stop cause is `Cancelled`, or a `Cancelled` leaf). Its leaf states must not be read: a
    /// cancelled run can leave an arbitrarily deep term.
    #[must_use]
    pub const fn timed_out(&self) -> bool {
        self.timed_out
    }

    /// Coarse backend phase active when the watchdog cancelled the run, if known.
    #[must_use]
    pub const fn timeout_phase(&self) -> Option<&'static str> {
        self.timeout_phase
    }

    /// k-rust's count of the run's stops for lack of native stack (`stackStops`). A run with any
    /// is no evidence ([`crate::exclusion::Exclusion::StackStop`]).
    #[must_use]
    pub const fn stack_stops(&self) -> usize {
        self.stack_stops
    }

    /// The modality the leaves were computed under.
    #[must_use]
    pub const fn modality(&self) -> ResultModality {
        self.modality
    }

    /// The states the run visited (k-rust `work`); 0 for a timed-out run.
    #[must_use]
    pub const fn work(&self) -> u64 {
        self.work
    }

    /// The polls the run counted (k-rust `polls`, the unit a request's `max_polls` bounds,
    /// counted inside steps too); 0 for a timed-out run. A function of the request and the
    /// definition wherever the result is, on a fresh and on a reused backend alike, so a bound
    /// computed from it is one too (k-rust `docs/compatibility.md`, "Poll budget").
    #[must_use]
    pub const fn polls(&self) -> u64 {
        self.polls
    }

    /// Whether the run ended at its bound of polls: its last leaf is `poll-bound`.
    #[must_use]
    pub fn poll_bound(&self) -> bool {
        self.leaves
            .last()
            .is_some_and(|leaf| leaf.halt == HaltClass::PollBound)
    }

    /// k-rust's run coverage; `None` for a timed-out run.
    #[must_use]
    pub const fn coverage(&self) -> Option<&RunCoverage> {
        self.coverage.as_ref()
    }

    /// This execution without its run coverage ([`Self::coverage`] `None`), for a store that keeps
    /// a run past the reading of its coverage (kink-campaign's `BaselineSession`, whose reuse of a
    /// stored baseline run judges its leaves, effects and facts and reads the coverage the run
    /// already gave as a `crate::coverage::TestCoverage`). Nothing of the execution's judgment
    /// reads the run coverage: only [`crate::coverage::TestCoverage::of_execution`] does, once, on
    /// the live run. The coverage is about half of what a kept run holds (guards with their terms
    /// and bindings over thousands of compiled ids).
    #[must_use]
    pub fn without_coverage(mut self) -> Self {
        self.coverage = None;
        self
    }

    /// k-rust's run-level facts (re-pin adoption A-1): its lists of open values read,
    /// contradicted claims, allowance refusals, unsupported hooks and short-circuit readings, and
    /// its count of undecided solver answers; empty for a timed-out run.
    #[must_use]
    pub const fn facts(&self) -> &RunFacts {
        &self.facts
    }

    /// k-rust's summary of the states the run reached that match the pattern the run asked for
    /// ([`ExecutionAdapter::execute_result_probed`]); `None` for a run that asked for none and
    /// for a timed-out run, whose states are not read.
    #[must_use]
    pub const fn state_matches(&self) -> Option<&StateMatches> {
        self.state_matches.as_ref()
    }

    /// Summaries for additional state-match targets (`extra_match_states`) in request order;
    /// empty when none were requested or when the run timed out.
    #[must_use]
    pub fn extra_state_matches(&self) -> &[StateMatches] {
        &self.extra_state_matches
    }

    /// The undecided solver answers the run's result rests on, summed over the three places that
    /// count them apart: the run's own decisions ([`RunFacts::smt_unknowns`]), the adapter's
    /// questions about its leaves' feasibility ([`RunFacts::decider_smt_unknowns`]) and the
    /// matcher's, for a run that matched its states ([`StateMatches::smt_unknowns`]). Every
    /// decision behind a reach, a refutation or an end is one of those, so a sum of 0 says that
    /// none rests on an undecided answer; a sum above 0 says only that some might. Always 0 in a
    /// build without a solver. A chain's matcher counts its own ([`ChainMatches::smt_unknowns`]),
    /// which this sum leaves out: no verdict of the request's own pattern rests on them.
    #[must_use]
    pub fn undecided_answers(&self) -> usize {
        self.facts
            .smt_unknowns
            .saturating_add(self.facts.decider_smt_unknowns)
            .saturating_add(
                self.state_matches
                    .as_ref()
                    .map_or(0, |matches| matches.smt_unknowns),
            )
    }

    /// This execution with `count` added to [`RunFacts::decider_smt_unknowns`]: the undecided
    /// solver answers that the caller of [`ExecutionAdapter::adapt_result`] took when it judged
    /// the leaf feasibility it gave there, which the result does not carry.
    #[must_use]
    pub const fn with_decider_smt_unknowns(mut self, count: usize) -> Self {
        self.facts.decider_smt_unknowns = self.facts.decider_smt_unknowns.saturating_add(count);
        self
    }
}

impl StopRules {
    /// The names of `self` that select no rewrite rule of `backend`'s definition for its default
    /// module, in the order written (`before`'s, then `after`'s). A name selects a rule here when
    /// it is the rule's label, exactly. k-rust also selects a rule by its `UNIQUE_ID`, but a stop
    /// names one observation on a baseline and on each of its mutants, and a `UNIQUE_ID` is a
    /// digest of one rule's text that any edit of the rule changes, so it names no observation.
    /// A name that labels only an equation selects nothing: k-rust stops only at rewrite steps.
    pub fn unresolved(
        &self,
        backend: &mut Backend,
    ) -> Result<Vec<String>, ExecutionAdapterFailure> {
        let labels = with_definition(backend, |definition| Ok(rewrite_labels(definition)))?;
        Ok(self
            .before
            .iter()
            .chain(&self.after)
            .filter(|name| !labels.contains(name.as_str()))
            .cloned()
            .collect())
    }
}

/// The labels of the definition's rewrite rules.
fn rewrite_labels(definition: &k_rust_backend::definition::BackendDefinition) -> BTreeSet<String> {
    definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .filter_map(|rule| rule.rule.attributes.label.clone())
        .collect()
}

/// Execution adapter failure. No adapted execution is returned.
#[derive(Clone, Debug, PartialEq)]
pub enum ExecutionAdapterFailure {
    /// The backend's solver profile ([`SolverProfile::of`]) differs from the profile the adapter
    /// expects ([`ExecutionAdapter::profile`]), in either direction.
    SolverProfileMismatch,
    InvalidState(String),
    Backend(String),
    /// A leaf reports a halt excluded by the adapter's request.
    ContractViolation(HaltClass),
    /// A free element variable of the initial state has a sort with no value shown by the
    /// definition, so the state may have no instance.
    UninhabitedVariable(k_rust::kore::ast::Variable),
    /// The run's stop condition ([`StopCondition`]) gave no answer the run can rest on: it
    /// refused at an arrival (the observation has no value at that stop state, k-rust
    /// `StopConditionRefused`, which names the rule, the depth and the reason), or the caller
    /// could not give the run its condition. The stop criterion is not defined on this run, so it
    /// has no result.
    StopCondition(String),
    /// The run's watch refused it at a sentence of the text that krust does not decide (k-rust
    /// `BackendErrorKind::UndecidedText`): no final state is established, so the run has no
    /// result. The backend did not fail; the text's answer there is undecided. `ticket` is the
    /// refusal's ticket; `open_definedness` says the refusal is met only at ends that carry an
    /// open deferred-definedness atom (the definedness of an operand `#if`, `andThenBool` or
    /// `orElseBool` discards, which k-rust left undecided); `message` is k-rust's text.
    UndecidedText {
        ticket: &'static str,
        open_definedness: bool,
        message: String,
    },
    /// The run was stopped from outside it ([`CancelHandle::cancel`]): it ended at a point
    /// another thread chose, not at one its request or its time budget names, so it is no answer
    /// of the request, and never a time limit, whatever its watchdog did. Its caller drops it.
    Cancelled,
}

/// The bounded request of one run. Strategy `all` is what makes the leaves the whole path set (or,
/// merged, the whole state set): every instance's every successor is followed, so a `Trivial`
/// leaf is an undefined step for each of its instances and the leaves cover the initial state.
/// Under `any` a step gives an instance one successor, from the first rule of its highest
/// applicable priority that is defined there (k-rust KK-73), so the events of the other
/// successors are missing; and it follows one collection candidate per rule, so an instance
/// matched only through another candidate may have a defined successor although its leaf is
/// `Trivial`. Stop-at-branch is off, so no leaf stops at a branch. The cut-point and terminal
/// rules are `requested.stop`'s ([`StopRules`]), none by default, so a leaf stops at a selected
/// rule only where the caller asked for it; a request without a stop is the request before stop
/// rules existed, field for field. `stop_count` is the count past a first arrival at a stop
/// ([`Requested::stop_count`]), absent otherwise, so a request whose paths end at their first
/// arrival is the request before counts existed, field for field.
///
/// The request is a full struct literal with no struct-update base (no defaults taken from
/// `ExecuteRequest::new`), so a field k-rust adds at a later pin is a compile error that forces a
/// decision here instead of a silent wire default (re-pin findings D-05, D-07). The four fields
/// k-rust 501f18b9 added are chosen for re-pin lane 1 (L1-1):
/// - `trace: false`: kink reads no trace; rule coverage and the leaf census read `coverage`
///   instead (findings A-02, D-04), and k-rust changes no other field of the result;
/// - `collect_coverage: true` on every run, so coverage is never empty where a run returns a
///   result; collecting changes no other field of the result;
/// - `cancelled_result: error`: a cancelled run answers `Err` with stop cause `Cancelled`, which
///   [`settle`] makes a timeout, and k-rust builds none of the leaves a timed-out run's caller
///   never reads (finding A-03);
/// - `max_work`: `requested.run.max_work` (none for a stepped run and by default); its
///   `work-bound` leaf is admitted exactly then ([`HaltClass::admitted_by`]).
/// - `max_polls`: `requested.run.max_polls` (none for a stepped run and by default; kink-campaign
///   sets it on a mutant's result run, `WorkBudget`); its `poll-bound` leaf is admitted exactly
///   then.
///
/// - `collect_offered: false` (k-rust 58720d2e5, KINK-04/3): no offered coverage is asked for,
///   which is the behaviour before that field existed; asking changes no other field of the
///   result, and adopting it is for the round-D re-pin (probe P-1).
/// - `collect_counts: false`: no applied counts are asked for (they are part of the coverage
///   k-rust reports only when asked, and asking changes no other field of the result).
/// - `collect_conditions: None`: no condition records are asked for (they are part of the
///   coverage k-rust reports only when asked, and asking changes no other field of the result).
/// - `match_states`: the caller's pattern on a run that asks for state matches
///   ([`ExecutionAdapter::execute_result_probed`]), absent otherwise: the result then also reports
///   which reached states match it ([`AdaptedExecution::state_matches`]). k-rust states that
///   asking changes no other field of the result (docs/compatibility.md, "State matches"), with
///   exceptions that only make a run fail, count a stack stop, or time a step out, so a run that
///   asks is no other run; no campaign run asks.
/// - `collect_committed: true` (KINK-R4): the run's coverage also reports the rewrite rules whose
///   successor it committed to ([`RunCoverage::committed`]), which kink-flow's `fired_by` reads.
///   k-rust states that asking changes no other field of the result (docs/compatibility.md,
///   "Committed transitions"), so no leaf, list, `applied` or `matched` set, and so no verdict or
///   schedule, differs from a run without it.
/// - `collect_windows`: the tables' depth ([`DefinitionTables::with_depth`]) on a run that asks
///   for the bindings of its fired instances (a baseline's result run that records coverage),
///   absent otherwise: the run's coverage then also reports every rule window of length up to it
///   ([`RunCoverage::windows`]), and the binding collection sent carries the depth, so the
///   bindings also report the syntax paths of length up to it. k-rust states that asking changes
///   no other field of the result (docs/compatibility.md, "Rule windows", "Run coverage").
///
/// Step timeouts stay off: a step deadline is host-dependent, which an Execute-promise run must
/// not be (finding A-03).
fn request(
    state: Pattern,
    budget: ExecutionBudget,
    requested: Requested<'_>,
    reading_mode: ReadingModeArg,
    start_readings: Vec<StartReadingArg>,
) -> ExecuteRequest {
    let stop_count = requested.stop_count();
    let Requested {
        run,
        stop,
        guards,
        bindings,
        depth,
        matching,
        extra_matching,
        prune_telemetry,
        ..
    } = requested;
    ExecuteRequest {
        state,
        module_name: None,
        max_depth: budget.max_depth,
        max_breadth: budget.max_breadth.map(NonZeroUsize::get),
        max_simplification_iterations: budget.max_simplification_iterations,
        strategy: ExecutionStrategy::All,
        stop_at_branch: false,
        cut_point_rules: stop.before.clone(),
        terminal_rules: stop.after.clone(),
        stop_count,
        step_timeout_ms: None,
        moving_average_timeout: false,
        assume_state_defined: false,
        result_modality: run.modality.output(),
        collect_coverage: true,
        collect_offered: false,
        collect_counts: false,
        collect_conditions: None,
        collect_guards: guards.map(|axioms| GuardCollection::new(axioms.iter().cloned())),
        collect_bindings: bindings.cloned().map(|mut collection| {
            collection.depth = depth;
            collection
        }),
        max_work: run.max_work,
        max_polls: run.max_polls,
        trace: false,
        cancelled_result: CancelledResultOutput::Error,
        match_states: matching.cloned(),
        extra_match_states: extra_matching.to_vec(),
        collect_committed: true,
        // Agreement pruning's telemetry, on a baseline's run that records coverage for a flow
        // that prunes ([`DefinitionTables::with_prune_telemetry`]); off, the run is the run
        // without it.
        collect_prune_telemetry: prune_telemetry,
        collect_windows: depth,
        // The adapter's mode, [`READING_MODE`] for every run kink judges or stores: a step on a
        // decided parameter takes its default or policy pick and records it on the path, and one
        // on an undecided parameter stops there, taking no reading of it
        // ([`EXECUTION_REQUEST_VERSION`] v11), so a verdict holds under the decided readings its
        // leaves recorded (kink `trust.md`, "What every verdict holds under").
        reading_mode,
        // The readings the admitted start's content rests on ([`start_reading_args`]; none for a
        // state no initializer's equation names): k-rust takes them at the start, in default
        // mode recording them on every leaf, and in strict mode stopping there.
        start_readings,
        schema_version: BACKEND_SCHEMA_VERSION,
    }
}

/// The version of the execution request kink sends for a run, and of how a result run's
/// modality and work budget are chosen: a run's leaves, and so a verdict, depend on it, so kink's
/// semantics identity names it (kink-campaign `identity`). Bump it whenever `request`,
/// [`ExecutionAdapter::execute_result`]'s choice of the run it returns, or kink-campaign's choice
/// of a test's modality and of a mutant's work budget (`RunOptions`, `WorkBudget`) changes what a
/// run returns. v1 (re-pin L1-1 and L1-1-fix-1; L1-1 review 1 minor 5): a result run is a state
/// set (path-set replacement on an undefined step, a vacuous leaf or a contradicted claim, decided
/// per side), a stepped run an observed path set; no trace; run coverage collected; a cancellation
/// answers an error; `max_work` only on a mutant's result run, calibrated from the baseline's run
/// of the test. v2 (fz26 KINK-PATHSET-FALLBACK): a result run is the state set k-rust answers,
/// whatever its leaves; no path-set replacement, so a baseline with an undefined step also
/// calibrates a mutant's `max_work` from its state set. A campaign that stores reports
/// (kink-corpus, replay) runs the default `RunOptions`; kink-flow's tier-1 context names its work
/// budget. Builds before packet CACHE-ID name no version (1ee9955 ran path sets with traces).
/// KINK-R4 asks for the committed transitions within v2: k-rust states that asking changes no
/// other field of the result, and nothing that decides a verdict or a schedule reads them; the one
/// store that holds them, kink-flow's result records, moved its own `RESULT_SCHEMA_VERSION`.
/// v3 (CF-21): a result run may carry stop rules ([`StopRules`],
/// [`ExecutionAdapter::execute_result_stopped`]), which the request sends as `cut_point_rules` and
/// `terminal_rules`; their leaves are admitted exactly then and read as final configurations of
/// the truncated system, and a run that passed a stop is excluded. A run without a stop sends the
/// request of v2, field for field, and is adapted and judged as under v2. A result run may also
/// end its paths at a later arrival at a stop than the first
/// ([`ExecutionAdapter::execute_result_counted`]), which the request sends as `stop_count` and
/// whose leaves must report their arrivals accordingly; only kink-campaign's counted stop asks for
/// one, and its version (kink-campaign `STOP_VERSION` v2) names that change, since every request
/// of v3 is sent and adapted as it was. v4: a result run with stop rules may carry an in-process
/// stop condition ([`StopCondition`], [`ExecutionAdapter::execute_result_counted`]), which k-rust
/// asks at each arrival (`Backend::execute_kore_with_condition`; the wire request is unchanged):
/// its paths count the arrivals where the condition holds, each leaf reports every arrival its
/// path passed, a `stop-undecided` leaf is admitted exactly then, and a refusal of the condition
/// fails the run as [`ExecutionAdapterFailure::StopCondition`]. A run without a condition sends
/// and adapts the request of v3, field for field. Within v4, a baseline's result run also asks
/// for the guard outcomes of the definition's guarded rewrite rules and function equations
/// (`collect_guards`, [`ResultRun::guards`]): k-rust states that asking changes no other field of
/// the result, as for the committed transitions, nothing that decides a verdict or a schedule
/// reads them, and a mutant's run and a stepped run ask for none; the one store that holds them,
/// kink-flow's result records, moved its `RESULT_SCHEMA_VERSION`. v5: a result run may carry an
/// in-process probe ([`RequestProbe`], [`ExecutionAdapter::execute_result_probed`]), which k-rust
/// asks at each point of the rules it selects (`Backend::execute_kore_with_probe`; the wire
/// request is unchanged): a `probe-difference` or `probe-done` leaf is admitted exactly then,
/// carries the probe's point and answer ([`AdaptedLeaf::probe`]) and must be the run's only leaf,
/// at the point's depth; the bridge reads it as a path the probe cut, never as an end of the
/// system (`bridge::probed_halt_stop`). A run without a probe sends and adapts the request of v4,
/// field for field, and its leaves are bridged as under v4. v6: a result run may ask for the
/// bindings of its fired instances ([`ResultRun::bindings`]), sending the collection its tables
/// hold (`collect_bindings`: the front end's authored symbols and template binders,
/// [`DefinitionTables::with_bindings`]); a baseline's result run that records coverage asks,
/// and a mutant's run and a stepped run never do. k-rust states that asking changes no other
/// field of the result, and nothing that decides a verdict or a schedule reads the bindings; the
/// one store that holds them, kink-flow's result records, moved its `RESULT_SCHEMA_VERSION`. A
/// run that does not ask sends the request of v5, field for field. v7: a result run that asks
/// for the bindings of its fired instances may also ask for the rule windows of length up to the
/// depth its tables hold (`collect_windows`, [`DefinitionTables::with_depth`]), where that
/// depth is above 1; a mutant's run and a stepped run never do. k-rust states that asking changes
/// no other field of the result, and nothing that decides a verdict or a schedule reads the
/// windows; the one store that holds them, kink-flow's result records, moved its
/// `RESULT_SCHEMA_VERSION`. A run that does not ask sends the request of v6, field for field.
/// Within v7, a result run may also ask k-rust to match every state it reaches against a pattern
/// (`match_states`, [`ExecutionAdapter::execute_result_probed`]): no campaign run, stepped run or
/// stored result asks, k-rust states that asking changes no other field of the result, and what
/// reads the summary answers a reachability question, not a verdict. v8: a run that collects
/// rule windows also sends the depth in its binding collection (`collect_bindings.depth`), so its
/// bindings report the syntax paths of length up to it its fired instances touched; the one
/// store that holds them, kink-flow's result records, moved its `RESULT_SCHEMA_VERSION`. A run
/// of depth 1 sends the request of v7, field for field. v9 (FB45-KINK): a result run may carry a
/// bound of polls (`max_polls`, [`ResultRun::max_polls`]), whose `poll-bound` leaf is admitted
/// exactly then ([`HaltClass::PollBound`]), and kink-campaign bounds a mutant's result run by
/// polls, `max(factor × P, floor)` with `P` the polls of the baseline's run of the test, in place
/// of v8's bound of states (`WorkBudget`); a run without the bound sends the request of v8.
/// v10: every request asks k-rust for strict readings (`readingMode: "strict"`): a run stops at
/// a step depending on a parameter of KCore's registry, taking no reading of it (an
/// `indeterminate` leaf with an `open-point` cause), instead of taking the parameter's default.
/// Under v9 k-rust stopped so at an ambiguous rule order too, but ran a rule or equation holding
/// a machine-integer literal its width cannot hold with the residue, marking the run (class
/// `literal`); such a run now stops there, taking no reading of mint-literal-out-of-range, so
/// its leaves differ.
/// v11 (KDEFRUN): every request reads in k-rust's default mode ([`READING_MODE`],
/// `readingMode: "default"`): a step on a decided parameter of KCore's registry takes the
/// registry default or its policy's pick and records it on the path (a leaf's `readings`); a step
/// on an undecided parameter still stops, taking no reading of it. Where v10 stopped at a decided
/// parameter, a v11 run goes on, so its leaves differ there; a leaf that lists a reading no
/// registry choice takes is adapted as an open-point leaf (`AdaptedLeaf::of`). The adapter
/// carries the mode ([`ExecutionAdapter::reading_mode`]), and every run kink judges or stores
/// is made in [`READING_MODE`], so this version keys every store by the mode: a v10 (strict)
/// record misses under v11 and is never read as a default-mode one.
/// v12 (krust-starts-admitted-everywhere): a request from an application of the definition's top
/// cell initializer, the start kink-corpus assembles, sends the start that side's definition
/// admits in the adapter's mode instead ([`admitted_start`], k-rust `KompiledStart::admit`): the
/// constructor pattern the initializers' equations give, which denotes the configuration the
/// application denotes and holds no `KConfigVar` domain value, so no run compares the
/// configuration map's keys and none records kk:t440-hookless-token-dv's `distinct-elements` for
/// it. Every leaf of such a run lists the readings the start's content rests on
/// (kink added them to each leaf then), kk:t439-kompiled-start's `initializer-value` where the
/// start writes `<generatedCounter>`'s content. Ends are those of v11; the leaves' `readings`
/// differ. Since STARTREAD (krust-integ-3) the request passes those readings
/// (`startReadings`, [`start_reading_args`]) and k-rust records them on each leaf itself, instead
/// of kink adding them after the run: a default-mode run's leaves, the only runs kink judges or
/// stores, are those of v12 exactly, so the version stands. A strict run now stops at the start
/// (`open(start-counter)`) where it went on before; no store holds one.
pub const EXECUTION_REQUEST_VERSION: &str = "kink-native/execution-request/v12";

/// The request of a stepped run: an observed path set without a work budget or stop rules.
const STEPPED: Requested<'static> = Requested::unstopped(ResultRun {
    modality: ResultModality::PathSet,
    max_work: None,
    max_polls: None,
    guards: false,
    bindings: false,
});

/// The tables a result run reads from its backend's definition, built once per backend and
/// kept for every later request to it ([`ExecutionAdapter::execute_result_counted`]): which sorts
/// have values (a leaf's feasibility and the initial state's inhabitation, [`Inhabitation`]) and
/// the `UNIQUE_ID`s of the rewrite rules (the rewrite rules among a run's coverage,
/// [`RunCoverage::applied_rewrites`]). Both are functions of the definition alone, so building
/// them per request would compute the same tables again; a request reads them, and nothing else
/// of a request changes them.
///
/// A value holds the tables of the first backend it is used with, and must be used with that
/// backend only: the caller that owns a backend owns its tables beside it. A new value builds them
/// on its first request; a failure to build them is not kept.
///
/// Beside them it may hold the binding collection a result run that asks for bindings sends
/// ([`Self::with_bindings`], [`ResultRun::bindings`]): which symbols are authored and which
/// variables are template binders is the front end's reading of the definition, not a table k-rust
/// gives, so the caller that owns the backend sets it.
///
/// It may also hold the depth up to which such a run collects rule windows and syntax paths
/// ([`Self::with_depth`]): the depth is the caller's question, not a fact of the definition.
#[derive(Clone, Debug, Default)]
pub struct DefinitionTables {
    built: Option<BuiltTables>,
    bindings: Option<BindingCollection>,
    depth: Option<NonZeroUsize>,
}

#[derive(Clone, Debug)]
struct BuiltTables {
    inhabitation: Inhabitation,
    rewrites: BTreeSet<String>,
    /// The axioms a run that collects guard outcomes names ([`guarded_unique_ids`]).
    guarded: BTreeSet<String>,
}

impl DefinitionTables {
    /// No table built yet.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            built: None,
            bindings: None,
            depth: None,
        }
    }

    /// These tables with `bindings` as the collection a result run that asks for bindings sends
    /// ([`ResultRun::bindings`]).
    #[must_use]
    pub fn with_bindings(mut self, bindings: BindingCollection) -> Self {
        self.bindings = Some(bindings);
        self
    }

    /// These tables with `depth` as the depth up to which a result run that asks for bindings
    /// also collects rule windows (k-rust `collect_windows`, [`RunCoverage::windows`]) and the
    /// syntax paths of its fired instances (the binding collection's `depth`). A depth of 1 asks
    /// for neither: the windows of length 1 are the run's `committed` rules, which every run
    /// reports, and the paths of length 1 are the operand heads and the axioms' own symbols.
    #[must_use]
    pub fn with_depth(mut self, depth: NonZeroUsize) -> Self {
        self.depth = (depth.get() > 1).then_some(depth);
        self
    }

    /// The tables of `backend`'s definition, built on the first call, with the binding
    /// collection and the depth these tables hold.
    fn of(
        &mut self,
        backend: &mut Backend,
    ) -> Result<
        (
            &BuiltTables,
            Option<&BindingCollection>,
            Option<NonZeroUsize>,
        ),
        ExecutionAdapterFailure,
    > {
        if self.built.is_none() {
            let built = with_definition(backend, |definition| {
                Ok(BuiltTables {
                    inhabitation: Inhabitation::of(definition),
                    rewrites: rewrite_unique_ids(definition),
                    guarded: guarded_unique_ids(definition),
                })
            })?;
            self.built = Some(built);
        }
        Ok((
            self.built.as_ref().expect("built above"),
            self.bindings.as_ref(),
            self.depth,
        ))
    }
}

/// Event-free and stepped execution in one expected solver profile and one reading mode.
#[derive(Clone, Debug, PartialEq)]
pub struct ExecutionAdapter {
    profile: SolverProfile,
    /// The reading mode every request of this adapter sends ([`READING_MODE`] unless a caller
    /// asks for another, [`Self::with_reading_mode`]).
    reading_mode: ReadingModeArg,
    /// Whether every run of this adapter collects agreement pruning's telemetry
    /// ([`Self::with_prune_telemetry`]); false unless a caller asks.
    prune_telemetry: bool,
}

impl ExecutionAdapter {
    /// An adapter that expects `profile`.
    #[must_use]
    pub const fn new(profile: SolverProfile) -> Self {
        Self::with_profile(profile)
    }

    /// An adapter that expects `profile`; a backend of the other profile is
    /// [`ExecutionAdapterFailure::SolverProfileMismatch`]. Its requests read in [`READING_MODE`].
    #[must_use]
    pub const fn with_profile(profile: SolverProfile) -> Self {
        Self {
            profile,
            reading_mode: READING_MODE,
            prune_telemetry: false,
        }
    }

    /// This adapter with every request read in `mode`. Every run kink judges or stores is made
    /// by an adapter in [`READING_MODE`], which kink's semantics identity names through
    /// [`EXECUTION_REQUEST_VERSION`]; another mode is for a check that compares the two modes on
    /// one run (kink-flow's admission tests), whose result no store keeps.
    #[must_use]
    pub const fn with_reading_mode(self, mode: ReadingModeArg) -> Self {
        Self {
            reading_mode: mode,
            ..self
        }
    }

    /// This adapter with every run, a result run and a stepped run alike, also collecting
    /// agreement pruning's telemetry when `on` (k-rust `collect_prune_telemetry`,
    /// [`RunCoverage::prune_telemetry`]): the baseline's runs of a flow that prunes, whose
    /// coverage pruning reads. Off, each run is the run without it, and its result is the same.
    #[must_use]
    pub const fn with_prune_telemetry(self, on: bool) -> Self {
        Self {
            prune_telemetry: on,
            ..self
        }
    }

    /// The stepped run's request ([`STEPPED`]) as this adapter sends it.
    const fn stepped(&self) -> Requested<'static> {
        Requested {
            prune_telemetry: self.prune_telemetry,
            ..STEPPED
        }
    }

    /// The solver profile this adapter accepts.
    #[must_use]
    pub const fn profile(&self) -> SolverProfile {
        self.profile
    }

    /// The reading mode this adapter's requests send.
    #[must_use]
    pub const fn reading_mode(&self) -> ReadingModeArg {
        self.reading_mode
    }

    fn check_profile(&self, backend: &Backend) -> Result<(), ExecutionAdapterFailure> {
        if SolverProfile::of(backend) == self.profile {
            Ok(())
        } else {
            Err(ExecutionAdapterFailure::SolverProfileMismatch)
        }
    }

    /// Executes `state` from the backend's default module as one result run with the default
    /// [`ResultRun`]: a state set without a work budget ([`Self::execute_result`]).
    pub fn execute<'s>(
        &self,
        backend: &mut Backend,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        self.execute_result(backend, state, budget, ResultRun::default())
    }

    /// Executes `state` from the backend's default module as one unobserved result run under
    /// `run`, exactly as k-rust answers it, in the request's modality whatever its leaves (fz26
    /// KINK-PATHSET-FALLBACK, which removed the replacement of a state set with an undefined,
    /// vacuous or contradicted leaf by its path set). In a run with no work or breadth bound, every
    /// `Trivial` and `Vacuous` leaf of the state set is a leaf of the path set of the same request,
    /// and the run's lists hold every record k-rust observes, absorbed arrivals' included. The one
    /// state-set leaf whose rule can differ from a path-set leaf's is a refuted remainder's, which
    /// names its parent's producing rule; its refutation rests on constraints a
    /// `preserves-definedness` producer does not add, so it shows no contradiction of that
    /// producer's claim on either run (D40, [`crate::exclusion`]). Under a work bound the state set
    /// can reach past the path set; only a mutant's run is bounded, and any exclusion makes it
    /// `Unknown`.
    pub fn execute_result<'s>(
        &self,
        backend: &mut Backend,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
        run: ResultRun,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        self.execute_result_stopped(backend, state, budget, run, &StopRules::NONE)
    }

    /// [`Self::execute_result`] with the stop rules `stop` ([`StopRules`]): its paths also end at a
    /// step of a selected rule that is its state's one successor, as a `cut-point` leaf before
    /// the step ([`AdaptedLeaf::proposal`] names it) or a `terminal` leaf after it, and the run's
    /// facts list each selected rule it went on past because the step had another successor
    /// ([`RunFacts::passed_stops`]). With [`StopRules::NONE`] it is [`Self::execute_result`].
    ///
    /// A backend that does not list passed stops (its `passed_stops` capability off) cannot be
    /// asked for a stop: an empty list would not tell a run that passed none from one whose
    /// backend lists none, so the adapter answers [`ExecutionAdapterFailure::Backend`] and runs
    /// nothing.
    pub fn execute_result_stopped<'s>(
        &self,
        backend: &mut Backend,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
        run: ResultRun,
        stop: &StopRules,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        self.execute_result_counted(
            backend,
            &mut DefinitionTables::new(),
            state,
            budget,
            run,
            stop,
            NonZeroU64::MIN,
            None,
        )
    }

    /// [`Self::execute_result_stopped`] whose paths end at their `count`th arrival at a stop
    /// instead of their first, reading the definition's tables from `tables`, which is filled on
    /// the first request that needs it and must hold the tables of `backend`'s definition
    /// ([`DefinitionTables`]).
    ///
    /// An *arrival* is a step at which a selected rule stops a path: the rule's step is its
    /// state's one successor, and that successor is defined (k-rust `docs/compatibility.md`,
    /// "Stop count"). A path takes each arrival before its `count`th as it takes any other step,
    /// and ends at the `count`th as a path without a count ends at its first: before the step as
    /// a `cut-point` leaf, after it as a `terminal` leaf. So the run is one request whose paths
    /// are the paths of the system truncated at the `count`th arrival, from `state`: its depth
    /// bound, work budget and watchdog bound each whole path and the whole run, its coverage is
    /// the coverage of those paths (an earlier arrival's step is committed where the path takes
    /// it), and its state set merges a state only into one whose path passed as many arrivals.
    /// Each leaf reports its arrivals, and a leaf whose report the request cannot yield is a
    /// [`ExecutionAdapterFailure::ContractViolation`]: a stop leaf must report `count`, any other
    /// leaf fewer. With `count` 1 the request is [`Self::execute_result_stopped`]'s, field for
    /// field.
    ///
    /// A backend that does not count arrivals (its `stop_count` capability off) cannot be asked
    /// for a count past the first: it would end every path at its first arrival, which is another
    /// observation, so the adapter answers [`ExecutionAdapterFailure::Backend`] and runs nothing.
    ///
    /// With a stop condition `condition` (and stop rules), an arrival counts only where the
    /// condition holds of its stop state (k-rust `Backend::execute_kore_with_condition`): the
    /// state before a cut-point rule's step, the successor of a terminal rule's. An arrival where
    /// it fails is taken as any other step; one where it is left undecided ends its path as a
    /// `stop-undecided` leaf, which completes nothing; a refusal fails the run
    /// ([`ExecutionAdapterFailure::StopCondition`]). Every leaf then reports the arrivals its path
    /// passed beside the events it counted. The request sent is the one without a condition,
    /// field for field. Without stop rules a condition is asked nowhere, and is not passed.
    #[expect(
        clippy::too_many_arguments,
        reason = "one request's inputs: the backend and its tables, the start, the budget, the run, \
                  the stop rules, their count and their condition, none of which belong to another"
    )]
    pub fn execute_result_counted<'s>(
        &self,
        backend: &mut Backend,
        tables: &mut DefinitionTables,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
        run: ResultRun,
        stop: &StopRules,
        count: NonZeroU64,
        condition: Option<&mut dyn StopCondition>,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        self.execute_result_probed(
            backend, tables, state, budget, run, stop, count, condition, None, None,
        )
    }

    /// [`Self::execute_result_counted`] with an in-process probe `probe` ([`RequestProbe`]),
    /// which k-rust asks at each point of the rules `probe.rules` selects (k-rust
    /// `Backend::execute_kore_with_probe`, docs/compatibility.md "Probes (in-process)"): a
    /// taken step of such a rule whose successor is defined, observed in the state before the
    /// step for a before point and in the normalized successor for an after point. The probe is
    /// asked only while the run is one path; it is told once where the path splits, or else of
    /// the leaf the path ended at. It composes with the stop condition: both are asked within
    /// the one request, each where it is asked.
    ///
    /// Its answer at a point decides what follows there:
    /// - `Continue`: nothing; the run goes on as without the probe.
    /// - `Differs`: the request ends with a `probe-difference` leaf at the observed state.
    /// - `Done`: the path ends with a `probe-done` leaf at the observed state: the probe's own end
    ///   of the path, never an end of the system.
    /// - `Latch`: nothing ends; the run records a mark of the point and goes on as under
    ///   `Continue`. This method drops the marks; [`Self::execute_result_marked`] returns them.
    ///
    /// Each such leaf carries the point and the answer ([`AdaptedLeaf::probe`]). A run that
    /// answers either is one path up to the point, so its leaf is the run's only leaf; a result
    /// with a probe's leaf beside another leaf, without the probe having answered so, or at
    /// another depth than the point's, is outside k-rust's contract
    /// ([`ExecutionAdapterFailure::ContractViolation`]). The two halts are admitted exactly when
    /// `probe` selects some rule or keeps states to be told of a return of its path (k-rust
    /// `Probe::cycle_states`, `Probe::cycled`), whose answer is read as at an after point of the
    /// rule whose step reached the state and recorded with the earlier state's depth
    /// ([`ProbeEnd::cycle`]); a probe that does neither is never asked about a point, only told
    /// where the path splits or ends.
    ///
    /// The request sent is the one without a probe, field for field, and without a probe (`None`)
    /// this is [`Self::execute_result_counted`], call for call. A probe that always continues
    /// leaves the leaves, coverage, facts and work as they are without it.
    ///
    /// With `matching`, the request also matches every state the run reaches against its pattern
    /// (k-rust `match_states`, docs/compatibility.md "State matches"), and the execution carries
    /// k-rust's summary ([`AdaptedExecution::state_matches`], [`StateMatches`]). The states
    /// matched are the ones the run reached in normal form, so under stop rules and a count they
    /// are the states of the truncated system its paths explored, up to each path's end: a
    /// cut-point leaf's state is matched and its proposed successor is not, a terminal leaf's
    /// successor is matched. The matcher is isolated from the run: k-rust states that asking
    /// changes no other field of the result, with exceptions that only fail the run, count a
    /// stack stop or time a step out, and counts its own undecided solver answers and stack stops
    /// apart from the run's ([`AdaptedExecution::undecided_answers`]). A backend that does not
    /// report state matches (its `state_matches` capability off) is
    /// [`ExecutionAdapterFailure::Backend`], and nothing runs. Without it (`None`) the request is
    /// the one without matches, field for field. A `matching` with a chain also gets the chain's
    /// summary ([`StateMatches::chain`]); a result that reports a chain exactly when the request
    /// did not ask for one is [`ExecutionAdapterFailure::Backend`].
    #[expect(
        clippy::too_many_arguments,
        reason = "one request's inputs: the backend and its tables, the start, the budget, the run, \
                  the stop rules, their count and their condition, the probe and the pattern its \
                  states are matched against, none of which belong to another"
    )]
    pub fn execute_result_probed<'s>(
        &self,
        backend: &mut Backend,
        tables: &mut DefinitionTables,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
        run: ResultRun,
        stop: &StopRules,
        count: NonZeroU64,
        condition: Option<&mut dyn StopCondition>,
        probe: Option<RequestProbe<'_>>,
        matching: Option<&StateMatchRequest>,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        self.execute_result_marked(
            backend, tables, state, budget, run, stop, count, condition, probe, matching,
        )
        .execution
    }

    /// [`Self::execute_result_probed`], with the marks the probe made beside the execution or
    /// the failure ([`MarkedExecution`]): one per `Latch` answer, in order, each the leaf a
    /// `Differs` answer would have made at its point, adapted as that leaf would be
    /// ([`AdaptedMark`]), with the run's facts as they stood there.
    ///
    /// The request is [`Self::execute_result_probed`]'s, and so is the execution or the failure.
    /// The marks are kept as k-rust tells the probe of them (`Probe::latched`), so they outlive
    /// a request that ends without a result: a refused stop condition, a cancellation, an
    /// infrastructure failure. Each mark's state is one the run reached before whatever ended it,
    /// so its feasibility is asked whatever became of the request, each mark with its own count
    /// of undecided answers; where it cannot be asked (the host refuses the stack), the marks are
    /// not read and the request is that failure. A request whose probe answered no `Latch` has no
    /// mark, asks nothing more of the backend, and is [`Self::execute_result_probed`]'s call for
    /// call.
    ///
    /// A mark is paired with the probe's own `Latch` answer that made it, by index, which gives
    /// its point and reason ([`AdaptedLeaf::probe`]): the mark must be at that answer's depth.
    /// Where k-rust returned the result, the probe was told of exactly one mark per `Latch`
    /// answer and the result lists the same number; where the request ended without one, the
    /// probe was told of every mark the run made, and an answer past the last of them made no
    /// mark. A mark of any other halt than `probe-mark`, or reporting arrivals the request cannot
    /// yield (`Requested::admits_arrivals`, read as for any leaf), or a pairing that fails any
    /// of these, is outside k-rust's contract
    /// ([`ExecutionAdapterFailure::ContractViolation`] with [`HaltClass::ProbeMark`]).
    #[expect(
        clippy::too_many_arguments,
        reason = "Self::execute_result_probed's inputs"
    )]
    pub fn execute_result_marked<'s>(
        &self,
        backend: &mut Backend,
        tables: &mut DefinitionTables,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
        run: ResultRun,
        stop: &StopRules,
        count: NonZeroU64,
        condition: Option<&mut dyn StopCondition>,
        probe: Option<RequestProbe<'_>>,
        matching: Option<&StateMatchRequest>,
    ) -> MarkedExecution {
        self.execute_result_marked_many(
            backend,
            tables,
            state,
            budget,
            run,
            stop,
            count,
            condition,
            probe,
            matching,
            &[],
        )
    }

    /// Like [`Self::execute_result_marked`], also matching every reached state against
    /// `extra_matching` (`extra_match_states`) within the same execution when `matching` is
    /// `Some`.
    #[expect(
        clippy::too_many_arguments,
        reason = "Self::execute_result_marked's inputs plus extra_matching"
    )]
    pub fn execute_result_marked_many<'s>(
        &self,
        backend: &mut Backend,
        tables: &mut DefinitionTables,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
        run: ResultRun,
        stop: &StopRules,
        count: NonZeroU64,
        condition: Option<&mut dyn StopCondition>,
        probe: Option<RequestProbe<'_>>,
        matching: Option<&StateMatchRequest>,
        extra_matching: &[StateMatchRequest],
    ) -> MarkedExecution {
        let start = state.into();
        let unmarked = |execution| MarkedExecution {
            execution,
            marks: Vec::new(),
        };
        if let Err(failure) = self.check_profile(backend) {
            return unmarked(Err(failure));
        }
        let condition = condition.filter(|_| !stop.is_none());
        let (built, bindings, depth) = match tables.of(backend) {
            Ok(tables) => tables,
            Err(failure) => return unmarked(Err(failure)),
        };
        let requested = Requested {
            run,
            stop,
            count,
            conditioned: condition.is_some(),
            probed: probe
                .as_ref()
                .is_some_and(|probe| !probe.rules.is_empty() || probe.probe.cycle_states() > 0),
            guards: run.guards.then_some(&built.guarded),
            bindings: bindings.filter(|_| run.bindings),
            depth: depth.filter(|_| run.bindings),
            matching,
            extra_matching,
            prune_telemetry: self.prune_telemetry,
        };
        let checked = stops_listed(requested, backend.capabilities())
            .and_then(|()| guards_order_free(requested, backend.capabilities()))
            .and_then(|()| {
                with_definition(backend, |definition| {
                    match uninhabited_variable(definition, &built.inhabitation, start.state) {
                        Ok(None) => Ok(()),
                        Ok(Some(variable)) => {
                            Err(ExecutionAdapterFailure::UninhabitedVariable(variable))
                        }
                        Err(error) => Err(ExecutionAdapterFailure::InvalidState(error)),
                    }
                })
            });
        if let Err(failure) = checked {
            return unmarked(Err(failure));
        }
        Self::result_once(
            backend,
            start,
            budget,
            (requested, self.reading_mode),
            condition,
            probe,
            &built.inhabitation,
            &built.rewrites,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Self::execute_result_counted's request with the definition's tables it read"
    )]
    fn result_once(
        backend: &mut Backend,
        start: RunStart<'_>,
        budget: ExecutionBudget,
        (requested, reading_mode): (Requested<'_>, ReadingModeArg),
        condition: Option<&mut dyn StopCondition>,
        probe: Option<RequestProbe<'_>>,
        inhabitation: &Inhabitation,
        rewrites: &BTreeSet<String>,
    ) -> MarkedExecution {
        let recorded = RecordedRun::of(backend, start.state);
        // The flags k-rust's facade converts the result, and so each mark, with.
        let asked = condition.is_some();
        let counted = requested.stop_count().is_some() || asked;
        let mut answers = None;
        let mut told = None;
        let outcome = match (condition, probe) {
            (None, None) => execute_with_watchdog(
                backend,
                start,
                budget,
                requested,
                reading_mode,
                Backend::execute_kore,
            ),
            (Some(condition), None) => execute_with_watchdog(
                backend,
                start,
                budget,
                requested,
                reading_mode,
                |backend, request| backend.execute_kore_with_condition(request, condition),
            ),
            (condition, Some(RequestProbe { rules, probe })) => {
                let several = probe.follows_paths();
                let mut recording = Recording::new(probe, counted, asked);
                let outcome = execute_with_watchdog(
                    backend,
                    start,
                    budget,
                    requested,
                    reading_mode,
                    |backend, request| {
                        backend.execute_kore_with_probe(
                            request,
                            rules,
                            InProcess {
                                condition: condition
                                    .map(|condition| condition as &mut dyn StopCondition),
                                reading: None,
                                probe: Some(&mut recording),
                            },
                        )
                    },
                );
                told = Some((
                    recording.latches,
                    recording.marks,
                    recording.answers.clone(),
                    recording.answered,
                ));
                answers = Some((recording.answers, several));
                outcome
            }
        };
        // Where k-rust returned the result (and the watchdog did not fire), how many marks it
        // lists.
        let listed = match &outcome {
            Ok((result, false, _)) => Some(result.marks.len()),
            _ => None,
        };
        let execution = outcome.and_then(|(result, timed_out, timeout_phase)| {
            Self::adapt_returned(
                backend,
                result,
                timed_out,
                timeout_phase,
                &budget,
                requested,
                inhabitation,
                rewrites,
                recorded,
                answers,
            )
        });
        let Some((latches, marks, all_answers, answered)) = told else {
            return MarkedExecution {
                execution,
                marks: Vec::new(),
            };
        };
        let marks = marks
            .map_err(ExecutionAdapterFailure::from)
            .and_then(|marks| {
                adapt_marks(
                    backend,
                    inhabitation,
                    &budget,
                    requested,
                    recorded,
                    Answers {
                        latches: &latches,
                        ended: &all_answers,
                        answered: &answered,
                    },
                    marks,
                    listed,
                )
            });
        match (execution, marks) {
            (execution, Ok(marks)) => MarkedExecution { execution, marks },
            (Ok(_), Err(failure)) | (Err(failure), Err(_)) => MarkedExecution {
                execution: Err(failure),
                marks: Vec::new(),
            },
        }
    }

    /// The adapted execution of `result`, which k-rust returned for a request of `budget` and
    /// `requested` (or [`settle`] made of a cancellation), `timed_out` as [`settle`] says, each
    /// leaf's feasibility asked unless it timed out, and each probe leaf paired with the probe's
    /// `answers` that ended a path ([`attach_probe_ends`], [`attach_followed_probe_ends`]).
    #[expect(
        clippy::too_many_arguments,
        reason = "Self::result_once's request and tables, with the result and the probe's answers"
    )]
    fn adapt_returned(
        backend: &mut Backend,
        result: KoreExecutionResult,
        timed_out: bool,
        timeout_phase: Option<&'static str>,
        budget: &ExecutionBudget,
        requested: Requested<'_>,
        inhabitation: &Inhabitation,
        rewrites: &BTreeSet<String>,
        recorded: RecordedRun,
        answers: Option<(Vec<ProbeAnswer>, bool)>,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        let undecided = Cell::new(0);
        // Under an analysis scope (a mutant's cell, [`AnalysisScope`]) the leaves' feasibility is
        // bounded by the cell's deadline and [`ANALYSIS_POLLS`]; a cut is the scope's to read.
        let feasibility = if timed_out {
            vec![LeafFeasibility::Unknown; result.leaves.len()]
        } else {
            bounded_analysis(|| {
                backend.with_solver(None, |definition, solver| {
                    result
                        .leaves
                        .iter()
                        .map(|leaf| {
                            read_feasibility(definition, solver, inhabitation, leaf, &undecided)
                        })
                        .collect::<Result<Vec<_>, _>>()
                })
            })?
        };
        let mut adapted = Self::adapt(
            result,
            timed_out,
            budget,
            requested,
            feasibility,
            rewrites,
            recorded,
        )?;
        adapted.timeout_phase = timeout_phase;
        if let Some((answers, several)) = answers {
            if several {
                attach_followed_probe_ends(&mut adapted, answers)?;
            } else {
                attach_probe_ends(&mut adapted, answers)?;
            }
        }
        adapted.facts.decider_smt_unknowns = undecided.get();
        Ok(adapted)
    }

    /// Execute once with every rewrite transition observed, retaining the states of each step:
    /// an observed path set without a work budget. An observation failure is returned
    /// separately from an execution failure.
    pub fn execute_steps<'s>(
        &self,
        backend: &mut Backend,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
    ) -> Result<Result<SteppedExecution, StepRunFailure>, ExecutionAdapterFailure> {
        self.check_profile(backend)?;
        let start = state.into();
        let (inhabitation, ids, rewrites) = with_definition(backend, |definition| {
            let inhabitation = Inhabitation::of(definition);
            match uninhabited_variable(definition, &inhabitation, start.state) {
                Ok(None) => Ok((
                    inhabitation,
                    rewrite_ids(definition),
                    rewrite_unique_ids(definition),
                )),
                Ok(Some(variable)) => Err(ExecutionAdapterFailure::UninhabitedVariable(variable)),
                Err(error) => Err(ExecutionAdapterFailure::InvalidState(error)),
            }
        })?;
        let ids = match ids {
            Ok(ids) => ids,
            Err(failure) => return Ok(Err(failure)),
        };
        let recorded = RecordedRun::of(backend, start.state);
        let (result, timed_out, timeout_phase) = execute_with_watchdog(
            backend,
            start,
            budget,
            self.stepped(),
            self.reading_mode,
            |backend, request| {
                backend.execute_observed_kore(ObservedRequest {
                    request,
                    rules: Some(ids),
                })
            },
        )?;
        if timed_out {
            let feasibility = vec![LeafFeasibility::Unknown; result.leaves.len()];
            let mut result = result;
            for leaf in &mut result.leaves {
                leaf.observations.clear();
            }
            let mut adapted = Self::adapt(
                result,
                true,
                &budget,
                STEPPED,
                feasibility,
                &rewrites,
                recorded,
            )?;
            adapted.timeout_phase = timeout_phase;
            return Ok(Ok(SteppedExecution {
                adapted,
                states: Vec::new(),
                unwritable: Vec::new(),
            }));
        }
        let mut result = result;
        let (states, unwritable): (Vec<_>, Vec<_>) = match result
            .leaves
            .iter_mut()
            .map(step_states)
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(states) => states.into_iter().unzip(),
            Err(failure) => return Ok(Err(failure)),
        };
        let undecided = Cell::new(0);
        // Bounded under an analysis scope, as a result run's ([`Self::adapt_returned`]).
        let feasibility = bounded_analysis(|| {
            backend.with_solver(None, |definition, solver| {
                result
                    .leaves
                    .iter()
                    .map(|leaf| {
                        read_feasibility(definition, solver, &inhabitation, leaf, &undecided)
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
        })?;
        // Step observations are consumed only by the configuration sequence, which took them.
        let mut adapted = Self::adapt(
            result,
            false,
            &budget,
            STEPPED,
            feasibility,
            &rewrites,
            recorded,
        )?;
        adapted.facts.decider_smt_unknowns = undecided.get();
        Ok(Ok(SteppedExecution {
            adapted,
            states,
            unwritable,
        }))
    }

    /// Executes the stepped run's path-set request without observation rules.
    pub fn execute_unobserved<'s>(
        &self,
        backend: &mut Backend,
        state: impl Into<RunStart<'s>>,
        budget: ExecutionBudget,
    ) -> Result<UnobservedExecution, ExecutionAdapterFailure> {
        self.check_profile(backend)?;
        let rewrites = with_definition(backend, |definition| Ok(rewrite_unique_ids(definition)))?;
        let start = state.into();
        let recorded = RecordedRun::of(backend, start.state);
        let (result, timed_out, _timeout_phase) = execute_with_watchdog(
            backend,
            start,
            budget,
            self.stepped(),
            self.reading_mode,
            Backend::execute_kore,
        )?;
        let mut result = result;
        // A timed-out run has no facts: it is a timeout before it is anything else.
        let facts = if timed_out {
            RunFacts::default()
        } else {
            RunFacts::take(&mut result, recorded)
        };
        let leaves = result
            .leaves
            .into_iter()
            .map(|leaf| {
                let halt = HaltClass::from_output(leaf.reason);
                if !halt.adapter_admits(&budget) {
                    return Err(ExecutionAdapterFailure::ContractViolation(halt));
                }
                Ok(BaselineLeaf {
                    halt,
                    state: leaf.state,
                    depth: leaf.depth,
                    trace: leaf.trace,
                    cause: leaf.cause,
                    diagnostics: leaf.diagnostics,
                    candidate_diagnostics: leaf
                        .candidates
                        .unwrap_or_default()
                        .into_iter()
                        .map(|candidate| candidate.diagnostics)
                        .collect(),
                    remainder_diagnostics: leaf
                        .remainder
                        .map_or_else(Vec::new, |remainder| remainder.diagnostics),
                    branch: leaf.branch,
                    undefined_rule: UndefinedStepRule::of(halt, leaf.rule_id, leaf.rule_label),
                    contradicted_total: leaf.contradicted_total,
                    unwritable: leaf.unwritable,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(UnobservedExecution {
            leaves,
            timed_out,
            stack_stops: result.stack_stops,
            coverage: result
                .coverage
                .map(|coverage| RunCoverage::of(coverage, &rewrites, None)),
            facts,
        })
    }

    /// The adapted execution of `result`, the answer to a request of `budget` and `requested`,
    /// which give the halts its leaves may hold ([`HaltClass::admitted_by`]); the result names
    /// its own modality.
    fn adapt(
        result: KoreExecutionResult,
        timed_out: bool,
        budget: &ExecutionBudget,
        requested: Requested<'_>,
        feasibility: Vec<LeafFeasibility>,
        rewrites: &BTreeSet<String>,
        recorded: RecordedRun,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        let modality = match result.modality {
            ResultModalityOutput::PathSet => ResultModality::PathSet,
            ResultModalityOutput::StateSet => ResultModality::StateSet,
        };
        let mut result = result;
        // A timed-out run has no facts: it is a timeout before it is anything else.
        let facts = if timed_out {
            RunFacts::default()
        } else {
            RunFacts::take(&mut result, recorded)
        };
        // A timed-out run's states are not read, its matched states included.
        let state_matches = if timed_out {
            None
        } else {
            let proof_agreement = requested
                .matching
                .is_some_and(|matching| matching.proof_agreement);
            result
                .state_matches
                .take()
                .map(|output| StateMatches::of(output, proof_agreement))
        };
        if requested.matching.is_some() != state_matches.is_some() && !timed_out {
            return Err(ExecutionAdapterFailure::Backend(
                "a run reports state matches exactly when it asked for them, and this one did not"
                    .to_owned(),
            ));
        }
        if let (Some(matching), Some(matches)) = (requested.matching, &state_matches)
            && matching.chain.is_some() != matches.chain.is_some()
        {
            return Err(ExecutionAdapterFailure::Backend(
                "a run reports a chain's matches exactly when it asked for a chain, and this one \
                 did not"
                    .to_owned(),
            ));
        }
        let extra_state_matches = if timed_out {
            Vec::new()
        } else {
            let outputs = std::mem::take(&mut result.extra_state_matches);
            if outputs.len() != requested.extra_matching.len() {
                return Err(ExecutionAdapterFailure::Backend(format!(
                    "a run reports one extra state-match summary per extra target ({} requested, {} reported)",
                    requested.extra_matching.len(),
                    outputs.len()
                )));
            }
            outputs
                .into_iter()
                .zip(requested.extra_matching)
                .map(|(output, req)| StateMatches::of(output, req.proof_agreement))
                .collect()
        };
        let leaves = result
            .leaves
            .into_iter()
            .zip(feasibility)
            .map(|(leaf, feasibility)| {
                let halt = HaltClass::from_output(leaf.reason);
                if !requested.admits(halt, budget)
                    || !requested.admits_arrivals(halt, leaf.stops, leaf.arrivals)
                {
                    return Err(ExecutionAdapterFailure::ContractViolation(halt));
                }
                AdaptedLeaf::of(leaf, halt, feasibility)
            })
            .collect::<Result<Vec<_>, ExecutionAdapterFailure>>()?;
        Ok(AdaptedExecution {
            leaves,
            effects: result.effects,
            timed_out,
            timeout_phase: None,
            stack_stops: result.stack_stops,
            modality,
            work: result.work,
            polls: result.polls,
            coverage: result
                .coverage
                .map(|coverage| RunCoverage::of(coverage, rewrites, requested.depth)),
            facts,
            state_matches,
            extra_state_matches,
        })
    }

    /// The adapted execution of a raw backend `result`, exactly as [`Self::execute`] adapts the
    /// result of its run: every halt is checked against `budget`'s request (without a work
    /// budget), and `feasibility` gives each leaf's state feasibility in leaf order. Coverage, if
    /// the result carries any, has no rewrite rules named (`applied_rewrites` is empty).
    /// `recorded` says how the result was recorded: the capability of the backend that returned
    /// it and whether its initial state was ground, which the result does not carry. For tests
    /// and tools that hold a result k-rust returned; a value built here is no more evidence than
    /// the result it is built from.
    pub fn adapt_result(
        result: KoreExecutionResult,
        timed_out: bool,
        budget: &ExecutionBudget,
        feasibility: Vec<LeafFeasibility>,
        recorded: RecordedRun,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        Self::adapt_bounded_result(
            result,
            timed_out,
            budget,
            RunBounds::NONE,
            feasibility,
            recorded,
        )
    }

    /// [`Self::adapt_result`] of a result whose request set `bounds`, so a `work-bound` leaf is
    /// admitted exactly when `max_work` is set and a `poll-bound` leaf exactly when `max_polls` is
    /// ([`HaltClass::admitted_by`]; re-pin L1-2: tests of the one-sided kill hold a bounded
    /// result).
    pub fn adapt_bounded_result(
        result: KoreExecutionResult,
        timed_out: bool,
        budget: &ExecutionBudget,
        bounds: RunBounds,
        feasibility: Vec<LeafFeasibility>,
        recorded: RecordedRun,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        let run = ResultRun {
            max_work: bounds.max_work,
            max_polls: bounds.max_polls,
            ..ResultRun::default()
        };
        Self::adapt(
            result,
            timed_out,
            budget,
            Requested::unstopped(run),
            feasibility,
            &BTreeSet::new(),
            recorded,
        )
    }

    /// [`Self::adapt_result`] of a result whose request matched every reached state against
    /// `matching` (k-rust `match_states`), so the result carries the summary exactly when it was
    /// not timed out ([`AdaptedExecution::state_matches`]).
    pub fn adapt_matching_result(
        result: KoreExecutionResult,
        timed_out: bool,
        budget: &ExecutionBudget,
        feasibility: Vec<LeafFeasibility>,
        recorded: RecordedRun,
        matching: &StateMatchRequest,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        Self::adapt_bounded_matching_result(
            result,
            timed_out,
            budget,
            RunBounds::NONE,
            feasibility,
            recorded,
            matching,
        )
    }

    /// [`Self::adapt_matching_result`] of a result whose request set `bounds`, as
    /// [`Self::adapt_bounded_result`] admits its leaves.
    pub fn adapt_bounded_matching_result(
        result: KoreExecutionResult,
        timed_out: bool,
        budget: &ExecutionBudget,
        bounds: RunBounds,
        feasibility: Vec<LeafFeasibility>,
        recorded: RecordedRun,
        matching: &StateMatchRequest,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        let run = ResultRun {
            max_work: bounds.max_work,
            max_polls: bounds.max_polls,
            ..ResultRun::default()
        };
        Self::adapt(
            result,
            timed_out,
            budget,
            Requested {
                matching: Some(matching),
                ..Requested::unstopped(run)
            },
            feasibility,
            &BTreeSet::new(),
            recorded,
        )
    }
}

/// Records on each probe leaf of `adapted` the point and answer `answers` holds, the answers the
/// run's probe gave that ended a path, in the order it gave them ([`Recording`]).
///
/// The probe is asked only while the run is one path, and an answer other than `Continue` ends
/// that path (`Done`) or the whole request (`Differs`), so it answers so at most once, and then
/// the run's only leaf is that answer's, of its halt, at its point's depth. Anything else is a
/// result outside k-rust's contract: a probe leaf beside another leaf, a probe leaf with no
/// answer or of another halt or depth than the answer's, an answer with no probe leaf in a run
/// that has leaves, or more than one answer.
///
/// A run the watchdog cancelled before k-rust returned has no leaf ([`settle`]), so an answer
/// the probe gave before that has no leaf to be recorded on, and nothing is paired. A run whose
/// watchdog fired after k-rust returned keeps its leaves, a probe's leaf among them, and is
/// paired as any other run, so that a probe's leaf always carries its point.
fn attach_probe_ends(
    adapted: &mut AdaptedExecution,
    answers: Vec<ProbeAnswer>,
) -> Result<(), ExecutionAdapterFailure> {
    let probed = adapted
        .leaves
        .iter()
        .find(|leaf| leaf.halt.is_probe())
        .map(|leaf| leaf.halt);
    let mut answers = answers.into_iter();
    let (first, second) = (answers.next(), answers.next());
    if let Some(extra) = second {
        return Err(ExecutionAdapterFailure::ContractViolation(extra.halt));
    }
    if adapted.timed_out && adapted.leaves.is_empty() {
        return Ok(());
    }
    match (adapted.leaves.as_mut_slice(), first) {
        ([leaf], Some(answer)) if leaf.halt == answer.halt && leaf.branch.depth == answer.depth => {
            leaf.probe = Some(answer.end);
            Ok(())
        }
        (_, Some(answer)) => Err(ExecutionAdapterFailure::ContractViolation(answer.halt)),
        (_, None) => probed.map_or(Ok(()), |halt| {
            Err(ExecutionAdapterFailure::ContractViolation(halt))
        }),
    }
}

/// [`attach_probe_ends`] for a probe that follows every path of the run (k-rust
/// `Probe::follows_paths`): a `Done` answer ends its path only, so the run may hold one probe
/// leaf per path, each beside other leaves, and a `Differs` answer ends the request, so it is the
/// last answer. k-rust never merges a probe's leaf, and keeps the leaves in the order the run made
/// them, so the probe leaves are the answers' in order: each probe leaf takes the next answer,
/// which must be of its halt and depth, and every answer must be taken. Anything else is outside
/// k-rust's contract. A run the watchdog cancelled before k-rust returned has no leaf, and nothing
/// is paired.
fn attach_followed_probe_ends(
    adapted: &mut AdaptedExecution,
    answers: Vec<ProbeAnswer>,
) -> Result<(), ExecutionAdapterFailure> {
    if adapted.timed_out && adapted.leaves.is_empty() {
        return Ok(());
    }
    let differs_last = answers
        .iter()
        .position(|answer| answer.halt == HaltClass::ProbeDifference)
        .is_none_or(|index| index + 1 == answers.len());
    if !differs_last {
        return Err(ExecutionAdapterFailure::ContractViolation(
            HaltClass::ProbeDifference,
        ));
    }
    let mut answers = answers.into_iter();
    for leaf in adapted
        .leaves
        .iter_mut()
        .filter(|leaf| leaf.halt.is_probe())
    {
        match answers.next() {
            Some(answer) if leaf.halt == answer.halt && leaf.branch.depth == answer.depth => {
                leaf.probe = Some(answer.end);
            }
            _ => return Err(ExecutionAdapterFailure::ContractViolation(leaf.halt)),
        }
    }
    match answers.next() {
        Some(extra) => Err(ExecutionAdapterFailure::ContractViolation(extra.halt)),
        None => Ok(()),
    }
}

/// The probe's answers a request's marks are paired with ([`adapt_marks`]): each `Latch` answer
/// (`latches`), the answers that ended a path (`ended`), and for each latch how many of those it
/// came after (`answered`).
#[derive(Clone, Copy)]
struct Answers<'a> {
    latches: &'a [ProbeAnswer],
    ended: &'a [ProbeAnswer],
    answered: &'a [usize],
}

/// The marks the run's probe was told of, `marks`, adapted ([`AdaptedMark`],
/// [`ExecutionAdapter::execute_result_marked`]): each paired with the `Latch` answer of its index
/// in `answers.latches`, its leaf admitted as a leaf of the request is (halt `probe-mark` and the
/// arrivals the request can yield), its state's feasibility asked, and its facts read as the
/// run's are, `recorded` as the run was recorded. `listed` is how many marks k-rust's result
/// lists where it returned one (the watchdog not having fired): then every answer made a mark
/// and the result lists each, so the three counts are equal; otherwise a `Latch` answer past the
/// last mark told made none.
///
/// Each mark's leaves (k-rust `ProbeMark::leaves`) are adapted as the result of the request a
/// `Differs` answer at its point ends would be ([`AdaptedMark::execution`]): the mark's own leaf
/// last, every other leaf admitted under `budget` and `requested` with its feasibility asked, and
/// the probe leaves among them paired, in order, with the answers that ended a path before the
/// latch (`answers.answered`). Anything else is outside k-rust's contract.
///
/// Without a mark nothing is asked of the backend, so a request whose probe never latched is
/// the request without marks, call for call.
#[expect(
    clippy::too_many_arguments,
    reason = "the request's tables, budget and recording, the probe's answers and the marks"
)]
fn adapt_marks(
    backend: &mut Backend,
    inhabitation: &Inhabitation,
    budget: &ExecutionBudget,
    requested: Requested<'_>,
    recorded: RecordedRun,
    answers: Answers<'_>,
    marks: Vec<KoreExecutionMark>,
    listed: Option<usize>,
) -> Result<Vec<AdaptedMark>, ExecutionAdapterFailure> {
    let violation = || ExecutionAdapterFailure::ContractViolation(HaltClass::ProbeMark);
    let latches = answers.latches;
    let accounted = match listed {
        Some(listed) => listed == marks.len() && latches.len() == marks.len(),
        None => marks.len() <= latches.len(),
    };
    if !accounted || answers.answered.len() != latches.len() {
        return Err(violation());
    }
    if marks.is_empty() {
        return Ok(Vec::new());
    }
    for (position, (mark, latch)) in marks.iter().zip(latches).enumerate() {
        let halt = HaltClass::from_output(mark.leaf.reason);
        let last = mark.leaves.last();
        if mark.index != position
            || halt != HaltClass::ProbeMark
            || !requested.admits_arrivals(halt, mark.leaf.stops, mark.leaf.arrivals)
            || mark.leaf.depth != latch.depth
            || last.is_none_or(|last| {
                HaltClass::from_output(last.reason) != HaltClass::ProbeMark
                    || last.depth != mark.leaf.depth
                    || last.state != mark.leaf.state
                    // The last leaf listed is the mark's own, so it carries the same mark (two
                    // values with no writing may share one KORE, so the state alone is no check).
                    || last.unwritable != mark.leaf.unwritable
            })
        {
            return Err(violation());
        }
    }
    // Each mark's own count of undecided answers, as a run's leaves are counted together; and
    // for each mark, its listed leaves' feasibility, counted together as that request's would be.
    // Each mark's is the mark's own analysis ([`AnalysisScope::for_mark`]): bounded by the work
    // bound per mark and one shared wall-clock deadline across the cell's marks. A work cut of it
    // leaves that mark, and only it, undecided; a clock cut also ends the cell as a timeout
    // ([`AnalysisScope::finish_mark`]).
    let feasibility = backend.with_solver(None, |definition, solver| {
        marks
            .iter()
            .map(|mark| {
                let scope = AnalysisScope::for_mark();
                let computed = bounded_analysis(|| {
                    let own = Cell::new(0);
                    let feasibility =
                        read_feasibility(definition, solver, inhabitation, &mark.leaf, &own)?;
                    let listed = Cell::new(0);
                    let leaves = mark
                        .leaves
                        .iter()
                        .map(|leaf| {
                            read_feasibility(definition, solver, inhabitation, leaf, &listed)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok::<_, ExecutionAdapterFailure>((
                        (feasibility, own.get()),
                        (leaves, listed.get()),
                    ))
                });
                let cut = scope.and_then(AnalysisScope::finish_mark);
                computed.map(|computed| (computed, cut))
            })
            .collect::<Result<Vec<_>, ExecutionAdapterFailure>>()
    })?;
    let modality = requested.run.modality;
    marks
        .into_iter()
        .zip(latches)
        .zip(answers.answered)
        .zip(feasibility)
        .map(
            |(
                ((mark, latch), &answered),
                (((feasibility, undecided), (listed, listed_undecided)), analysis_cut),
            )| {
                let mut leaf = AdaptedLeaf::of(mark.leaf, HaltClass::ProbeMark, feasibility)?;
                leaf.probe = Some(latch.end.clone());
                let (mut facts, stack_stops) = RunFacts::of_mark(mark.facts, recorded);
                facts.decider_smt_unknowns = undecided;
                let count = mark.leaves.len();
                let mut ended = answers.ended[..answered.min(answers.ended.len())].iter();
                let leaves = mark
                    .leaves
                    .into_iter()
                    .zip(listed)
                    .enumerate()
                    .map(|(position, (listed, feasibility))| {
                        if position + 1 == count {
                            // The point's leaf, as the `Differs` answer there makes it.
                            let mut point =
                                AdaptedLeaf::of(listed, HaltClass::ProbeDifference, feasibility)?;
                            point.probe = Some(latch.end.clone());
                            return Ok(point);
                        }
                        let halt = HaltClass::from_output(listed.reason);
                        if !requested.admits(halt, budget)
                            || !requested.admits_arrivals(halt, listed.stops, listed.arrivals)
                            || halt == HaltClass::ProbeMark
                        {
                            return Err(ExecutionAdapterFailure::ContractViolation(halt));
                        }
                        let mut adapted = AdaptedLeaf::of(listed, halt, feasibility)?;
                        if halt.is_probe() {
                            match ended.next() {
                                Some(answer)
                                    if answer.halt == halt
                                        && answer.depth == adapted.branch.depth =>
                                {
                                    adapted.probe = Some(answer.end.clone());
                                }
                                _ => return Err(ExecutionAdapterFailure::ContractViolation(halt)),
                            }
                        }
                        Ok(adapted)
                    })
                    .collect::<Result<Vec<_>, ExecutionAdapterFailure>>()?;
                if let Some(extra) = ended.next() {
                    return Err(ExecutionAdapterFailure::ContractViolation(extra.halt));
                }
                let execution = AdaptedExecution {
                    leaves,
                    effects: Vec::new(),
                    timed_out: false,
                    timeout_phase: None,
                    stack_stops,
                    modality,
                    work: 0,
                    polls: 0,
                    coverage: None,
                    facts: RunFacts {
                        decider_smt_unknowns: listed_undecided,
                        ..facts.clone()
                    },
                    state_matches: None,
                    extra_state_matches: Vec::new(),
                };
                Ok(AdaptedMark {
                    index: mark.index,
                    leaf,
                    facts,
                    stack_stops,
                    execution,
                    analysis_cut,
                })
            },
        )
        .collect()
}

/// Refuses stop rules `stop` on a backend whose `capabilities` do not list passed stops
/// (`BackendCapabilities::passed_stops`): such a backend answers an empty list whether or not the
/// run went on past a stop rule, so a run that passed one could not be told from one that passed
/// none, and its leaves could be read as ends of the truncated system they need not be. A
/// request without stop rules passes none, so it needs nothing. Refuses a count past the first
/// arrival ([`Requested::stop_count`]) on a backend that does not count arrivals
/// (`BackendCapabilities::stop_count`), which would end every path at its first. Refuses a
/// request for state matches on a backend that does not report them
/// (`BackendCapabilities::state_matches`), which would reject the field.
fn stops_listed(
    requested: Requested<'_>,
    capabilities: BackendCapabilities,
) -> Result<(), ExecutionAdapterFailure> {
    if !requested.stop.is_none() && !capabilities.passed_stops {
        Err(ExecutionAdapterFailure::Backend(
            "a run with stop rules needs a backend that lists passed stops".to_owned(),
        ))
    } else if requested.stop_count().is_some() && !capabilities.stop_count {
        Err(ExecutionAdapterFailure::Backend(
            "a run to a later stop than the first needs a backend that counts stops".to_owned(),
        ))
    } else if (requested.matching.is_some() || !requested.extra_matching.is_empty())
        && !capabilities.state_matches
    {
        Err(ExecutionAdapterFailure::Backend(
            "a run that matches its states needs a backend that reports state matches".to_owned(),
        ))
    } else {
        Ok(())
    }
}

/// Refuses a run that collects guard outcomes ([`Requested::guards`]) on a backend whose guard
/// outcomes are not order free (`BackendCapabilities::coverage_guards_untried`, which implies
/// `coverage_guards`). Such a backend enters only the equations a function scan tried: of the
/// equations of one priority group whose left-hand sides match an application, it stops at the
/// first that applies, in an order the definition does not state, so the outcomes of the later
/// ones (two complementary equations' second `false`) would be missing for a reason no case can
/// change, and a requirement open for it would read as a gap of the corpus. A request that
/// collects no guard outcomes needs neither.
fn guards_order_free(
    requested: Requested<'_>,
    capabilities: BackendCapabilities,
) -> Result<(), ExecutionAdapterFailure> {
    if requested.guards.is_some()
        && !(capabilities.coverage_guards && capabilities.coverage_guards_untried)
    {
        Err(ExecutionAdapterFailure::Backend(
            "a run that collects guard outcomes needs a backend whose guard outcomes cover every \
             matching equation of the group that applied"
                .to_owned(),
        ))
    } else {
        Ok(())
    }
}

/// The clock a run's watchdog reads ([`execute_with_watchdog`]): the time spent off it
/// ([`off_the_clock`]) is not the run's, and the watchdog waits while work is off it.
#[derive(Default)]
struct Clock {
    state: Mutex<ClockState>,
    changed: Condvar,
}

#[derive(Default)]
struct ClockState {
    /// The run ended: the watchdog stops waiting.
    finished: bool,
    /// The work off the clock now: how deep, and since when.
    off: usize,
    since: Option<Instant>,
    /// The time spent off the clock so far, which extends the run's deadline.
    credited: Duration,
}

impl Clock {
    fn lock(&self) -> std::sync::MutexGuard<'_, ClockState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Wait until the run ends (`false`) or its time, `budget` plus the time spent off the clock,
    /// has passed with no work off it (`true`).
    fn expires(&self, budget: Duration) -> bool {
        let start = Instant::now();
        let mut state = self.lock();
        loop {
            if state.finished {
                return false;
            }
            if state.off > 0 {
                state = self
                    .changed
                    .wait(state)
                    .unwrap_or_else(PoisonError::into_inner);
                continue;
            }
            let deadline = start + budget + state.credited;
            let now = Instant::now();
            if now >= deadline {
                return true;
            }
            state = self
                .changed
                .wait_timeout(state, deadline - now)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    fn finish(&self) {
        self.lock().finished = true;
        self.changed.notify_all();
    }
}

thread_local! {
    /// The clock of the watchdog of the run this thread executes, if any.
    static CLOCK: RefCell<Option<Arc<Clock>>> = const { RefCell::new(None) };
    /// The handle that stops, from outside, every run this thread makes ([`cancelling`]), if any.
    static CANCEL: RefCell<Option<CancelHandle>> = const { RefCell::new(None) };
}

/// A stop, from outside, of the runs made inside [`cancelling`] with it (kink-flow `run --jobs`:
/// a worker's job placed after a kill its call found, whose runs that call never takes).
///
/// Each run keeps its own request token, which its watchdog cancels at its time budget
/// ([`execute_with_watchdog`]); the handle never shares it, since a token once cancelled stays
/// cancelled and a time limit of one request must not stop the next. The handle instead holds the
/// tokens of the runs in flight under it: [`Self::cancel`] cancels each, and a run that starts
/// after it has its token cancelled before it begins, so k-rust stops it at its next poll. A
/// run the handle was cancelled during, or before, is [`ExecutionAdapterFailure::Cancelled`],
/// never a time limit and never an answer: where it ended is another thread's choice, not a
/// function of its request. A handle that is never cancelled changes no run: the token it holds
/// is the run's own, cancelled by its watchdog alone, and the run settles as without a handle.
#[derive(Clone, Default)]
pub struct CancelHandle(Arc<Mutex<Cancels>>);

/// The state of a [`CancelHandle`]: whether it was cancelled, and the request tokens of the runs
/// in flight under it, by the order they were linked.
#[derive(Default)]
struct Cancels {
    cancelled: bool,
    next: u64,
    live: BTreeMap<u64, CancellationToken>,
}

impl std::fmt::Debug for CancelHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CancelHandle")
            .field("cancelled", &self.is_cancelled())
            .finish_non_exhaustive()
    }
}

/// A run's token linked to a [`CancelHandle`]: dropped, the handle no longer holds it.
struct Linked<'h> {
    handle: &'h CancelHandle,
    id: u64,
}

impl Drop for Linked<'_> {
    fn drop(&mut self) {
        self.handle.lock().live.remove(&self.id);
    }
}

impl CancelHandle {
    /// A handle not cancelled, holding no run.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Cancels> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Stops every run in flight under the handle, and every one that starts under it later;
    /// whether this call cancelled it (`false` when it was cancelled already).
    pub fn cancel(&self) -> bool {
        let mut cancels = self.lock();
        let first = !cancels.cancelled;
        cancels.cancelled = true;
        for token in cancels.live.values() {
            token.cancel();
        }
        first
    }

    /// Whether [`Self::cancel`] was called.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.lock().cancelled
    }

    /// Links `token`, a run's own request token: cancelled now when the handle is, else held until
    /// the guard is dropped, so that [`Self::cancel`] cancels it.
    fn link(&self, token: &CancellationToken) -> Linked<'_> {
        let mut cancels = self.lock();
        if cancels.cancelled {
            token.cancel();
        }
        let id = cancels.next;
        cancels.next += 1;
        cancels.live.insert(id, token.clone());
        Linked { handle: self, id }
    }
}

/// `work`, every run this thread makes in it stopped from outside once `handle` is cancelled
/// ([`CancelHandle`]); the handle installed before is restored afterwards, also on unwind.
pub fn cancelling<R>(handle: &CancelHandle, work: impl FnOnce() -> R) -> R {
    struct Restore(Option<CancelHandle>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CANCEL.with(|current| *current.borrow_mut() = self.0.take());
        }
    }
    let _restore = Restore(CANCEL.with(|current| current.replace(Some(handle.clone()))));
    work()
}

/// The work bound of each post-run analysis made under an [`AnalysisScope`] ([`bounded_analysis`]):
/// a budget of polls of k-rust's one interruption point (k-rust-backend `stop::with_poll_budget`),
/// as an invariant's evaluation has ([`crate::invariant::EVALUATION_POLLS`], whose measure it
/// takes: about ten seconds of simplification on a desktop core). A judgement of a run's leaves
/// that ends polls far less (one simplification and one solver query per leaf or end), so in
/// practice only analysis that does not end spends it. Where the budget cuts is the count of the
/// analysis's polls, which does not depend on the host's speed or load; as for an invariant's work
/// bound ([`crate::invariant`], "The work bound"), that count is not shown to be a function of the
/// question alone. A cell it cuts is `unknown` (kink-campaign `ExecutionFailureKind::AnalysisBound`),
/// never a kill and never an agreement. Not calibrated against kore.k's leaves: an honest analysis
/// past it would make its cell `unknown`, never a wrong verdict.
pub const ANALYSIS_POLLS: u64 = 10_000_000;

/// What ended a post-run analysis made under an [`AnalysisScope`] before its answer.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum AnalysisCut {
    /// Its work bound, [`ANALYSIS_POLLS`]: a count of polls, independent of the host's speed.
    Work,
    /// The scope's deadline, the deadline of the run it analyses: a wall clock, so a fact of the
    /// host's speed and load, read as a time limit of the run.
    Clock,
}

/// The analysis scope in force on this thread ([`AnalysisScope`]).
struct AnalysisState {
    /// Wall-clock deadline for analyses in this scope.
    deadline: Option<Instant>,
    /// Original wall-clock budget of the enclosing cell, used to bound mark analyses
    /// ([`AnalysisScope::for_mark`]) without inheriting an already-expired run deadline.
    budget: Duration,
    /// Shared wall-clock deadline across all marks judged in the enclosing cell, lazily armed on
    /// the first [`AnalysisScope::for_mark`] call so mark analyses cannot overrun the cell's
    /// `time_ms` budget unboundedly.
    mark_deadline: Option<Instant>,
    /// Whether this scope belongs to mark analysis ([`AnalysisScope::for_mark`]).
    is_mark: bool,
    cut: Option<AnalysisCut>,
    cut_phase: Option<&'static str>,
}

thread_local! {
    static ANALYSIS: RefCell<Option<AnalysisState>> = const { RefCell::new(None) };
}

/// A scope in which every post-run analysis kink makes of a run ([`bounded_analysis`]: the
/// leaves' and the marks' feasibility here, kink-campaign's judgements of a run and of a pair's
/// ends) is bounded by `deadline` and by [`ANALYSIS_POLLS`], and records what cut it. kink-campaign
/// opens one for each mutant cell, with the deadline of the mutant's run (its start plus the time
/// budget), so a cell's run and the analysis of its ends together end by that deadline. Outside a
/// scope every analysis runs as before, unbounded (a baseline's).
///
/// The scope reads nothing an analysis answers once one was cut: an analysis a stop ended can
/// give an answer that is not the analysis's (a stop a site dismisses, a leaf whose admission
/// was stopped read as `Unknown`), so the caller replaces the cell's evidence by the cut
/// ([`Self::finish`]), whatever the analyses returned. Dropped, the scope restores the one before.
#[must_use = "a scope's cut decides the cell"]
pub struct AnalysisScope {
    outer: Option<AnalysisState>,
}

impl AnalysisScope {
    /// Opens a scope of `deadline` on this thread, nested in the one in force, if any.
    pub fn begin(deadline: Instant) -> Self {
        let budget = deadline.saturating_duration_since(Instant::now());
        Self::begin_with_budget(deadline, budget)
    }

    /// Opens a scope of `deadline` on this thread with explicit wall-clock `budget` (used to arm
    /// the shared mark-analysis deadline in [`Self::for_mark`] without losing time between
    /// computing `deadline` and calling `begin`).
    pub fn begin_with_budget(deadline: Instant, budget: Duration) -> Self {
        Self::open(Some(deadline), budget, false)
    }

    /// The scope of the analysis of one mark of a cell's run (its leaves' feasibility here, its
    /// judgement in kink-campaign), nested in the cell's, when one is in force: bounded by
    /// [`ANALYSIS_POLLS`] per mark and by one shared wall-clock deadline across all marks of the
    /// cell (lazily armed on the first mark as `now + cell_budget`, so marks recorded before the
    /// run timed out can still be judged, while hundreds of marks cannot run unboundedly past
    /// `time_ms`). A cut leaves that mark undecided; a clock cut of a mark's deciding judgement
    /// also ends the cell as a timeout ([`Self::finish_mark`]). `None` outside a cell's scope,
    /// where nothing is bounded (a baseline's run).
    #[must_use]
    pub fn for_mark() -> Option<Self> {
        let mark = ANALYSIS.with(|current| {
            let mut borrow = current.borrow_mut();
            let state = borrow.as_mut()?;
            let deadline = *state
                .mark_deadline
                .get_or_insert_with(|| Instant::now() + state.budget);
            Some((deadline, state.budget))
        });
        mark.map(|(deadline, budget)| Self::open(Some(deadline), budget, true))
    }

    fn open(deadline: Option<Instant>, budget: Duration, is_mark: bool) -> Self {
        let outer = ANALYSIS.with(|current| {
            current.borrow_mut().replace(AnalysisState {
                deadline,
                budget,
                mark_deadline: if is_mark { deadline } else { None },
                is_mark,
                cut: None,
                cut_phase: None,
            })
        });
        Self { outer }
    }

    /// What cut an analysis of the scope so far: the clock where both did.
    #[must_use]
    pub fn cut(&self) -> Option<AnalysisCut> {
        ANALYSIS.with(|current| current.borrow().as_ref().and_then(|state| state.cut))
    }

    /// Coarse backend phase active when a clock cut fired inside this scope, if known.
    #[must_use]
    pub fn cut_phase(&self) -> Option<&'static str> {
        ANALYSIS.with(|current| current.borrow().as_ref().and_then(|state| state.cut_phase))
    }

    /// Closes the scope, giving what cut an analysis of it ([`Self::cut`]).
    #[must_use]
    pub fn finish(self) -> Option<AnalysisCut> {
        self.cut()
    }

    /// Closes a mark's scope ([`Self::for_mark`]) whose judgement decides the mark, giving what
    /// cut an analysis of it, as [`Self::finish`] does. A clock cut is also recorded, with its
    /// phase, on the scope the mark's was nested in, the cell's: a mark the clock cut is
    /// undecided for want of time, not for want of a difference, so the cell ends as one its
    /// clock stopped ([`AnalysisCut::Clock`]), and no verdict of the cell rests on how far the
    /// marks' analyses got before the deadline. A work cut stays the mark's: the work bound
    /// counts polls, so it cuts the same analysis wherever it runs.
    ///
    /// The marks' deadline is shared by every request of the cell and by the judgement after
    /// them, armed at the first mark: a mark reached after it has passed is cut at once
    /// ([`bounded_analysis`]), and so ends the cell as a timeout too.
    #[must_use]
    pub fn finish_mark(self) -> Option<AnalysisCut> {
        let cut = self.cut();
        let phase = self.cut_phase();
        drop(self);
        if cut == Some(AnalysisCut::Clock) {
            ANALYSIS.with(|current| {
                if let Some(state) = current.borrow_mut().as_mut() {
                    state.cut = state.cut.max(cut);
                    if let Some(phase) = phase {
                        state.cut_phase.get_or_insert(phase);
                    }
                }
            });
        }
        cut
    }
}

impl Drop for AnalysisScope {
    fn drop(&mut self) {
        let outer = self.outer.take();
        ANALYSIS.with(|current| *current.borrow_mut() = outer);
    }
}

/// Whether an [`AnalysisScope`] is in force on this thread, so that [`bounded_analysis`] bounds.
#[must_use]
pub fn analysis_bounded() -> bool {
    ANALYSIS.with(|current| current.borrow().is_some())
}

/// `work`, a post-run analysis of a run, bounded by the [`AnalysisScope`] in force: its request
/// token is cancelled at the scope's deadline (by a watchdog thread, as a run's is, and at once
/// where the deadline has passed) and by the outside handle ([`cancelling`]), and it runs under a
/// budget of [`ANALYSIS_POLLS`] polls. What cut it is recorded in the scope; its value is
/// returned whatever it is, and a caller reads the cut, not the value ([`AnalysisScope`]).
/// Outside a scope it is `work`.
pub fn bounded_analysis<R>(work: impl FnOnce() -> R) -> R {
    let Some((deadline, is_mark)) =
        ANALYSIS.with(|current| current.borrow().as_ref().map(|s| (s.deadline, s.is_mark)))
    else {
        return work();
    };
    let token = CancellationToken::new();
    let fired = Arc::new(AtomicBool::new(false));
    let remaining = deadline.map(|deadline| deadline.saturating_duration_since(Instant::now()));
    if remaining.is_some_and(|remaining| remaining.is_zero()) {
        fired.store(true, Ordering::Release);
        token.cancel();
    }
    let outside = CANCEL.with(|current| current.borrow().clone());
    let linked = outside.as_ref().map(|handle| handle.link(&token));
    let clock = Arc::new(Clock::default());
    let watchdog = remaining.map(|remaining| {
        let token = token.clone();
        let fired = Arc::clone(&fired);
        let clock = Arc::clone(&clock);
        thread::spawn(move || {
            if clock.expires(remaining) {
                fired.store(true, Ordering::Release);
                token.cancel();
            }
        })
    });
    struct Finish(Arc<Clock>);
    impl Drop for Finish {
        fn drop(&mut self) {
            self.0.finish();
        }
    }
    let finish = Finish(clock);
    let (value, record) = token.scope(|| {
        let run = || {
            with_poll_budget(
                analysis_polls(),
                StepTimeoutMode::Manual(Duration::ZERO),
                || {
                    #[cfg(test)]
                    spin_analysis();
                    work()
                },
            )
        };
        if is_mark {
            in_phase(StopPhase::MarkAnalysis, run)
        } else {
            run()
        }
    });
    drop(finish);
    if let Some(watchdog) = watchdog {
        watchdog.join().expect("watchdog thread does not panic");
    }
    drop(linked);
    let cut = if fired.load(Ordering::Acquire) {
        Some(AnalysisCut::Clock)
    } else if record.budget_exhausted {
        Some(AnalysisCut::Work)
    } else {
        None
    };
    if let Some(cut) = cut {
        let phase = (cut == AnalysisCut::Clock).then(|| {
            token
                .stop_phase()
                .map(StopPhase::as_str)
                .or_else(|| is_mark.then_some(StopPhase::MarkAnalysis.as_str()))
        });
        ANALYSIS.with(|current| {
            if let Some(state) = current.borrow_mut().as_mut() {
                state.cut = state.cut.max(Some(cut));
                if let Some(Some(phase)) = phase {
                    state.cut_phase.get_or_insert(phase);
                }
            }
        });
    }
    value
}

#[cfg(test)]
thread_local! {
    static SPIN_ANALYSES: Cell<bool> = const { Cell::new(false) };
    static WORK_BOUND: Cell<u64> = const { Cell::new(ANALYSIS_POLLS) };
}

/// The work bound of an analysis on this thread: [`ANALYSIS_POLLS`], which a test may lift
/// ([`lift_work_bound`]).
fn analysis_polls() -> u64 {
    #[cfg(test)]
    return WORK_BOUND.with(Cell::get);
    #[cfg(not(test))]
    ANALYSIS_POLLS
}

/// A test's switch: while on, the analyses of this thread have no work bound, so that only a
/// deadline cuts them. Without it, a spin on a fast host can spend [`ANALYSIS_POLLS`] polls
/// before a short deadline passes, and which bound cuts it would be a race.
#[cfg(test)]
pub(crate) fn lift_work_bound(on: bool) {
    WORK_BOUND.with(|bound| bound.set(if on { u64::MAX } else { ANALYSIS_POLLS }));
}

/// A test's switch: while on, every analysis [`bounded_analysis`] bounds on this thread first
/// polls k-rust's interruption point until a stop is raised, as analysis that does not end does
/// (a simplification without a normal form): only the scope's deadline or work bound ends it.
#[cfg(test)]
pub(crate) fn spin_analyses(on: bool) {
    SPIN_ANALYSES.with(|spin| spin.set(on));
}

#[cfg(test)]
fn spin_analysis() {
    if SPIN_ANALYSES.with(Cell::get) {
        while k_rust_backend::stop::check()
            .map_err(k_rust_backend::stop::Stop::into_cause)
            .is_ok()
        {}
    }
}

/// `work`, with the time it takes not counted against the time bound of the run this thread
/// executes, whose watchdog does not fire while it runs: work a reader of the run does at its
/// points (an invariant's evaluation, kink-flow's evidence) that is not the run's own. Outside a
/// watched run, or on a thread other than the run's, it is `work`. Work off the clock must be
/// bounded by its own bounds, never by the run's watchdog, which waits while it runs (an
/// invariant's evaluation by its work bound, [`crate::invariant`], "The work bound"); a
/// cancellation that came before it began still stops it.
pub fn off_the_clock<R>(work: impl FnOnce() -> R) -> R {
    struct Resume(Arc<Clock>);
    impl Drop for Resume {
        fn drop(&mut self) {
            let mut state = self.0.lock();
            state.off -= 1;
            if state.off == 0
                && let Some(since) = state.since.take()
            {
                state.credited += since.elapsed();
            }
            drop(state);
            self.0.changed.notify_all();
        }
    }
    let Some(clock) = CLOCK.with(|clock| clock.borrow().clone()) else {
        return work();
    };
    {
        let mut state = clock.lock();
        if state.off == 0 {
            state.since = Some(Instant::now());
        }
        state.off += 1;
    }
    let _resume = Resume(clock);
    work()
}

fn execute_with_watchdog(
    backend: &mut Backend,
    start: RunStart<'_>,
    budget: ExecutionBudget,
    requested: Requested<'_>,
    reading_mode: ReadingModeArg,
    execute: impl FnOnce(&mut Backend, ExecuteRequest) -> Result<KoreExecutionResult, BackendError>,
) -> Result<(KoreExecutionResult, bool, Option<&'static str>), ExecutionAdapterFailure> {
    // The request starts at the start this side's definition admits, and passes the readings its
    // content rests on, which k-rust takes at the start and records on every leaf after it
    // ([`RunStart::admitted`], [`start_reading_args`]).
    let (state, start_readings) = with_definition(backend, |definition| {
        start
            .admitted(definition, reading_mode)
            .map_err(|error| ExecutionAdapterFailure::InvalidState(error.to_string()))
    })?;
    let start_readings = start_reading_args(&start_readings);
    let token = CancellationToken::new();
    let fired = Arc::new(AtomicBool::new(false));
    // A zero budget has already expired; do not race the solver's entry poll against
    // scheduling the watchdog thread.
    if budget.time.is_zero() {
        fired.store(true, Ordering::Release);
        token.cancel();
    }
    // The outside stop of this thread's runs, if any ([`cancelling`]): it holds the run's token
    // while the run is in flight.
    let outside = CANCEL.with(|current| current.borrow().clone());
    let linked = outside.as_ref().map(|handle| handle.link(&token));
    let clock = Arc::new(Clock::default());
    let watchdog = {
        let token = token.clone();
        let fired = Arc::clone(&fired);
        let clock = Arc::clone(&clock);
        thread::spawn(move || {
            if clock.expires(budget.time) {
                fired.store(true, Ordering::Release);
                token.cancel();
            }
        })
    };
    // This thread's run is watched by `clock` until it returns, or unwinds.
    struct Watched {
        clock: Arc<Clock>,
        outer: Option<Arc<Clock>>,
    }
    impl Drop for Watched {
        fn drop(&mut self) {
            CLOCK.with(|current| *current.borrow_mut() = self.outer.take());
            self.clock.finish();
        }
    }
    let watched = Watched {
        outer: CLOCK.with(|current| current.replace(Some(Arc::clone(&clock)))),
        clock,
    };
    let outcome = token.scope(|| {
        execute(
            backend,
            request(state, budget, requested, reading_mode, start_readings),
        )
    });
    // Stop the watchdog, then read whether it fired before the run ended.
    drop(watched);
    watchdog.join().expect("watchdog thread does not panic");
    // A run stopped from outside, or one the handle was cancelled during, is no answer, and no
    // time limit even where the watchdog fired too ([`ExecutionAdapterFailure::Cancelled`]).
    drop(linked);
    if outside.as_ref().is_some_and(CancelHandle::is_cancelled) {
        return Err(ExecutionAdapterFailure::Cancelled);
    }
    let modality = requested.run.modality;
    let (result, timed_out) = settle(outcome, fired.load(Ordering::Acquire), modality)?;
    assert_eq!(result.modality, modality.output());
    let timeout_phase = timed_out
        .then(|| token.stop_phase().map(StopPhase::as_str))
        .flatten();
    Ok((result, timed_out, timeout_phase))
}

/// The start a run of `state` on `definition` begins at in reading mode `mode`, where `state` is
/// an application of the definition's top cell initializer (its `topCellInitializer`
/// attribute), as kink-corpus assembles every program's start: the admitted start
/// (k-rust `KompiledStart::admit`), the constructor pattern the initializers' equations give,
/// with the positions whose content rests on a reading. `None` for every other state (a KORE
/// state a case gives, a state a run reached), which no initializer's equation names, and for
/// a definition with no top cell initializer, whose start is run as given.
///
/// Each side of a comparison admits its start against its own definition, since the unfolding
/// reads that definition's equations: a mutant whose edits reach none of them admits the
/// baseline's start, with the same readings, and one whose edits reach one (a nullary function
/// a cell's initial content applies) starts where its own equations say. The start holds no
/// domain value of the hookless sort `KConfigVar`, so no run compares its keys, and no run reads
/// kk:t440-hookless-token-dv's point there.
///
/// Where the constructor start cannot be built, admission decides by `mode` as its docs direct:
/// in default mode, kink's ([`READING_MODE`]), the start is the application, whose evaluation
/// the run reads and records, with no content reading; in strict mode it is refused, and the run with it
/// ([`ExecutionAdapterFailure::InvalidState`], with the refusal's reason).
///
/// # Errors
///
/// Admission's refusal: a variable an initializer looks up that `state` does not bind, or, in
/// a mode that does not read the evaluation, a start that cannot be built.
///
/// The readings `start` rests on ([`RunStart::readings`], those its assembly took) are the
/// assembled start's own (k-rust `KompiledStart::content_readings`), which its admission keeps:
/// the admission is that start written otherwise, so it rests on them as the start does.
pub fn admitted_start(
    definition: &k_rust_backend::definition::BackendDefinition,
    start: RunStart<'_>,
    mode: ReadingModeArg,
) -> Result<Option<k_rust::kompile::AdmittedStart>, k_rust::kompile::ConfigurationError> {
    let Pattern::Application { symbol, .. } = start.state else {
        return Ok(None);
    };
    if definition.top_cell_initializer() != Some(symbol.name.as_str()) {
        return Ok(None);
    }
    k_rust::kompile::KompiledStart {
        pattern: start.state.clone(),
        content_readings: start.readings.to_vec(),
    }
    .admit(definition, mode.into())
    .map(Some)
}

/// The state a run or a search begins at and the readings it rests on as a whole, the readings
/// it is the state it is only under: those the parses that assembled it took and those of the
/// macro rules its expansion instantiated (k-rust `KompiledStart::content_readings`, at its
/// root; kink-corpus `InputAssembler::assemble`, a test's `start_readings`). A state no parse
/// gave (a state a run reached, a KORE state a case gives) rests on none, and converts from its
/// pattern ([`From<&Pattern>`]). A test's start converts from its pattern too, so a caller that
/// runs a test passes [`Self::new`] with the test's readings: a start run without them is run
/// under readings it records nowhere.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RunStart<'a> {
    pub state: &'a Pattern,
    pub readings: &'a [k_rust::kompile::ContentReading],
}

impl<'a> RunStart<'a> {
    /// `state`, resting on `readings`.
    #[must_use]
    pub const fn new(state: &'a Pattern, readings: &'a [k_rust::kompile::ContentReading]) -> Self {
        Self { state, readings }
    }

    /// The start a run of this state sends on `definition` in reading mode `mode`, and the
    /// readings it passes ([`start_reading_args`]): an initializer application's admission with
    /// its readings ([`admitted_start`]); every other state as given, with the readings it rests
    /// on, since it is the state it is only under them however the definition reads it.
    ///
    /// # Errors
    ///
    /// [`admitted_start`]'s.
    pub fn admitted(
        self,
        definition: &k_rust_backend::definition::BackendDefinition,
        mode: ReadingModeArg,
    ) -> Result<(Pattern, Vec<k_rust::kompile::ContentReading>), k_rust::kompile::ConfigurationError>
    {
        Ok(match admitted_start(definition, self, mode)? {
            Some(start) => (start.pattern, start.content_readings),
            None => (self.state.clone(), self.readings.to_vec()),
        })
    }
}

impl<'a> From<&'a Pattern> for RunStart<'a> {
    fn from(state: &'a Pattern) -> Self {
        Self::new(state, &[])
    }
}

/// The readings an admitted start's content rests on ([`admitted_start`],
/// `AdmittedStart::content_readings`), as a leaf lists them: sorted, each once.
#[must_use]
pub fn start_readings(content: &[k_rust::kompile::ContentReading]) -> Vec<ReadingOutput> {
    let mut readings = content
        .iter()
        .map(|reading| ReadingOutput {
            parameter: reading.parameter.to_owned(),
            reading: reading.reading.to_owned(),
        })
        .collect::<Vec<_>>();
    readings.sort();
    readings.dedup();
    readings
}

/// The readings an admitted start's content rests on, as a request passes them (wire
/// `startReadings`, [`ExecuteRequest::start_readings`], and kink-flow's pattern searches,
/// `SearchPatternRequest::start_readings`): the pairs k-rust's admission gives, unchanged.
/// k-rust takes each at the start: in default mode, kink's ([`READING_MODE`]), every initial
/// state and every leaf after it records it, each mark's leaf included, and a search records it
/// on every state it reports and on its own list, whether or not its path reads the position, so
/// every answer the run or the search gives rests on its start; in strict mode either stops
/// there, taking no reading of it.
#[must_use]
pub fn start_reading_args(content: &[k_rust::kompile::ContentReading]) -> Vec<StartReadingArg> {
    content
        .iter()
        .map(|reading| StartReadingArg {
            parameter: reading.parameter.to_owned(),
            reading: reading.reading.to_owned(),
        })
        .collect()
}

/// How a run ended (re-pin finding A-04/A-05, answers section 2.3): a timeout exactly when kink's
/// watchdog `fired`, or k-rust answers an error whose stop cause is `Cancelled` (every request
/// sets `cancelled_result: error`, so this is how k-rust answers a cancellation, and the
/// portable build answers a token already cancelled at entry that way, section_2_2_summary
/// (5)), or an `Ok` result with a `Cancelled` leaf (which the request excludes; the adapter then
/// refuses the leaf, [`HaltClass::admitted_by`]). A timed-out run publishes no completed state:
/// after an error it has no leaves, and its leaves are never read. A refusal of the run's stop
/// condition (k-rust `StopConditionRefused`) is [`ExecutionAdapterFailure::StopCondition`], and
/// a refusal of the run's watch at a sentence k-rust does not decide (k-rust `UndecidedText`)
/// is [`ExecutionAdapterFailure::UndecidedText`]. Every other error, a stack or deadline stop
/// included, is an infrastructure failure, never a timeout.
fn settle(
    outcome: Result<KoreExecutionResult, BackendError>,
    fired: bool,
    modality: ResultModality,
) -> Result<(KoreExecutionResult, bool), ExecutionAdapterFailure> {
    match outcome {
        Ok(result) => {
            let cancelled = result
                .leaves
                .iter()
                .any(|leaf| leaf.reason == HaltReasonOutput::Cancelled);
            Ok((result, fired || cancelled))
        }
        Err(error) if fired || matches!(error.stop_cause(), Some(StopCause::Cancelled)) => Ok((
            KoreExecutionResult {
                modality: modality.output(),
                leaves: Vec::new(),
                effects: Vec::new(),
                discarded: Vec::new(),
                coverage: None,
                work: 0,
                expanded: 0,
                polls: 0,
                stack_stops: 0,
                // A timed-out run publishes nothing (k-rust 58720d2e5 added these lists,
                // KINK-19/1, KINK-17/1, KINK-18/2); its leaves are never read.
                smt_unknowns: 0,
                implementation_chosen_values: Vec::new(),
                contradicted_claims: Vec::new(),
                allowance_refusals: Vec::new(),
                unsupported_hooks: Vec::new(),
                short_circuit_readings: Vec::new(),
                passed_stops: Vec::new(),
                state_matches: None,
                extra_state_matches: Vec::new(),
                // The marks a probe was told of are its own (k-rust `Probe::latched`).
                marks: Vec::new(),
            },
            true,
        )),
        Err(error) if error.kind() == Some(BackendErrorKind::StopConditionRefused) => {
            Err(ExecutionAdapterFailure::StopCondition(error.to_string()))
        }
        Err(error) => match error.kind() {
            Some(BackendErrorKind::UndecidedText {
                ticket,
                open_definedness,
            }) => Err(ExecutionAdapterFailure::UndecidedText {
                ticket,
                open_definedness,
                message: error.to_string(),
            }),
            _ => Err(ExecutionAdapterFailure::Backend(error.to_string())),
        },
    }
}

/// The `UNIQUE_ID`s of the definition's rewrite rules and function equations whose `requires`
/// is not empty: the axioms whose guard outcomes a run that collects them names
/// ([`ResultRun::guards`]). Simplifications, ceil and predicate equations are no sentence of the
/// definition's runs in coverage's sense, so they are not named.
pub(crate) fn guarded_unique_ids(
    definition: &k_rust_backend::definition::BackendDefinition,
) -> BTreeSet<String> {
    let rewrites = definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .map(|rule| rule.rule.as_ref());
    let equations = definition
        .function_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .map(|rule| rule.as_ref());
    rewrites
        .chain(equations)
        .filter(|rule| !rule.requires.is_empty())
        .map(|rule| rule.attributes.unique_id.clone())
        .collect()
}

/// The `UNIQUE_ID`s of the definition's rewrite rules: the ids [`RunCoverage::applied_rewrites`]
/// keeps.
fn rewrite_unique_ids(
    definition: &k_rust_backend::definition::BackendDefinition,
) -> BTreeSet<String> {
    definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .map(|rule| rule.rule.attributes.unique_id.clone())
        .collect()
}

/// Mirror the ambiguity checks of k-rust's observation allow-list before a run, so a
/// rejected observation filter is reported as a step failure rather than a backend error.
fn rewrite_ids(
    definition: &k_rust_backend::definition::BackendDefinition,
) -> Result<Vec<String>, StepRunFailure> {
    let mut available = BTreeMap::<(String, Option<usize>), usize>::new();
    let mut identities = BTreeMap::<&str, usize>::new();
    for axiom in definition.classified_axioms() {
        *identities
            .entry(axiom.attributes().unique_id.as_str())
            .or_default() += 1;
    }
    let mut selected = BTreeSet::new();
    for priorities in definition.rewrite_theory().values() {
        for rules in priorities.values() {
            for rule in rules {
                let id = &rule.rule.attributes.unique_id;
                selected.insert(id.clone());
                *available
                    .entry((id.clone(), rule.rule.lhs_alternative))
                    .or_default() += 1;
            }
        }
    }
    for theory in [
        definition.function_theory(),
        definition.simplification_theory(),
        definition.ceil_theory(),
    ] {
        for priorities in theory.values() {
            for rules in priorities.values() {
                for rule in rules {
                    *available
                        .entry((rule.attributes.unique_id.clone(), rule.lhs_alternative))
                        .or_default() += 1;
                }
            }
        }
    }
    for id in &selected {
        if available
            .iter()
            .any(|((available_id, _), count)| available_id == id && *count > 1)
            || identities.get(id.as_str()).is_some_and(|count| *count > 1)
        {
            return Err(StepRunFailure::AmbiguousRule(id.clone()));
        }
    }
    Ok(selected.into_iter().collect())
}

/// The configuration sequence of `leaf`: the state before each committed rewrite, taken out of
/// its observations (which only this sequence consumes), then the leaf's own state; every
/// reported id must equal its branch entry. Beside it, in the same shape, k-rust's `unwritable`
/// mark of each state: a rewrite's `beforeUnwritable`, the leaf's own mark for the last. A
/// rewrite's `afterUnwritable` marks the next state too: the sequence reads that state as the
/// step's after, so a mark of the step's own after bears on it.
///
/// Nothing else of an event is read: a transition's `after` (the next state is the next
/// rewrite's `before`, or the leaf's state), its `bindings` and `introducedPredicates`, and
/// every evaluation event are dropped unread, so no value with no writing is read from them.
fn step_states(
    leaf: &mut KoreExecutionLeaf,
) -> Result<(Vec<Pattern>, Vec<Option<UnwritableOutput>>), StepRunFailure> {
    let mut reported = Vec::new();
    let mut states = Vec::new();
    let mut marks: Vec<Option<UnwritableOutput>> = Vec::new();
    // The mark of the last rewrite's after, which the next state takes.
    let mut after_mark = None;
    for event in std::mem::take(&mut leaf.observations) {
        match event {
            ObservationEventOutput::Transition {
                id,
                class,
                rule_label: _,
                bindings: _,
                introduced_predicates: _,
                before,
                after: _,
                effects: _,
                before_unwritable,
                after_unwritable,
            } => match class {
                TransitionClassOutput::Rewrite => {
                    reported.push(id);
                    states.push(before);
                    marks.push(before_unwritable.or(after_mark.take()));
                    after_mark = after_unwritable;
                }
                TransitionClassOutput::Remainder | TransitionClassOutput::Claim => {
                    return Err(StepRunFailure::Unobservable);
                }
            },
            ObservationEventOutput::Evaluation { .. }
            | ObservationEventOutput::Uncommitted { .. } => {}
        }
    }
    if leaf
        .branch
        .iter()
        .filter(|id| !id.rule.starts_with("remainder:"))
        .cloned()
        .collect::<Vec<_>>()
        != reported
    {
        return Err(StepRunFailure::Unobservable);
    }
    // The leaf keeps its state as its branch's end; the sequence's last configuration is a copy.
    states.push(leaf.state.clone());
    marks.push(leaf.unwritable.clone().or(after_mark));
    Ok((states, marks))
}

/// Runs `operation` on the definition of `backend`'s default module.
fn with_definition<T>(
    backend: &mut Backend,
    operation: impl FnOnce(
        &k_rust_backend::definition::BackendDefinition,
    ) -> Result<T, ExecutionAdapterFailure>,
) -> Result<T, ExecutionAdapterFailure> {
    backend.with_solver(None, |definition, _| operation(definition))
}

impl From<BackendError> for ExecutionAdapterFailure {
    fn from(value: BackendError) -> Self {
        Self::Backend(value.to_string())
    }
}

/// A stop of the solver operation (cancellation, deadline, exhausted stack or a failed solver
/// prelude) is a backend failure: the adapter returns no execution.
impl From<StopCause> for ExecutionAdapterFailure {
    fn from(value: StopCause) -> Self {
        Self::Backend(value.to_string())
    }
}

/// The host's refusal to map the stack a leaf's feasibility needs is a backend failure, as the
/// facade's own refusal of a request's stack is: it is a fact about the host, never an answer
/// about the leaf, so the adapter returns no execution.
fn host_stack_refused(refused: k_rust_backend::nesting::SegmentRefused) -> ExecutionAdapterFailure {
    ExecutionAdapterFailure::Backend(format!("leaf feasibility: {refused}"))
}

/// The feasibility of `leaf`'s state ([`leaf_feasibility`]), or `Unknown` without a question
/// where k-rust marks the state `unwritable` ([`unwritable_reason`]): its KORE states another
/// value, so an answer of the solver about that KORE is no answer about the state.
fn read_feasibility(
    definition: &k_rust_backend::definition::BackendDefinition,
    solver: &dyn k_rust_backend::smt::SmtSolver,
    inhabitation: &Inhabitation,
    leaf: &KoreExecutionLeaf,
    undecided: &Cell<usize>,
) -> Result<LeafFeasibility, ExecutionAdapterFailure> {
    if leaf.unwritable.is_some() {
        return Ok(LeafFeasibility::Unknown);
    }
    leaf_feasibility(definition, solver, inhabitation, &leaf.state, undecided)
        .map_err(host_stack_refused)
}

#[cfg(test)]
mod tests {
    use super::*;

    // The profile kink names is the solver k-rust consults: `Z3` exactly when k-rust reports a
    // Z3 build. Run under both profiles (the default features and `--no-default-features`).
    #[test]
    fn build_profile_agrees_with_k_rust_solver() {
        assert_eq!(
            SolverProfile::BUILD == SolverProfile::Z3,
            k_rust::backend::z3_version().is_some()
        );
        assert_eq!(
            k_rust::Z3_INFERENCE,
            k_rust::backend::z3_version().is_some()
        );
        #[cfg(feature = "z3")]
        assert_eq!(SolverProfile::BUILD, SolverProfile::Z3);
        #[cfg(not(feature = "z3"))]
        assert_eq!(SolverProfile::BUILD, SolverProfile::NoZ3);
    }

    use k_rust::kore::ast::Symbol;

    /// A leaf's reading is cited by its parameter's catalogue entry and the reading, and a
    /// parameter the registry does not hold is no reading of this build's backend.
    #[test]
    fn a_reading_is_cited_by_its_entry_and_reading() {
        let reading = |parameter: &str, reading: &str| k_rust::backend::ReadingOutput {
            parameter: parameter.to_owned(),
            reading: reading.to_owned(),
        };
        assert_eq!(
            reading_id(&reading("hookless-token-literal", "distinct-elements")),
            Ok("kk:t440-hookless-token-dv#distinct-elements".to_owned())
        );
        assert_eq!(
            reading_id(&reading("start-counter", "initializer-value")),
            Ok("kk:t439-kompiled-start#initializer-value".to_owned())
        );
        assert!(reading_id(&reading("no-such-parameter", "x")).is_err());
    }

    /// C1 (KDEFRUN): a reading is decided exactly where its registry row's choice takes it, its
    /// default or one of a decided policy's picks; a leaf whose path took any other reading is
    /// adapted as an open-point leaf naming the parameter, whatever k-rust's halt, so no comparison
    /// reads its end. A leaf with decided readings, or none, keeps its halt and cause.
    #[test]
    fn a_leaf_with_a_reading_that_is_not_decided_is_open() {
        let reading = |parameter: &str, reading: &str| ReadingOutput {
            parameter: parameter.to_owned(),
            reading: reading.to_owned(),
        };
        // A default, and each pick of a policy.
        assert!(reading_decided(&reading(
            "hookless-token-literal",
            "distinct-elements"
        )));
        assert!(reading_decided(&reading("int-pow-negative", "no-value")));
        assert!(reading_decided(&reading(
            "int-pow-negative",
            "integer-power"
        )));
        assert!(reading_decided(&reading(
            "overload-uncovered-arguments",
            "overload-equal"
        )));
        assert!(reading_decided(&reading(
            "overload-uncovered-arguments",
            "overload-equal-covered-only"
        )));
        // Another reading of a row decided by a policy, and of rows decided by a default, and a
        // parameter the registry does not hold. No reading of an undecided row is pinned here:
        // KCore is deciding every row, and `Choice::admits` takes no reading of one.
        assert!(!reading_decided(&reading("int-pow-negative", "rest")));
        assert!(!reading_decided(&reading(
            "overload-uncovered-arguments",
            "distinct"
        )));
        assert!(!reading_decided(&reading(
            "hookless-token-literal",
            "unconstrained"
        )));
        assert!(!reading_decided(&reading(
            "rule-blocks-with-undefined-result",
            "undefined-rhs-does-not-block"
        )));
        assert!(!reading_decided(&reading("no-such-parameter", "x")));

        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lblunit".into(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let leaf = |readings: Vec<ReadingOutput>| KoreExecutionLeaf {
            state: state.clone(),
            diagnostics: Vec::new(),
            readings,
            picks: Vec::new(),
            candidates: None,
            remainder: None,
            depth: 1,
            reason: HaltReasonOutput::Stuck,
            rule_id: None,
            rule_label: None,
            contradicted_total: None,
            cause: None,
            detail: None,
            trace: Vec::new(),
            branch: Vec::new(),
            effects: Vec::new(),
            observations: Vec::new(),
            stops: None,
            arrivals: None,
            unwritable: None,
        };
        let adapted = |readings| {
            AdaptedLeaf::of(leaf(readings), HaltClass::Stuck, LeafFeasibility::Unknown).unwrap()
        };
        let decided = adapted(vec![reading("int-pow-negative", "no-value")]);
        assert_eq!(decided.halt, HaltClass::Stuck);
        assert_eq!(decided.cause, None);
        assert_eq!(decided.readings, ["kk:t202-int-pow-negative#no-value"]);
        assert_eq!(adapted(Vec::new()).halt, HaltClass::Stuck);
        let open = adapted(vec![
            reading("hookless-token-literal", "distinct-elements"),
            reading("int-pow-negative", "rest"),
        ]);
        assert_eq!(open.halt, HaltClass::Indeterminate);
        assert_eq!(
            open.cause,
            Some(SearchFailureOutput::OpenPoint {
                parameter: Some("int-pow-negative".to_owned()),
                parameters: None,
                points_kind: None,
                rule: None,
                term: None,
                at: None,
            })
        );
        assert_eq!(
            open.readings,
            [
                "kk:t440-hookless-token-dv#distinct-elements",
                "kk:t202-int-pow-negative#rest"
            ]
        );
        assert!(crate::bridge::open_point_leaf(&open));
        // A probe's leaf is no end, and keeps its halt.
        let probe = AdaptedLeaf::of(
            leaf(vec![reading("int-pow-negative", "rest")]),
            HaltClass::ProbeMark,
            LeafFeasibility::Unknown,
        )
        .unwrap();
        assert_eq!(probe.halt, HaltClass::ProbeMark);
    }

    /// A leaf whose path took readings that are not decided of two parameters is open at both:
    /// its cause names the two points under `parameters`, in the registry's row order
    /// (`int-pow-negative`'s row before `hookless-token-literal`'s), whatever the order the leaf
    /// lists them in, and no `parameter`; a leaf of one of them names it alone under `parameter`.
    #[test]
    fn a_leaf_with_readings_not_decided_of_two_parameters_names_both() {
        let reading = |parameter: &str, reading: &str| ReadingOutput {
            parameter: parameter.to_owned(),
            reading: reading.to_owned(),
        };
        let leaf = |readings: Vec<ReadingOutput>| KoreExecutionLeaf {
            state: Pattern::Application {
                symbol: Symbol {
                    name: "Lblunit".into(),
                    sort_parameters: Vec::new(),
                },
                arguments: Vec::new(),
            },
            diagnostics: Vec::new(),
            readings,
            picks: Vec::new(),
            candidates: None,
            remainder: None,
            depth: 1,
            reason: HaltReasonOutput::Stuck,
            rule_id: None,
            rule_label: None,
            contradicted_total: None,
            cause: None,
            detail: None,
            trace: Vec::new(),
            branch: Vec::new(),
            effects: Vec::new(),
            observations: Vec::new(),
            stops: None,
            arrivals: None,
            unwritable: None,
        };
        let adapted = |readings| {
            AdaptedLeaf::of(leaf(readings), HaltClass::Stuck, LeafFeasibility::Unknown).unwrap()
        };
        let both = adapted(vec![
            reading("hookless-token-literal", "unconstrained"),
            reading("int-pow-negative", "rest"),
        ]);
        assert_eq!(both.halt, HaltClass::Indeterminate);
        assert_eq!(
            both.cause,
            Some(SearchFailureOutput::OpenPoint {
                parameter: None,
                parameters: Some(vec![
                    "int-pow-negative".to_owned(),
                    "hookless-token-literal".to_owned()
                ]),
                points_kind: Some(k_rust::backend::OpenPointsKindOutput::Joint),
                rule: None,
                term: None,
                at: None,
            })
        );
        // The contrast: the same leaf with one of the two readings decided names the other alone.
        let one = adapted(vec![
            reading("hookless-token-literal", "distinct-elements"),
            reading("int-pow-negative", "rest"),
        ]);
        assert_eq!(one.halt, HaltClass::Indeterminate);
        assert_eq!(
            one.cause,
            Some(SearchFailureOutput::OpenPoint {
                parameter: Some("int-pow-negative".to_owned()),
                parameters: None,
                points_kind: None,
                rule: None,
                term: None,
                at: None,
            })
        );
    }

    /// A run's watchdog expires once its budget has passed on its clock: the time this thread
    /// spends off it extends the deadline and never fires it, and time on it does.
    #[test]
    fn time_off_a_runs_clock_does_not_expire_its_watchdog() {
        let budget = Duration::from_millis(500);
        let longer = Duration::from_millis(1_000);
        let watch = |clock: &Arc<Clock>| {
            let clock = Arc::clone(clock);
            thread::spawn(move || clock.expires(budget))
        };

        let clock = Arc::new(Clock::default());
        let watchdog = watch(&clock);
        let outer = CLOCK.with(|current| current.replace(Some(Arc::clone(&clock))));
        off_the_clock(|| thread::sleep(longer));
        CLOCK.with(|current| *current.borrow_mut() = outer);
        clock.finish();
        assert!(
            !watchdog.join().unwrap(),
            "time off the clock fired the watchdog"
        );
        assert!(clock.lock().credited >= longer);

        let clock = Arc::new(Clock::default());
        let watchdog = watch(&clock);
        thread::sleep(longer);
        assert!(watchdog.join().unwrap(), "the budget passed on the clock");

        // Outside a watched run, the work is just done.
        assert_eq!(off_the_clock(|| 7), 7);
    }

    /// A post-run analysis under an [`AnalysisScope`]: one that ends is its own value with no
    /// cut; one that does not end (it polls until stopped) is cut by the scope's deadline, within
    /// it, or by its work bound where the deadline is far, and the scope records which, the clock
    /// over the work bound. Outside a scope the analysis is unbounded and records nothing.
    #[test]
    fn an_analysis_under_a_scope_ends_by_its_deadline_or_its_work_bound() {
        struct Spin;
        impl Drop for Spin {
            fn drop(&mut self) {
                spin_analyses(false);
            }
        }
        assert_eq!(bounded_analysis(|| 7), 7);

        let scope = AnalysisScope::begin(Instant::now() + Duration::from_secs(600));
        assert_eq!(bounded_analysis(|| 7), 7);
        assert_eq!(scope.finish(), None);

        let deadline = Duration::from_millis(300);
        let started = Instant::now();
        let scope = AnalysisScope::begin(started + deadline);
        let spin = Spin;
        spin_analyses(true);
        // The deadline alone may cut this one: a fast host spends the work bound in less than
        // the deadline (0.17 s, measured), and the cut would then be the work bound's.
        lift_work_bound(true);
        assert_eq!(bounded_analysis(|| 7), 7);
        let elapsed = started.elapsed();
        assert_eq!(scope.cut(), Some(AnalysisCut::Clock));
        assert!(
            elapsed >= deadline && elapsed < deadline * 20,
            "{elapsed:?}"
        );
        // A later analysis of the scope starts past its deadline and is cut at once: its token is
        // cancelled before it begins, so it waits for no deadline and never reaches the work
        // bound. The time allows for a loaded host's thread start and join, as above.
        let again = Instant::now();
        bounded_analysis(|| ());
        assert!(again.elapsed() < deadline * 20, "{:?}", again.elapsed());
        assert_eq!(scope.finish(), Some(AnalysisCut::Clock));
        lift_work_bound(false);

        let scope = AnalysisScope::begin(Instant::now() + Duration::from_secs(3600));
        bounded_analysis(|| ());
        assert_eq!(scope.cut(), Some(AnalysisCut::Work));
        drop(spin);
        // Nested scopes: the inner one's cut is its own, and the outer one is restored after it.
        let inner = AnalysisScope::begin(Instant::now());
        bounded_analysis(|| ());
        assert_eq!(inner.finish(), Some(AnalysisCut::Clock));
        assert_eq!(scope.finish(), Some(AnalysisCut::Work));
        assert!(ANALYSIS.with(|current| current.borrow().is_none()));

        // `for_mark` shares one wall-clock deadline derived from the enclosing cell's budget: a
        // stalled mark analysis cuts cleanly by clock (recording `mark-analysis`) rather than
        // running unboundedly, and subsequent marks in the same cell inherit the expired deadline.
        struct LiftWorkBound;
        impl Drop for LiftWorkBound {
            fn drop(&mut self) {
                lift_work_bound(false);
            }
        }
        let mark_budget = Duration::from_millis(200);
        let cell =
            AnalysisScope::begin_with_budget(Instant::now() + mark_budget, mark_budget);
        let spin = Spin;
        spin_analyses(true);
        let lift = LiftWorkBound;
        lift_work_bound(true);
        let started = Instant::now();
        let mark_scope = AnalysisScope::for_mark().expect("inside cell scope");
        bounded_analysis(|| ());
        let elapsed = started.elapsed();
        assert_eq!(mark_scope.cut_phase(), Some("mark-analysis"));
        assert_eq!(mark_scope.finish(), Some(AnalysisCut::Clock));
        assert!(
            elapsed >= mark_budget && elapsed < mark_budget * 20,
            "{elapsed:?}"
        );
        // A second mark in the same cell shares the already-expired mark deadline and cuts
        // immediately without waiting another `mark_budget`.
        let second_started = Instant::now();
        let second_mark = AnalysisScope::for_mark().expect("inside cell scope");
        bounded_analysis(|| ());
        assert_eq!(second_mark.finish(), Some(AnalysisCut::Clock));
        assert!(
            second_started.elapsed() < mark_budget,
            "{:?}",
            second_started.elapsed()
        );
        // A mark's deciding judgement the clock cut ends the cell as a timeout: `finish_mark`
        // records the clock cut, with its phase, on the cell's scope.
        let third_mark = AnalysisScope::for_mark().expect("inside cell scope");
        bounded_analysis(|| ());
        assert_eq!(third_mark.finish_mark(), Some(AnalysisCut::Clock));
        assert_eq!(cell.cut_phase(), Some("mark-analysis"));
        drop(lift);
        drop(spin);
        assert_eq!(cell.finish(), Some(AnalysisCut::Clock));
        assert!(ANALYSIS.with(|current| current.borrow().is_none()));

        // A work cut of a mark stays the mark's.
        let cell = AnalysisScope::begin(Instant::now() + Duration::from_secs(3600));
        let spin = Spin;
        spin_analyses(true);
        let mark = AnalysisScope::for_mark().expect("inside cell scope");
        bounded_analysis(|| ());
        assert_eq!(mark.finish_mark(), Some(AnalysisCut::Work));
        drop(spin);
        assert_eq!(cell.finish(), None);
        assert!(ANALYSIS.with(|current| current.borrow().is_none()));
    }

    #[test]
    fn stepped_run_failure_is_reported_as_step_run_failure() {
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lblunit".into(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let before = Pattern::Application {
            symbol: Symbol {
                name: "Lblstart".into(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let id = TransitionIdOutput {
            rule: "rewrite".into(),
            target: "target".into(),
        };
        let event = |class, before| ObservationEventOutput::Transition {
            id: id.clone(),
            class,
            rule_label: None,
            bindings: Vec::new(),
            introduced_predicates: Vec::new(),
            before,
            after: state.clone(),
            effects: Vec::new(),
            before_unwritable: None,
            after_unwritable: None,
        };
        let mut leaf = KoreExecutionLeaf {
            state: state.clone(),
            diagnostics: Vec::new(),
            readings: Vec::new(),
            picks: Vec::new(),
            candidates: None,
            remainder: None,
            depth: 1,
            reason: HaltReasonOutput::Stuck,
            rule_id: None,
            rule_label: None,
            contradicted_total: None,
            cause: None,
            detail: None,
            trace: Vec::new(),
            branch: vec![id.clone()],
            effects: Vec::new(),
            observations: vec![event(TransitionClassOutput::Remainder, state.clone())],
            stops: None,
            arrivals: None,
            unwritable: None,
        };
        assert_eq!(step_states(&mut leaf), Err(StepRunFailure::Unobservable));
        leaf.observations = vec![event(TransitionClassOutput::Rewrite, state.clone())];
        leaf.branch[0].target = "other".into();
        assert_eq!(step_states(&mut leaf), Err(StepRunFailure::Unobservable));
        // A committed rewrite's state before it, then the leaf's state; the observations are
        // taken out of the leaf.
        leaf.branch[0] = id.clone();
        leaf.observations = vec![event(TransitionClassOutput::Rewrite, before.clone())];
        assert_eq!(
            step_states(&mut leaf),
            Ok((vec![before.clone(), state.clone()], vec![None, None]))
        );
        assert!(leaf.observations.is_empty());
        // EXECUNWRIT-2: a rewrite's `beforeUnwritable` marks its before; its `afterUnwritable`
        // the next state, the step's after as the sequence reads it; the leaf's own mark the
        // last. The states are the same KORE either way.
        let mark = UnwritableOutput {
            sort: "SortL{}".to_owned(),
            role: CollectionRoleOutput::Unit,
            entry: "kk:t794-collection-sort-keys".to_owned(),
        };
        let marked = |before_mark: bool, after_mark: bool| {
            let ObservationEventOutput::Transition {
                id,
                class,
                rule_label,
                bindings,
                introduced_predicates,
                before,
                after,
                effects,
                ..
            } = event(TransitionClassOutput::Rewrite, before.clone())
            else {
                unreachable!("a transition")
            };
            ObservationEventOutput::Transition {
                id,
                class,
                rule_label,
                bindings,
                introduced_predicates,
                before,
                after,
                effects,
                before_unwritable: before_mark.then(|| mark.clone()),
                after_unwritable: after_mark.then(|| mark.clone()),
            }
        };
        leaf.observations = vec![marked(true, false)];
        assert_eq!(
            step_states(&mut leaf),
            Ok((
                vec![before.clone(), state.clone()],
                vec![Some(mark.clone()), None]
            ))
        );
        leaf.observations = vec![marked(false, true)];
        assert_eq!(
            step_states(&mut leaf),
            Ok((
                vec![before.clone(), state.clone()],
                vec![None, Some(mark.clone())]
            ))
        );
        leaf.observations = vec![marked(false, false)];
        leaf.unwritable = Some(mark.clone());
        assert_eq!(
            step_states(&mut leaf),
            Ok((vec![before, state], vec![None, Some(mark)]))
        );
    }

    #[test]
    fn every_halt_variant_is_classified_exhaustively() {
        let actual = HaltReasonOutput::ALL.map(HaltClass::from_output);
        // FB45-KINK: `poll-bound` is a class of its own, admitted for a request that sets
        // `max_polls`, as every other reason is.
        assert_eq!(
            HaltClass::from_output(HaltReasonOutput::PollBound),
            HaltClass::PollBound
        );
        assert_eq!(actual.len(), HaltClass::ALL.len());
        for class in HaltClass::ALL {
            assert!(actual.contains(&class), "{class:?}");
        }
    }

    /// The adapter refuses an initial state with a variable of an uninhabited sort before it
    /// executes anything.
    #[test]
    fn uninhabited_initial_variable_is_rejected() {
        use k_rust::backend::BackendOptions;
        use k_rust::kore::ast::{Sort, Variable, VariableKind};
        let mut backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
                sort SortEmpty{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
                symbol Lblwrap{}(SortEmpty{}) : SortS{} [constructor{}()]
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let variable = Variable {
            kind: VariableKind::Element,
            name: "VarE".to_owned(),
            sort: Sort::Application {
                name: "SortEmpty".to_owned(),
                arguments: Vec::new(),
            },
        };
        let state = Pattern::Application {
            symbol: k_rust::kore::ast::Symbol {
                name: "Lblwrap".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: vec![Pattern::Variable(variable.clone())],
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(10),
            max_simplification_iterations: 10,
            max_depth: None,
            max_breadth: None,
        };
        assert_eq!(
            adapter.execute(&mut backend, &state, budget),
            Err(ExecutionAdapterFailure::UninhabitedVariable(variable))
        );
    }

    /// The adapter accepts exactly the backend profile it expects: a no-Z3 adapter rejects a Z3
    /// backend and a Z3 adapter rejects a no-Z3 backend. One build has one backend profile, so
    /// each gate exercises one rejection direction (`cargo test` the Z3-expecting adapter, the
    /// Z3 gate the no-Z3 adapter).
    #[test]
    fn z3_build_rejects_no_z3_profile_and_vice_versa() {
        use k_rust::backend::BackendOptions;
        let build = SolverProfile::BUILD;
        assert_eq!(build == SolverProfile::Z3, cfg!(feature = "z3"));
        let mut backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        assert_eq!(SolverProfile::of(&backend), build);
        let state = Pattern::Application {
            symbol: k_rust::kore::ast::Symbol {
                name: "Lbla".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(10),
            max_simplification_iterations: 10,
            max_depth: None,
            max_breadth: None,
        };
        assert_eq!(
            ExecutionAdapter::new(SolverProfile::NoZ3).profile(),
            SolverProfile::NoZ3
        );
        for profile in [SolverProfile::NoZ3, SolverProfile::Z3] {
            let adapter = ExecutionAdapter::with_profile(profile);
            assert_eq!(adapter.profile(), profile);
            let observed = adapter.execute(&mut backend, &state, budget);
            let unobserved = adapter.execute_unobserved(&mut backend, &state, budget);
            if profile == build {
                let observed = observed.expect("matching profile executes");
                assert_eq!(observed.leaves().len(), 1);
                let unobserved = unobserved.expect("matching profile executes");
                assert!(!unobserved.timed_out);
                assert_eq!(unobserved.leaves.len(), 1);
            } else {
                assert_eq!(
                    observed,
                    Err(ExecutionAdapterFailure::SolverProfileMismatch)
                );
                assert_eq!(
                    unobserved,
                    Err(ExecutionAdapterFailure::SolverProfileMismatch)
                );
            }
        }
    }

    /// VI-03F review minor M1 (routed to VI-06): a fired watchdog makes the unobserved run a
    /// timeout, as it does for `execute` and `execute_steps`, whether the backend then returns
    /// leaves or an error. It is never a complete run.
    #[test]
    fn zero_budget_unobserved_execution_is_timeout() {
        use k_rust::backend::BackendOptions;
        let mut backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lbla".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::ZERO,
            max_simplification_iterations: 10,
            max_depth: None,
            max_breadth: None,
        };
        let unobserved = ExecutionAdapter::with_profile(SolverProfile::BUILD).execute_unobserved(
            &mut backend,
            &state,
            budget,
        );
        // Before the fix (measured): no-Z3 `Ok([one Cancelled leaf])`, Z3 `Ok([])` (the backend's
        // cancellation error mapped to no leaves), both indistinguishable from a complete run.
        let unobserved = unobserved.expect("a timeout is not an adapter failure");
        assert!(unobserved.timed_out, "a fired watchdog is a timeout");
        // Re-pin R0a (finding E-14; answers section_2_2_summary (5)): at 927b9ce6 the no-Z3
        // build kept the cancelled leaf (1 leaf) and Z3 returned the cancellation error. At
        // 501f18b9 both builds return the error for a cancellation seen at the operation's entry,
        // so no leaf is published; the fired watchdog still makes the run a Timeout.
        assert_eq!(
            unobserved.leaves.len(),
            0,
            "a cancellation at entry returns the error in both profiles"
        );
    }

    /// A handle holds the token of each run linked to it while the run is in flight: cancelling
    /// it cancels each, a token linked after it is cancelled at once, and a token unlinked is
    /// cancelled no more.
    #[test]
    fn a_cancel_handle_cancels_the_runs_in_flight_under_it_and_those_after() {
        let handle = CancelHandle::new();
        let (before, during, unlinked) = (
            CancellationToken::new(),
            CancellationToken::new(),
            CancellationToken::new(),
        );
        drop(handle.link(&unlinked));
        let held = handle.link(&during);
        assert!(!during.is_cancelled() && !handle.is_cancelled());
        assert!(handle.cancel(), "the first cancel cancels it");
        assert!(!handle.cancel(), "a second finds it cancelled");
        assert!(during.is_cancelled(), "the run in flight is stopped");
        assert!(!unlinked.is_cancelled(), "a run no longer linked is not");
        drop(held);
        let _after = handle.link(&before);
        assert!(
            before.is_cancelled(),
            "a run starting after the cancel is stopped at its start"
        );
        assert_eq!(handle.lock().live.len(), 1);
    }

    /// A run stopped from outside ([`cancelling`] with a cancelled [`CancelHandle`]) is
    /// [`ExecutionAdapterFailure::Cancelled`], never a timeout, even where its own budget has
    /// expired too; a handle never cancelled changes no run, and outside [`cancelling`] a zero
    /// budget is still a timeout.
    #[test]
    fn a_run_cancelled_from_outside_is_cancelled_never_a_timeout() {
        use k_rust::backend::BackendOptions;
        let mut backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lbla".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = |time| ExecutionBudget {
            time,
            max_simplification_iterations: 10,
            max_depth: None,
            max_breadth: None,
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let mut run = |time| adapter.execute_unobserved(&mut backend, &state, budget(time));
        let plain = run(Duration::from_secs(10)).expect("a complete run");
        assert!(!plain.timed_out);
        let live = CancelHandle::new();
        let unstopped = cancelling(&live, || run(Duration::from_secs(10)));
        assert_eq!(
            unstopped,
            Ok(plain),
            "a handle never cancelled changes no run"
        );
        let cancelled = CancelHandle::new();
        cancelled.cancel();
        for time in [Duration::from_secs(10), Duration::ZERO] {
            assert_eq!(
                cancelling(&cancelled, || run(time)),
                Err(ExecutionAdapterFailure::Cancelled),
                "{time:?}"
            );
        }
        let timeout = run(Duration::ZERO).expect("a timeout is not an adapter failure");
        assert!(
            timeout.timed_out,
            "outside the handle's scope the run is its own"
        );
    }

    /// Re-pin R0b deliverable 3 (findings A-04, A-05; answers section 2.3): a run is a timeout
    /// exactly when the watchdog fired, k-rust answers an error whose stop cause is `Cancelled`,
    /// or an `Ok` result has a `Cancelled` leaf; every other error is an infrastructure failure.
    /// The cancelled-at-entry error is real: a token already cancelled when the request enters
    /// makes the backend answer `Err` with stop cause `Cancelled` in both profiles
    /// (section_2_2_summary (5)), and it is a timeout even when kink's own watchdog did not fire.
    #[test]
    fn timeouts_are_exactly_cancellations() {
        use k_rust::backend::BackendOptions;
        let mut backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lbla".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(10),
            max_simplification_iterations: 10,
            max_depth: None,
            max_breadth: None,
        };
        // An `Err` whose stop cause is `Cancelled`, with the watchdog not fired: Timeout.
        let token = CancellationToken::new();
        token.cancel();
        let cancelled = token.scope(|| {
            backend.execute_kore(request(
                state.clone(),
                budget,
                Requested::unstopped(ResultRun::default()),
                READING_MODE,
                Vec::new(),
            ))
        });
        let error = cancelled
            .as_ref()
            .expect_err("a cancelled entry answers Err");
        assert_eq!(error.stop_cause(), Some(&StopCause::Cancelled));
        let (result, timed_out) =
            settle(cancelled, false, ResultModality::StateSet).expect("a timeout");
        assert!(timed_out && result.leaves.is_empty());
        // An `Err` that is no stop at all (an unknown symbol), the watchdog not fired: an
        // infrastructure failure, never a timeout; with the watchdog fired it is a timeout.
        let unknown = Pattern::Application {
            symbol: Symbol {
                name: "Lblnowhere".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let failed = backend.execute_kore(request(
            unknown.clone(),
            budget,
            Requested::unstopped(ResultRun::default()),
            READING_MODE,
            Vec::new(),
        ));
        let error = failed.as_ref().expect_err("an unknown symbol fails");
        assert_eq!(error.stop_cause(), None);
        assert!(matches!(
            settle(failed, false, ResultModality::StateSet),
            Err(ExecutionAdapterFailure::Backend(_))
        ));
        assert!(
            settle(
                backend.execute_kore(request(
                    unknown,
                    budget,
                    Requested::unstopped(ResultRun::default()),
                    READING_MODE,
                    Vec::new(),
                )),
                true,
                ResultModality::StateSet
            )
            .is_ok_and(|(_, t)| t)
        );
        // An `Ok` result: a timeout exactly when the watchdog fired or a leaf is `Cancelled`.
        let complete = backend
            .execute_kore(request(
                state.clone(),
                budget,
                Requested::unstopped(ResultRun::default()),
                READING_MODE,
                Vec::new(),
            ))
            .unwrap();
        assert!(
            complete
                .leaves
                .iter()
                .all(|leaf| leaf.reason != HaltReasonOutput::Cancelled)
        );
        let state_set = ResultModality::StateSet;
        assert!(!settle(Ok(complete.clone()), false, state_set).unwrap().1);
        assert!(settle(Ok(complete.clone()), true, state_set).unwrap().1);
        let mut cancelled_leaf = complete;
        cancelled_leaf.leaves[0].reason = HaltReasonOutput::Cancelled;
        assert!(
            settle(Ok(cancelled_leaf.clone()), false, state_set)
                .unwrap()
                .1
        );
        // Re-pin L1-1 (finding A-03): the request answers a cancellation with an error, so a
        // `Cancelled` leaf is outside its contract and the adapter refuses it.
        assert_eq!(
            ExecutionAdapter::adapt_result(
                cancelled_leaf,
                true,
                &budget,
                vec![LeafFeasibility::Unknown],
                RecordedRun {
                    short_circuit_readings: true,
                    ground: true,
                },
            ),
            Err(ExecutionAdapterFailure::ContractViolation(
                HaltClass::Cancelled
            ))
        );
    }

    /// Re-pin L1-1: the request kink sends, field by field. Every run collects coverage and
    /// carries no trace, a cancellation answers an error, step timeouts stay off, and the result
    /// run's modality and work budget are the caller's.
    #[test]
    fn the_request_sets_the_lane_1_options() {
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lbla".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(1),
            max_simplification_iterations: 7,
            max_depth: Some(3),
            max_breadth: None,
        };
        for run in [
            ResultRun::default(),
            STEPPED.run,
            ResultRun {
                guards: false,
                bindings: false,
                modality: ResultModality::StateSet,
                max_work: Some(11),
                max_polls: Some(13),
            },
        ] {
            // A stop is sent as the backend's stop rules, before as cut points and after as
            // terminal rules, and changes no other field.
            let stop = StopRules {
                before: vec!["before".to_owned()],
                after: vec!["after".to_owned(), "MAIN.after".to_owned()],
            };
            // A count is sent past the first arrival, and only with a stop rule: a request to
            // the first arrival, or with no rule to arrive at, is the request before counts.
            let three = NonZeroU64::new(3).unwrap();
            for (stop, before, after, count, sent) in [
                (
                    &StopRules::NONE,
                    Vec::new(),
                    Vec::new(),
                    NonZeroU64::MIN,
                    None,
                ),
                (&StopRules::NONE, Vec::new(), Vec::new(), three, None),
                (
                    &stop,
                    stop.before.clone(),
                    stop.after.clone(),
                    NonZeroU64::MIN,
                    None,
                ),
                (
                    &stop,
                    stop.before.clone(),
                    stop.after.clone(),
                    three,
                    Some(three),
                ),
            ] {
                let request = request(
                    state.clone(),
                    budget,
                    Requested {
                        run,
                        stop,
                        count,
                        conditioned: false,
                        probed: false,
                        guards: None,
                        bindings: None,
                        depth: None,
                        matching: None,
                        extra_matching: &[],
                        prune_telemetry: false,
                    },
                    READING_MODE,
                    Vec::new(),
                );
                assert_eq!(request.stop_count, sent);
                assert_eq!(request.reading_mode, ReadingModeArg::Default);
                assert_eq!(request.result_modality, run.modality.output());
                assert_eq!(request.max_work, run.max_work);
                assert_eq!(request.max_polls, run.max_polls);
                assert!(request.collect_coverage);
                assert!(request.collect_committed);
                assert!(!request.trace);
                assert_eq!(request.cancelled_result, CancelledResultOutput::Error);
                assert_eq!(request.step_timeout_ms, None);
                assert!(!request.moving_average_timeout);
                assert_eq!(request.max_depth, Some(3));
                assert_eq!(request.max_simplification_iterations, 7);
                assert!(matches!(request.strategy, ExecutionStrategy::All));
                assert!(!request.stop_at_branch);
                // Without a stop the request selects no stop rule: the request of v2.
                assert_eq!(request.cut_point_rules, before);
                assert_eq!(request.terminal_rules, after);
            }
        }
        assert_eq!(ResultRun::default().modality, ResultModality::StateSet);
        assert_eq!(ResultRun::default().max_work, None);
        assert_eq!(STEPPED.run.modality, ResultModality::PathSet);
        assert_eq!(STEPPED.run.max_work, None);
        assert_eq!(ResultRun::default().max_polls, None);
        assert_eq!(STEPPED.run.max_polls, None);
        assert!(STEPPED.stop.is_none());
    }

    /// A stop is refused on a backend that does not list passed stops, before anything runs: its
    /// empty list would not tell a run that passed a stop rule from one that passed none. A
    /// request without stop rules needs no list. The in-process backend lists them.
    #[test]
    fn a_stop_needs_a_backend_that_lists_passed_stops() {
        use k_rust::backend::BackendOptions;
        let mut backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        let listing = backend.capabilities();
        assert!(listing.passed_stops);
        let unlisting = BackendCapabilities {
            passed_stops: false,
            ..listing
        };
        let stop = StopRules {
            before: Vec::new(),
            after: vec!["next".to_owned()],
        };
        let requested = |stop, count| Requested {
            run: ResultRun::default(),
            stop,
            count: NonZeroU64::new(count).unwrap(),
            conditioned: false,
            probed: false,
            guards: None,
            bindings: None,
            depth: None,
            matching: None,
            extra_matching: &[],
            prune_telemetry: false,
        };
        assert_eq!(stops_listed(requested(&NO_STOP_RULES, 1), listing), Ok(()));
        assert_eq!(stops_listed(requested(&stop, 1), listing), Ok(()));
        assert_eq!(
            stops_listed(requested(&NO_STOP_RULES, 1), unlisting),
            Ok(())
        );
        assert!(matches!(
            stops_listed(requested(&stop, 1), unlisting),
            Err(ExecutionAdapterFailure::Backend(_))
        ));
        // A count past the first arrival needs a backend that counts arrivals, which the
        // in-process backend does; to the first arrival, or without a rule, it needs nothing.
        assert!(listing.stop_count);
        let uncounting = BackendCapabilities {
            stop_count: false,
            ..listing
        };
        assert_eq!(stops_listed(requested(&stop, 3), listing), Ok(()));
        assert_eq!(stops_listed(requested(&stop, 1), uncounting), Ok(()));
        assert_eq!(
            stops_listed(requested(&NO_STOP_RULES, 3), uncounting),
            Ok(())
        );
        assert!(matches!(
            stops_listed(requested(&stop, 3), uncounting),
            Err(ExecutionAdapterFailure::Backend(_))
        ));
        // With a listing backend the stopped run goes ahead.
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lbla".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(10),
            max_simplification_iterations: 10,
            max_depth: None,
            max_breadth: None,
        };
        let adapter = ExecutionAdapter::new(SolverProfile::of(&backend));
        let stopped = adapter
            .execute_result_stopped(&mut backend, &state, budget, ResultRun::default(), &stop)
            .expect("a listing backend runs a stop");
        assert!(stopped.facts().passed_stops.is_empty());
    }

    /// A run that collects guard outcomes is refused on a backend whose guard outcomes are not
    /// order free within a priority group, before anything runs: the equations its function
    /// scans did not try would have no entry, which no case can change. A run that collects none
    /// needs neither capability. The in-process backend has both.
    #[test]
    fn guard_outcomes_need_a_backend_whose_outcomes_are_order_free() {
        use k_rust::backend::BackendOptions;
        let backend = Backend::new(
            r"[]
            module MAIN
                sort SortS{} []
            endmodule []",
            "MAIN",
            BackendOptions::default(),
        )
        .expect("backend");
        let listing = backend.capabilities();
        assert!(listing.coverage_guards && listing.coverage_guards_untried);
        let tried_only = BackendCapabilities {
            coverage_guards_untried: false,
            ..listing
        };
        let guardless = BackendCapabilities {
            coverage_guards: false,
            coverage_guards_untried: false,
            ..listing
        };
        let axioms = BTreeSet::from(["a".to_owned()]);
        let requested = |guards| Requested {
            run: ResultRun::default(),
            stop: &NO_STOP_RULES,
            count: NonZeroU64::MIN,
            conditioned: false,
            probed: false,
            guards,
            bindings: None,
            depth: None,
            matching: None,
            extra_matching: &[],
            prune_telemetry: false,
        };
        assert_eq!(guards_order_free(requested(Some(&axioms)), listing), Ok(()));
        for capabilities in [listing, tried_only, guardless] {
            assert_eq!(guards_order_free(requested(None), capabilities), Ok(()));
        }
        for capabilities in [tried_only, guardless] {
            assert!(matches!(
                guards_order_free(requested(Some(&axioms)), capabilities),
                Err(ExecutionAdapterFailure::Backend(_))
            ));
        }
    }

    /// CF-21: a stop halt is admitted exactly for a request that selected a rule in its
    /// direction, a cut point before and a terminal leaf after; under any other request it is a
    /// contract violation and the adapter publishes no leaf. A cut-point leaf exposes the one step
    /// it stopped before, and one that proposes another number of successors is outside k-rust's
    /// contract. The run's passed stops reach its facts as k-rust lists them.
    #[test]
    fn unrequested_stop_halts_are_contract_violations() {
        let constant = |name: &str| Pattern::Application {
            symbol: Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let candidate = |name: &str| k_rust::backend::ExecutionCandidateOutput {
            state: constant(name),
            unique_id: format!("id-{name}"),
            label: Some(name.to_owned()),
            diagnostics: Vec::new(),
            readings: Vec::new(),
            unwritable: None,
        };
        let leaf = |reason, candidates| KoreExecutionLeaf {
            state: constant("Lblunit"),
            diagnostics: Vec::new(),
            readings: Vec::new(),
            picks: Vec::new(),
            candidates,
            remainder: None,
            depth: 1,
            reason,
            rule_id: None,
            rule_label: None,
            contradicted_total: None,
            cause: None,
            detail: None,
            trace: Vec::new(),
            branch: Vec::new(),
            effects: Vec::new(),
            observations: Vec::new(),
            stops: None,
            arrivals: None,
            unwritable: None,
        };
        let result = |leaf, passed_stops| KoreExecutionResult {
            modality: ResultModalityOutput::StateSet,
            leaves: vec![leaf],
            effects: Vec::new(),
            discarded: Vec::new(),
            coverage: None,
            work: 2,
            expanded: 1,
            polls: 0,
            stack_stops: 0,
            smt_unknowns: 0,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            passed_stops,
            state_matches: None,
            extra_state_matches: Vec::new(),
            marks: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(1),
            max_simplification_iterations: 1,
            max_depth: None,
            max_breadth: None,
        };
        let adapt = |leaf, passed_stops, stop: &StopRules| {
            ExecutionAdapter::adapt(
                result(leaf, passed_stops),
                false,
                &budget,
                Requested {
                    run: ResultRun::default(),
                    stop,
                    count: NonZeroU64::MIN,
                    conditioned: false,
                    probed: false,
                    guards: None,
                    bindings: None,
                    depth: None,
                    matching: None,
                    extra_matching: &[],
                    prune_telemetry: false,
                },
                vec![LeafFeasibility::Syntactic],
                &BTreeSet::new(),
                RecordedRun {
                    short_circuit_readings: true,
                    ground: true,
                },
            )
        };
        let before = StopRules {
            before: vec!["next".to_owned()],
            after: Vec::new(),
        };
        let after = StopRules {
            before: Vec::new(),
            after: vec!["next".to_owned()],
        };
        let cut = || leaf(HaltReasonOutput::CutPoint, Some(vec![candidate("Lblnext")]));
        let terminal = || leaf(HaltReasonOutput::Terminal, None);
        let violation = ExecutionAdapterFailure::ContractViolation;
        for stop in [&StopRules::NONE, &after] {
            assert_eq!(
                adapt(cut(), Vec::new(), stop),
                Err(violation(HaltClass::CutPoint))
            );
        }
        for stop in [&StopRules::NONE, &before] {
            assert_eq!(
                adapt(terminal(), Vec::new(), stop),
                Err(violation(HaltClass::TerminalRule))
            );
        }
        let stopped = adapt(cut(), Vec::new(), &before).expect("a requested cut point");
        assert_eq!(stopped.leaves()[0].halt, HaltClass::CutPoint);
        assert_eq!(
            stopped.leaves()[0].proposal,
            Some(StopProposal {
                successor: constant("Lblnext"),
                rule_id: "id-Lblnext".to_owned(),
                label: Some("Lblnext".to_owned()),
                unwritable: None,
            })
        );
        // EXECUNWRIT: a mark k-rust puts on the proposed successor is carried on the proposal, so
        // no reader takes its KORE for the successor; the leaf's own state stays as it was. A
        // mark on the leaf's state is carried on the leaf, whose feasibility is then `Unknown`
        // whatever was computed of its KORE. The unmarked cut point above carries neither.
        let mark = || UnwritableOutput {
            sort: "SortL{}".to_owned(),
            role: CollectionRoleOutput::Unit,
            entry: "kk:t794-collection-sort-keys".to_owned(),
        };
        assert_eq!(stopped.leaves()[0].unwritable, None);
        assert_eq!(stopped.leaves()[0].feasibility, LeafFeasibility::Syntactic);
        let mut successor_marked = cut();
        if let Some([candidate]) = successor_marked.candidates.as_deref_mut() {
            candidate.unwritable = Some(mark());
        }
        let marked = adapt(successor_marked, Vec::new(), &before).expect("a cut point");
        let proposal = marked.leaves()[0].proposal.as_ref().expect("a proposal");
        assert_eq!(proposal.unwritable, Some(mark()));
        assert!(
            proposal
                .unwritable_successor()
                .is_some_and(|why| why.contains("unwritable: kk:t794-collection-sort-keys"))
        );
        assert_eq!(marked.leaves()[0].unwritable, None);
        assert_eq!(marked.leaves()[0].feasibility, LeafFeasibility::Syntactic);
        let mut state_marked = cut();
        state_marked.unwritable = Some(mark());
        let marked = adapt(state_marked, Vec::new(), &before).expect("a cut point");
        assert_eq!(marked.leaves()[0].unwritable, Some(mark()));
        assert_eq!(marked.leaves()[0].feasibility, LeafFeasibility::Unknown);
        let ended = adapt(terminal(), Vec::new(), &after).expect("a requested terminal leaf");
        assert_eq!(ended.leaves()[0].halt, HaltClass::TerminalRule);
        assert_eq!(ended.leaves()[0].proposal, None);
        for candidates in [
            None,
            Some(Vec::new()),
            Some(vec![candidate("Lbla"), candidate("Lblb")]),
        ] {
            assert_eq!(
                adapt(
                    leaf(HaltReasonOutput::CutPoint, candidates.clone()),
                    Vec::new(),
                    &before
                ),
                Err(violation(HaltClass::CutPoint)),
                "{candidates:?}"
            );
        }
        // A stuck leaf proposes nothing, under a stop as without one.
        for stop in [&StopRules::NONE, &before, &after] {
            let stuck = adapt(leaf(HaltReasonOutput::Stuck, None), Vec::new(), stop).unwrap();
            assert_eq!(stuck.leaves()[0].proposal, None);
            assert!(stuck.facts().passed_stops.is_empty());
        }
        let passed = vec![PassedStopOutput {
            rule: "next".to_owned(),
            depth: 3,
        }];
        let listed = adapt(terminal(), passed.clone(), &after).unwrap();
        assert_eq!(listed.facts().passed_stops, passed);
    }

    /// CF-21, end to end on k-rust: a run that stops before a rule ends at the state its step
    /// leaves, a cut point proposing the step's successor, which the run's coverage applies but
    /// does not commit; a run that stops after it ends at the successor; the bridge reads both as
    /// complete ends, and neither run is excluded. Where the stop rule's step has another
    /// successor, the run stops nothing, lists the rule as passed with the step's depth, and is
    /// excluded (`passed-stop`), in both directions.
    #[test]
    fn requested_stop_leaves_are_complete() {
        use crate::bridge::{BridgeContext, paths_from_execution};
        use crate::exclusion::{DefinitionExclusions, Exclusion};
        use k_rust::backend::BackendOptions;
        use kink_pattern::{CollectionStop, ExecutionTerminalKind, PathStop, SymbolSorts};
        let constructor = |name: &str| {
            format!(
                "symbol Lbl{name}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]"
            )
        };
        let rule = |from: &str, to: &str| {
            format!(
                r#"axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(Lbl{from}{{}}(), \top{{SortS{{}}}}()), Lbl{to}{{}}()) [label{{}}("{from}-{to}"), UNIQUE'Unds'ID{{}}("id-{from}-{to}")]"#
            )
        };
        let source = format!(
            "[]\nmodule MAIN\n    sort SortS{{}} []\n    {}\n    {}\nendmodule []",
            ["a", "b", "c", "x", "y", "z"]
                .map(constructor)
                .join("\n    "),
            [
                rule("a", "b"),
                rule("b", "c"),
                rule("x", "y"),
                rule("x", "z")
            ]
            .join("\n    "),
        );
        let kore = k_rust::kore::parser::parse_definition(&source).expect("KORE");
        let mut backend = Backend::from_definition(kore.clone(), "MAIN", BackendOptions::default())
            .expect("backend");
        let exclusions = {
            let selected = backend.select_definition(None).expect("definition");
            DefinitionExclusions::of(&kore, &selected, &[])
        };
        let sorts = SymbolSorts::from_definition(&kore);
        let context = BridgeContext {
            test_id: "t",
            classify: &|_| ExecutionTerminalKind::Normal,
            sorts: &sorts,
        };
        let constant = |name: &str| Pattern::Application {
            symbol: Symbol {
                name: format!("Lbl{name}"),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(30),
            max_simplification_iterations: 100,
            max_depth: None,
            max_breadth: None,
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let mut run = |start: &str, before: &[&str], after: &[&str]| {
            let stop = StopRules {
                before: before.iter().map(|name| (*name).to_owned()).collect(),
                after: after.iter().map(|name| (*name).to_owned()).collect(),
            };
            adapter
                .execute_result_stopped(
                    &mut backend,
                    &constant(start),
                    budget,
                    ResultRun::default(),
                    &stop,
                )
                .expect("the run is adapted")
        };
        let summary = |execution: &AdaptedExecution| {
            execution
                .leaves()
                .iter()
                .map(|leaf| (leaf.halt, leaf.branch.state.clone(), leaf.branch.depth))
                .collect::<Vec<_>>()
        };
        let ends = |execution: &AdaptedExecution| {
            let bridged = paths_from_execution(execution, &context, &|_| true).expect("bridged");
            assert_eq!(bridged.collection.stop, CollectionStop::SearchExhausted);
            bridged
                .paths
                .into_iter()
                .map(|path| {
                    assert!(path.complete);
                    assert_eq!(path.stop, PathStop::Terminal);
                    path.execution_terminal.expect("terminal").state
                })
                .collect::<Vec<_>>()
        };

        // Without a stop: the run's own end.
        let own = run("a", &[], &[]);
        assert_eq!(summary(&own), [(HaltClass::Stuck, constant("c"), 2)]);
        assert_eq!(exclusions.run_exclusion(&own), None);

        // Before `b-c`: a cut point at `b`, proposing `c` by `b-c`, which is applied and not
        // committed.
        let cut = run("a", &["b-c"], &[]);
        assert_eq!(summary(&cut), [(HaltClass::CutPoint, constant("b"), 1)]);
        let proposal = cut.leaves()[0].proposal.as_ref().expect("a proposal");
        assert_eq!(proposal.successor, constant("c"));
        assert_eq!(proposal.rule_id, "id-b-c");
        assert!(cut.facts().passed_stops.is_empty());
        assert_eq!(exclusions.run_exclusion(&cut), None);
        assert_eq!(ends(&cut), [constant("b")]);
        let coverage = cut.coverage().expect("coverage");
        assert!(coverage.applied.contains("id-b-c"));
        assert!(!coverage.committed.contains("id-b-c"));
        assert!(coverage.committed.contains("id-a-b"));

        // After `b-c`: a terminal leaf at `c`, which the run committed.
        let terminal = run("a", &[], &["b-c"]);
        assert_eq!(
            summary(&terminal),
            [(HaltClass::TerminalRule, constant("c"), 2)]
        );
        assert_eq!(terminal.leaves()[0].proposal, None);
        assert_eq!(exclusions.run_exclusion(&terminal), None);
        assert_eq!(ends(&terminal), [constant("c")]);
        assert!(
            terminal
                .coverage()
                .expect("coverage")
                .committed
                .contains("id-b-c")
        );

        // `x-y` is one of two successors of `x`: no stop, the rule is passed at depth 0, and the
        // run is excluded.
        for (before, after) in [(&["x-y"][..], &[][..]), (&[][..], &["x-y"][..])] {
            let passed = run("x", before, after);
            assert!(
                passed
                    .leaves()
                    .iter()
                    .all(|leaf| leaf.halt == HaltClass::Stuck),
                "{before:?} {after:?}"
            );
            assert_eq!(
                passed.facts().passed_stops,
                [PassedStopOutput {
                    rule: "x-y".to_owned(),
                    depth: 0,
                }]
            );
            assert_eq!(
                exclusions.run_exclusion(&passed),
                Some(Exclusion::PassedStop)
            );
        }

        // Counted, with both steps selected and one table for every request: after the second
        // arrival the run ends at `c`, having committed both steps; before it, at `b`, proposing
        // `c` by `b-c` and having committed `a-b`, whose arrival it took; past the arrivals, the
        // run's own end. Each is one request, whose leaf reports its arrivals.
        let mut tables = DefinitionTables::new();
        let mut counted = |before: &[&str], after: &[&str], count: u64| {
            let stop = StopRules {
                before: before.iter().map(|name| (*name).to_owned()).collect(),
                after: after.iter().map(|name| (*name).to_owned()).collect(),
            };
            adapter
                .execute_result_counted(
                    &mut backend,
                    &mut tables,
                    &constant("a"),
                    budget,
                    ResultRun::default(),
                    &stop,
                    NonZeroU64::new(count).unwrap(),
                    None,
                )
                .expect("the run is adapted")
        };
        let both = ["a-b", "b-c"];
        let second = counted(&[], &both, 2);
        assert_eq!(
            summary(&second),
            [(HaltClass::TerminalRule, constant("c"), 2)]
        );
        assert_eq!(ends(&second), [constant("c")]);
        let committed = &second.coverage().expect("coverage").committed;
        assert!(committed.contains("id-a-b") && committed.contains("id-b-c"));
        let cut = counted(&both, &[], 2);
        assert_eq!(summary(&cut), [(HaltClass::CutPoint, constant("b"), 1)]);
        assert_eq!(
            cut.leaves()[0].proposal.as_ref().map(|p| &p.successor),
            Some(&constant("c"))
        );
        let coverage = cut.coverage().expect("coverage");
        assert!(coverage.committed.contains("id-a-b"));
        assert!(!coverage.committed.contains("id-b-c"));
        assert_eq!(ends(&cut), [constant("b")]);
        for (before, after) in [(&both[..], &[][..]), (&[][..], &both[..])] {
            let past = counted(before, after, 5);
            assert_eq!(summary(&past), [(HaltClass::Stuck, constant("c"), 2)]);
            assert_eq!(ends(&past), [constant("c")]);
        }
    }

    /// A leaf's arrivals at a stop must be ones its request can yield: none reported without a
    /// count; with one, a stop leaf at the count and any other leaf short of it. Otherwise a stop
    /// leaf short of the count would be read as an end its path has not reached.
    #[test]
    fn a_leaf_reports_the_arrivals_its_request_counts() {
        let stop = StopRules {
            before: vec!["r".to_owned()],
            after: Vec::new(),
        };
        let requested = |stop, count| Requested {
            run: ResultRun::default(),
            stop,
            count: NonZeroU64::new(count).unwrap(),
            conditioned: false,
            probed: false,
            guards: None,
            bindings: None,
            depth: None,
            matching: None,
            extra_matching: &[],
            prune_telemetry: false,
        };
        for halt in [HaltClass::CutPoint, HaltClass::Stuck] {
            for request in [requested(&NO_STOP_RULES, 3), requested(&stop, 1)] {
                assert!(request.admits_arrivals(halt, None, None));
                assert!(!request.admits_arrivals(halt, Some(1), None));
                // Arrivals are reported exactly when a condition was asked.
                assert!(!request.admits_arrivals(halt, None, Some(1)));
            }
            assert!(!requested(&stop, 3).admits_arrivals(halt, None, None));
        }
        let conditioned = Requested {
            conditioned: true,
            ..requested(&stop, 3)
        };
        assert!(conditioned.admits_arrivals(HaltClass::StopUndecided, Some(2), Some(5)));
        assert!(!conditioned.admits_arrivals(HaltClass::StopUndecided, Some(3), Some(5)));
        assert!(!conditioned.admits_arrivals(HaltClass::CutPoint, Some(3), None));
        // With a condition the events are reported at the count 1 too.
        let first = Requested {
            conditioned: true,
            ..requested(&stop, 1)
        };
        assert!(first.admits_arrivals(HaltClass::CutPoint, Some(1), Some(4)));
        assert!(first.admits_arrivals(HaltClass::StopUndecided, Some(0), Some(4)));
        assert!(!first.admits_arrivals(HaltClass::CutPoint, None, Some(4)));
        let budget = ExecutionBudget {
            time: Duration::from_secs(1),
            max_simplification_iterations: 1,
            max_depth: None,
            max_breadth: None,
        };
        assert!(conditioned.admits(HaltClass::StopUndecided, &budget));
        assert!(!requested(&stop, 3).admits(HaltClass::StopUndecided, &budget));
        let three = requested(&stop, 3);
        for (halt, admitted) in [
            (HaltClass::CutPoint, [false, false, false, true, false]),
            (HaltClass::TerminalRule, [false, false, false, true, false]),
            (HaltClass::Stuck, [true, true, true, false, false]),
            (HaltClass::DepthBound, [true, true, true, false, false]),
        ] {
            for (stops, admitted) in admitted.into_iter().enumerate() {
                assert_eq!(
                    three.admits_arrivals(halt, Some(stops as u64), None),
                    admitted,
                    "{halt:?} {stops}"
                );
            }
        }
    }

    #[test]
    fn unrequested_depth_bound_is_a_contract_violation() {
        let budget = ExecutionBudget {
            time: Duration::from_secs(1),
            max_simplification_iterations: 1,
            max_depth: None,
            max_breadth: None,
        };
        assert!(!HaltClass::DepthBound.adapter_admits(&budget));
    }

    /// Re-pin R0a (findings E-02, E-05), L1-1: a request without `max_work` (every stepped run,
    /// and a result run without a work budget) never admits a `work-bound` leaf: whatever the
    /// budget and whatever leaves surround it, the adapter answers `ContractViolation` and
    /// publishes no leaf. A request with `max_work` admits it, and the bridge makes its path
    /// incomplete without a real prefix (bridge `halt_stop`; oracles.rs
    /// `work_bound_leaf_never_yields_distinguish`). FB45-KINK: the same of a `poll-bound` leaf and
    /// `max_polls`, and neither bound admits the other's leaf.
    #[test]
    fn work_bound_leaf_is_a_contract_violation_under_every_budget() {
        let state = Pattern::Application {
            symbol: Symbol {
                name: "Lblunit".into(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let leaf = |reason| KoreExecutionLeaf {
            state: state.clone(),
            diagnostics: Vec::new(),
            readings: Vec::new(),
            picks: Vec::new(),
            candidates: None,
            remainder: None,
            depth: 0,
            reason,
            rule_id: None,
            rule_label: None,
            contradicted_total: None,
            cause: None,
            detail: None,
            trace: Vec::new(),
            branch: Vec::new(),
            effects: Vec::new(),
            observations: Vec::new(),
            stops: None,
            arrivals: None,
            unwritable: None,
        };
        let result = |leaves: Vec<KoreExecutionLeaf>| KoreExecutionResult {
            modality: ResultModalityOutput::PathSet,
            leaves,
            effects: Vec::new(),
            discarded: Vec::new(),
            coverage: None,
            work: 1,
            expanded: 0,
            polls: 0,
            stack_stops: 0,
            smt_unknowns: 0,
            implementation_chosen_values: Vec::new(),
            contradicted_claims: Vec::new(),
            allowance_refusals: Vec::new(),
            unsupported_hooks: Vec::new(),
            short_circuit_readings: Vec::new(),
            passed_stops: Vec::new(),
            state_matches: None,
            extra_state_matches: Vec::new(),
            marks: Vec::new(),
        };
        let one = NonZeroUsize::new(1).expect("nonzero");
        for (max_depth, max_breadth) in [
            (None, None),
            (Some(1), None),
            (None, Some(one)),
            (Some(1), Some(one)),
        ] {
            let budget = ExecutionBudget {
                time: Duration::from_secs(1),
                max_simplification_iterations: 1,
                max_depth,
                max_breadth,
            };
            let work = RunBounds::work(Some(1));
            let polls = RunBounds {
                max_work: None,
                max_polls: Some(1),
            };
            for (halt, output, bounds, other) in [
                (
                    HaltClass::WorkBound,
                    HaltReasonOutput::WorkBound,
                    work,
                    polls,
                ),
                (
                    HaltClass::PollBound,
                    HaltReasonOutput::PollBound,
                    polls,
                    work,
                ),
            ] {
                assert!(!halt.adapter_admits(&budget), "{budget:?}");
                assert!(
                    halt.admitted_by(&budget, bounds, &StopRules::NONE),
                    "{budget:?}"
                );
                assert!(
                    !halt.admitted_by(&budget, other, &StopRules::NONE),
                    "{budget:?}"
                );
                for leaves in [
                    vec![leaf(output)],
                    vec![leaf(HaltReasonOutput::Stuck), leaf(output)],
                ] {
                    let feasibility = vec![LeafFeasibility::Syntactic; leaves.len()];
                    for timed_out in [false, true] {
                        assert_eq!(
                            ExecutionAdapter::adapt(
                                result(leaves.clone()),
                                timed_out,
                                &budget,
                                Requested::unstopped(ResultRun::default()),
                                feasibility.clone(),
                                &BTreeSet::new(),
                                RecordedRun {
                                    short_circuit_readings: true,
                                    ground: true,
                                },
                            ),
                            Err(ExecutionAdapterFailure::ContractViolation(halt)),
                            "{budget:?} timed_out={timed_out}"
                        );
                        let admitted = ExecutionAdapter::adapt(
                            result(leaves.clone()),
                            timed_out,
                            &budget,
                            Requested::unstopped(ResultRun {
                                max_work: bounds.max_work,
                                max_polls: bounds.max_polls,
                                ..ResultRun::default()
                            }),
                            feasibility.clone(),
                            &BTreeSet::new(),
                            RecordedRun {
                                short_circuit_readings: true,
                                ground: true,
                            },
                        )
                        .expect("a bound admits its leaf");
                        assert_eq!(admitted.leaves().last().map(|leaf| leaf.halt), Some(halt));
                        assert_eq!(admitted.poll_bound(), halt == HaltClass::PollBound);
                    }
                }
            }
        }
    }

    /// The chain `a -> b -> c` and the choice `x -> y | x -> z`, each rule labelled `from-to`,
    /// as a backend with its KORE.
    fn probe_fixture() -> (Backend, k_rust::kore::ast::Definition) {
        use k_rust::backend::BackendOptions;
        let constructor = |name: &str| {
            format!(
                "symbol Lbl{name}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]"
            )
        };
        let rule = |from: &str, to: &str| {
            format!(
                r#"axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(Lbl{from}{{}}(), \top{{SortS{{}}}}()), Lbl{to}{{}}()) [label{{}}("{from}-{to}"), UNIQUE'Unds'ID{{}}("id-{from}-{to}")]"#
            )
        };
        let source = format!(
            "[]\nmodule MAIN\n    sort SortS{{}} []\n    {}\n    {}\nendmodule []",
            ["a", "b", "c", "x", "y", "z"]
                .map(constructor)
                .join("\n    "),
            [
                rule("a", "b"),
                rule("b", "c"),
                rule("x", "y"),
                rule("x", "z")
            ]
            .join("\n    "),
        );
        let kore = k_rust::kore::parser::parse_definition(&source).expect("KORE");
        let backend = Backend::from_definition(kore.clone(), "MAIN", BackendOptions::default())
            .expect("backend");
        (backend, kore)
    }

    fn constant(name: &str) -> Pattern {
        Pattern::Application {
            symbol: Symbol {
                name: format!("Lbl{name}"),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        }
    }

    /// A probe that answers `answer` at the point whose observed state is `at` and continues
    /// elsewhere, and records what it was asked and told.
    struct Answering {
        at: Option<Pattern>,
        answer: ProbeDecision,
        asked: Vec<(String, StopSide, u64, Pattern)>,
        branched: Vec<u64>,
        ended: Vec<Pattern>,
    }

    impl Answering {
        fn new(at: Option<&str>, answer: ProbeDecision) -> Self {
            Self {
                at: at.map(constant),
                answer,
                asked: Vec::new(),
                branched: Vec::new(),
                ended: Vec::new(),
            }
        }
    }

    impl Probe for Answering {
        fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
            let state = point.configuration();
            self.asked.push((
                point.rule().to_owned(),
                point.side(),
                point.depth(),
                state.clone(),
            ));
            if self.at.as_ref() == Some(&state) {
                self.answer.clone()
            } else {
                ProbeDecision::Continue
            }
        }

        fn branched(&mut self, depth: u64) {
            self.branched.push(depth);
        }

        fn ended(&mut self, leaf: &ProbeLeaf<'_>) {
            self.ended.push(leaf.configuration());
        }
    }

    fn probe_rules(before: &[&str], after: &[&str]) -> ProbeRules {
        ProbeRules {
            before: before.iter().map(|name| (*name).to_owned()).collect(),
            after: after.iter().map(|name| (*name).to_owned()).collect(),
        }
    }

    /// KINK-observation-traces T3a, end to end on k-rust: a request with a probe receives each
    /// of the probe's halts with its observed state and the point and answer that made it
    /// (`AdaptedLeaf::probe`), as the run's only leaf; the bridge reads it as a path the probe
    /// cut, never an end. A probe that always continues, one that selects no rule, and one whose
    /// path splits before any point leave the run as it is without a probe, leaves, coverage,
    /// facts and work alike. The probe composes with stop rules and with a stop condition.
    #[test]
    fn a_probed_request_receives_each_halt_and_its_state() {
        use crate::bridge::{BridgeContext, paths_from_execution};
        use kink_pattern::{CollectionStop, ExecutionTerminalKind, PathStop, SymbolSorts};
        let (mut backend, kore) = probe_fixture();
        let sorts = SymbolSorts::from_definition(&kore);
        let context = BridgeContext {
            test_id: "t",
            classify: &|_| ExecutionTerminalKind::Normal,
            sorts: &sorts,
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(30),
            max_simplification_iterations: 100,
            max_depth: None,
            max_breadth: None,
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let mut tables = DefinitionTables::new();
        let mut run = |start: &str,
                       stop: &StopRules,
                       condition: Option<&mut dyn StopCondition>,
                       probe: Option<RequestProbe<'_>>| {
            adapter
                .execute_result_probed(
                    &mut backend,
                    &mut tables,
                    &constant(start),
                    budget,
                    ResultRun::default(),
                    stop,
                    NonZeroU64::MIN,
                    condition,
                    probe,
                    None,
                )
                .expect("the run is adapted")
        };
        let summary = |execution: &AdaptedExecution| {
            execution
                .leaves()
                .iter()
                .map(|leaf| {
                    (
                        leaf.halt,
                        leaf.branch.state.clone(),
                        leaf.branch.depth,
                        leaf.probe.clone(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let end = |rule: &str, side, reason: Option<&str>| {
            Some(ProbeEnd {
                rule: rule.to_owned(),
                side,
                reason: reason.map(str::to_owned),
                cycle: None,
            })
        };

        // A probe that continues at a before point of `a-b` and an after point of `b-c`: asked
        // at each in path order, told of the end at `c`, and the run is the run without it.
        let plain = run("a", &StopRules::NONE, None, None);
        let mut continuing = Answering::new(None, ProbeDecision::Continue);
        let continued = run(
            "a",
            &StopRules::NONE,
            None,
            Some(RequestProbe {
                rules: probe_rules(&["a-b"], &["b-c"]),
                probe: &mut continuing,
            }),
        );
        assert_eq!(continued, plain);
        assert_eq!(
            continuing.asked,
            [
                ("a-b".to_owned(), StopSide::Before, 0, constant("a")),
                ("b-c".to_owned(), StopSide::After, 2, constant("c")),
            ]
        );
        assert_eq!(continuing.ended, [constant("c")]);
        assert!(continuing.branched.is_empty());

        // `Differs` at the after point of `b-c`: the request ends there, at `c`.
        let mut differing = Answering::new(Some("c"), ProbeDecision::Differs("seen c".to_owned()));
        let differs = run(
            "a",
            &StopRules::NONE,
            None,
            Some(RequestProbe {
                rules: probe_rules(&["a-b"], &["b-c"]),
                probe: &mut differing,
            }),
        );
        assert_eq!(
            summary(&differs),
            [(
                HaltClass::ProbeDifference,
                constant("c"),
                2,
                end("b-c", StopSide::After, Some("seen c")),
            )]
        );
        assert!(differing.ended.is_empty());
        let bridged = paths_from_execution(&differs, &context, &|_| true).expect("bridged");
        let [path] = bridged.paths.as_slice() else {
            panic!("one path");
        };
        assert!(!path.complete);
        assert_eq!(path.stop, PathStop::ResultLimit);
        assert_eq!(path.execution_terminal, None);
        assert_eq!(bridged.collection.stop, CollectionStop::ResultLimit);

        // `Done` at the before point of `a-b`: the path ends at `a`, the probe's own end.
        let mut done = Answering::new(Some("a"), ProbeDecision::Done);
        let finished = run(
            "a",
            &StopRules::NONE,
            None,
            Some(RequestProbe {
                rules: probe_rules(&["a-b"], &[]),
                probe: &mut done,
            }),
        );
        assert_eq!(
            summary(&finished),
            [(
                HaltClass::ProbeDone,
                constant("a"),
                0,
                end("a-b", StopSide::Before, None),
            )]
        );
        let bridged = paths_from_execution(&finished, &context, &|_| true).expect("bridged");
        assert_eq!(bridged.paths[0].stop, PathStop::ResultLimit);
        assert!(!bridged.paths[0].complete);

        // A probe that selects no rule is never asked about a point, and admits no probe halt.
        let mut idle = Answering::new(Some("a"), ProbeDecision::Done);
        let unselected = run(
            "a",
            &StopRules::NONE,
            None,
            Some(RequestProbe {
                rules: ProbeRules::default(),
                probe: &mut idle,
            }),
        );
        assert_eq!(unselected, plain);
        assert!(idle.asked.is_empty());
        assert_eq!(idle.ended, [constant("c")]);

        // A split before any point: told once, asked nothing, the run unchanged.
        let split_plain = run("x", &StopRules::NONE, None, None);
        let mut split = Answering::new(Some("y"), ProbeDecision::Done);
        let splitting = run(
            "x",
            &StopRules::NONE,
            None,
            Some(RequestProbe {
                rules: probe_rules(&[], &["x-y"]),
                probe: &mut split,
            }),
        );
        assert_eq!(splitting, split_plain);
        assert!(split.asked.is_empty());
        assert_eq!(split.branched, [0]);

        // With stop rules and a condition that holds: the probe's `Done` at `b`, before the
        // terminal arrival at `c`, ends the path there; its leaf reports the arrivals it passed
        // (none) and the condition is asked nowhere before it.
        let after_c = StopRules {
            before: Vec::new(),
            after: vec!["b-c".to_owned()],
        };
        let mut asked = 0_u32;
        let mut holds = |_: &StopArrival<'_>| {
            asked += 1;
            StopDecision::Holds
        };
        let mut done_at_b = Answering::new(Some("b"), ProbeDecision::Done);
        let composed = run(
            "a",
            &after_c,
            Some(&mut holds),
            Some(RequestProbe {
                rules: probe_rules(&[], &["a-b"]),
                probe: &mut done_at_b,
            }),
        );
        assert_eq!(
            summary(&composed),
            [(
                HaltClass::ProbeDone,
                constant("b"),
                1,
                end("a-b", StopSide::After, None),
            )]
        );
        assert_eq!(asked, 0);
        // Where the probe continues, the condition's stop ends the path as without the probe.
        let mut holds_again = |_: &StopArrival<'_>| StopDecision::Holds;
        let mut passing = Answering::new(None, ProbeDecision::Continue);
        let stopped = run(
            "a",
            &after_c,
            Some(&mut holds_again),
            Some(RequestProbe {
                rules: probe_rules(&[], &["a-b"]),
                probe: &mut passing,
            }),
        );
        let mut holds_alone = |_: &StopArrival<'_>| StopDecision::Holds;
        assert_eq!(stopped, run("a", &after_c, Some(&mut holds_alone), None));
        assert_eq!(
            summary(&stopped),
            [(HaltClass::TerminalRule, constant("c"), 2, None)]
        );
    }

    /// KINK-observation-traces T3a: a probe's halt is admitted exactly for a request that asked
    /// a probe at some selected rule's points; any other request refuses either as a contract
    /// violation, whatever its stop rules, condition or budgets. Its adaptation pairs the leaf
    /// with the probe's answer and refuses every result k-rust's contract excludes.
    #[test]
    fn a_request_without_a_probe_refuses_its_halts() {
        let stop = StopRules {
            before: vec!["r".to_owned()],
            after: vec!["s".to_owned()],
        };
        let budget = ExecutionBudget {
            time: Duration::from_secs(1),
            max_simplification_iterations: 1,
            max_depth: Some(4),
            max_breadth: NonZeroUsize::new(4),
        };
        let requested = |stop, conditioned, probed| Requested {
            run: ResultRun {
                max_work: Some(9),
                ..ResultRun::default()
            },
            stop,
            count: NonZeroU64::MIN,
            conditioned,
            probed,
            guards: None,
            bindings: None,
            depth: None,
            matching: None,
            extra_matching: &[],
            prune_telemetry: false,
        };
        for halt in [HaltClass::ProbeDifference, HaltClass::ProbeDone] {
            assert!(halt.is_probe());
            assert!(!halt.admitted_by(&budget, RunBounds::work(Some(9)), &stop));
            for stop in [&NO_STOP_RULES, &stop] {
                for conditioned in [false, true] {
                    assert!(!requested(stop, conditioned, false).admits(halt, &budget));
                    assert!(requested(stop, conditioned, true).admits(halt, &budget));
                }
            }
        }
        // A probe admits nothing else that the request without it does not.
        for halt in HaltClass::ALL.into_iter().filter(|halt| !halt.is_probe()) {
            assert!(!halt.is_probe());
            for stop in [&NO_STOP_RULES, &stop] {
                for conditioned in [false, true] {
                    assert_eq!(
                        requested(stop, conditioned, true).admits(halt, &budget),
                        requested(stop, conditioned, false).admits(halt, &budget),
                        "{halt:?}"
                    );
                }
            }
        }

        // A result of a request without a probe that holds a probe's halt is refused.
        let (mut backend, _) = probe_fixture();
        let complete = backend
            .execute_kore(request(
                constant("a"),
                budget,
                Requested::unstopped(ResultRun::default()),
                READING_MODE,
                Vec::new(),
            ))
            .unwrap();
        for (reason, halt) in [
            (
                HaltReasonOutput::ProbeDifference,
                HaltClass::ProbeDifference,
            ),
            (HaltReasonOutput::ProbeDone, HaltClass::ProbeDone),
        ] {
            let mut probed = complete.clone();
            probed.leaves[0].reason = reason;
            assert_eq!(
                ExecutionAdapter::adapt_result(
                    probed,
                    false,
                    &budget,
                    vec![LeafFeasibility::Unknown],
                    RecordedRun {
                        short_circuit_readings: true,
                        ground: true,
                    },
                ),
                Err(ExecutionAdapterFailure::ContractViolation(halt))
            );
        }

        // The pairing of a probed run's leaves with its probe's answers.
        let adapted = |halts: &[(HaltClass, u64)]| AdaptedExecution {
            leaves: halts
                .iter()
                .map(|&(halt, depth)| AdaptedLeaf {
                    halt,
                    branch: AdaptedBranch {
                        identity: Vec::new(),
                        state: constant("a"),
                        depth,
                        trace: Vec::new(),
                    },
                    feasibility: LeafFeasibility::Unknown,
                    cause: None,
                    diagnostics: Vec::new(),
                    candidate_diagnostics: Vec::new(),
                    remainder_diagnostics: Vec::new(),
                    undefined_rule: None,
                    contradicted_total: None,
                    proposal: None,
                    unwritable: None,
                    probe: None,
                    readings: Vec::new(),
                })
                .collect(),
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: ResultModality::StateSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        let answer = |halt, depth| ProbeAnswer {
            halt,
            depth,
            end: ProbeEnd {
                rule: "r".to_owned(),
                side: StopSide::Before,
                reason: (halt == HaltClass::ProbeDifference).then(|| "why".to_owned()),
                cycle: None,
            },
        };
        let (d, n, s) = (
            HaltClass::ProbeDifference,
            HaltClass::ProbeDone,
            HaltClass::Stuck,
        );
        // Leaves (halt and depth), answers, whether they are paired, and a halt.
        type PairingRow<'a> = (&'a [(HaltClass, u64)], Vec<ProbeAnswer>, bool, HaltClass);
        let (accepted, violation) = (true, false);
        // Leaves, answers, whether they are paired, and the halt of the leaf read or refused.
        #[rustfmt::skip]
        let rows: [PairingRow<'_>; 9] = [
            // The answer's leaf, alone, of its halt and depth.
            (&[(d, 3)], vec![answer(d, 3)], accepted, d),
            (&[(n, 0)], vec![answer(n, 0)], accepted, n),
            // No answer and no probe leaf: the probe continued throughout.
            (&[(s, 2)], vec![], accepted, s),
            // A probe leaf the probe did not answer, or of another halt or depth.
            (&[(d, 3)], vec![], violation, d),
            (&[(d, 3)], vec![answer(n, 3)], violation, n),
            (&[(n, 3)], vec![answer(n, 2)], violation, n),
            // An answer whose leaf is missing, or beside another leaf.
            (&[(s, 2)], vec![answer(d, 2)], violation, d),
            (&[(d, 2), (s, 2)], vec![answer(d, 2)], violation, d),
            // Two answers.
            (&[(d, 2)], vec![answer(n, 1), answer(d, 2)], violation, d),
        ];
        for (halts, answers, expected, halt) in rows {
            let id = format!("{halts:?} {answers:?}");
            let mut execution = adapted(halts);
            let attached = attach_probe_ends(&mut execution, answers.clone());
            if expected {
                assert_eq!(attached, Ok(()), "{id}");
                let probes = execution
                    .leaves()
                    .iter()
                    .map(|leaf| leaf.probe.clone())
                    .collect::<Vec<_>>();
                let paired = halts
                    .iter()
                    .map(|&(leaf, _)| leaf.is_probe().then(|| answers[0].end.clone()))
                    .collect::<Vec<_>>();
                assert_eq!(probes, paired, "{id}");
                assert_eq!(execution.leaves()[0].halt, halt, "{id}");
            } else {
                assert_eq!(
                    attached,
                    Err(ExecutionAdapterFailure::ContractViolation(halt)),
                    "{id}"
                );
            }
        }
        // A run the watchdog cancelled before k-rust returned has no leaf, whatever the probe
        // answered before the watchdog fired.
        let mut timed_out = adapted(&[]);
        timed_out.timed_out = true;
        assert_eq!(
            attach_probe_ends(&mut timed_out, vec![answer(d, 2)]),
            Ok(())
        );
        // A run whose watchdog fired after k-rust returned keeps its leaves: a probe's leaf is
        // paired with its answer as in any other run, and a probe's leaf without one is refused.
        let mut late = adapted(&[(d, 2)]);
        late.timed_out = true;
        assert_eq!(attach_probe_ends(&mut late, vec![answer(d, 2)]), Ok(()));
        assert_eq!(late.leaves()[0].probe, Some(answer(d, 2).end));
        let mut unanswered = adapted(&[(n, 2)]);
        unanswered.timed_out = true;
        assert_eq!(
            attach_probe_ends(&mut unanswered, Vec::new()),
            Err(ExecutionAdapterFailure::ContractViolation(n))
        );
        let mut continued = adapted(&[(s, 2)]);
        continued.timed_out = true;
        assert_eq!(attach_probe_ends(&mut continued, Vec::new()), Ok(()));
    }

    /// KINK-observation-traces T3a pin: the request a probe's run sends is the request without
    /// a probe, field for field (the probe is an in-process callback no wire request carries),
    /// for every run and stop shape, so a run without a probe sends what it sent before probes.
    #[test]
    fn a_probe_leaves_the_request_unchanged() {
        let budget = ExecutionBudget {
            time: Duration::from_secs(1),
            max_simplification_iterations: 7,
            max_depth: Some(3),
            max_breadth: None,
        };
        let stop = StopRules {
            before: vec!["r".to_owned()],
            after: vec!["s".to_owned()],
        };
        for run in [
            ResultRun::default(),
            ResultRun {
                max_work: Some(11),
                ..ResultRun::default()
            },
        ] {
            for stop in [&NO_STOP_RULES, &stop] {
                for count in [1, 3] {
                    for conditioned in [false, true] {
                        let requested = |probed| Requested {
                            run,
                            stop,
                            count: NonZeroU64::new(count).unwrap(),
                            conditioned,
                            probed,
                            guards: None,
                            bindings: None,
                            depth: None,
                            matching: None,
                            extra_matching: &[],
                            prune_telemetry: false,
                        };
                        assert_eq!(
                            format!(
                                "{:?}",
                                request(
                                    constant("a"),
                                    budget,
                                    requested(true),
                                    READING_MODE,
                                    Vec::new()
                                )
                            ),
                            format!(
                                "{:?}",
                                request(
                                    constant("a"),
                                    budget,
                                    requested(false),
                                    READING_MODE,
                                    Vec::new()
                                )
                            ),
                        );
                    }
                }
            }
        }
    }

    /// Answers `answer` at the point of `rule` on `side` and `at_return` at a return of its path
    /// (keeping states to be told of one exactly then), continues elsewhere, sleeps `hold` at
    /// every later point once it has been told of a mark, and follows paths where `follows`.
    struct Latching {
        rule: &'static str,
        side: StopSide,
        answer: ProbeDecision,
        at_return: Option<ProbeDecision>,
        hold: Option<Duration>,
        follows: bool,
        told: usize,
    }

    impl Latching {
        fn new(rule: &'static str, side: StopSide, answer: ProbeDecision) -> Self {
            Self {
                rule,
                side,
                answer,
                at_return: None,
                hold: None,
                follows: false,
                told: 0,
            }
        }
    }

    impl Probe for Latching {
        fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
            if point.rule() == self.rule && point.side() == self.side {
                return self.answer.clone();
            }
            if let Some(hold) = self.hold.filter(|_| self.told > 0) {
                thread::sleep(hold);
            }
            ProbeDecision::Continue
        }

        fn ended(&mut self, _: &ProbeLeaf<'_>) {}

        fn follows_paths(&self) -> bool {
            self.follows
        }

        fn cycle_states(&self) -> usize {
            if self.at_return.is_some() { 4 } else { 0 }
        }

        fn cycled(&mut self, _: &ProbeCycle<'_>) -> ProbeDecision {
            self.at_return.clone().unwrap_or(ProbeDecision::Continue)
        }

        fn latched(&mut self, _: &ProbeMark) {
            self.told += 1;
        }
    }

    /// The leaf a `Differs` answer made in `marked`, its facts, its stack stops and its path.
    fn difference(
        marked: MarkedExecution,
        context: &crate::bridge::BridgeContext<'_>,
    ) -> (AdaptedLeaf, RunFacts, usize, crate::bridge::BridgedPaths) {
        assert_eq!(marked.marks, Vec::new());
        let execution = marked.execution.expect("the difference is adapted");
        let [leaf] = execution.leaves() else {
            panic!("one leaf: {execution:?}");
        };
        assert_eq!(leaf.halt, HaltClass::ProbeDifference);
        let path =
            crate::bridge::paths_from_execution(&execution, context, &|_| true).expect("bridged");
        (
            leaf.clone(),
            execution.facts().clone(),
            execution.stack_stops(),
            path,
        )
    }

    /// `marked`'s one mark is the difference `differed` read at its point ([`difference`]):
    /// halt aside the same leaf, the same facts and stack stops, and the same path but for its
    /// key. Gives the mark's feasibility.
    fn mark_is_difference(
        marked: &MarkedExecution,
        differed: &(AdaptedLeaf, RunFacts, usize, crate::bridge::BridgedPaths),
        context: &crate::bridge::BridgeContext<'_>,
    ) -> LeafFeasibility {
        let (leaf, facts, stack_stops, path) = differed;
        let [mark] = marked.marks.as_slice() else {
            panic!("one mark: {marked:?}");
        };
        assert_eq!(mark.index, 0);
        assert_eq!(mark.leaf.halt, HaltClass::ProbeMark);
        assert_eq!(
            AdaptedLeaf {
                halt: HaltClass::ProbeDifference,
                ..mark.leaf.clone()
            },
            *leaf
        );
        assert_eq!(mark.leaf.feasibility, leaf.feasibility);
        assert_eq!(mark.facts, *facts);
        assert_eq!(mark.stack_stops, *stack_stops);
        // The execution the `Differs` request returned, as the mark lists it.
        assert_eq!(mark.execution.leaves(), std::slice::from_ref(leaf));
        assert_eq!(mark.execution.facts(), facts);
        assert_eq!(mark.execution.stack_stops(), *stack_stops);
        assert!(!mark.execution.timed_out());
        let read = crate::bridge::mark_paths(mark, context, &|term| Some(term.clone()))
            .expect("the mark is read");
        let (mut read_path, mut cut_path) = (read.paths[0].clone(), path.paths[0].clone());
        assert_eq!(read_path.path_key.as_deref(), Some("mark:0"));
        (read_path.path_key, cut_path.path_key) = (None, None);
        assert_eq!(read_path, cut_path);
        assert_eq!(read.collection, path.collection);
        mark.leaf.feasibility
    }

    /// R2-1 step 2: a probe's `Latch` answers reach kink-native's outcome
    /// ([`ExecutionAdapter::execute_result_marked`]), each mark adapted as the `Differs` leaf of
    /// its point is: halt aside, the same leaf (its state, depth, diagnostics, feasibility and
    /// point, the latch's reason in place of the difference's), the facts that request lists, the
    /// same stack stops, and, through the bridge, the same path. On `a -> b -> c`, from `a` and
    /// from `a` under a path condition, at the before point of `a-b` and the after point of
    /// `b-c`:
    /// - a completed request lists the mark beside the execution the request without a latch
    ///   gives, and reads the whole run's claims;
    /// - a request whose stop condition refuses at the terminal arrival at `c`, after the latch
    ///   at `a`, fails and still lists the mark;
    /// - a request whose probe holds the run past its clock after the latch at `a` times out and
    ///   still lists the mark.
    ///
    /// A request whose probe never latches lists no mark.
    #[test]
    fn a_probes_marks_reach_the_outcome_whatever_ends_the_request() {
        use crate::bridge::BridgeContext;
        use kink_pattern::{ExecutionTerminalKind, SymbolSorts};
        let (mut backend, kore) = probe_fixture();
        let sorts = SymbolSorts::from_definition(&kore);
        let context = BridgeContext {
            test_id: "t",
            classify: &|_| ExecutionTerminalKind::Normal,
            sorts: &sorts,
        };
        let budget = |time| ExecutionBudget {
            time,
            max_simplification_iterations: 100,
            max_depth: None,
            max_breadth: None,
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let mut tables = DefinitionTables::new();
        let after_c = StopRules {
            before: Vec::new(),
            after: vec!["b-c".to_owned()],
        };
        let mut run = |start: &Pattern,
                       time: Duration,
                       stop: &StopRules,
                       condition: Option<&mut dyn StopCondition>,
                       probe: &mut Latching| {
            adapter.execute_result_marked(
                &mut backend,
                &mut tables,
                start,
                budget(time),
                ResultRun::default(),
                stop,
                NonZeroU64::MIN,
                condition,
                Some(RequestProbe {
                    rules: probe_rules(&["a-b"], &["b-c"]),
                    probe,
                }),
                None,
            )
        };
        let latching =
            |rule, side| Latching::new(rule, side, ProbeDecision::Latch("seen".to_owned()));
        let differing =
            |rule, side| Latching::new(rule, side, ProbeDecision::Differs("seen".to_owned()));
        let continuing = || Latching::new("a-b", StopSide::Before, ProbeDecision::Continue);
        let check =
            |marked: &MarkedExecution, differed: &_| mark_is_difference(marked, differed, &context);
        let difference = |marked: MarkedExecution| difference(marked, &context);
        let constrained = k_rust::kore::parser::parse_pattern(
            r"\and{SortS{}}(Lbla{}(), \not{SortS{}}(\equals{SortS{}, SortS{}}(V:SortS{}, Lblx{}())))",
        )
        .expect("pattern");
        let long = Duration::from_secs(30);
        // A ground state is shown to exist by its form; the path condition is not.
        for (start, ground) in [(constant("a"), true), (constrained, false)] {
            let shown = |feasibility| (feasibility == LeafFeasibility::Syntactic) == ground;
            let plain = run(&start, long, &StopRules::NONE, None, &mut continuing());
            assert_eq!(plain.marks, Vec::new());
            for (rule, side) in [("a-b", StopSide::Before), ("b-c", StopSide::After)] {
                let id = format!("{start} {rule} {side:?}");
                let differed = difference(run(
                    &start,
                    long,
                    &StopRules::NONE,
                    None,
                    &mut differing(rule, side),
                ));
                let mut probe = latching(rule, side);
                let marked = run(&start, long, &StopRules::NONE, None, &mut probe);
                assert_eq!(probe.told, 1, "{id}");
                assert!(marked.completed(), "{id}");
                assert_eq!(marked.execution, plain.execution, "{id}");
                assert!(shown(check(&marked, &differed)), "{id}");
                assert_eq!(
                    marked.facts_at(&marked.marks[0]).contradicted_claims,
                    plain
                        .execution
                        .as_ref()
                        .unwrap()
                        .facts()
                        .contradicted_claims,
                    "{id}"
                );
            }

            // A refused stop condition at the arrival at `c`, after the latch at `a`.
            let mut refusing = |_: &StopArrival<'_>| StopDecision::Refused("no value".to_owned());
            let mut unasked = |_: &StopArrival<'_>| StopDecision::Refused("no value".to_owned());
            let differed = difference(run(
                &start,
                long,
                &after_c,
                Some(&mut unasked),
                &mut differing("a-b", StopSide::Before),
            ));
            let refused = run(
                &start,
                long,
                &after_c,
                Some(&mut refusing),
                &mut latching("a-b", StopSide::Before),
            );
            assert!(
                matches!(
                    refused.execution,
                    Err(ExecutionAdapterFailure::StopCondition(_))
                ),
                "{refused:?}"
            );
            assert!(!refused.completed());
            assert!(shown(check(&refused, &differed)));
            assert_eq!(refused.facts_at(&refused.marks[0]), refused.marks[0].facts);

            // The probe holds the run past its clock after the latch at `a`: the request times
            // out, whether k-rust then answers the cancellation or returns first.
            let differed = difference(run(
                &start,
                long,
                &StopRules::NONE,
                None,
                &mut differing("a-b", StopSide::Before),
            ));
            let mut holding = Latching {
                hold: Some(Duration::from_secs(3)),
                ..latching("a-b", StopSide::Before)
            };
            let timed_out = run(
                &start,
                Duration::from_secs(1),
                &StopRules::NONE,
                None,
                &mut holding,
            );
            assert!(
                timed_out
                    .execution
                    .as_ref()
                    .is_ok_and(AdaptedExecution::timed_out),
                "{timed_out:?}"
            );
            assert!(!timed_out.completed());
            assert!(shown(check(&timed_out, &differed)));
        }
    }

    /// A backend of `constructors` (each `Lbl<name>`) and `axioms`, with its KORE; each rule
    /// `from-to` from [`rule`].
    fn fixture_of(
        constructors: &[&str],
        axioms: &[String],
    ) -> (Backend, k_rust::kore::ast::Definition) {
        use k_rust::backend::BackendOptions;
        let source = format!(
            "[]\nmodule MAIN\n    sort SortS{{}} []\n    {}\n    {}\nendmodule []",
            constructors
                .iter()
                .map(|name| format!(
                    "symbol Lbl{name}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]"
                ))
                .collect::<Vec<_>>()
                .join("\n    "),
            axioms.join("\n    "),
        );
        let kore = k_rust::kore::parser::parse_definition(&source).expect("KORE");
        let backend = Backend::from_definition(kore.clone(), "MAIN", BackendOptions::default())
            .expect("backend");
        (backend, kore)
    }

    /// The rule `label` from the state `from` (a constructor) to the term `to`.
    fn rule(from: &str, to: &str, label: &str) -> String {
        format!(
            r#"axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(Lbl{from}{{}}(), \top{{SortS{{}}}}()), {to}) [label{{}}("{label}"), UNIQUE'Unds'ID{{}}("id-{label}")]"#
        )
    }

    /// R2-1 step 2 (Q5): a kill at a mark rests on the contradicted claims known when its
    /// request ended ([`MarkedExecution::facts_at`]). On `a -> b -> c -> d`, `a` and `c` each also
    /// step to an application of a `total` function whose equation reduces it to `\bottom`, a
    /// contradicted claim the run notes while it expands that state, and the candidate vanishes
    /// beside the defined one. A mark at a point of `b-c`, asked while the run expands `b`, holds
    /// the claim found at `a` and not the one found later at `c`, as the request a `Differs`
    /// answer ends there lists:
    /// - where the request completes, a kill at the mark reads the run's two claims;
    /// - where it then fails (the stop condition refuses at the terminal arrival at `d`, after
    ///   the run met `c`'s claim) or times out, it reads the mark's one.
    #[test]
    fn a_kill_at_a_mark_reads_the_claims_known_when_the_request_ended() {
        use crate::bridge::BridgeContext;
        use kink_pattern::{ExecutionTerminalKind, SymbolSorts};
        let dead = |name: &str| {
            format!(
                r#"symbol {name}{{}}(SortS{{}}) : SortS{{}} [function{{}}(), total{{}}()]
    axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}({name}{{}}(X:SortS{{}}), \and{{SortS{{}}}}(Lbldead{{}}(), \bottom{{SortS{{}}}}()))) [label{{}}("{name}"), simplification{{}}()]"#
            )
        };
        let (mut backend, kore) = fixture_of(
            &["a", "b", "c", "d", "dead"],
            &[
                dead("deada"),
                dead("deadc"),
                rule("a", "deada{}(Lbla{}())", "vanish-a"),
                rule("a", "Lblb{}()", "a-b"),
                rule("b", "Lblc{}()", "b-c"),
                rule("c", "deadc{}(Lblc{}())", "vanish-c"),
                rule("c", "Lbld{}()", "c-d"),
            ],
        );
        let sorts = SymbolSorts::from_definition(&kore);
        let context = BridgeContext {
            test_id: "t",
            classify: &|_| ExecutionTerminalKind::Normal,
            sorts: &sorts,
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let mut tables = DefinitionTables::new();
        let after_d = StopRules {
            before: Vec::new(),
            after: vec!["c-d".to_owned()],
        };
        let mut run = |time: Duration,
                       stop: &StopRules,
                       condition: Option<&mut dyn StopCondition>,
                       probe: &mut Latching| {
            adapter.execute_result_marked(
                &mut backend,
                &mut tables,
                &constant("a"),
                ExecutionBudget {
                    time,
                    max_simplification_iterations: 100,
                    max_depth: None,
                    max_breadth: None,
                },
                ResultRun::default(),
                stop,
                NonZeroU64::MIN,
                condition,
                Some(RequestProbe {
                    rules: probe_rules(&["b-c"], &["b-c"]),
                    probe,
                }),
                None,
            )
        };
        let long = Duration::from_secs(30);
        let claims = |facts: &RunFacts| facts.contradicted_claims.len();
        // The vanishing candidates split the path where they stand, so the probe follows paths.
        let following = |side, answer| Latching {
            follows: true,
            ..Latching::new("b-c", side, answer)
        };
        for side in [StopSide::Before, StopSide::After] {
            let latch = || following(side, ProbeDecision::Latch("seen".to_owned()));
            let differs = || following(side, ProbeDecision::Differs("seen".to_owned()));
            let differed = difference(run(long, &StopRules::NONE, None, &mut differs()), &context);
            assert_eq!(claims(&differed.1), 1, "{side:?}");

            let completed = run(long, &StopRules::NONE, None, &mut latch());
            assert!(completed.completed(), "{side:?}");
            mark_is_difference(&completed, &differed, &context);
            let mark = &completed.marks[0];
            let whole = completed.execution.as_ref().unwrap().facts();
            assert_eq!(claims(whole), 2, "{side:?}");
            assert_eq!(
                whole.contradicted_claims[..1],
                mark.facts.contradicted_claims[..],
                "{side:?}"
            );
            assert_eq!(
                completed.facts_at(mark),
                RunFacts {
                    contradicted_claims: whole.contradicted_claims.clone(),
                    ..mark.facts.clone()
                },
                "{side:?}"
            );

            let mut refusing = |_: &StopArrival<'_>| StopDecision::Refused("no value".to_owned());
            let mut unasked = |_: &StopArrival<'_>| StopDecision::Refused("no value".to_owned());
            let differed = difference(
                run(long, &after_d, Some(&mut unasked), &mut differs()),
                &context,
            );
            let refused = run(long, &after_d, Some(&mut refusing), &mut latch());
            assert!(
                matches!(
                    refused.execution,
                    Err(ExecutionAdapterFailure::StopCondition(_))
                ),
                "{side:?} {refused:?}"
            );
            mark_is_difference(&refused, &differed, &context);
            assert_eq!(claims(&refused.facts_at(&refused.marks[0])), 1, "{side:?}");
            assert_eq!(
                refused.facts_at(&refused.marks[0]),
                refused.marks[0].facts,
                "{side:?}"
            );
        }

        // Held past its clock at the after point of `b-c`, once the latch at its before point
        // made a mark.
        let differed = difference(
            run(
                long,
                &StopRules::NONE,
                None,
                &mut following(StopSide::Before, ProbeDecision::Differs("seen".to_owned())),
            ),
            &context,
        );
        let mut holding = Latching {
            hold: Some(Duration::from_secs(3)),
            ..following(StopSide::Before, ProbeDecision::Latch("seen".to_owned()))
        };
        let timed_out = run(Duration::from_secs(1), &StopRules::NONE, None, &mut holding);
        assert!(
            timed_out
                .execution
                .as_ref()
                .is_ok_and(AdaptedExecution::timed_out),
            "{timed_out:?}"
        );
        assert!(!timed_out.completed());
        mark_is_difference(&timed_out, &differed, &context);
        assert_eq!(
            timed_out.facts_at(&timed_out.marks[0]),
            timed_out.marks[0].facts
        );
        assert_eq!(claims(&timed_out.marks[0].facts), 1);
    }

    /// R2-1 step 2: a `Latch` answer at a return of the path to an earlier state of itself
    /// (k-rust `Probe::cycled`) marks the state of the return, paired with that answer: on the
    /// loop `p -> q -> p` from `p`, the return is told at `q` at depth 3, back to its state at
    /// depth 1, and the mark is the `Differs` leaf of that return, its point the rule `p-q` after
    /// the step with the earlier state's depth; the run goes on to its depth bound.
    #[test]
    fn a_latch_at_a_return_marks_the_state_of_the_return() {
        use crate::bridge::BridgeContext;
        use kink_pattern::{ExecutionTerminalKind, SymbolSorts};
        let (mut backend, kore) = fixture_of(
            &["p", "q"],
            &[rule("p", "Lblq{}()", "p-q"), rule("q", "Lblp{}()", "q-p")],
        );
        let sorts = SymbolSorts::from_definition(&kore);
        let context = BridgeContext {
            test_id: "t",
            classify: &|_| ExecutionTerminalKind::Normal,
            sorts: &sorts,
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        let mut tables = DefinitionTables::new();
        let mut run = |answer: &str| {
            let at_return = if answer == "latch" {
                ProbeDecision::Latch("returned".to_owned())
            } else {
                ProbeDecision::Differs("returned".to_owned())
            };
            let mut probe = Latching {
                at_return: Some(at_return),
                ..Latching::new("none", StopSide::Before, ProbeDecision::Continue)
            };
            adapter.execute_result_marked(
                &mut backend,
                &mut tables,
                &constant("p"),
                ExecutionBudget {
                    time: Duration::from_secs(30),
                    max_simplification_iterations: 100,
                    max_depth: Some(6),
                    max_breadth: None,
                },
                ResultRun::default(),
                &StopRules::NONE,
                NonZeroU64::MIN,
                None,
                Some(RequestProbe {
                    rules: ProbeRules::default(),
                    probe: &mut probe,
                }),
                None,
            )
        };
        let differed = difference(run("differs"), &context);
        let marked = run("latch");
        assert!(marked.completed());
        mark_is_difference(&marked, &differed, &context);
        let mark = &marked.marks[0];
        assert_eq!(mark.leaf.branch.state, constant("q"));
        assert_eq!(mark.leaf.branch.depth, 3);
        assert_eq!(
            mark.leaf.probe,
            Some(ProbeEnd {
                rule: "p-q".to_owned(),
                side: StopSide::After,
                reason: Some("returned".to_owned()),
                cycle: Some(1),
            })
        );
        let execution = marked.execution.as_ref().unwrap();
        assert_eq!(
            execution
                .leaves()
                .iter()
                .map(|leaf| (leaf.halt, leaf.branch.depth))
                .collect::<Vec<_>>(),
            [(HaltClass::DepthBound, 6)]
        );
    }
}
