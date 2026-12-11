//! Stops: a computation ended before producing its answer because a resource or context it runs
//! under ran out or failed (design CBC-04).
//!
//! There are six such causes: the request was cancelled, the run spent its bound of polls, the
//! deadline of the active rewrite or proof step passed, the simplifier's recursion exhausted its
//! native stack, a hook module's runtime exhausted a resource it meters, or the solver's prelude
//! failed. Each resource belongs to an owner (the step, the request, the operation that
//! uses the solver), so a site below that owner cannot know what the missing answer means for the
//! owner's outcome, and must not substitute a value for it. A stop is therefore carried as a
//! [`Stop`] and propagated with `?` up to its owner, which publishes it with
//! [`Stop::into_cause`]; a failure (a fact about the sub-question itself) is not a stop.
//!
//! A [`Stop`] cannot be built outside this module; it is minted where a stop signal is observed:
//!
//! ```compile_fail,E0451
//! use k_rust_backend::stop::{Stop, StopCause};
//!
//! let stop: Stop = Stop { cause: StopCause::Cancelled, armed: todo!() };
//! assert_eq!(stop.into_cause(), StopCause::Cancelled);
//! ```
//!
//! The same stop obtained from the one poll, under a cancelled request token, and published:
//!
//! ```
//! use k_rust_backend::stop::{self, CancellationToken, Stop, StopCause};
//!
//! let token = CancellationToken::new();
//! token.cancel();
//! let stop: Stop = token.scope(stop::check).unwrap_err();
//! assert_eq!(stop.into_cause(), StopCause::Cancelled);
//! ```

#[cfg(debug_assertions)]
use std::panic::Location;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;
use std::{
    cell::{Cell, RefCell},
    fmt,
    sync::{
        Arc, Mutex, OnceLock,
        atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering},
    },
};

pub use k_rust_hooks::Exhausted;

use crate::{smt::SmtSolver, timeout::StepTimeoutMode};

/// Coarse execution phase active on the current thread when a wall-clock cancellation fires.
/// Diagnostic only: never enters hashes, caches, lockfiles, or semantic outcomes.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StopPhase {
    Rewriting,
    Matching,
    Simplification,
    Definedness,
    ConditionRecording,
    Z3,
    MarkAnalysis,
}

impl StopPhase {
    /// Stable lowercase identifier for diagnostic output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rewriting => "rewriting",
            Self::Matching => "matching",
            Self::Simplification => "simplification",
            Self::Definedness => "definedness",
            Self::ConditionRecording => "condition-recording",
            Self::Z3 => "z3",
            Self::MarkAnalysis => "mark-analysis",
        }
    }

    const fn to_code(self) -> u8 {
        match self {
            Self::Rewriting => 1,
            Self::Matching => 2,
            Self::Simplification => 3,
            Self::Definedness => 4,
            Self::ConditionRecording => 5,
            Self::Z3 => 6,
            Self::MarkAnalysis => 7,
        }
    }

    const fn from_code(code: u8) -> Option<Self> {
        match code {
            1 => Some(Self::Rewriting),
            2 => Some(Self::Matching),
            3 => Some(Self::Simplification),
            4 => Some(Self::Definedness),
            5 => Some(Self::ConditionRecording),
            6 => Some(Self::Z3),
            7 => Some(Self::MarkAnalysis),
            _ => None,
        }
    }
}

impl fmt::Display for StopPhase {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

thread_local! {
    /// Active coarse phase on this thread ([`in_phase`]).
    static CURRENT_PHASE: Cell<Option<StopPhase>> = const { Cell::new(None) };
}

/// RAII guard restoring the previous thread-local [`StopPhase`] on drop.
#[must_use = "hold the guard for the duration of the phase"]
pub struct PhaseGuard(Option<StopPhase>);

impl Drop for PhaseGuard {
    fn drop(&mut self) {
        CURRENT_PHASE.set(self.0);
    }
}

/// Marks `phase` as the active coarse phase on this thread until the returned guard is dropped.
#[inline]
pub fn enter_phase(phase: StopPhase) -> PhaseGuard {
    PhaseGuard(CURRENT_PHASE.replace(Some(phase)))
}

/// Runs `work` while marking `phase` as the active coarse phase on this thread, restoring the
/// enclosing phase on return or unwind.
#[inline]
pub fn in_phase<T>(phase: StopPhase, work: impl FnOnce() -> T) -> T {
    let _guard = enter_phase(phase);
    work()
}

/// Why a computation stopped. Deliberately not `#[non_exhaustive]`: every consumer decides every
/// cause, and adding one is a breaking change.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum StopCause {
    /// The request was cancelled by its client, or its session ended.
    Cancelled,
    /// The deadline of the active rewrite or proof step passed; the mode is the one that armed it.
    Deadline(StepTimeoutMode),
    /// Less than `STACK_RED_ZONE` bytes of native stack remained to the simplifier, and it could
    /// not go on on a new segment; the payload says which limit refused the segment.
    StackExhausted(StackLimit),
    /// The solver's prelude is unsatisfiable or undecided, so none of its answers means anything.
    SolverPrelude(PreludeFailure),
    /// The run spent its bound of polls, the payload ([`counting_run_polls`]; an execution's
    /// `ExecutionOptions::max_polls`): the poll that found the count at the bound, and every
    /// later poll of the run, raises it. Where it is raised is a function of the run's own work,
    /// not of the clock, so it is no fault of the host.
    PollBound(u64),
    /// The runtime of the hook module `provider` (a provider of the definition's hook table,
    /// named by its manifest) exhausted `resource`, a resource it meters, while it evaluated one
    /// application of a hook the provider serves (`hook_table`'s `HostPoll`). The application has
    /// no answer, which is no claim about the hook's meaning: a limit of the module's runtime,
    /// like the simplifier's native stack ([`Self::StackExhausted`]), it ends the step that
    /// needed the application. `Fuel` and `Memory` are a function of the module and the
    /// application; `Time` and `Stack` are of the host and its engine.
    HookExhausted {
        provider: Arc<str>,
        resource: Exhausted,
    },
}

/// Whether a hook module's exhaustion of `resource` depends on the host rather than on the module
/// and the application: `Time` (a wall clock) and `Stack` (the engine's call stack) do, `Fuel`
/// and `Memory` (metered by the module's own operators and its own growths against the cap) do
/// not. A resource a later interface adds counts as host-dependent until this backend learns it,
/// so that no outcome is taken for a function of its inputs on an unknown limit. A runtime that
/// reports a failed allocation of the host's own as `Memory` (the wasmtime provider does) makes
/// that report host-dependent too; it is not counted here.
const fn is_host_dependent(resource: Exhausted) -> bool {
    !matches!(resource, Exhausted::Fuel | Exhausted::Memory)
}

/// The words for a hook module's exhausted resource, after `exhausted its `.
fn exhausted_resource(resource: Exhausted) -> &'static str {
    match resource {
        Exhausted::Fuel => "fuel",
        Exhausted::Memory => "memory cap",
        Exhausted::Time => "time limit",
        Exhausted::Stack => "engine's call stack",
        // `Exhausted` is `#[non_exhaustive]`: a resource a later interface adds is named here
        // when this backend learns it.
        _ => "a metered resource",
    }
}

/// The limit that refused the simplifier's recursion another stack segment
/// ([`StopCause::StackExhausted`]).
///
/// The three are different facts with different remedies: a thread's budget is reached by one
/// recursion that went too deep (or by a budget set too small), the process's by deep recursions
/// on several threads at once or by one thread whose budget an embedder set above the process's
/// (`nesting::with_simplification_stack_budget` accepts any), and the system's refusal by an
/// address space or memory smaller than the budgets assume.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StackLimit {
    /// The segments held on this thread would exceed its budget, the bytes given
    /// (`nesting::SIMPLIFICATION_STACK_BUDGET`, or `nesting::with_simplification_stack_budget`).
    ThreadBudget(usize),
    /// The segments held on every thread of the process would exceed the process's budget, the
    /// bytes given (`nesting::SIMPLIFICATION_STACK_PROCESS_BUDGET`).
    ProcessBudget(usize),
    /// Both budgets admitted the segment, and the system refused to map it.
    MappingRefused(crate::nesting::SegmentRefused),
}

/// A size in bytes as the stop texts print it: in GiB or MiB when it is a whole number of them.
fn display_bytes(bytes: usize) -> String {
    if bytes != 0 && bytes.is_multiple_of(1 << 30) {
        format!("{} GiB", bytes >> 30)
    } else if bytes != 0 && bytes.is_multiple_of(1 << 20) {
        format!("{} MiB", bytes >> 20)
    } else {
        format!("{bytes} bytes")
    }
}

/// The texts that name each limit, after `simplification exhausted its native stack: `.
impl fmt::Display for StackLimit {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ThreadBudget(budget) => write!(
                formatter,
                "the thread's stack and its budget of {} more are used up: a recursion went too \
                 deep",
                display_bytes(*budget)
            ),
            Self::ProcessBudget(budget) => write!(
                formatter,
                "the segments of every thread together reached the process's budget of {}: \
                 deep recursions on several threads at once, or one thread whose budget is above \
                 the process's",
                display_bytes(*budget)
            ),
            Self::MappingRefused(refused) => write!(
                formatter,
                "the system refused to map another {} segment: the address space or memory \
                 the process may use ran out before the stack budget did",
                display_bytes(refused.size)
            ),
        }
    }
}

/// How a solver's prelude (definition axioms and user prelude) failed.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum PreludeFailure {
    /// The prelude is unsatisfiable, so every query posed under it is trivially unsatisfiable.
    Inconsistent,
    /// The solver could not decide the prelude; the payload is its reason.
    Unknown(Arc<str>),
    /// The solver rejected the prelude's text (a parse or sort error, an undeclared or a
    /// redeclared symbol), so it holds no formula the prelude states and no query posed under it
    /// is read; the payload is the solver's message.
    Malformed(Arc<str>),
}

/// Why a solver's prelude failed, in words: it is unsatisfiable, the solver did not decide
/// whether it is satisfiable, or the solver rejected its text, followed by the solver's own
/// reason.
impl fmt::Display for PreludeFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Inconsistent => formatter.write_str(
                "the SMT prelude (the definition's SMT axioms and any user prelude) is \
                 unsatisfiable",
            ),
            Self::Unknown(reason) => write!(
                formatter,
                "the solver did not decide whether the SMT prelude (the definition's SMT axioms \
                 and any user prelude) is satisfiable ({reason})"
            ),
            Self::Malformed(message) => write!(
                formatter,
                "the solver rejected the SMT prelude (the definition's SMT axioms and any user \
                 prelude) as malformed ({message})"
            ),
        }
    }
}

/// The fault texts the surfaces print for each cause: a cancelled request is `Request cancelled`,
/// a failed prelude `could not initialize Z3: <failure>`, an exhausted stack
/// `simplification exhausted its native stack: <limit>`, where the limit is the
/// [`StackLimit`]'s text, for example `the thread's stack and its budget of 1 GiB more are used
/// up: a recursion went too deep`, and a hook module's exhausted resource
/// `hook module exhausted: the runtime of <provider> exhausted its <resource>`, for example
/// `hook module exhausted: the runtime of k-rust-hooks-krypto exhausted its fuel`; the prefix
/// `hook module exhausted` is the cause's stable name.
impl fmt::Display for StopCause {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => formatter.write_str("Request cancelled"),
            Self::Deadline(mode) => write!(
                formatter,
                "the step exceeded its {} timeout of {:?}",
                match mode {
                    StepTimeoutMode::Manual(_) => "manual",
                    StepTimeoutMode::MovingAverage(_) => "moving-average",
                },
                mode.timeout()
            ),
            Self::StackExhausted(limit) => {
                write!(
                    formatter,
                    "simplification exhausted its native stack: {limit}"
                )
            }
            Self::SolverPrelude(failure) => write!(formatter, "could not initialize Z3: {failure}"),
            Self::PollBound(bound) => {
                write!(formatter, "the run reached its bound of {bound} polls")
            }
            Self::HookExhausted { provider, resource } => write!(
                formatter,
                "hook module exhausted: the runtime of {provider} exhausted its {}",
                exhausted_resource(*resource)
            ),
        }
    }
}

/// What a stop ends. A cause that ends more work outranks one that ends less.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum StopScope {
    /// The state being stepped: the deadline of its step, the thread's stack, or the resource
    /// a hook module's runtime metered for one of the step's hook applications.
    Step,
    /// Every remaining state of the request: its cancellation, or its run's bound of polls.
    Request,
    /// Every operation that uses the solver.
    Solver,
}

impl StopCause {
    /// The work this cause ends; the one definition of precedence between simultaneous causes.
    pub const fn scope(&self) -> StopScope {
        match self {
            // A hook module's exhaustion is minted once, where the module reported it, and no
            // signal stays raised for a later poll to mint again, so it can end no more than the
            // step whose application it left without an answer.
            Self::Deadline(_) | Self::StackExhausted(_) | Self::HookExhausted { .. } => {
                StopScope::Step
            }
            Self::Cancelled | Self::PollBound(_) => StopScope::Request,
            Self::SolverPrelude(_) => StopScope::Solver,
        }
    }
}

/// Evidence that a stop was observed.
///
/// Minted only by [`check`], `as_one_poll`, `with_stack_headroom`, [`operation`],
/// `Stop::solver_prelude` and `Stop::hook_exhausted`; consumed
/// only by `?`, [`Stop::into_cause`], [`Stop::merge`] or [`Stop::forgo_refinement`]. In debug
/// builds dropping it any other way panics, naming where it was minted: the drop is a fallback
/// that decided an outcome from a missing answer.
#[must_use = "propagate a stop with `?` or publish it with `Stop::into_cause`"]
#[derive(Debug)]
pub struct Stop {
    cause: StopCause,
    armed: Armed,
}

/// Equality of causes. Comparing borrows, so it neither consumes nor disarms; it exists so that
/// `Unwind<F>` and the layered results are `PartialEq`, which assertions over them need.
impl PartialEq for Stop {
    fn eq(&self, other: &Self) -> bool {
        self.cause == other.cause
    }
}

impl Eq for Stop {}

thread_local! {
    /// How many stops were minted on this thread ([`stops_minted`]).
    static STOPS_MINTED: Cell<u64> = const { Cell::new(0) };
}

/// How many stops were minted on this thread so far, of any cause, whether they ended a
/// computation or a site dismissed them ([`Stop::forgo_refinement`]): a caller that keeps work's
/// outcome as a function of its inputs compares two readings to know that no stop, whose
/// raising depends on budgets, deadlines and cancellation outside the work, met it.
pub(crate) fn stops_minted() -> u64 {
    STOPS_MINTED.get()
}

impl Stop {
    #[cold]
    #[inline(never)]
    #[cfg_attr(debug_assertions, track_caller)]
    fn mint(cause: StopCause) -> Self {
        STOPS_MINTED.set(STOPS_MINTED.get().wrapping_add(1));
        Self {
            cause,
            armed: Armed::new(),
        }
    }

    /// The prelude check of a solver found its prelude failed.
    #[cfg_attr(debug_assertions, track_caller)]
    pub(crate) fn solver_prelude(failure: PreludeFailure) -> Self {
        Self::mint(StopCause::SolverPrelude(failure))
    }

    /// The runtime of the hook module `provider` reported `resource` exhausted
    /// (`hook_table`'s `HostPoll`). An exhaustion that depends on the host
    /// ([`is_host_dependent`]) is recorded as a stack stop is, in the enclosing
    /// [`with_poll_budget`] and [`OperationRecord`] scopes, so that one a site dismisses still
    /// marks the work's outcome as resting on the host.
    #[cfg_attr(debug_assertions, track_caller)]
    pub(crate) fn hook_exhausted(provider: &str, resource: Exhausted) -> Self {
        if is_host_dependent(resource) {
            record_host_stop();
            REGISTRY.with(|registry| registry.borrow().record_stack_stop());
        }
        Self::mint(StopCause::HookExhausted {
            provider: provider.into(),
            resource,
        })
    }

    /// The simplifier's recursion was refused another stack segment by `limit`; the enclosing
    /// [`with_poll_budget`] scope records it.
    #[cfg(not(target_family = "wasm"))]
    #[cfg_attr(debug_assertions, track_caller)]
    fn out_of_stack(limit: StackLimit) -> Self {
        record_host_stop();
        REGISTRY.with(|registry| registry.borrow().record_stack_stop());
        Self::mint(StopCause::StackExhausted(limit))
    }

    pub fn cause(&self) -> &StopCause {
        &self.cause
    }

    /// Publish the stop in a step's or operation's result.
    pub fn into_cause(self) -> StopCause {
        let Self { cause, armed } = self;
        armed.disarm();
        cause
    }

    /// Two stops observed by one computation: keep the one of wider scope, the first on a tie.
    pub fn merge(self, later: Self) -> Self {
        if later.cause.scope() > self.cause.scope() {
            let _published = self.into_cause();
            later
        } else {
            let _published = later.into_cause();
            self
        }
    }

    /// Dismiss the stop because the interrupted computation only refined an outcome that is
    /// already sound without it. Each call site states the outcome it keeps.
    ///
    /// A dismissed stop of `Request` or `Solver` scope is not lost: its signal stays raised, so
    /// the owner's next poll mints it again, and [`operation`]'s exit poll publishes a dismissed
    /// `Solver` stop.
    pub fn forgo_refinement(self) {
        let _dismissed = self.into_cause();
    }
}

/// Result of a computation that can stop: the stop is the outer layer.
pub type Stoppable<T> = Result<T, Stop>;

// ---- the unreported-stop checker ---------------------------------------------------------

/// The drop check of a [`Stop`]: in debug builds it records where the stop was minted and panics
/// if it is dropped before being disarmed; in release builds it is zero-sized, has no drop glue,
/// and `disarm` compiles to nothing.
#[cfg(debug_assertions)]
#[derive(Debug)]
struct Armed(&'static Location<'static>);

#[cfg(not(debug_assertions))]
#[derive(Debug)]
struct Armed;

#[cfg(not(debug_assertions))]
const _: () = assert!(std::mem::size_of::<Armed>() == 0);

impl Armed {
    #[cfg_attr(debug_assertions, track_caller)]
    fn new() -> Self {
        #[cfg(debug_assertions)]
        {
            Self(Location::caller())
        }
        #[cfg(not(debug_assertions))]
        {
            Self
        }
    }

    /// Consume the check without running it; in release builds there is nothing to run.
    fn disarm(self) {
        #[cfg(debug_assertions)]
        std::mem::forget(self);
    }
}

#[cfg(debug_assertions)]
impl Drop for Armed {
    fn drop(&mut self) {
        // A stop dropped while its thread unwinds is not a fallback: the unwinding panic already
        // reports the failure, and a second panic would abort the process.
        if !std::thread::panicking() {
            panic!(
                "a stop minted at {} was dropped without being propagated or published \
                 (a fallback absorbed it; design CBC-04)",
                self.0
            );
        }
    }
}

// ---- the one registry and the one poll ---------------------------------------------------

thread_local! {
    static REGISTRY: RefCell<Registry> = const { RefCell::new(Registry::EMPTY) };
}

/// Every stop signal visible to the computation running on this thread. Backend work is
/// synchronous and thread-confined, so a thread-local registry keeps the poll free of arguments
/// while each scope restores what it replaced when it ends.
struct Registry {
    /// The cancellation token of the request being served.
    request: Option<CancellationToken>,
    /// The prelude signals of the solvers the enclosing operations use.
    solvers: Vec<PreludeSignal>,
    /// The earliest deadline of the active steps, with the mode of the step that armed it.
    #[cfg(not(target_arch = "wasm32"))]
    deadline: Option<(Instant, StepTimeoutMode)>,
    /// The budget of polls of the enclosing [`with_poll_budget`] scope, if any.
    polls: Option<PollBudget>,
    /// The count of polls of the run being served ([`counting_run_polls`]), if one is open and
    /// the work running is the run's own (not set aside by [`off_the_run_count`]).
    run: Option<RunPolls>,
    /// What the work inside the innermost open [`with_operation_record`] scope (or
    /// [`counting_stack_stops`], [`StackStopCount`]) met so far, if one is open.
    record: Option<Cell<OperationRecord>>,
}

/// A budget of polls ([`with_poll_budget`]): a bound on the work of a computation that is a
/// function of the computation alone, since it counts the points at which the computation polls.
/// It is a `Cell` because [`check`] reads the registry through a shared borrow.
struct PollBudget {
    /// The polls that may still pass.
    remaining: Cell<u64>,
    /// The cause every poll past the budget raises.
    mode: StepTimeoutMode,
    /// What the scope met so far.
    record: Cell<PollBudgetRecord>,
}

/// What a [`with_poll_budget`] scope met: whether its budget refused a poll, and whether a stop
/// for lack of native stack, or a hook module's exhaustion of a host-dependent resource, was
/// minted on its thread while it ran, whether or not that stop reached the scope's caller (a
/// site that only refines a sound outcome may dismiss it, [`Stop::forgo_refinement`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PollBudgetRecord {
    /// The budget refused a poll.
    pub budget_exhausted: bool,
    /// A stop for lack of native stack, or a hook module's exhaustion of its `Time` or `Stack`
    /// ([`StopCause::HookExhausted`]; any resource but `Fuel` and `Memory`), was minted on the
    /// scope's thread while it ran: either depends on the host, not on the work.
    pub stack_exhausted: bool,
}

/// The polls of one run ([`counting_run_polls`]) and its bound. A `Cell` because [`check`] reads
/// the registry through a shared borrow.
struct RunPolls {
    /// The polls counted so far, with the work charged in their place ([`charge`]).
    used: Cell<u64>,
    /// The most polls the run may count; the poll that finds the count there is refused.
    bound: Option<u64>,
}

impl RunPolls {
    /// Count one poll of the run, or refuse it, uncounted, when the count is at the bound. Once
    /// refused, every later poll is refused too, since nothing lowers the count.
    fn spend(&self) -> Option<StopCause> {
        match self.bound {
            Some(bound) if self.used.get() >= bound => Some(StopCause::PollBound(bound)),
            _ => {
                self.used.set(self.used.get().saturating_add(1));
                None
            }
        }
    }

    fn charge(&self, work: u64) {
        self.used.set(self.used.get().saturating_add(work));
    }
}

impl PollBudgetRecord {
    /// Whether the scope met either stop.
    #[must_use]
    pub fn any(self) -> bool {
        self.budget_exhausted || self.stack_exhausted
    }
}

impl Registry {
    const EMPTY: Self = Self {
        request: None,
        solvers: Vec::new(),
        #[cfg(not(target_arch = "wasm32"))]
        deadline: None,
        polls: None,
        run: None,
        record: None,
    };

    /// The raised cause of widest scope, if any: the signals are read in decreasing
    /// `StopScope` order (solver, request cancellation, run's bound of polls, step deadline,
    /// poll budget), so the first raised one wins. Called once per poll: a poll that passes the
    /// solver and the cancellation counts one poll of the run, and one that reaches the budget
    /// spends one poll of it.
    fn raised(&self) -> Option<StopCause> {
        if let Some(failure) = self.raised_prelude() {
            return Some(StopCause::SolverPrelude(failure.clone()));
        }
        if self.request_cancelled() {
            self.record_current_phase();
            return Some(StopCause::Cancelled);
        }
        if let Some(refused) = self.run.as_ref().and_then(RunPolls::spend) {
            return Some(refused);
        }
        #[cfg(not(target_arch = "wasm32"))]
        if let Some((deadline, mode)) = self.deadline
            && Instant::now() >= deadline
        {
            return Some(StopCause::Deadline(mode));
        }
        if let Some(budget) = &self.polls {
            match budget.remaining.get().checked_sub(1) {
                Some(remaining) => budget.remaining.set(remaining),
                None => {
                    budget.record.set(PollBudgetRecord {
                        budget_exhausted: true,
                        ..budget.record.get()
                    });
                    // The budget, not a clock, is spent; the cause is the step deadline's because
                    // a spent budget means what a passed deadline means to every site the stop
                    // crosses: the step's work ended before its answer.
                    return Some(StopCause::Deadline(budget.mode));
                }
            }
        }
        None
    }

    /// Note in the enclosing [`with_poll_budget`] scope and [`OperationRecord`], if any, that a
    /// stop for lack of native stack, or a hook module's exhaustion of a host-dependent resource
    /// ([`Stop::hook_exhausted`], on every target), was minted.
    fn record_stack_stop(&self) {
        if let Some(budget) = &self.polls {
            budget.record.set(PollBudgetRecord {
                stack_exhausted: true,
                ..budget.record.get()
            });
        }
        if let Some(record) = &self.record {
            record.set(OperationRecord {
                stack_stops: record.get().stack_stops.saturating_add(1),
                ..record.get()
            });
        }
    }

    fn raised_prelude(&self) -> Option<&PreludeFailure> {
        self.solvers.iter().find_map(PreludeSignal::failure)
    }

    fn request_cancelled(&self) -> bool {
        self.request
            .as_ref()
            .is_some_and(CancellationToken::is_cancelled)
    }

    fn record_current_phase(&self) {
        if let (Some(token), Some(phase)) = (&self.request, CURRENT_PHASE.get()) {
            token.record_phase(phase);
        }
    }
}

/// The one cooperative interruption point. Loop heads, hook loops and solver retries call it.
#[inline]
#[cfg_attr(debug_assertions, track_caller)]
pub fn check() -> Result<(), Stop> {
    match REGISTRY.with(|registry| registry.borrow().raised()) {
        None => Ok(()),
        Some(cause) => Err(Stop::mint(cause)),
    }
}

/// Whether this thread's request token has been cancelled, without spending execution polls.
#[must_use]
pub fn request_cancelled() -> bool {
    REGISTRY.with(|registry| registry.borrow().request_cancelled())
}

/// Checks whether this thread's request token has been cancelled without spending `RunPolls` or
/// `PollBudget`. When cancelled, records the active [`StopPhase`] on the token (if none was
/// recorded yet) and returns `true`.
#[inline]
#[must_use]
pub fn check_cancelled() -> bool {
    REGISTRY.with(|registry| {
        let registry = registry.borrow();
        if registry.request_cancelled() {
            registry.record_current_phase();
            true
        } else {
            false
        }
    })
}

/// Spend `work` polls of the enclosing [`with_poll_budget`] scope's budget at once, or all that
/// remain if fewer do, without raising anything: the next [`check`] past the budget raises.
/// With no budget in force it does nothing, so a computation outside such a scope is unchanged.
///
/// For work done between two polls that is not bounded by a constant, such as a walk over every
/// node of a term the computation builds: charged by the nodes it visits, the walk counts as the
/// polls a traversal polling at each node would make. Without that, a loop that polls once per
/// round while each round walks a term growing by one node per round spends a budget of `n`
/// polls on about `n²/2` nodes, and the budget no longer bounds the computation's work. A walk
/// charges after it ends, so the budget bounds the work to the budget plus one walk; the walks
/// the simplifier charges (its path condition's, `simplify::replace_terms_bottom_up` and
/// `simplify::term_contains_replacement_original`) visit each distinct node of a term once, so
/// one walk is bounded by the term's DAG size.
///
/// Every budget counts the charged work: the load-time checks' (`confluence::budgeted`,
/// `data_term::instance::budgeted`), a request-time record's ([`off_the_clock`],
/// `coverage::isolated`), and a run's count of polls ([`counting_run_polls`]), which a run's
/// bound of polls (`ExecutionOptions::max_polls`) bounds. A record or a bounded run ends sooner
/// than when only its polls were counted, which is its budget bounding its work.
pub(crate) fn charge(work: u64) {
    REGISTRY.with(|registry| {
        let registry = registry.borrow();
        if let Some(budget) = &registry.polls {
            budget
                .remaining
                .set(budget.remaining.get().saturating_sub(work));
        }
        if let Some(run) = &registry.run {
            run.charge(work);
        }
    });
}

/// Runs `action`, a run of the backend, and counts its polls: every [`check`] on this thread
/// while it runs that the solver's prelude and the request's cancellation pass, with the work
/// charged in their place ([`charge`]), except the work set aside from the run
/// ([`off_the_run_count`]: work done only to describe the run, and the inside of a solver query,
/// which counts one poll, [`as_one_poll`]). With `bound`, the poll that finds the count at the
/// bound, and every later one, raises [`StopCause::PollBound`] instead, uncounted. Returns
/// `action`'s value and the count.
///
/// The count is a function of the run's own work: backend work is single-threaded and its
/// choices are functions of its inputs, every memo it is served from within the run is opened
/// by the run's outermost scopes and closed with them, and the state that outlives a request
/// (a solver's caches and its prelude's check) is inside the queries, which count one poll
/// whatever they find there. So a run counts the same polls, and a bound stops it at the same
/// poll, on a fresh backend and on one that served other requests first.
///
/// A count opened inside another replaces it while it runs, and adds its polls to it when it
/// ends; a [`detached`] computation (a definition loaded on first use) counts in none. Restored
/// on every exit, also when `action` unwinds.
pub(crate) fn counting_run_polls<T>(bound: Option<u64>, action: impl FnOnce() -> T) -> (T, u64) {
    struct Restore(Option<Option<RunPolls>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(previous) = self.0.take() {
                REGISTRY.with(|registry| {
                    let mut registry = registry.borrow_mut();
                    let inner = registry.run.take();
                    if let (Some(outer), Some(inner)) = (&previous, inner) {
                        outer.charge(inner.used.get());
                    }
                    registry.run = previous;
                });
            }
        }
    }
    let previous = REGISTRY.with(|registry| {
        registry.borrow_mut().run.replace(RunPolls {
            used: Cell::new(0),
            bound,
        })
    });
    let restore = Restore(Some(previous));
    let value = action();
    let used = REGISTRY.with(|registry| {
        registry
            .borrow()
            .run
            .as_ref()
            .map_or(0, |run| run.used.get())
    });
    drop(restore);
    (value, used)
}

/// Runs `action` off the count of polls of the enclosing run ([`counting_run_polls`]), and
/// restores the count afterwards, also when `action` unwinds: its polls and charges count in
/// no run, and a run's bound of polls neither stops it nor is spent by it. Every other signal
/// stays in force inside, a poll budget installed inside bounds it, and a count opened inside
/// counts its own run.
///
/// For work done only to describe a run to its caller (an in-process caller's code, coverage
/// records, a state match, an effect observer, `coverage::isolated`), so that a run counts the
/// same polls with or without it, as its result is the same; and for the inside of a solver
/// query ([`as_one_poll`]).
pub(crate) fn off_the_run_count<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(Option<Option<RunPolls>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(run) = self.0.take() {
                REGISTRY.with(|registry| registry.borrow_mut().run = run);
            }
        }
    }
    let _restore = Restore(Some(
        REGISTRY.with(|registry| registry.borrow_mut().run.take()),
    ));
    action()
}

/// Runs `action`, one query of a solver, as one poll of the enclosing run
/// ([`counting_run_polls`]): the run counts one poll for it, or the bound refuses that poll and
/// the query does not start, and `action` itself runs off the run's count
/// ([`off_the_run_count`]).
///
/// The polls inside a query depend on what outlives the request: whether the solver's caches
/// hold the query's answer or its preparation, whether the prelude was checked by an earlier
/// request, and, under a solver budget of time, how many attempts the clock let fail. None of
/// that is the run's work, so none of it may move the run's count. The solver's own work is
/// bounded without the run's bound: by its budget of resource units or time for each attempt,
/// its limit of attempts, and the caps of its translation. Its polls inside still observe every
/// other signal, and a poll budget installed around the query.
#[cfg_attr(not(feature = "z3"), allow(dead_code))]
pub(crate) fn as_one_poll<T>(action: impl FnOnce() -> Stoppable<T>) -> Stoppable<T> {
    let refused =
        REGISTRY.with(|registry| registry.borrow().run.as_ref().and_then(RunPolls::spend));
    if let Some(cause) = refused {
        return Err(Stop::mint(cause));
    }
    off_the_run_count(action)
}

/// Bytes of native stack that must remain when the simplifier enters a call of
/// `simplify_with_budget` or `simplify_predicate_with_budget`, the points at which it checks the
/// stack (`with_stack_headroom`); with less, the call runs on a new segment or stops.
///
/// The zone must hold the deepest stretch of the same thread between two checks: the frames of
/// one level of simplifier recursion (at most 3.0 KiB in a release build, 4.0 KiB at opt-level 1
/// with debug assertions, the `dev` profile, and 17.3 KiB unoptimized: the distance between
/// consecutive checks along ground function chains `f^N(a)`, `h(…h(a, a)…, a)`, `g(w^N(a))` with
/// `g(w(X)) = w(g(X))`, and list counts over `cons` that add with `INT.add` once or twice per
/// level), plus the matching, builtin hooks, and SMT solver call that run on the thread between
/// two checks. Unoptimized (opt-level 0, the `debugging` profile), a whole simplification of a
/// conditional equation whose condition Z3 decides takes 62 KiB of stack from its entry, and the
/// Z3 call on such a condition alone takes 23 KiB (both measured by stack painting); the zone is
/// twice the whole simplification.
///
/// So a walk between two checks must not take stack in proportion to the height of a term: the
/// simplifier reaches the zone with the rest of a deep term still below it whenever its descent
/// takes more stack per level of the term than `nesting` provides (as an equation's does when its
/// result nests several function applications for each level of the argument it consumes), and such
/// a walk would then overrun the zone and abort the process. The walks the simplifier runs on terms
/// of any height keep their pending work on the heap instead, after a few levels of recursion at
/// most: definedness (`definedness::ceil_term`), apartness (`Term::apart_with`, eight levels,
/// `RECURSIVE_APART_LEVELS`), `Eq` and `Ord` for `Term` (eight levels,
/// `RECURSIVE_COMPARISON_LEVELS`), and the `KEQUAL` hook. The zone does not bound walks over the definition's own patterns (matching a
/// left-hand side, instantiating a right-hand side), which take stack in proportion to the height
/// of the definition's rules; the translation of a condition for the SMT solver and the solver
/// itself; hooks other than `KEQUAL` that walk their operands (`SUBSTITUTION`); or the derived
/// `Clone`, `Hash` and `Eq` of predicates, which a predicate's simplification applies to the rest
/// of a chain of connectives. Those take the stack `nesting::with_stack` provides for the height of
/// the operation's patterns, which holds them while the simplifier's descent stays within the
/// per-level bound there.
///
/// The zone is also a floor below which a thread simplifies nothing, so it stays well under the
/// smallest thread stacks embedders commonly run (512 KiB, the macOS default for secondary
/// threads). The stack that `nesting` provides for the recursive passes over patterns and
/// definitions keeps the same zone beyond what those passes take.
pub(crate) const STACK_RED_ZONE: usize = 128 * 1024;

/// Bytes of native stack left on the current thread, when they are known.
///
/// The resource is bytes of this thread's stack, and only the OS knows its bounds, which
/// `stacker` reads for every native thread whoever created it. The bounds of a thread that
/// `stacker` cannot read, and of every wasm32 build, where the engine's call-stack limit is
/// invisible to the module, are unknown, and a guard on them admits everything.
#[inline]
pub(crate) fn remaining_stack() -> Option<usize> {
    #[cfg(not(target_family = "wasm"))]
    {
        stacker::remaining_stack()
    }
    #[cfg(target_family = "wasm")]
    {
        None
    }
}

/// Whether the current thread has less than `STACK_RED_ZONE` bytes of stack left; an unknown
/// remaining stack never counts as exhausted.
#[inline]
fn stack_exhausted() -> bool {
    remaining_stack().is_some_and(|remaining| remaining < STACK_RED_ZONE)
}

/// The native stack of each segment [`with_stack_headroom`] runs the simplifier's recursion on:
/// a few thousand levels of it in a release build, so that the mapping is paid once per few
/// thousand levels. It is far above `STACK_RED_ZONE`, which the work on a fresh segment needs.
#[cfg(not(target_family = "wasm"))]
const SIMPLIFICATION_SEGMENT: usize = 16 << 20;

std::thread_local! {
    /// The bytes of the segments [`with_stack_headroom`] holds on this thread, and the most it may
    /// hold (`nesting::with_simplification_stack_budget`).
    static SIMPLIFICATION_SEGMENTS: Cell<(usize, usize)> =
        const { Cell::new((0, crate::nesting::SIMPLIFICATION_STACK_BUDGET)) };
}

/// The bytes of the segments [`with_stack_headroom`] holds on every thread of the process, which
/// stay within `nesting::SIMPLIFICATION_STACK_PROCESS_BUDGET`.
#[cfg(not(target_family = "wasm"))]
static PROCESS_SEGMENTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Count one more segment of `segment` bytes in `total` if the count stays within `budget`, and
/// say whether it did.
#[cfg(not(target_family = "wasm"))]
fn reserve_segment(total: &std::sync::atomic::AtomicUsize, segment: usize, budget: usize) -> bool {
    total
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |held| {
            held.checked_add(segment)
                .filter(|holding| *holding <= budget)
        })
        .is_ok()
}

/// The budget of the segments the simplifier's recursion may hold on this thread while `work`
/// runs; see `nesting::with_simplification_stack_budget`.
pub(crate) fn with_segment_budget<R>(budget: usize, work: impl FnOnce() -> R) -> R {
    struct Restore(usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            SIMPLIFICATION_SEGMENTS.with(|segments| segments.set((segments.get().0, self.0)));
        }
    }
    let previous = SIMPLIFICATION_SEGMENTS.with(|segments| {
        let (held, previous) = segments.get();
        segments.set((held, budget));
        previous
    });
    let _restore = Restore(previous);
    work()
}

/// Run `work`, one level of the simplifier's recursion, with at least `STACK_RED_ZONE` bytes of
/// native stack. On a thread with that much left it runs inline: the check the simplifier has
/// always made at each level, and nothing more. Below it, `work` and the recursion under it run on
/// a new segment of `SIMPLIFICATION_SEGMENT` bytes, while the segments held on this thread stay
/// within the thread's budget and those held on every thread within the process's; past either,
/// or when the system refuses to map the segment, it stops with [`StopCause::StackExhausted`]
/// naming that limit, without running.
///
/// So a recursion takes stack only as deep as it goes: an operation that stays within its
/// thread's stack maps nothing, and one that recurses deeper pays one mapping per segment.
#[inline]
#[cfg_attr(debug_assertions, track_caller)]
pub(crate) fn with_stack_headroom<R, E: From<Stop>>(
    work: impl FnOnce() -> Result<R, E>,
) -> Result<R, E> {
    if stack_exhausted() {
        on_new_segment(work)
    } else {
        work()
    }
}

/// On wasm32 the remaining stack is unknown, so it is never exhausted and no segment is mapped.
#[cfg(target_family = "wasm")]
fn on_new_segment<R, E: From<Stop>>(work: impl FnOnce() -> Result<R, E>) -> Result<R, E> {
    work()
}

#[cfg(not(target_family = "wasm"))]
#[cold]
#[cfg_attr(debug_assertions, track_caller)]
fn on_new_segment<R, E: From<Stop>>(work: impl FnOnce() -> Result<R, E>) -> Result<R, E> {
    on_new_segment_within(
        &PROCESS_SEGMENTS,
        crate::nesting::SIMPLIFICATION_STACK_PROCESS_BUDGET,
        SIMPLIFICATION_SEGMENT,
        work,
    )
}

/// [`on_new_segment`] with the process's count and budget and the segment's size given:
/// `process` holds the bytes of the segments held on every thread, which stay within
/// `process_budget`, and the segment is `segment` bytes.
#[cfg(not(target_family = "wasm"))]
#[cfg_attr(debug_assertions, track_caller)]
fn on_new_segment_within<R, E: From<Stop>>(
    process: &std::sync::atomic::AtomicUsize,
    process_budget: usize,
    segment: usize,
    work: impl FnOnce() -> Result<R, E>,
) -> Result<R, E> {
    struct Release<'a> {
        held: usize,
        segment: usize,
        process: &'a std::sync::atomic::AtomicUsize,
    }
    impl Drop for Release<'_> {
        fn drop(&mut self) {
            SIMPLIFICATION_SEGMENTS.with(|segments| segments.set((self.held, segments.get().1)));
            self.process.fetch_sub(self.segment, Ordering::Relaxed);
        }
    }
    let (held, budget) = SIMPLIFICATION_SEGMENTS.with(Cell::get);
    let Some(holding) = held
        .checked_add(segment)
        .filter(|holding| *holding <= budget)
    else {
        return Err(Stop::out_of_stack(StackLimit::ThreadBudget(budget)).into());
    };
    if !reserve_segment(process, segment, process_budget) {
        return Err(Stop::out_of_stack(StackLimit::ProcessBudget(process_budget)).into());
    }
    SIMPLIFICATION_SEGMENTS.with(|segments| segments.set((holding, budget)));
    let _release = Release {
        held,
        segment,
        process,
    };
    match crate::nesting::map_segment(segment, work) {
        Ok(result) => result,
        Err(refused) => Err(Stop::out_of_stack(StackLimit::MappingRefused(refused)).into()),
    }
}

type CancelHookEntry = (u64, Option<StopPhase>, Box<dyn Fn() + Send + 'static>);

#[derive(Default)]
struct CancellationState {
    cancelled: AtomicBool,
    stop_phase: AtomicU8,
    #[cfg_attr(not(feature = "z3"), allow(dead_code))]
    next_id: AtomicU64,
    hooks: Mutex<Vec<CancelHookEntry>>,
}

impl CancellationState {
    fn record_phase(&self, phase: StopPhase) {
        let _ = self.stop_phase.compare_exchange(
            0,
            phase.to_code(),
            Ordering::AcqRel,
            Ordering::Acquire,
        );
    }
}

/// A cheaply clonable signal used to cancel one in-process backend request.
#[derive(Clone, Default)]
pub struct CancellationToken(Arc<CancellationState>);

impl fmt::Debug for CancellationToken {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CancellationToken")
            .field("cancelled", &self.is_cancelled())
            .field("stop_phase", &self.stop_phase())
            .finish()
    }
}

impl CancellationToken {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cancel(&self) {
        self.0.cancelled.store(true, Ordering::Release);
        // Invoke registered interrupt hooks while holding the lock so `CancelHookGuard::drop`
        // cannot drop the underlying resource (for example a Z3 `Context`) concurrently with its
        // interrupt callback.
        let mut hooks = self
            .0
            .hooks
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for (_, phase, hook) in hooks.drain(..) {
            if let Some(phase) = phase {
                self.0.record_phase(phase);
            }
            hook();
        }
    }

    pub fn is_cancelled(&self) -> bool {
        self.0.cancelled.load(Ordering::Acquire)
    }

    /// The first coarse execution phase observed when this token cancelled, if any.
    #[must_use]
    pub fn stop_phase(&self) -> Option<StopPhase> {
        StopPhase::from_code(self.0.stop_phase.load(Ordering::Acquire))
    }

    fn record_phase(&self, phase: StopPhase) {
        self.0.record_phase(phase);
    }

    /// Install this token as the request token for `action`; restores the previous one on exit,
    /// including when `action` panics.
    pub fn scope<T>(&self, action: impl FnOnce() -> T) -> T {
        let previous =
            REGISTRY.with(|registry| registry.borrow_mut().request.replace(self.clone()));
        let _restore = RequestGuard(previous);
        action()
    }
}

/// Unregisters a cancel hook installed via [`register_cancel_hook`] on drop, synchronizing with
/// any concurrent [`CancellationToken::cancel`] call before returning.
#[cfg_attr(not(feature = "z3"), allow(dead_code))]
#[must_use = "hold the guard until the interruptible resource finishes"]
pub(crate) struct CancelHookGuard {
    state: Option<(Arc<CancellationState>, u64)>,
}

impl Drop for CancelHookGuard {
    fn drop(&mut self) {
        if let Some((state, id)) = self.state.take() {
            let mut hooks = state
                .hooks
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(position) = hooks.iter().position(|(entry_id, _, _)| *entry_id == id) {
                let _ = hooks.swap_remove(position);
            }
        }
    }
}

/// Registers a thread-safe interrupt `hook` on the current thread's active [`CancellationToken`],
/// if any. If the token is already cancelled, `hook` is invoked immediately and a no-op guard is
/// returned. Dropping the returned guard unregisters `hook` under the token's lock before the
/// caller drops the resource `hook` interrupts.
///
/// The hook must be non-blocking and must not acquire any backend locks or touch `REGISTRY`.
#[cfg_attr(not(feature = "z3"), allow(dead_code))]
pub(crate) fn register_cancel_hook(
    phase: Option<StopPhase>,
    hook: impl Fn() + Send + 'static,
) -> CancelHookGuard {
    let token = REGISTRY.with(|registry| registry.borrow().request.clone());
    let Some(token) = token else {
        return CancelHookGuard { state: None };
    };
    let effective_phase = phase.or_else(|| CURRENT_PHASE.get());
    let mut hooks = token
        .0
        .hooks
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if token.0.cancelled.load(Ordering::Acquire) {
        if let Some(phase) = effective_phase {
            token.0.record_phase(phase);
        }
        hook();
        return CancelHookGuard { state: None };
    }
    let id = token.0.next_id.fetch_add(1, Ordering::Relaxed);
    hooks.push((id, effective_phase, Box::new(hook)));
    drop(hooks);
    CancelHookGuard {
        state: Some((Arc::clone(&token.0), id)),
    }
}

struct RequestGuard(Option<CancellationToken>);

thread_local! {
    /// Monotonic counter of host-dependent stack/hook stops minted on this thread, unaffected by
    /// [`detached`] (which replaces `REGISTRY` with `Registry::EMPTY` to isolate request-scoped
    /// stops). Read via [`observing_host_stops`].
    static HOST_STACK_STOPS: Cell<u64> = const { Cell::new(0) };
}

fn record_host_stop() {
    HOST_STACK_STOPS.with(|count| count.set(count.get().wrapping_add(1)));
}

/// Runs `action` and returns whether any host-dependent stack or hook stop
/// ([`StopCause::StackExhausted`] or host-dependent [`StopCause::HookExhausted`]) was minted on
/// this thread during `action`, including inside nested [`detached`] scopes.
pub fn observing_host_stops<T>(action: impl FnOnce() -> T) -> (T, bool) {
    let before = HOST_STACK_STOPS.get();
    let value = action();
    (value, HOST_STACK_STOPS.get() != before)
}

/// Runs `action` with no request cancellation, no solver prelude signal, no step deadline and no
/// poll budget in force on this thread, and restores them afterwards: a computation whose result
/// is cached with a definition (the load-time critical-pair check) must not depend on the request
/// that happens to load it. Stops `action` arms itself (its own poll budget) still apply inside.
pub(crate) fn detached<T>(action: impl FnOnce() -> T) -> T {
    let saved =
        REGISTRY.with(|registry| std::mem::replace(&mut *registry.borrow_mut(), Registry::EMPTY));
    let _restore = DetachedGuard(Some(saved));
    action()
}

struct DetachedGuard(Option<Registry>);

impl Drop for DetachedGuard {
    fn drop(&mut self) {
        if let Some(saved) = self.0.take() {
            REGISTRY.with(|registry| *registry.borrow_mut() = saved);
        }
    }
}

impl Drop for RequestGuard {
    fn drop(&mut self) {
        let previous = self.0.take();
        REGISTRY.with(|registry| registry.borrow_mut().request = previous);
    }
}

/// A solver's prelude-failure signal, raised once with the failure and shared by every clone of
/// the solver, so every operation using the solver observes a failure found by any of them.
#[derive(Clone, Debug, Default)]
pub struct PreludeSignal(Arc<OnceLock<PreludeFailure>>);

impl PreludeSignal {
    /// Raise the signal. A prelude is checked once, so its failure does not change; a second
    /// raise keeps the first failure.
    #[cfg_attr(not(feature = "z3"), allow(dead_code))]
    pub(crate) fn raise(&self, failure: PreludeFailure) {
        let _first_failure_kept = self.0.set(failure);
    }

    pub fn failure(&self) -> Option<&PreludeFailure> {
        self.0.get()
    }

    fn same_signal(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// Install `signal` for the rest of the enclosing scope unless it is installed already; the
/// returned guard uninstalls it, including on unwinding.
fn install(signal: &PreludeSignal) -> Option<SolverGuard> {
    REGISTRY.with(|registry| {
        let mut registry = registry.borrow_mut();
        if registry
            .solvers
            .iter()
            .any(|installed| installed.same_signal(signal))
        {
            None
        } else {
            registry.solvers.push(signal.clone());
            Some(SolverGuard)
        }
    })
}

struct SolverGuard;

impl Drop for SolverGuard {
    fn drop(&mut self) {
        // Guards live in nested scopes, so the signal a guard installed is the last one.
        REGISTRY.with(|registry| registry.borrow_mut().solvers.pop());
    }
}

/// Install `signal` for `body` without polling, as [`operation`] installs its solver's signal;
/// tests observe the registry through it.
#[cfg(test)]
pub(crate) fn with_prelude_signal<T>(signal: &PreludeSignal, body: impl FnOnce() -> T) -> T {
    let _installed = install(signal);
    body()
}

/// The operation boundary.
///
/// Installs `solver`'s prelude signal for `body` unless it is already installed (pointer
/// equality), so every loop inside observes a prelude failure found by any operation sharing the
/// solver. Polls on entry: a request that was cancelled before it starts, or a solver whose prelude
/// already failed, does not run. On exit it polls the solver's prelude signal, so a prelude
/// failure found during a refinement whose stop was dismissed is still the operation's result;
/// `body`'s value is then discarded, so `body` publishes its own stops in-band rather than
/// returning a [`Stop`].
#[cfg_attr(debug_assertions, track_caller)]
pub fn operation<T>(solver: &dyn SmtSolver, body: impl FnOnce() -> T) -> Stoppable<T> {
    let signal = solver.prelude_signal();
    let _installed = signal.and_then(install);
    check()?;
    let value = body();
    match signal.and_then(PreludeSignal::failure) {
        None => Ok(value),
        Some(failure) => Err(Stop::solver_prelude(failure.clone())),
    }
}

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    /// The time this thread spent off the clock ([`off_the_clock`]) so far.
    static OFF_THE_CLOCK: Cell<std::time::Duration> =
        const { Cell::new(std::time::Duration::ZERO) };
}

/// The time this thread has spent off the clock so far ([`off_the_clock`]): a step's measured
/// time leaves out what it spent there (`timeout::StepTimer`).
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn time_off_the_clock() -> std::time::Duration {
    OFF_THE_CLOCK.get()
}

/// Runs `action`, work that only describes a run to its caller, off the run's clock, with a
/// budget of `polls` polls of its own ([`with_poll_budget`]); returns its value and whether it
/// spent the budget.
///
/// While it runs the step deadline is lifted, so the clock never stops it; afterwards the
/// deadline is restored moved later by the time it took, and that time is added to
/// [`time_off_the_clock`], which a step's moving-average measurement leaves out. So the step
/// meets its deadline at the same point of its own work as without `action`. The budget bounds
/// `action`'s work instead, as a function of the work alone: its polls and the nodes of the walks
/// charged in their place ([`charge`]). It is also off the run's count of polls
/// ([`off_the_run_count`]), so the run counts the same polls, and its bound of polls stops it at
/// the same point, as without `action`. A cancellation of the request and a
/// failed solver prelude stay visible inside it: such a stop ends the run at its next poll in
/// any case. Restored on every exit.
///
/// It moves only the registry's current deadline, which is one level deep: a [`DeadlineGuard`]
/// saves the deadline it replaces and restores that saved value when it drops. A record never
/// runs under nested step deadlines, since records are taken only inside `execute`, which arms
/// one deadline per step (`rewrite::execute`, `StepTimeoutController::begin_step`), and nothing
/// a step runs arms another. If one did, the enclosing step's restored deadline would not be
/// moved, so that step would be charged the time spent here: it would meet its deadline that
/// much earlier in its own work than without `action`.
pub(crate) fn off_the_clock<T>(polls: u64, action: impl FnOnce() -> T) -> (T, bool) {
    lifting_the_deadline(|| {
        // The budget's stop is the record's own and is dismissed inside it; the mode is not read.
        // Work off the run's clock is off its count of polls too: it describes the run.
        let (value, record) = off_the_run_count(|| {
            with_poll_budget(
                polls,
                StepTimeoutMode::Manual(std::time::Duration::ZERO),
                action,
            )
        });
        (value, record.budget_exhausted)
    })
}

/// Runs `action`, work the run does for itself whose time must not decide its outcome, off the
/// run's clock with a budget of `polls` polls of its own, as [`off_the_clock`] does, but on the
/// run's count of polls ([`counting_run_polls`]): returns its value and whether it spent the
/// budget.
///
/// Its polls and charges count in the run as the run's own, so the run's bound of polls stops
/// it, and is spent by it, as it stops and is spent by any work of the run; `polls` bounds it
/// besides. A poll the budget refuses is counted in the run all the same, as is every poll the
/// run's bound lets pass. The step deadline is lifted as by [`off_the_clock`], so the clock
/// never stops it, and the step meets its deadline at the same point of its own work; the run's
/// count bounds it instead, as a function of the work alone. Restored on every exit.
pub(crate) fn off_the_clock_counted<T>(polls: u64, action: impl FnOnce() -> T) -> (T, bool) {
    lifting_the_deadline(|| {
        // The budget's stop is the caller's own and is dismissed inside it; the mode is not read.
        let (value, record) = with_poll_budget(
            polls,
            StepTimeoutMode::Manual(std::time::Duration::ZERO),
            action,
        );
        (value, record.budget_exhausted)
    })
}

/// Runs `action` with the step deadline lifted, and restores it moved later by the time `action`
/// took, which is added to [`time_off_the_clock`] ([`off_the_clock`]). Restored on every exit.
fn lifting_the_deadline<T>(action: impl FnOnce() -> T) -> T {
    #[cfg(not(target_arch = "wasm32"))]
    struct Restore {
        started: Instant,
        deadline: Option<(Instant, StepTimeoutMode)>,
    }
    #[cfg(not(target_arch = "wasm32"))]
    impl Drop for Restore {
        fn drop(&mut self) {
            let elapsed = self.started.elapsed();
            let deadline = self
                .deadline
                .map(|(deadline, mode)| (deadline.checked_add(elapsed).unwrap_or(deadline), mode));
            REGISTRY.with(|registry| registry.borrow_mut().deadline = deadline);
            OFF_THE_CLOCK.set(OFF_THE_CLOCK.get().saturating_add(elapsed));
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    let _restore = Restore {
        started: Instant::now(),
        deadline: REGISTRY.with(|registry| registry.borrow_mut().deadline.take()),
    };
    action()
}

/// Meet a stop for lack of native stack and dismiss it, as a site that only refines a sound
/// outcome does ([`Stop::forgo_refinement`]): the enclosing [`counting_stack_stops`] counts it.
/// For a test that needs such a stop inside work without recursing deeper than the stack.
#[cfg(all(test, not(target_family = "wasm")))]
pub(crate) fn dismiss_a_stack_stop() {
    Stop::out_of_stack(StackLimit::ThreadBudget(0)).forgo_refinement();
}

/// Runs `action` with no [`OperationRecord`] open, and restores the enclosing one afterwards,
/// also when `action` unwinds: a stop for lack of native stack minted inside, and a solver's
/// `Unknown` answer received inside, are recorded by no [`with_operation_record`] (or
/// [`counting_stack_stops`]) scope around it. For work that only describes a run to its caller
/// (`coverage::isolated`), whose stops and answers are no part of the run.
pub(crate) fn uncounted_stack_stops<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(Option<Cell<OperationRecord>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let record = self.0.take();
            REGISTRY.with(|registry| registry.borrow_mut().record = record);
        }
    }
    let _restore = Restore(REGISTRY.with(|registry| registry.borrow_mut().record.take()));
    action()
}

/// What one operation met that its outcome does not show and that is no function of its
/// inputs ([`with_operation_record`]).
///
/// Both counts are facts about the run of the operation, not about what it computed: a caller
/// that promises its outcome is a function of its inputs (a cached answer, a verdict) reads them
/// to know whether the outcome may rest on something else.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OperationRecord {
    /// The `Unknown` answers of the solver the work received: an `Unknown` from
    /// [`SmtSolver::is_sat`] or [`SmtSolver::check_predicates`], and an `Unknown` from
    /// [`SmtSolver::get_model`] other than the one that reports an approximate model (a fact
    /// about the query), each counted once, where it reaches the work that asked, after the
    /// solver's own retries. Such an answer is a fact about the solver's bounds and
    /// incompleteness, not about the query: the work treats it as "not decided", so a condition
    /// it answered stays undecided, while a condition left undecided on decided answers alone
    /// (one the definition does not determine) adds nothing here. Counted where the work
    /// queries through a counting solver (`smt::UndecidedCounting`): every operation of the
    /// `k-rust` facade does (`Backend::with_solver`), as do the backend's executions, proofs and
    /// equation-condition decisions.
    ///
    /// [`SmtSolver::is_sat`]: crate::smt::SmtSolver::is_sat
    /// [`SmtSolver::check_predicates`]: crate::smt::SmtSolver::check_predicates
    /// [`SmtSolver::get_model`]: crate::smt::SmtSolver::get_model
    pub unknown_answers: usize,
    /// The stops for lack of native stack ([`StopCause::StackExhausted`]) minted on the thread
    /// while the work ran, whether they ended a computation or a site that only refines a sound
    /// outcome dismissed them ([`Stop::forgo_refinement`]): such a stop leaves no trace in the
    /// outcome, and whether it happens depends on the thread's stack and on the stack other
    /// threads hold. A hook module's exhaustion of its `Time` or `Stack`
    /// ([`StopCause::HookExhausted`]; any resource but `Fuel` and `Memory`) is counted here too:
    /// it depends on the host's clock or engine, not on the module and the application.
    pub stack_stops: usize,
}

impl OperationRecord {
    /// Whether the work met either.
    #[must_use]
    pub const fn any(self) -> bool {
        self.unknown_answers > 0 || self.stack_stops > 0
    }

    const fn plus(self, other: Self) -> Self {
        Self {
            unknown_answers: self.unknown_answers.saturating_add(other.unknown_answers),
            stack_stops: self.stack_stops.saturating_add(other.stack_stops),
        }
    }
}

/// Note in the innermost open [`OperationRecord`], if any, that the work received an `Unknown`
/// answer of its solver (`smt::UndecidedCounting`, once per answer).
pub(crate) fn note_unknown_answer() {
    REGISTRY.with(|registry| {
        if let Some(record) = &registry.borrow().record {
            record.set(OperationRecord {
                unknown_answers: record.get().unknown_answers.saturating_add(1),
                ..record.get()
            });
        }
    });
}

/// Runs `action` and returns what it met ([`OperationRecord`]): the solver's `Unknown` answers
/// it received and the stops for lack of native stack minted on this thread while it ran.
///
/// The scope composes with every other scope on the thread: it leaves an enclosing poll budget
/// ([`with_poll_budget`]) and step deadline in force, and when it ends it adds its record to the
/// enclosing [`OperationRecord`], if one is open, so a scope opened around work that opens others
/// (the backend's own counts of stack stops included) records everything inside. A [`detached`]
/// computation inside (a definition loaded on first use) and work that only describes a run
/// (`coverage::isolated`) are recorded in neither. Restored on every exit, also when `action`
/// unwinds.
///
/// A host reads it around one operation whose outcome it must know to be a function of the
/// operation's inputs: krs reads it around the evaluation of a view, kink around its
/// judgements of a run.
pub fn with_operation_record<T>(action: impl FnOnce() -> T) -> (T, OperationRecord) {
    let open = StackStopCount::start();
    let value = action();
    let record = open.finish_record();
    (value, record)
}

/// The stops for lack of native stack the innermost open [`OperationRecord`] of this thread
/// counted so far, 0 where none is open: read inside [`counting_stack_stops`] where no record is
/// open within it, the stops it has counted up to now. A record open within it adds its count
/// only when it closes, so a reader inside one sees that one's.
pub(crate) fn stack_stops_so_far() -> usize {
    REGISTRY.with(|registry| {
        registry
            .borrow()
            .record
            .as_ref()
            .map_or(0, |record| record.get().stack_stops)
    })
}

/// Runs `action` and counts the stops for lack of native stack ([`StopCause::StackExhausted`])
/// minted on this thread while it runs ([`OperationRecord::stack_stops`]); see
/// [`with_operation_record`], whose record it opens.
pub(crate) fn counting_stack_stops<T>(action: impl FnOnce() -> T) -> (T, usize) {
    let (value, record) = with_operation_record(action);
    (value, record.stack_stops)
}

/// An open count of stack stops on this thread: [`counting_stack_stops`] as a guard, for a
/// caller that cannot run its work inside a closure (the term simplifier's routed level,
/// `simplify::simplify_on_stack`, keeps the record's state off its recursive frame). The count
/// is closed by [`StackStopCount::finish`], or by the drop, also when the work unwinds; counts
/// close in the reverse order they start. It is an [`OperationRecord`] scope: what it records
/// is added to the enclosing one when it closes.
pub(crate) struct StackStopCount {
    /// The enclosing record, restored at the close with this one's added.
    previous: Option<Cell<OperationRecord>>,
}

impl StackStopCount {
    pub(crate) fn start() -> Self {
        Self {
            previous: REGISTRY.with(|registry| {
                registry
                    .borrow_mut()
                    .record
                    .replace(Cell::new(OperationRecord::default()))
            }),
        }
    }

    /// The stops counted since [`StackStopCount::start`], closing the count.
    pub(crate) fn finish(self) -> usize {
        self.finish_record().stack_stops
    }

    /// What was recorded since [`StackStopCount::start`], closing the record.
    fn finish_record(self) -> OperationRecord {
        REGISTRY.with(|registry| {
            registry
                .borrow()
                .record
                .as_ref()
                .map_or_else(OperationRecord::default, Cell::get)
        })
    }

    /// Closes the count, adding to the enclosing record what it recorded but its stops for lack
    /// of native stack (a hook module's host-dependent exhaustion among them): for work set aside whose stops the work that replaces it meets again and
    /// counts there (`step::successor_introduced_count`, whose successor normalizes itself), so
    /// that each is counted once.
    pub(crate) fn withdraw(self) {
        REGISTRY.with(|registry| {
            if let Some(record) = &registry.borrow().record {
                record.set(OperationRecord {
                    stack_stops: 0,
                    ..record.get()
                });
            }
        });
    }
}

impl Drop for StackStopCount {
    fn drop(&mut self) {
        let previous = self.previous.take();
        REGISTRY.with(|registry| {
            let mut registry = registry.borrow_mut();
            let inner = registry
                .record
                .take()
                .map_or_else(OperationRecord::default, Cell::into_inner);
            registry.record = previous.map(|outer| Cell::new(outer.get().plus(inner)));
        });
    }
}

/// Runs `action` with at most `polls` polls of [`check`] passing on this thread: every later poll
/// raises `StopCause::Deadline(mode)`, as a passed deadline of that mode would, so every site the
/// stop crosses treats it as it treats a deadline. Unlike a deadline, the budget is spent by the
/// computation's own polls, so where it stops the computation is a function of the computation
/// alone, not of the time it takes on a loaded host or of the clock (which wasm32 lacks). Once
/// spent it stays spent for the rest of the scope, so a stop a site dismisses is raised again at
/// the next poll.
///
/// The budget replaces an enclosing one for the scope and is restored when the scope ends,
/// including on unwinding; a budget installed under it is the only one in force while it runs.
/// The count of polls of an enclosing run ([`counting_run_polls`]) is no budget of this kind: it
/// goes on counting inside, unless the work is set aside from it ([`off_the_run_count`]).
/// Returns `action`'s value and what the scope met ([`PollBudgetRecord`]).
///
/// A host bounds an operation it runs on this thread with it where the bound must not depend on
/// the host's speed or load (krs bounds the evaluation of a view so).
pub fn with_poll_budget<T>(
    polls: u64,
    mode: StepTimeoutMode,
    action: impl FnOnce() -> T,
) -> (T, PollBudgetRecord) {
    struct Restore(Option<PollBudget>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            REGISTRY.with(|registry| registry.borrow_mut().polls = previous);
        }
    }
    let budget = PollBudget {
        remaining: Cell::new(polls),
        mode,
        record: Cell::new(PollBudgetRecord::default()),
    };
    let previous = REGISTRY.with(|registry| registry.borrow_mut().polls.replace(budget));
    let restore = Restore(previous);
    let value = action();
    let record = REGISTRY.with(|registry| {
        registry
            .borrow()
            .polls
            .as_ref()
            .map_or_else(PollBudgetRecord::default, |budget| budget.record.get())
    });
    drop(restore);
    (value, record)
}

/// Arm the step deadline for the rest of the enclosing scope, keeping the earlier one (and its
/// mode) when a deadline is already armed; the returned guard restores the previous deadline.
/// Used only by `timeout::StepTimeoutController::begin_step`.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn arm_deadline(deadline: Instant, mode: StepTimeoutMode) -> DeadlineGuard {
    let previous = REGISTRY.with(|registry| {
        let mut registry = registry.borrow_mut();
        let previous = registry.deadline;
        registry.deadline = Some(match previous {
            Some(armed) if armed.0 <= deadline => armed,
            _ => (deadline, mode),
        });
        previous
    });
    DeadlineGuard { previous }
}

/// Restores the step deadline that `arm_deadline` replaced.
#[cfg(not(target_arch = "wasm32"))]
#[must_use = "the deadline is disarmed when the guard is dropped"]
pub(crate) struct DeadlineGuard {
    previous: Option<(Instant, StepTimeoutMode)>,
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for DeadlineGuard {
    fn drop(&mut self) {
        let previous = self.previous;
        REGISTRY.with(|registry| registry.borrow_mut().deadline = previous);
    }
}

// ---- `?` inside one module ---------------------------------------------------------------

/// The error type for `?` inside one module: both layers propagate. Never returned across a
/// module boundary; [`Layered::layered`] converts it there.
///
/// Both layers are boxed, so that the type is two words whatever the failure: every result of the
/// recursive simplifier holds one, and a frame of its recursion holds several such results, while
/// a stop or a failure is the exceptional outcome, whose allocation costs nothing on the paths
/// that answer (`simplify`'s `tests::recursion_stack`).
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Unwind<F> {
    Stop(Box<Stop>),
    Fail(Box<F>),
}

impl<F> From<Stop> for Unwind<F> {
    #[cold]
    fn from(stop: Stop) -> Self {
        Self::Stop(Box::new(stop))
    }
}

impl<F> Unwind<F> {
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the layered modules convert failures with `?` and the cross `From` pairs; no \
                      module maps an `Unwind` failure by hand yet"
        )
    )]
    pub(crate) fn map_fail<G>(self, map: impl FnOnce(F) -> G) -> Unwind<G> {
        match self {
            Self::Stop(stop) => Unwind::Stop(stop),
            Self::Fail(failure) => Unwind::Fail(Box::new(map(*failure))),
        }
    }
}

/// `impl From<F> for Unwind<F>` per failure type (a blanket impl would overlap `From<Stop>`), and
/// `impl From<G> for Unwind<F>` for each failure `G` that `F` wraps, so that `callee(..)??` in an
/// `Unwind<F>` function propagates a callee failure `G` through `F`'s wrapping variant. There is
/// deliberately no `From<Stop>` for any failure type.
macro_rules! unwind_failures {
    ($($failure:ty),* $(,)?) => {
        $(impl From<$failure> for Unwind<$failure> {
            #[cold]
            fn from(failure: $failure) -> Self {
                Self::Fail(Box::new(failure))
            }
        })*
    };
}

unwind_failures!(
    crate::builtin::BuiltinError,
    crate::simplify::SimplificationError,
    crate::implication::ImplicationError,
);

impl From<crate::builtin::BuiltinError> for Unwind<crate::simplify::SimplificationError> {
    #[cold]
    fn from(failure: crate::builtin::BuiltinError) -> Self {
        Self::Fail(Box::new(match failure {
            crate::builtin::BuiltinError::OpenPoint { points, term } => {
                crate::simplify::SimplificationError::OpenPoint { points, term }
            }
            failure => crate::simplify::SimplificationError::Builtin(failure),
        }))
    }
}

impl From<crate::simplify::SimplificationError> for Unwind<crate::implication::ImplicationError> {
    #[cold]
    fn from(failure: crate::simplify::SimplificationError) -> Self {
        Self::Fail(Box::new(
            crate::implication::ImplicationError::Simplification(failure),
        ))
    }
}

impl From<crate::matching::SortError> for Unwind<crate::implication::ImplicationError> {
    #[cold]
    fn from(failure: crate::matching::SortError) -> Self {
        Self::Fail(Box::new(crate::implication::ImplicationError::Subsorting(
            failure,
        )))
    }
}

/// Converts a module's internal `Unwind` result into the layered result it returns across the
/// module boundary: the stop outside, the failure inside.
pub(crate) trait Layered<T, F> {
    fn layered(self) -> Stoppable<Result<T, F>>;
}

impl<T, F> Layered<T, F> for Result<T, Unwind<F>> {
    #[inline]
    fn layered(self) -> Stoppable<Result<T, F>> {
        match self {
            Ok(value) => Ok(Ok(value)),
            Err(Unwind::Fail(failure)) => Ok(Err(*failure)),
            Err(Unwind::Stop(stop)) => Err(*stop),
        }
    }
}

// `Unwind` is two words whatever the failure, and the layering adds no bytes to a failure: the
// stop variant fits in its niche. A regression would grow the frames of the recursive simplifier
// that `STACK_RED_ZONE` is sized for, so the assertions hold wherever the red zone does. On wasm32
// the stack is unguarded, and there the 8-byte alignment of `StopCause::Deadline`'s `Duration`
// rounds the 4-byte-aligned failures up by 4 bytes.
#[cfg(not(target_family = "wasm"))]
const _: () = {
    use std::mem::size_of;

    use crate::{
        builtin::BuiltinError,
        implication::ImplicationError,
        simplify::SimplificationError,
        smt::{Satisfiability, SmtError},
    };

    assert!(size_of::<Unwind<BuiltinError>>() == 2 * size_of::<usize>());
    assert!(size_of::<Unwind<SimplificationError>>() == 2 * size_of::<usize>());
    assert!(size_of::<Unwind<ImplicationError>>() == 2 * size_of::<usize>());
    assert!(
        size_of::<Stoppable<Result<(), SimplificationError>>>() == size_of::<SimplificationError>()
    );
    assert!(
        size_of::<Stoppable<Result<Satisfiability, SmtError>>>()
            == size_of::<Result<Satisfiability, SmtError>>()
    );
};

#[cfg(test)]
mod tests {
    use std::{
        cell::Cell,
        panic::{AssertUnwindSafe, catch_unwind},
        time::Duration,
    };

    use super::*;
    use crate::{
        rule::Predicate,
        simplify::SimplificationError,
        smt::{NoSolver, Satisfiability, SmtError, Validity},
        substitution::Substitution,
    };

    #[test]
    fn scopes_and_restores_active_tokens() {
        let outer = CancellationToken::new();
        let inner = CancellationToken::new();
        outer.cancel();

        assert_eq!(polled(), None);
        outer.scope(|| {
            assert!(polled().is_some());
            inner.scope(|| assert_eq!(polled(), None));
            assert!(polled().is_some());
        });
        assert_eq!(polled(), None);
    }

    #[test]
    fn cloned_tokens_signal_across_threads() {
        let token = CancellationToken::new();
        let signal = token.clone();
        std::thread::spawn(move || signal.cancel()).join().unwrap();

        assert!(token.is_cancelled());
    }

    #[test]
    fn prelude_signal_composes_with_outer_cancellation_and_does_not_leak() {
        let outer = CancellationToken::new();
        let operation = PreludeSignal::default();
        outer.scope(|| {
            with_prelude_signal(&operation, || {
                assert_eq!(polled(), None);
                operation.raise(PreludeFailure::Inconsistent);
                assert!(polled().is_some());
                assert!(!outer.is_cancelled());
            });
            assert_eq!(polled(), None);
            let next = PreludeSignal::default();
            with_prelude_signal(&next, || assert_eq!(polled(), None));
            outer.cancel();
            with_prelude_signal(&next, || assert!(polled().is_some()));
        });
        assert_eq!(polled(), None);
    }

    /// The cause `check` reports, published so that no stop is dropped armed.
    fn polled() -> Option<StopCause> {
        check().err().map(Stop::into_cause)
    }

    fn registry_is_empty() -> bool {
        REGISTRY.with(|registry| {
            let registry = registry.borrow();
            #[cfg(not(target_arch = "wasm32"))]
            let no_deadline = registry.deadline.is_none();
            #[cfg(target_arch = "wasm32")]
            let no_deadline = true;
            registry.request.is_none()
                && registry.solvers.is_empty()
                && no_deadline
                && registry.polls.is_none()
                && registry.run.is_none()
                && registry.record.is_none()
        })
    }

    /// A budget of `n` polls lets `n` polls pass, raises the mode's deadline cause at every later
    /// one, records that it did, and is gone when its scope ends.
    #[test]
    fn a_poll_budget_passes_its_polls_then_stops_every_later_one() {
        for polls in [0, 1, 3] {
            let (outcomes, record) = with_poll_budget(polls, MANUAL, || {
                (0..polls + 2).map(|_| polled()).collect::<Vec<_>>()
            });
            let passed = usize::try_from(polls).unwrap();
            assert!(
                outcomes[..passed].iter().all(Option::is_none),
                "{outcomes:?}"
            );
            assert!(
                outcomes[passed..]
                    .iter()
                    .all(|outcome| *outcome == Some(StopCause::Deadline(MANUAL))),
                "{outcomes:?}"
            );
            assert_eq!(
                record,
                PollBudgetRecord {
                    budget_exhausted: true,
                    stack_exhausted: false
                }
            );
            assert!(registry_is_empty());
        }
        let ((), record) = with_poll_budget(2, MANUAL, || {
            assert_eq!((polled(), polled()), (None, None));
        });
        assert_eq!(record, PollBudgetRecord::default());
    }

    /// Work charged to a budget spends its polls as that many polls would, without raising: the
    /// next poll past the budget raises. Outside a budget's scope a charge changes nothing.
    #[test]
    fn charged_work_spends_the_budget_as_polls_do() {
        charge(u64::MAX);
        assert_eq!(polled(), None);
        let ((), record) = with_poll_budget(5, MANUAL, || {
            charge(4);
            assert_eq!(polled(), None);
            assert_eq!(polled(), Some(StopCause::Deadline(MANUAL)));
        });
        assert!(record.budget_exhausted);
        let ((), record) = with_poll_budget(5, MANUAL, || {
            charge(6);
            assert_eq!(polled(), Some(StopCause::Deadline(MANUAL)));
        });
        assert!(record.budget_exhausted);
        let ((), record) = with_poll_budget(5, MANUAL, || charge(5));
        assert!(!record.budget_exhausted);
        assert!(registry_is_empty());
    }

    /// A run's count of polls counts every poll and every charge of its own work, refuses,
    /// uncounted, the poll that finds it at its bound and every later one, and is gone when its
    /// scope ends.
    #[test]
    fn a_run_counts_its_polls_and_its_bound_refuses_the_rest() {
        let (outcomes, used) = counting_run_polls(None, || {
            charge(5);
            (0..3).map(|_| polled()).collect::<Vec<_>>()
        });
        assert_eq!((outcomes, used), (vec![None, None, None], 8));
        for bound in [0, 1, 3] {
            let (outcomes, used) = counting_run_polls(Some(bound), || {
                (0..bound + 2).map(|_| polled()).collect::<Vec<_>>()
            });
            let passed = usize::try_from(bound).unwrap();
            assert!(
                outcomes[..passed].iter().all(Option::is_none),
                "{outcomes:?}"
            );
            assert!(
                outcomes[passed..]
                    .iter()
                    .all(|outcome| *outcome == Some(StopCause::PollBound(bound))),
                "{outcomes:?}"
            );
            assert_eq!(used, bound);
            assert!(registry_is_empty());
        }
        // A charge reaching the bound is refused at the next poll, not at the charge.
        let ((charged, next), used) = counting_run_polls(Some(4), || {
            charge(4);
            (polled(), polled())
        });
        assert_eq!(
            (charged, next, used),
            (
                Some(StopCause::PollBound(4)),
                Some(StopCause::PollBound(4)),
                4
            )
        );
        // The bound outranks a step deadline and a poll budget, and yields to a cancellation.
        let ((), _) = counting_run_polls(Some(0), || {
            let ((), _) = with_poll_budget(0, MANUAL, || {
                assert_eq!(polled(), Some(StopCause::PollBound(0)));
            });
            let token = CancellationToken::new();
            token.cancel();
            token.scope(|| assert_eq!(polled(), Some(StopCause::Cancelled)));
        });
    }

    /// Work set aside from the run counts in no run's polls, and the bound neither refuses it
    /// nor is spent by it; a solver query counts one poll whatever it polls inside; work
    /// detached from the request counts in none; a count opened inside another adds its polls
    /// to it; a poll budget inside the run goes on being counted by it.
    #[test]
    fn work_off_the_run_count_and_a_solver_query_leave_the_count_as_it_was() {
        let ((), used) = counting_run_polls(Some(2), || {
            assert_eq!(polled(), None);
            off_the_run_count(|| {
                charge(100);
                assert!((0..10).all(|_| polled().is_none()));
            });
            let answer = as_one_poll(|| {
                charge(100);
                assert!((0..10).all(|_| polled().is_none()));
                Ok(7)
            });
            assert_eq!(answer.map_err(Stop::into_cause), Ok(7));
            // The bound is spent: a query does not start, and nothing else counts.
            let refused = as_one_poll(|| -> Stoppable<()> { unreachable!("refused") });
            assert_eq!(
                refused.map_err(Stop::into_cause),
                Err(StopCause::PollBound(2))
            );
            detached(|| assert!((0..10).all(|_| polled().is_none())));
            let (passed, spent) = off_the_clock(u64::MAX, || (0..10).all(|_| polled().is_none()));
            assert!(passed && !spent);
            off_the_run_count(|| assert_eq!(polled(), None));
        });
        assert_eq!(used, 2);
        let ((inner, outer), used) = counting_run_polls(None, || {
            assert_eq!(polled(), None);
            let ((), inner) = counting_run_polls(None, || {
                assert_eq!((polled(), polled()), (None, None));
            });
            let ((), _) = with_poll_budget(5, MANUAL, || assert_eq!(polled(), None));
            (
                inner,
                REGISTRY.with(|r| r.borrow().run.as_ref().map(|run| run.used.get())),
            )
        });
        assert_eq!((inner, outer, used), (2, Some(4), 4));
        assert!(registry_is_empty());
    }

    /// Work off the clock on the run's count counts its polls and charges in the run, is stopped
    /// by the run's bound and spends it, and is bounded by its own budget besides.
    #[test]
    fn work_off_the_clock_on_the_run_count_is_counted_and_bounded_by_both() {
        let ((passed, spent), used) = counting_run_polls(None, || {
            off_the_clock_counted(5, || {
                charge(2);
                (0..3).all(|_| polled().is_none())
            })
        });
        assert_eq!((passed, spent, used), (true, false, 5));
        // Its own budget: the poll it refuses is the run's all the same.
        let ((outcomes, spent), used) = counting_run_polls(None, || {
            off_the_clock_counted(2, || (0..3).map(|_| polled()).collect::<Vec<_>>())
        });
        assert!(outcomes[..2].iter().all(Option::is_none), "{outcomes:?}");
        assert!(outcomes[2].is_some(), "{outcomes:?}");
        assert!(spent);
        assert_eq!(used, 3);
        // The run's bound stops it, and stays spent after it.
        let (((first, second), spent, after), used) = counting_run_polls(Some(1), || {
            let (polls, spent) = off_the_clock_counted(10, || (polled(), polled()));
            (polls, spent, polled())
        });
        assert_eq!(
            (first, second, spent, after, used),
            (
                None,
                Some(StopCause::PollBound(1)),
                false,
                Some(StopCause::PollBound(1)),
                1
            )
        );
        assert!(registry_is_empty());
    }

    /// An inner budget is the only one in force in its scope, the outer one is restored after it
    /// (on unwinding too), a detached computation runs without either, and a wider cause still
    /// wins over a spent budget.
    #[test]
    fn a_poll_budget_is_scoped() {
        let ((), outer) = with_poll_budget(1, MANUAL, || {
            let ((), inner) = with_poll_budget(0, AVERAGE, || {
                assert_eq!(polled(), Some(StopCause::Deadline(AVERAGE)));
            });
            assert!(inner.budget_exhausted);
            detached(|| assert_eq!(polled(), None));
            let unwound = catch_unwind(AssertUnwindSafe(|| {
                with_poll_budget(0, AVERAGE, || panic!("unwinds through the scope"))
            }));
            assert!(unwound.is_err());
            assert_eq!(polled(), None);
            assert_eq!(polled(), Some(StopCause::Deadline(MANUAL)));
            cancelled_token().scope(|| assert_eq!(polled(), Some(StopCause::Cancelled)));
        });
        assert!(outer.budget_exhausted);
        assert!(registry_is_empty());
    }

    /// The stack of the threads the tests below the red zone start: enough for the descent of
    /// [`below_the_red_zone`] and the work under it.
    const BELOW_THE_RED_ZONE_THREAD: usize = 1 << 20;

    /// Run `work` with less than `STACK_RED_ZONE` bytes of this thread's stack left, descending
    /// in frames of 4 KiB until it is so. A thread's requested stack size does not place it there:
    /// the system raises a request to its own minimum, which is the zone itself on aarch64 Linux
    /// (glibc's `PTHREAD_STACK_MIN` is 128 KiB there, 16 KiB on x86_64), with a page and the static
    /// TLS on top, so a thread asked for 64 KiB starts above the zone and runs its work inline.
    fn below_the_red_zone<R>(work: impl FnOnce() -> R) -> R {
        fn descend<R, F: FnOnce() -> R>(work: F) -> R {
            if stack_exhausted() {
                return work();
            }
            let frame = std::hint::black_box([0_u8; 4096]);
            let result = descend(work);
            std::hint::black_box(&frame);
            result
        }
        assert!(
            remaining_stack().is_some(),
            "the bounds of this thread's stack are known"
        );
        descend(work)
    }

    /// A stack stop minted inside a budget's scope is recorded there, even when a site dismisses
    /// it before it reaches the scope's caller.
    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn a_poll_budget_records_a_dismissed_stack_stop() {
        let record = std::thread::Builder::new()
            .stack_size(BELOW_THE_RED_ZONE_THREAD)
            .spawn(|| {
                with_poll_budget(u64::MAX, MANUAL, || {
                    with_segment_budget(0, || {
                        below_the_red_zone(|| with_stack_headroom(|| Ok::<_, Stop>(())))
                            .expect_err("the thread's budget refuses a segment")
                            .forgo_refinement();
                    });
                })
                .1
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(
            record,
            PollBudgetRecord {
                budget_exhausted: false,
                stack_exhausted: true
            }
        );
    }

    fn raised_signal(failure: PreludeFailure) -> PreludeSignal {
        let signal = PreludeSignal::default();
        signal.raise(failure);
        signal
    }

    fn cancelled_token() -> CancellationToken {
        let token = CancellationToken::new();
        token.cancel();
        token
    }

    fn passed_deadline(mode: StepTimeoutMode) -> DeadlineGuard {
        arm_deadline(Instant::now(), mode)
    }

    const MANUAL: StepTimeoutMode = StepTimeoutMode::Manual(Duration::from_secs(1));
    const AVERAGE: StepTimeoutMode = StepTimeoutMode::MovingAverage(Duration::from_secs(2));

    #[test]
    fn check_is_ok_with_an_empty_registry() {
        assert!(registry_is_empty());
        assert_eq!(polled(), None);
    }

    #[test]
    fn each_signal_alone_yields_its_cause() {
        cancelled_token().scope(|| assert_eq!(polled(), Some(StopCause::Cancelled)));
        CancellationToken::new().scope(|| assert_eq!(polled(), None));

        let signal = raised_signal(PreludeFailure::Unknown("timeout".into()));
        with_prelude_signal(&signal, || {
            assert_eq!(
                polled(),
                Some(StopCause::SolverPrelude(PreludeFailure::Unknown(
                    "timeout".into()
                )))
            );
        });
        with_prelude_signal(&PreludeSignal::default(), || assert_eq!(polled(), None));

        {
            let _deadline = passed_deadline(MANUAL);
            assert_eq!(polled(), Some(StopCause::Deadline(MANUAL)));
        }
        {
            let _deadline = arm_deadline(Instant::now() + Duration::from_secs(3600), MANUAL);
            assert_eq!(polled(), None);
        }

        let headroom = || {
            with_stack_headroom(|| Ok::<_, Stop>(()))
                .err()
                .map(Stop::into_cause)
        };
        let exhausted = std::thread::Builder::new()
            .stack_size(BELOW_THE_RED_ZONE_THREAD)
            .spawn(move || with_segment_budget(0, || below_the_red_zone(headroom)))
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(
            exhausted,
            Some(StopCause::StackExhausted(StackLimit::ThreadBudget(0)))
        );
        assert_eq!(headroom(), None);
        assert!(registry_is_empty());
    }

    /// Below the red zone, the work runs on a new segment while the budget holds one, and the
    /// segment is released afterwards, from the thread's count and the process's; nested past the
    /// budget, it stops.
    #[test]
    fn a_recursion_below_the_red_zone_goes_on_on_segments_within_the_budget() {
        fn descend(levels: usize) -> Result<usize, Stop> {
            with_stack_headroom(|| {
                let frame = std::hint::black_box([0_u8; 4096]);
                Ok(if levels == 0 {
                    0
                } else {
                    descend(levels - 1)? + usize::from(frame[0] == 0)
                })
            })
        }
        let held = || SIMPLIFICATION_SEGMENTS.with(Cell::get).0;
        let outcome = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                // About 9,000 levels of 4 KiB: two segments beyond the thread.
                let deep = with_segment_budget(3 * SIMPLIFICATION_SEGMENT, || descend(9_000));
                let released = held();
                let stopped = with_segment_budget(SIMPLIFICATION_SEGMENT, || descend(9_000))
                    .err()
                    .map(Stop::into_cause);
                // One segment at a time, more segments in all than the process may hold at once:
                // each is released from the process's count too.
                let repeated = (0..=crate::nesting::SIMPLIFICATION_STACK_PROCESS_BUDGET
                    / SIMPLIFICATION_SEGMENT)
                    .all(|_| {
                        with_segment_budget(SIMPLIFICATION_SEGMENT, || descend(200))
                            .map_err(Stop::into_cause)
                            .is_ok()
                    });
                (deep.ok(), released, stopped, held(), repeated)
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(
            outcome,
            (
                Some(9_000),
                0,
                Some(StopCause::StackExhausted(StackLimit::ThreadBudget(
                    SIMPLIFICATION_SEGMENT
                ))),
                0,
                true
            )
        );
    }

    /// A segment is counted in a total while the total stays within its budget, and a released
    /// one makes room for another.
    #[test]
    fn a_segment_is_reserved_only_within_the_total_budget() {
        let total = std::sync::atomic::AtomicUsize::new(0);
        let budget = 2 * SIMPLIFICATION_SEGMENT;
        let segment = SIMPLIFICATION_SEGMENT;
        assert!(reserve_segment(&total, segment, budget));
        assert!(reserve_segment(&total, segment, budget));
        assert!(!reserve_segment(&total, segment, budget));
        assert_eq!(total.load(Ordering::Relaxed), budget);
        total.fetch_sub(segment, Ordering::Relaxed);
        assert!(reserve_segment(&total, segment, budget));
        assert!(!reserve_segment(&total, segment, budget + segment - 1));
    }

    /// A segment the thread's budget allows is refused when the process's count is at its
    /// budget, and it is released from that count afterwards.
    #[test]
    fn a_segment_is_refused_at_the_process_budget() {
        let process = std::sync::atomic::AtomicUsize::new(0);
        let held = || SIMPLIFICATION_SEGMENTS.with(Cell::get).0;
        let outcome = with_segment_budget(3 * SIMPLIFICATION_SEGMENT, || {
            let segment = SIMPLIFICATION_SEGMENT;
            on_new_segment_within(&process, segment, segment, || {
                let inner = on_new_segment_within(&process, segment, segment, || Ok::<_, Stop>(()))
                    .err()
                    .map(Stop::into_cause);
                Ok::<_, Stop>((inner, held(), process.load(Ordering::Relaxed)))
            })
        });
        assert_eq!(
            outcome.ok(),
            Some((
                Some(StopCause::StackExhausted(StackLimit::ProcessBudget(
                    SIMPLIFICATION_SEGMENT
                ))),
                SIMPLIFICATION_SEGMENT,
                SIMPLIFICATION_SEGMENT
            ))
        );
        assert_eq!((held(), process.load(Ordering::Relaxed)), (0, 0));
    }

    /// A segment both budgets admit and the system refuses to map (here larger than the address
    /// space of the process) stops with the refused mapping named, not with a budget: the work
    /// does not run, and the segment is released from the thread's count and the process's.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn a_segment_the_system_refuses_stops_naming_the_refused_mapping() {
        let process = std::sync::atomic::AtomicUsize::new(0);
        let held = || SIMPLIFICATION_SEGMENTS.with(Cell::get).0;
        let segment = 1 << 60;
        let mut ran = false;
        let stopped = with_segment_budget(usize::MAX, || {
            on_new_segment_within(&process, usize::MAX, segment, || {
                ran = true;
                Ok::<_, Stop>(())
            })
            .err()
            .map(Stop::into_cause)
        });
        assert!(!ran);
        assert_eq!(
            stopped,
            Some(StopCause::StackExhausted(StackLimit::MappingRefused(
                crate::nesting::SegmentRefused { size: segment }
            )))
        );
        assert_eq!((held(), process.load(Ordering::Relaxed)), (0, 0));
    }

    #[test]
    fn the_cause_of_widest_scope_wins() {
        let signal = raised_signal(PreludeFailure::Inconsistent);
        let prelude = StopCause::SolverPrelude(PreludeFailure::Inconsistent);
        {
            let _deadline = passed_deadline(MANUAL);
            cancelled_token().scope(|| {
                assert_eq!(polled(), Some(StopCause::Cancelled));
                with_prelude_signal(&signal, || assert_eq!(polled(), Some(prelude.clone())));
            });
            with_prelude_signal(&signal, || assert_eq!(polled(), Some(prelude.clone())));
        }
        assert!(StopCause::Cancelled.scope() > StopCause::Deadline(MANUAL).scope());
        assert!(prelude.scope() > StopCause::Cancelled.scope());
        for limit in [
            StackLimit::ThreadBudget(0),
            StackLimit::ProcessBudget(0),
            StackLimit::MappingRefused(crate::nesting::SegmentRefused { size: 0 }),
        ] {
            assert_eq!(
                StopCause::StackExhausted(limit).scope(),
                StopCause::Deadline(MANUAL).scope()
            );
        }
    }

    #[test]
    fn scopes_and_deadlines_restore_on_exit() {
        let outer = cancelled_token();
        outer.scope(|| {
            CancellationToken::new().scope(|| assert_eq!(polled(), None));
            assert_eq!(polled(), Some(StopCause::Cancelled));
        });
        let signal = raised_signal(PreludeFailure::Inconsistent);
        with_prelude_signal(&signal, || {
            // Installing an installed signal again does not uninstall it on exit.
            with_prelude_signal(&signal, || {});
            assert!(polled().is_some());
        });
        {
            let _deadline = passed_deadline(MANUAL);
        }
        assert!(registry_is_empty());
        assert_eq!(polled(), None);
    }

    #[test]
    fn scopes_and_deadlines_restore_when_the_body_panics() {
        let token = cancelled_token();
        let signal = raised_signal(PreludeFailure::Inconsistent);
        let unwound = catch_unwind(AssertUnwindSafe(|| {
            token.scope(|| {
                with_prelude_signal(&signal, || {
                    let _deadline = passed_deadline(MANUAL);
                    panic!("the body panics");
                })
            })
        }));
        assert!(unwound.is_err());
        let unwound = catch_unwind(AssertUnwindSafe(|| {
            operation(&SignalledSolver(PreludeSignal::default()), || {
                panic!("the operation panics")
            })
        }));
        assert!(unwound.is_err());
        assert!(registry_is_empty());
        assert_eq!(polled(), None);
    }

    #[test]
    fn nested_deadlines_keep_the_earliest_and_its_mode() {
        let now = Instant::now();
        let later = now + Duration::from_secs(3600);
        {
            let _outer = arm_deadline(now, MANUAL);
            {
                let _inner = arm_deadline(later, AVERAGE);
                assert_eq!(polled(), Some(StopCause::Deadline(MANUAL)));
            }
            assert_eq!(polled(), Some(StopCause::Deadline(MANUAL)));
        }
        {
            let _outer = arm_deadline(later, MANUAL);
            assert_eq!(polled(), None);
            {
                let _inner = arm_deadline(now, AVERAGE);
                assert_eq!(polled(), Some(StopCause::Deadline(AVERAGE)));
            }
            assert_eq!(polled(), None);
        }
        assert!(registry_is_empty());
    }

    /// A solver with a prelude signal and no answers.
    struct SignalledSolver(PreludeSignal);

    impl SmtSolver for SignalledSolver {
        fn is_sat(
            &self,
            _predicates: &[Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(Err(SmtError::Unavailable))
        }

        fn check_predicates(
            &self,
            _known: &[Predicate],
            _substitution: &Substitution,
            _checked: &[Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Err(SmtError::Unavailable))
        }

        fn prelude_signal(&self) -> Option<&PreludeSignal> {
            Some(&self.0)
        }
    }

    #[test]
    fn operation_under_a_raised_prelude_signal_does_not_run_its_body() {
        let solver = SignalledSolver(raised_signal(PreludeFailure::Inconsistent));
        let ran = Cell::new(false);
        let result = operation(&solver, || ran.set(true));
        assert_eq!(
            result.map_err(Stop::into_cause),
            Err(StopCause::SolverPrelude(PreludeFailure::Inconsistent))
        );
        assert!(!ran.get());
        assert!(registry_is_empty());
    }

    #[test]
    fn operation_publishes_a_prelude_failure_whose_stop_the_body_dismissed() {
        let solver = SignalledSolver(PreludeSignal::default());
        let result = operation(&solver, || {
            solver.0.raise(PreludeFailure::Unknown("incomplete".into()));
            match check() {
                Ok(()) => unreachable!("the installed signal is raised"),
                // The refinement is abandoned; the unrefined answer is kept.
                Err(stop) => stop.forgo_refinement(),
            }
            7
        });
        assert_eq!(
            result.map_err(Stop::into_cause),
            Err(StopCause::SolverPrelude(PreludeFailure::Unknown(
                "incomplete".into()
            )))
        );
        assert!(registry_is_empty());
    }

    #[test]
    fn operation_with_a_clean_body_yields_its_value() {
        let solver = SignalledSolver(PreludeSignal::default());
        let result = operation(&solver, || {
            assert_eq!(polled(), None);
            7
        });
        assert_eq!(result.map_err(Stop::into_cause), Ok(7));
        assert_eq!(operation(&NoSolver, || 8).map_err(Stop::into_cause), Ok(8));
        assert!(registry_is_empty());
    }

    #[test]
    fn operation_polls_the_request_on_entry() {
        let ran = Cell::new(false);
        let result = cancelled_token().scope(|| operation(&NoSolver, || ran.set(true)));
        assert_eq!(result.map_err(Stop::into_cause), Err(StopCause::Cancelled));
        assert!(!ran.get());
    }

    #[test]
    fn operation_installs_its_solver_signal_for_the_body() {
        let solver = SignalledSolver(PreludeSignal::default());
        let result = operation(&solver, || {
            solver.0.raise(PreludeFailure::Inconsistent);
            polled()
        });
        assert_eq!(
            result.map_err(Stop::into_cause),
            Err(StopCause::SolverPrelude(PreludeFailure::Inconsistent))
        );
        // Uninstalled on exit: the raised signal no longer stops this thread.
        assert_eq!(polled(), None);
    }

    /// A layered result, as a module boundary returns it. Only the drop-check tests, which run
    /// under debug assertions, use it.
    #[cfg(debug_assertions)]
    fn layered_answer() -> Stoppable<Result<u32, &'static str>> {
        check()?;
        Ok(Ok(1))
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "dropped without being propagated or published")]
    #[expect(
        clippy::let_unit_value,
        reason = "reproduces the fallback shape `let decided = answer.unwrap_or(fallback)` verbatim"
    )]
    fn a_single_layer_fallback_over_a_stop_panics() {
        cancelled_token().scope(|| {
            let answer: Result<(), Stop> = check();
            let _decided = answer.unwrap_or(());
        });
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "dropped without being propagated or published")]
    fn a_two_layer_wildcard_fallback_over_a_stop_panics() {
        cancelled_token().scope(|| {
            let _decided = match layered_answer() {
                Ok(Ok(value)) => value,
                _ => 0,
            };
        });
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "dropped without being propagated or published")]
    fn is_ok_over_a_stoppable_result_panics() {
        cancelled_token().scope(|| {
            let _decided = layered_answer().is_ok();
        });
    }

    #[test]
    fn publishing_merging_and_dismissing_do_not_panic() {
        let token = cancelled_token();
        let signal = raised_signal(PreludeFailure::Inconsistent);
        token.scope(|| {
            assert_eq!(check().unwrap_err().into_cause(), StopCause::Cancelled);
            check().unwrap_err().forgo_refinement();
            let merged = with_prelude_signal(&signal, || {
                let first = check().unwrap_err();
                first.merge(check().unwrap_err())
            });
            assert_eq!(
                merged.into_cause(),
                StopCause::SolverPrelude(PreludeFailure::Inconsistent)
            );
            let _deadline = passed_deadline(MANUAL);
            let wider = check().unwrap_err();
            let narrower = check().unwrap_err();
            assert_eq!(wider.merge(narrower).into_cause(), StopCause::Cancelled);
        });
        // A narrower later stop loses; a wider later stop wins.
        let deadline = {
            let _deadline = passed_deadline(AVERAGE);
            check().unwrap_err()
        };
        let cancelled = cancelled_token().scope(|| check().unwrap_err());
        assert_eq!(deadline.merge(cancelled).into_cause(), StopCause::Cancelled);
    }

    #[test]
    fn stops_compare_by_cause() {
        let token = cancelled_token();
        token.scope(|| {
            let first = check().unwrap_err();
            let second = check().unwrap_err();
            assert_eq!(first, second);
            first.forgo_refinement();
            second.forgo_refinement();
        });
    }

    #[test]
    fn unwind_propagates_both_layers_and_layers_at_the_boundary() {
        fn inner(stop: bool) -> Result<u32, Unwind<SimplificationError>> {
            if stop {
                check()?;
            }
            Err(arity_failure())?
        }
        fn arity_failure() -> crate::builtin::BuiltinError {
            crate::builtin::BuiltinError::WrongArity {
                hook: "INT.add".into(),
                expected: 2,
                actual: 1,
            }
        }
        assert_eq!(
            inner(false).layered(),
            Ok(Err(SimplificationError::Builtin(arity_failure())))
        );
        let stopped = cancelled_token().scope(|| inner(true).layered());
        assert_eq!(stopped.map_err(Stop::into_cause), Err(StopCause::Cancelled));
        let mapped = inner(false)
            .map_err(|unwind| unwind.map_fail(|failure| failure.to_string()))
            .err();
        assert!(matches!(mapped, Some(Unwind::Fail(_))));
    }

    #[test]
    fn displays_reproduce_the_surface_texts() {
        // Each limit is named with its own remedy, and its size as the budget or segment had it.
        assert_eq!(
            StopCause::StackExhausted(StackLimit::ThreadBudget(1 << 30)).to_string(),
            "simplification exhausted its native stack: the thread's stack and its budget of \
             1 GiB more are used up: a recursion went too deep"
        );
        assert_eq!(
            StopCause::StackExhausted(StackLimit::ProcessBudget(4 << 30)).to_string(),
            "simplification exhausted its native stack: the segments of every thread together \
             reached the process's budget of 4 GiB: deep recursions on several threads at once, \
             or one thread whose budget is above the process's"
        );
        assert_eq!(
            StopCause::StackExhausted(StackLimit::MappingRefused(crate::nesting::SegmentRefused {
                size: 16 << 20
            }))
            .to_string(),
            "simplification exhausted its native stack: the system refused to map another \
             16 MiB segment: the address space or memory the process may use ran out before the \
             stack budget did"
        );
        assert_eq!(
            StopCause::StackExhausted(StackLimit::ThreadBudget(0)).to_string(),
            "simplification exhausted its native stack: the thread's stack and its budget of \
             0 bytes more are used up: a recursion went too deep"
        );
        assert_eq!(
            PreludeFailure::Inconsistent.to_string(),
            "the SMT prelude (the definition's SMT axioms and any user prelude) is unsatisfiable"
        );
        assert_eq!(
            PreludeFailure::Unknown("timeout".into()).to_string(),
            "the solver did not decide whether the SMT prelude (the definition's SMT axioms and \
             any user prelude) is satisfiable (timeout)"
        );
        assert_eq!(
            StopCause::SolverPrelude(PreludeFailure::Inconsistent).to_string(),
            "could not initialize Z3: the SMT prelude (the definition's SMT axioms and any user \
             prelude) is unsatisfiable"
        );
        assert_eq!(StopCause::Cancelled.to_string(), "Request cancelled");
    }

    /// An operation record counts every stack stop minted inside it, a dismissed one included,
    /// beside the poll budget it runs under and inside, without replacing either budget: an
    /// enclosing budget's record still sees the stop, and the backend's own counts opened inside
    /// (`counting_stack_stops`) add theirs to it. A count set aside (`uncounted_stack_stops`) adds
    /// nothing, and nothing is left open afterwards.
    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn an_operation_record_counts_stack_stops_and_composes_with_budgets_and_counts() {
        let ((record, own), budget) = with_poll_budget(u64::MAX, MANUAL, || {
            with_operation_record(|| {
                dismiss_a_stack_stop();
                let ((), inner) = counting_stack_stops(dismiss_a_stack_stop);
                uncounted_stack_stops(dismiss_a_stack_stop);
                let ((), nested) = with_poll_budget(u64::MAX, AVERAGE, dismiss_a_stack_stop);
                assert!(nested.stack_exhausted);
                inner
            })
        });
        assert_eq!(record, 1);
        assert_eq!(
            own,
            OperationRecord {
                unknown_answers: 0,
                stack_stops: 3,
            }
        );
        assert!(own.any());
        assert!(budget.stack_exhausted && !budget.budget_exhausted);
        assert!(registry_is_empty());
        assert!(!OperationRecord::default().any());
    }

    /// A hook module's exhaustion of `Time` or `Stack`, which depends on the host, is recorded
    /// as a stack stop is, by the poll budget and the operation record around it, also when a
    /// site dismisses it; one of `Fuel` or `Memory`, a function of the module and the
    /// application, is recorded by neither.
    #[test]
    fn a_dismissed_host_dependent_hook_exhaustion_is_counted_as_a_stack_stop() {
        let exhaust = |resource| Stop::hook_exhausted("p", resource).forgo_refinement();
        let (((), own), budget) = with_poll_budget(u64::MAX, MANUAL, || {
            with_operation_record(|| {
                exhaust(Exhausted::Time);
                exhaust(Exhausted::Stack);
            })
        });
        assert_eq!(own.stack_stops, 2);
        assert!(budget.stack_exhausted && !budget.budget_exhausted);
        let (((), own), budget) = with_poll_budget(u64::MAX, MANUAL, || {
            with_operation_record(|| {
                exhaust(Exhausted::Fuel);
                exhaust(Exhausted::Memory);
            })
        });
        assert!(!own.any(), "{own:?}");
        assert!(!budget.any(), "{budget:?}");
        assert!(registry_is_empty());
    }

    #[test]
    fn cancel_hook_fires_once_on_cancel_and_immediately_when_already_cancelled() {
        let hits = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let token = CancellationToken::new();
        token.scope(|| {
            let hits_a = Arc::clone(&hits);
            let guard = register_cancel_hook(Some(StopPhase::Z3), move || {
                hits_a.fetch_add(1, Ordering::Relaxed);
            });
            assert_eq!(hits.load(Ordering::Relaxed), 0);
            token.cancel();
            assert_eq!(hits.load(Ordering::Relaxed), 1);
            assert_eq!(token.stop_phase(), Some(StopPhase::Z3));
            // Cancelling again does not re-fire already-drained hooks.
            token.cancel();
            assert_eq!(hits.load(Ordering::Relaxed), 1);
            drop(guard);

            // Registering on an already-cancelled token fires immediately and keeps first phase.
            let hits_b = Arc::clone(&hits);
            let guard2 = register_cancel_hook(Some(StopPhase::Matching), move || {
                hits_b.fetch_add(1, Ordering::Relaxed);
            });
            assert_eq!(hits.load(Ordering::Relaxed), 2);
            assert_eq!(token.stop_phase(), Some(StopPhase::Z3));
            drop(guard2);
        });
        assert!(registry_is_empty());
    }

    #[test]
    fn cancel_hook_unregisters_on_drop_and_check_cancelled_spends_no_polls() {
        let hits = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let token = CancellationToken::new();
        let ((), used) = counting_run_polls(Some(10), || {
            token.scope(|| {
                in_phase(StopPhase::Matching, || {
                    let hits_a = Arc::clone(&hits);
                    let guard = register_cancel_hook(None, move || {
                        hits_a.fetch_add(1, Ordering::Relaxed);
                    });
                    assert!(!check_cancelled());
                    drop(guard);
                    token.cancel();
                    assert_eq!(hits.load(Ordering::Relaxed), 0);
                    assert!(check_cancelled());
                });
            });
        });
        assert_eq!(used, 0);
        assert_eq!(token.stop_phase(), Some(StopPhase::Matching));
        assert!(registry_is_empty());
    }
}
