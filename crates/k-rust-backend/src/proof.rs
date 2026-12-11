//! ```toml algorithm
//! id = "backend.proof.search"
//! name = "reachability-logic proof search"
//! sites = ["prove_claim", "search_claim", "prepare_destinations", "extend_frontier", "finish_at_breadth_limit", "apply_claim", "stuck_leaf", "terminal_instance_leaf", "report_leaves", "ProofLeaf::proven_vacuously", "ProofLeaf::with_contradicted_total"]
//! variable = "s = explored states: breadth-first, every state of the search tree no deeper than the depth of its max_counterexamples-th shallowest leaf that is not proven, or within the depth and breadth bounds when it has fewer such leaves; depth-first, the states taken until the max_counterexamples-th such leaf; c = circularities; u = states still pending when the breadth limit is reached; l = leaves that are not proven"
//! counters = ["ProofStatesExplored", "ProofImplicationChecks"]
//! span = "per problem"
//! consumes = [
//!   { type = "k_rust_backend::claim::ReachabilityClaim", role = "claim" },
//!   { type = "k_rust_backend::matching::MatchResult", role = "match result" },
//!   { type = "k_rust_backend::rewrite::RewriteResult", role = "rewrite result" },
//!   { type = "k_rust_backend::unification::UnificationResult", role = "unification result" },
//!   { type = "k_rust_backend::substitution::Substitution", role = "extracted substitution" },
//! ]
//! produces = [{ type = "k_rust_backend::proof::ProofResult", role = "proof result" }]
//!
//! [[cost]]
//! mode = "one proof"
//! bound = "O(s) x (simplification + one is_sat + implication when depth >= min_depth + O(c) claim applications + one rewrite step), plus, once per proof at its first implication check (prepare_destinations, again only after a stop there), one walk of each destination term down to its maximal ground subterms outside the operands a short-circuit hook may leave unevaluated and one simplification under no assumption of each distinct such subterm that lacks the evaluated mark, whose determined ground function steps no budget bounds (as in any simplification of the destination), plus u leaf simplifications at the breadth limit, plus one terminal-instance certification attempt at each current target whose condition or obligation is refuted on a certifiable trace and for each Stuck leaf (stuck_leaf), each up to two is_sat queries and two rewrite steps, plus at each term-mismatched current target on a certifiable trace to which no claim applied and that has a variable of sort K one is_sat query and one rewrite step on its terminal instance (terminal_instance_leaf), plus, for a claim that is not proven, a sort of the l leaves by status and depth and one canonical state key (RequestNames::state_key) for each such leaf that ties with the last one reported and for each proven leaf (report_leaves), plus for a step's undefined step (decide_undefined_step, shared with executions) one normalization of each sibling candidate not yet normalized, one predicate simplification and one is_sat per undefined candidate and trivial entry, and one more simplification when several are non-empty over one term; a step with trivial entries and an applied candidate normalizes each candidate within the step"
//!
//! [[cost]]
//! mode = "facade evidence projection"
//! bound = "one scan of each retained leaf trace to select actual claim applications, one sorted set of the available trusted reachability labels, and encoding of a contradicted-total record only where the core retained one; no solver query or rerun"
//! ```
//!
//! Reachability-logic proof search: per explored state one
//! simplification, one subsumption check (`Counter::ProofImplicationChecks`), circularity
//! application at depth > 0, one rewrite step (one-path: tracking whether it may drop a
//! successor, until one may have been dropped); breadth- or depth-first by option, no state
//! deduplication; O(explored states) x (simplification + implication + |circularities| x
//! claim application + one step), `Counter::ProofStatesExplored`. A `Stuck` leaf is certified
//! as a refutation by at most two more satisfiability queries and two more rewrite steps
//! (`stuck_leaf`); the same refinement can find a terminal counterexample at a refuted
//! current target before branching on a symbolic continuation (`terminal_instance_leaf` at a
//! term mismatch). Breadth-first, a leaf that is not proven does not end the search by itself:
//! it explores every state no deeper than its `max_counterexamples`-th shallowest such leaf (the
//! horizon), or the whole search tree within its bounds when it has fewer, so a status other than
//! `Disproved` and the leaves reported are functions of that tree, not of the order the search
//! took its states in (`report_leaves`); a counterexample found anywhere disproves the claim.
//! Depth-first, it ends at its `max_counterexamples`-th leaf that is not proven.

#![deny(clippy::wildcard_enum_match_arm)]

use std::{
    collections::{BTreeSet, VecDeque},
    error::Error,
    fmt,
    sync::Arc,
    time::Duration,
};

use k_rust_kore::{
    measure::{self, Algorithm, Counter},
    names::{BuiltinSort, WellKnownSymbol},
};

use crate::{
    claim::{ReachabilityClaim, ReachabilityMode},
    condition::{MatchSolution, eliminate_bindings, instantiate_constraints},
    definedness::{ceil_term, pattern_knowledge},
    definition::BackendDefinition,
    fresh::{FreshCounter, RequestNames},
    implication::{
        Consequent, Coverage, CoverageCondition, ImplicationCondition, ImplicationError, Instance,
        check_disjunctive_implication_of,
    },
    matching::{
        MatchMode, MatchResult, match_terms_noting_overloads, solve_collection_pairs_in_definition,
    },
    rewrite::{
        HaltReason, IndeterminateReason, Pattern, RecoveredMatch, Refutation, RemainderBranch,
        RewriteResult, Sibling, TraceEntry, TraceKind, Truth, UndecidedCause, UndecidedStep,
        UndefinedDecision, UndefinedGroup, UndefinedPart, collection_unification_definedness,
        conjoins_bottom, conjunctively_contains_alpha_equivalent, decide_undefined_step,
        entry_undefined_part, polled_phase, predicates_truth, quantify_introduced_variables,
        recover_indeterminate_match, rewrite_step_sequential_tracking_dropped,
        rewrite_step_sequential_with_options, rewrite_step_with_options, sibling_undefined_parts,
        simplify_leaf_pattern, solver_refutation, substitute_predicates, successor_undefinedness,
    },
    rule::Predicate,
    simplify::{
        ContradictedTotal, DEFAULT_MAX_SIMPLIFICATION_ITERATIONS, SimplificationError,
        SimplificationOptions, simplify_predicates_with_solver, simplify_with_solver,
    },
    smt::{Satisfiability, SmtError, SmtSolver, Validity},
    stop::{self, StopCause, Stoppable},
    substitution::{Substitution, compose, extract_substitution_for, substitute},
    term::names::FreshMarker,
    term::{HeadRole, Term, TermKind},
    timeout::{StepTimeoutController, StepTimeoutOptions, StepTimer},
    unification::{MatchUnification, unify_from},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProofOptions {
    pub max_depth: u64,
    pub min_depth: u64,
    pub breadth_limit: Option<usize>,
    /// How many leaves that are not proven the search looks for, and at most how many the result
    /// reports. Breadth-first, the search ends once it has explored every state no deeper than
    /// the `max_counterexamples`-th shallowest such leaf of its search tree (the horizon,
    /// [`horizon`]), so it finishes the depth at which it found the last of them; with fewer such
    /// leaves it explores the whole search tree within the depth and breadth bounds, as a proof
    /// of the claim does. Depth-first, it ends at its `max_counterexamples`-th such leaf, so its
    /// status depends on the order the rules are tried in ([`ProofStatus`]).
    pub max_counterexamples: usize,
    pub max_simplification_iterations: usize,
    pub allow_vacuous: bool,
    pub search_order: ProofSearchOrder,
    pub step_timeout: Option<Duration>,
    pub moving_average_timeout: bool,
    /// How the proof reads the parameters of KCore's registry (`crate::open_point`), as
    /// [`crate::rewrite::ExecutionOptions::reading_mode`] says; the readings it took are
    /// [`ProofResult::readings`].
    pub reading_mode: crate::open_point::ReadingMode,
}

/// The order the proof takes its pending states in.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProofSearchOrder {
    /// The earliest queued first; the proof explores down to its horizon, so a status that is not
    /// `Disproved` does not depend on the order of a step's successors ([`ProofStatus`]).
    #[default]
    BreadthFirst,
    /// The latest queued first, a first-found strategy: the proof ends at its
    /// `max_counterexamples`-th leaf that is not proven, so its status depends on the order the
    /// rules are tried in.
    DepthFirst,
}

impl Default for ProofOptions {
    fn default() -> Self {
        Self {
            max_depth: u64::MAX,
            min_depth: 0,
            breadth_limit: None,
            max_counterexamples: 1,
            max_simplification_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            allow_vacuous: false,
            search_order: ProofSearchOrder::BreadthFirst,
            step_timeout: None,
            moving_average_timeout: false,
            reading_mode: crate::open_point::ReadingMode::Default,
        }
    }
}

/// A claim's verdict.
///
/// `Disproved` states that the claim is false: some leaf is a certified refutation
/// ([`ProofLeaf::certified`]). `Failed` states only what the search established: it stopped at
/// a leaf outside the destination that it did not continue (an uncertified `Stuck` leaf), or at
/// an empty leaf that the vacuity policy rejects (`Trivial`, `Vacuous`). Neither shows the claim
/// false. Precedence when leaves disagree: `Disproved`, `Failed`, `Indeterminate`, `DepthBound`,
/// `BreadthBound`.
///
/// Only `Proven` and `Disproved` are facts about the claim: every instance reaches the
/// destination (under the trusted claims the proof assumes), or some instance does not. A
/// counterexample the search found (a certified refutation) makes the claim `Disproved` however
/// deep it lies, so which order the search took its states in decides at most whether a true
/// certificate is found, never the status between two that prove nothing. Each other status is a
/// function of the search tree, `max_counterexamples` and the bounds, and names why a branch did
/// not reach a proof: breadth-first (the default), it is the strongest among the leaves no deeper
/// than the horizon, the depth of the `max_counterexamples`-th shallowest leaf that is not proven
/// ([`ProofOptions::max_counterexamples`]), or among all leaves when there are fewer. Every order
/// of exploration finds those leaves, so the status does not depend on the order in which a step
/// lists its successors. The precedence ranks the reasons by how far the search settled a branch:
/// followed to a state outside the destination that it did not continue, then stopped at a
/// question the solver did not answer, then stopped by a spent budget.
///
/// What still depends on that order, and on `max_counterexamples`:
/// - depth-first ([`ProofSearchOrder::DepthFirst`]), the first-found strategy, the proof ends at
///   its `max_counterexamples`-th leaf that is not proven wherever it lies, so its status is that
///   of the leaves the order reaches first: a horizon would make it explore every state down to
///   the horizon, exponentially many in the depth;
/// - a one-path step follows the first of several rules that apply;
/// - the breadth limit ends the search when the frontier first grows past it, and how far the
///   frontier grows before that depends on the order and on the horizon, so on
///   `max_counterexamples`;
/// - the instances a step leaves without a successor are reported as `Trivial` leaves grouped by
///   the step's undefined step, and a candidate counted defined whose successor then denotes no
///   state takes its own decision against the candidates still counted defined
///   (`StepUndefinedness`), so which `Trivial` leaves are reported depends on which sibling is
///   found empty first.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofStatus {
    Proven,
    Disproved,
    Failed,
    Indeterminate,
    DepthBound,
    BreadthBound,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofIndeterminateReason {
    /// The destination's term matched the state's, and whether the state's instances satisfy
    /// the destination's condition was not decided. The branch ends at that state: the search
    /// does not step it or apply a circularity to it.
    Implication,
    /// Whether the state has an instance was left undecided at a step depending on `point`'s
    /// parameter ([`crate::open_point`]), taking no reading of it: the solver query that would
    /// show the state empty was not posed because it needs that reading (a strict run, or work
    /// that withholds the point). The readings may differ on whether the state is empty, so the
    /// branch ends at the state: neither stepped as a state with instances nor graded as empty.
    EmptinessOpenPoint {
        points: crate::open_point::OpenPoints,
    },
    /// Whether the state has an instance was not decided: the solver answered neither `Unsat`
    /// nor `Sat` on its constraints (an `Unknown`, its per-query timeout among them, no solver,
    /// or a refused query; the payload), and the leaf's outcome rests on its having one. Where
    /// an empty state would be graded otherwise than the leaf ([`vacuous_outcome`]), neither
    /// grade may stand: the leaf is this, and it is never proven, failed or a refutation.
    Emptiness(SmtError),
    Rewrite(IndeterminateReason),
    Simplification(SimplificationError),
    Claim {
        claim_id: String,
        reason: ClaimIndeterminateReason,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClaimIndeterminateReason {
    Simplification(SimplificationError),
    Match {
        substitution: Substitution,
        remainder: Vec<(Term, Term)>,
    },
    Smt(SmtError),
    /// The claim matched the state by one instance at a non-free head, and does not apply at
    /// that instance; that it applies at no other instance needs the fact, which no sentence
    /// states (`MissingFact::Injectivity`, [`apply_claim`]).
    UnstatedFact(crate::matching::MissingFact),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofLeafOutcome {
    Proven(ImplicationCondition),
    Trusted,
    Stuck,
    Trivial,
    Vacuous,
    DepthBound,
    BreadthBound,
    /// The state's step stopped before it produced its answer: the step deadline passed (the
    /// proof then ends) or the thread's stack ran out (the proof goes on with the other states).
    /// A cancelled request or a failed solver prelude is never a leaf: it ends the proof without
    /// a leaf for the state being explored, and a leaf whose outcome was already decided when it
    /// arrived during its normalisation keeps that outcome; [`ProofResult::stopped`] is the one
    /// place it is named. A stop during a leaf's normalisation keeps the decided outcome whatever
    /// its cause; a stop during a `Stuck` leaf's certification is its state's step's stop.
    Stopped(StopCause),
    Indeterminate(ProofIndeterminateReason),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofLeaf {
    pub pattern: Pattern,
    pub depth: u64,
    pub trace: Vec<TraceEntry>,
    pub outcome: ProofLeafOutcome,
    /// Set only on a `Stuck` leaf that certifies a refutation of the claim: some configuration
    /// the claim's left-hand side covers reaches a configuration of this leaf on every path
    /// the search followed, never passes through the destination, and has no successor there.
    /// The conditions are listed at `stuck_leaf` in this module.
    pub certified: bool,
    /// Set when emptiness or an undefined step comes from an equation of a symbol declared
    /// `total` (or `functional`), including accepted vacuous success: the equation reduced an application to bottom and the
    /// definition contradicts the attribute there. A diagnostic only; the leaf and the verdict
    /// are the same with or without it ([`ContradictedTotal`]).
    pub contradicted_total: Option<Box<ContradictedTotal>>,
}

impl ProofLeaf {
    /// Whether this leaf was accepted as Proven(False) by the vacuity policy. An undefined
    /// step may retain its nonempty predecessor as the displayed pattern; this flag does not
    /// assert that the displayed pattern itself is empty.
    #[must_use]
    pub fn proven_vacuously(&self) -> bool {
        matches!(&self.outcome, ProofLeafOutcome::Proven(condition)
            if condition.predicates == [crate::rule::Predicate::False])
    }

    /// Retain the contradiction on an empty/undefined branch, including accepted
    /// Proven(False). The displayed pattern can be its predecessor; the record explains
    /// the branch's undefinedness and does not change the verdict.
    fn with_contradicted_total(
        mut self,
        contradicted_total: Option<Box<ContradictedTotal>>,
    ) -> Self {
        if matches!(
            self.outcome,
            ProofLeafOutcome::Vacuous | ProofLeafOutcome::Trivial
        ) || self.proven_vacuously()
        {
            self.contradicted_total = contradicted_total;
        }
        self
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofResult {
    pub status: ProofStatus,
    /// The leaves the result reports: every leaf of a proven claim; otherwise, among every
    /// counterexample found and the leaves no deeper than the horizon, at most
    /// `max_counterexamples` leaves that are not proven, strongest status first, then every
    /// proven leaf, each in a canonical order of the leaf (`report_leaves`).
    pub leaves: Vec<ProofLeaf>,
    pub explored_states: u64,
    pub unexplored_states: u64,
    /// Set when the exploration ended early because it stopped: a cancelled request, a failed
    /// solver prelude, or a passed step deadline (whose state is also a `Stopped` leaf). Also set
    /// when the request was cancelled or the solver's prelude failed while a leaf whose outcome
    /// was already decided (`Stuck`, `DepthBound`, `BreadthBound`, `Indeterminate`) was being
    /// normalised, even if no state remains: that leaf keeps its outcome with its pattern left
    /// unsimplified, and the poll after the refinement names the stop. The status is still the
    /// one the leaves found establish, so a `Disproved` or `Failed` verdict reached before the
    /// stop stands; `Proven` is not reachable, since states remain unexplored or a leaf that is
    /// not proven was being refined.
    pub stopped: Option<StopCause>,
    /// Whether the status is the one the search gives without a stop: the search found a
    /// counterexample, so the status is `Disproved` whatever remains; or no stop left unexplored a
    /// state that could still add a leaf at most as deep as the horizon (`horizon`; any state
    /// without one) and no refinement of a leaf forwent a stop. Always set when
    /// [`ProofResult::stopped`] is `None`.
    pub settled: bool,
    /// The provided hooks the proof evaluated, each by the name of the hook table's entry that
    /// serves it (`crate::provided_hooks`): the verdict holds of every provider that meets its
    /// entry's declaration, given the values these hooks' providers gave. Empty when the proof
    /// read no provided hook's value. A proof run inside another proof reports also what the
    /// enclosing one had read when it began. It holds what the definition's load evaluated
    /// ([`BackendDefinition::load_provided_hooks`]), whose verdicts every proof reads, but not
    /// yet what a solver's answer cache serves from an earlier request.
    pub provided_hooks: crate::provided_hooks::ProvidedHooks,
    /// The readings of open parameters the proof's steps took (default mode,
    /// `crate::open_point`), sorted, each once: the status holds under them. A proof's status is
    /// a property of its whole search tree, so they are listed for the result, not per leaf.
    /// Empty where no step met an open parameter, and in strict mode
    /// ([`ProofOptions::reading_mode`]) except for the named readings the proof runs under
    /// ([`prove_claim_under`]), which it lists whole in either mode.
    pub readings: Vec<crate::open_point::ParameterReading>,
    /// The definedness of the claim's start that its constraints leave open: the `\ceil` atoms
    /// the start's obligations simplify to and no decision settles (a8 Q69, part 1). The claim's
    /// left-hand side denotes its defined instances only, so every step is restricted to them
    /// and a `Proven` status holds where these hold: "proved where the start is defined", never
    /// an unconditional proof. Where they may fail at every valuation the proof is vacuous; they
    /// are listed so that this is visible. Empty where the constraints settle the start's
    /// definedness ([`answer_start_definedness`]).
    pub start_defined_where: Vec<Predicate>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofError {
    Implication(ImplicationError),
    ZeroCounterexampleLimit,
    /// The claim's constraints have no definedness-explicit form
    /// ([`ReachabilityClaim::unstated`]), so no proof decision on them would answer for the
    /// instances where one of their terms is undefined: the claim is refused, not proven.
    UnstatedDefinedness(crate::definition::UnstatedDefinedness),
}

impl fmt::Display for ProofError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Implication(error) => write!(formatter, "{error}"),
            Self::UnstatedDefinedness(
                reason @ (crate::definition::UnstatedDefinedness::SetVariable(_)
                | crate::definition::UnstatedDefinedness::AxiomReading(_)),
            ) => write!(formatter, "the claim cannot be read faithfully: {reason}"),
            Self::UnstatedDefinedness(reason) => {
                write!(
                    formatter,
                    "the claim's constraints cannot be read faithfully: {reason}"
                )
            }
            Self::ZeroCounterexampleLimit => formatter.write_str(
                "the counterexample limit is 0, and a proof needs a limit of at least 1",
            ),
        }
    }
}

impl Error for ProofError {}

pub fn prove_claim(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    circularities: &[&ReachabilityClaim],
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Result<ProofResult, ProofError> {
    prove_claim_under(
        definition,
        claim,
        circularities,
        options,
        &crate::open_point::NamedReadings::default(),
        solver,
    )
}

/// [`prove_claim`] under the named readings `named` (`crate::open_point::NamedReadings`, krun's
/// and kprove's `--reading`): at a point they name the proof takes their reading in either mode
/// and records it, so a strict proof steps on past it, and [`ProofResult::readings`] lists them
/// whole. Elsewhere it reads as [`ProofOptions::reading_mode`] says. Empty, the proof's scope
/// takes the named readings of the run it is opened in, as [`prove_claim`]'s does.
pub fn prove_claim_under(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    circularities: &[&ReachabilityClaim],
    options: ProofOptions,
    named: &crate::open_point::NamedReadings,
    solver: &dyn SmtSolver,
) -> Result<ProofResult, ProofError> {
    // The record of the provided hooks the proof evaluates (`crate::provided_hooks`), opened
    // before the memo scopes below and closed after them, on every exit. Those scopes are
    // crate-private and no caller in this crate holds one around a proof, so each starts empty
    // here, or shares one that an enclosing proof filled while its record, which this one shares,
    // was open. So every result they serve was recorded when it was computed.
    let provided_hooks = crate::provided_hooks::Scope::open();
    let _apart = crate::rule::ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let _hook_values = crate::deferred::HookValueScope::enter(definition);
    // Every step of the proof reads the parameters of KCore's registry in the request's mode,
    // under its named readings, and the result lists what its steps took (`crate::open_point`).
    let readings = if named.is_empty() {
        crate::open_point::ReadingScope::enter(options.reading_mode)
    } else {
        crate::open_point::ReadingScope::enter_named(options.reading_mode, named.clone())
    };
    // The status may rest on what the definition's load decided under its readings
    // (`BackendDefinition::load_readings`), so the proof takes them first (none in strict mode).
    crate::open_point::take_load_readings(definition.load_readings());
    // The proof's equation-condition verdicts, kept until it ends (`simplify::ConditionMemo`);
    // the proof queries the scope's solver, which counts the undecided answers its decisions
    // receive.
    let condition_memo = crate::simplify::condition_memo_scope(solver);
    let solver = condition_memo.solver();
    // The proof's clean simplifications, kept until it ends (`simplify::normal_forms`): a
    // destination checked again under equal state constraints is served its simplification. It
    // reads the undecided answers the scope's solver counts.
    let _normal_forms = crate::simplify::normal_forms::scope();
    let _span = measure::algorithm_span(Algorithm::BackendProofSearch);
    if let Some(reason) = &claim.unstated {
        return Err(ProofError::UnstatedDefinedness(reason.clone()));
    }
    if options.max_counterexamples == 0 {
        return Err(ProofError::ZeroCounterexampleLimit);
    }
    // A claim holding a machine-integer literal its width cannot hold states one configuration
    // per reading of it: a default-mode proof takes the reading `residue` and records it, and a
    // strict one stops at the claim's left-hand side, taking no reading of it (the
    // `open(mint-literal-out-of-range)` halt), without
    // a step (`crate::literal`). A strict proof stops there too, without a step, at a reading the
    // load's verdicts rest on unasked by any step (`open_point::unread_load_verdict_reading`).
    //
    // A claim whose `requires` reads `requires-predicate-at-bool` or
    // `requires-of-several-values-or` (its encoding `\equals{Bool, S}(P, true)` read as "`P`
    // holds", `ReachabilityClaim::requires_reads`) has the instances that reading selects, so
    // the proof rests on the rows from its start: a default-mode proof takes
    // `can-evaluate-to-true` and records it, a strict one stops at the claim's left-hand side,
    // taking no reading (the `open(<parameter>)` halt), without a step.
    //
    // After the load's verdicts, as a run's start takes them, the readings the frontend took in
    // writing the claim's KORE (`ReachabilityClaim::frontend_readings`): the claim is what its K
    // text states under them only, so every answer of the proof rests on them. A default-mode
    // proof takes each and records it; a strict one takes those its named readings name and
    // stops at the claim's left-hand side naming the parameter of the first one they do not,
    // without a step (`open_point::unread_start_reading`).
    let open_start = if let Some(point) =
        crate::open_point::unread_load_verdict_reading(definition.load_readings())
    {
        Some(crate::simplify::SimplificationError::OpenPoint {
            points: point.into(),
            term: claim.lhs.term.clone(),
        })
    } else if let Some(point) = crate::open_point::unread_start_reading(&claim.frontend_readings) {
        Some(crate::simplify::SimplificationError::OpenPoint {
            points: point.into(),
            term: claim.lhs.term.clone(),
        })
    } else if crate::literal::answer(&claim.open_literals)
        .is_some_and(|answer| answer != crate::open_point::Answer::Read)
    {
        Some(crate::literal::open_point_failure(&claim.lhs.term))
    } else {
        match claim.requires_reads.answer(true) {
            None | Some((_, crate::open_point::Answer::Read)) => None,
            Some((point, _)) => Some(crate::simplify::SimplificationError::OpenPoint {
                points: point.into(),
                term: claim.lhs.term.clone(),
            }),
        }
    };
    if let Some(failure) = open_start {
        return Ok(ProofResult {
            status: ProofStatus::Indeterminate,
            leaves: vec![ProofLeaf {
                pattern: claim.lhs.clone(),
                depth: 0,
                trace: Vec::new(),
                outcome: ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
                    failure,
                )),
                certified: false,
                contradicted_total: None,
            }],
            explored_states: 0,
            unexplored_states: 1,
            stopped: None,
            settled: true,
            provided_hooks: read_provided_hooks(definition, &provided_hooks),
            // What the scope took before the claim's start: the named readings, whole, and in
            // default mode the load's, as every other result of the proof lists them.
            readings: readings.readings(),
            start_defined_where: Vec::new(),
        });
    }
    // A claim whose meaning cannot be stated is no assumption either, trusted or not; one
    // holding an out-of-range literal, or whose `requires` or `ensures` reads a row of the
    // condition encoding, or that rests on a reading the frontend took in writing it
    // (`ReachabilityClaim::frontend_readings`), is one in default reading mode only, which
    // records the reading it rests on; leaving it out elsewhere assumes nothing. A strict proof
    // whose named readings name every frontend reading of the claim took them before its first
    // step (`open_point::take_load_readings`), so the claim states there what it states, and is
    // one.
    let circularities = circularities
        .iter()
        .copied()
        .filter(|circularity| {
            circularity.unstated.is_none()
                && ((circularity.open_literals.is_empty()
                    && !circularity.requires_reads.any()
                    && !circularity.ensures_reads.any()
                    && crate::open_point::names_readings(&circularity.frontend_readings))
                    || crate::open_point::current()
                        == Some(crate::open_point::ReadingMode::Default))
        })
        .collect::<Vec<_>>();
    let circularities = circularities.as_slice();
    if claim.attributes.trusted {
        let mut result = ProofResult {
            status: ProofStatus::Proven,
            leaves: vec![ProofLeaf {
                pattern: claim.lhs.clone(),
                depth: 0,
                trace: Vec::new(),
                outcome: ProofLeafOutcome::Trusted,
                certified: false,
                contradicted_total: None,
            }],
            explored_states: 0,
            unexplored_states: 0,
            stopped: None,
            settled: true,
            provided_hooks: read_provided_hooks(definition, &provided_hooks),
            readings: Vec::new(),
            start_defined_where: Vec::new(),
        };
        answer_destination_reads(claim.ensures_reads, &mut result);
        result.readings = readings.readings();
        return Ok(result);
    }

    // One request: the proved claim with every circularity and trusted lemma it may apply.
    // Every name the proof mints, rewriting or renaming a claim, is apart from all of them.
    let fresh_counter = FreshCounter::for_request(
        &std::iter::once(claim)
            .chain(circularities.iter().copied())
            .flat_map(|claim| std::iter::once(&claim.lhs).chain(claim.rhs.iter()))
            .collect::<Vec<_>>(),
    );
    let names = fresh_counter.request().clone();
    let mut unexplored = Unexplored::default();
    let mut result = search_claim(
        definition,
        claim,
        circularities,
        options,
        solver,
        fresh_counter,
        &mut unexplored,
    )?;
    report_leaves(&mut result, &unexplored, options, &names);
    answer_destination_reads(claim.ensures_reads, &mut result);
    answer_start_definedness(definition, claim, options, solver, &mut result);
    result.provided_hooks = read_provided_hooks(definition, &provided_hooks);
    result.readings = readings.readings();
    Ok(result)
}

/// The start's definedness the claim's constraints leave open, recorded on `result`
/// ([`ProofResult::start_defined_where`]), and the refutations that rest on it answered (a8 Q69,
/// part 1).
///
/// The claim's left-hand side denotes its defined instances only (`search_claim` states its
/// `\ceil` among the start's constraints), so restricting every step to them loses nothing: a
/// proof holds where the start is defined, and the condition is reported with it. A refutation (a
/// stuck leaf: a configuration of the start that reaches no destination) exists only where the
/// start is defined. Where that definedness is the opaque `\ceil` of a set whose value rests on
/// the reading `hook-carries` of hook-at-declared-sort, withheld (`TermAttributes::value_claimed`),
/// the start has instances under that reading and may have none under the other: the refutation
/// rests on the point. It is asked there, where the answer needs it, as a step asks it
/// (`definedness::ask_element_value_at_step`): a default-mode proof took the reading in the walk
/// already and records it; otherwise each stuck leaf is left `open(hook-at-declared-sort)`, taking
/// no reading, and the status is that of the leaves so left. A proven leaf needs no answer: it
/// holds where the start is defined, which is the reported condition.
///
/// The obligations are simplified under the claim's constraints apart from the proof's scope
/// ([`crate::open_point::read_apart`], in the proof's reading mode), so the report adds no stop
/// and no reading to the proof's; a failed simplification reports nothing, as the start's own
/// simplification met the same failure.
fn answer_start_definedness(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    options: ProofOptions,
    solver: &dyn SmtSolver,
    result: &mut ProofResult,
) {
    fn opaque(predicate: &Predicate, output: &mut Vec<Predicate>) {
        match predicate {
            Predicate::Ceil(_) | Predicate::Defined(_) => {
                if !output.contains(predicate) {
                    output.push(predicate.clone());
                }
            }
            Predicate::And(conjuncts) => conjuncts
                .iter()
                .for_each(|conjunct| opaque(conjunct, output)),
            // A decided atom, or one a decision reads (an equality, a disequality, a key's
            // absence), is no opaque definedness; one under a connective is no conjunct.
            Predicate::True
            | Predicate::False
            | Predicate::Term(_)
            | Predicate::Equals(..)
            | Predicate::Floor(_)
            | Predicate::In(..)
            | Predicate::Not(_)
            | Predicate::Or(_)
            | Predicate::Implies(..)
            | Predicate::Iff(..)
            | Predicate::Exists(..)
            | Predicate::Forall(..)
            | Predicate::Absent(_) => {}
        }
    }
    // A proof that ended at a stop reports what it found; the report's own work is not begun.
    if result.stopped.is_some() {
        return;
    }
    let Ok(obligations) = ceil_term(definition, &claim.lhs.term) else {
        return;
    };
    if obligations.is_empty() {
        return;
    }
    let (simplified, _) = crate::open_point::read_apart(options.reading_mode, || {
        simplify_predicates_with_solver(
            definition,
            &obligations,
            &claim.lhs.constraints,
            SimplificationOptions::keep_partial(options.max_simplification_iterations),
            solver,
        )
    });
    let simplified = match simplified {
        Ok(Ok(simplified)) => simplified,
        Ok(Err(_)) => return,
        // A stop during the report's simplification leaves the decided status as it is and
        // reports no condition. A cancelled request or a failed solver prelude is named by the
        // result, as a stop during a decided leaf's refinement is ([`forgone_refinement_stop`]);
        // a step's own stop is dismissed.
        Err(stop) => {
            stop.forgo_refinement();
            result.stopped = forgone_refinement_stop();
            return;
        }
    };
    let mut open = Vec::new();
    for predicate in &simplified {
        opaque(predicate, &mut open);
    }
    let open = crate::definedness::without_implied_ceils(open, &[], &claim.lhs.constraints);
    // `open` holds `\ceil` and definedness atoms only (`opaque`).
    let withheld = open.iter().any(|predicate| {
        matches!(predicate, Predicate::Ceil(term) | Predicate::Defined(term)
            if term.attributes().rests_on_element_value_reading())
    });
    result.start_defined_where = open;
    let refuted = |leaf: &ProofLeaf| matches!(leaf.outcome, ProofLeafOutcome::Stuck);
    if !withheld || !result.leaves.iter().any(refuted) {
        return;
    }
    let point = crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT;
    let reading = crate::open_point::chosen_reading(point, false);
    if reading != Some(crate::open_point::HOOK_CARRIES)
        || crate::open_point::answer_readings(point, &[reading]) == crate::open_point::Answer::Read
    {
        return;
    }
    for leaf in result.leaves.iter_mut().filter(|leaf| refuted(leaf)) {
        leaf.outcome = ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
            crate::simplify::SimplificationError::OpenPoint {
                points: point.into(),
                term: leaf.pattern.term.clone(),
            },
        ));
        leaf.certified = false;
    }
    if let Some(status) = result
        .leaves
        .iter()
        .filter_map(leaf_status)
        .min_by_key(|status| precedence(*status))
    {
        result.status = status;
    }
}

/// The leaves of `result` whose outcome rests on the claim's destination where its `ensures`
/// reads the rows of `reads` (`ReachabilityClaim::ensures_reads`), answered. The slot's
/// reading of `\equals{Bool, S}(P, true)` as "`P` holds" holds wherever `true` is among `P`'s
/// values, the written equality only where `P` denotes `true` alone: a leaf found to reach the
/// destination (`Proven`, or a trusted claim's `Trusted`) rests on every row read, a stuck leaf
/// found not to reach it only on an encoding in a position that is not positive
/// (`RequiresReads::decision_rests_on_rows`). A default-mode proof takes `can-evaluate-to-true`
/// there and records it; otherwise each such leaf is left `open(<parameter>)`, taking no
/// reading, and the status is that of the leaves so left.
fn answer_destination_reads(reads: crate::rule::RequiresReads, result: &mut ProofResult) {
    let holds = |leaf: &ProofLeaf| match leaf.outcome {
        ProofLeafOutcome::Proven(_) | ProofLeafOutcome::Trusted => Some(true),
        ProofLeafOutcome::Stuck => Some(false),
        ProofLeafOutcome::Trivial
        | ProofLeafOutcome::Vacuous
        | ProofLeafOutcome::DepthBound
        | ProofLeafOutcome::BreadthBound
        | ProofLeafOutcome::Stopped(_)
        | ProofLeafOutcome::Indeterminate(_) => None,
    };
    let rests =
        |leaf: &ProofLeaf| holds(leaf).is_some_and(|holds| reads.decision_rests_on_rows(holds));
    // One answer per decision the leaves make, asked only where a leaf makes it.
    let mut open = None;
    for decision in [true, false] {
        if !result
            .leaves
            .iter()
            .any(|leaf| rests(leaf) && holds(leaf) == Some(decision))
        {
            continue;
        }
        match reads.answer(decision) {
            None | Some((_, crate::open_point::Answer::Read)) => {}
            Some((point, _)) => open = Some(point),
        }
    }
    let Some(point) = open else {
        return;
    };
    for leaf in result.leaves.iter_mut().filter(|leaf| rests(leaf)) {
        leaf.outcome = ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
            crate::simplify::SimplificationError::OpenPoint {
                points: point.into(),
                term: leaf.pattern.term.clone(),
            },
        ));
        leaf.certified = false;
    }
    if let Some(status) = result
        .leaves
        .iter()
        .filter_map(leaf_status)
        .min_by_key(|status| precedence(*status))
    {
        result.status = status;
    }
}

/// The provided hooks a proof on `definition` read, its record being `scope`: those it evaluated,
/// and those the definition's load evaluated, whose verdicts (value claims, discharged
/// definedness, the claims' stated definedness) the proof reads without evaluating them again.
fn read_provided_hooks(
    definition: &BackendDefinition,
    scope: &crate::provided_hooks::Scope,
) -> crate::provided_hooks::ProvidedHooks {
    let mut hooks = scope.evaluated();
    hooks.extend(definition.load_provided_hooks().iter().cloned());
    hooks
}

/// The states [`search_claim`] left unexplored that its result does not list as leaves.
#[derive(Default)]
struct Unexplored {
    /// The states set aside because they lie deeper than the horizon ([`horizon`]).
    beyond_horizon: u64,
    /// The least depth of a state a stop left unexplored, `None` when no stop left one.
    least_stopped_depth: Option<u64>,
    /// Whether the search ended at a stop of its own (a step's, or one it polled), rather than
    /// at the end of its exploration or a bound.
    stop_exit: bool,
    /// Whether a stop was observed and forgone while a decided leaf was refined before such a
    /// stop: that leaf keeps an outcome its refinement might have changed.
    forgone: bool,
}

/// The search of [`prove_claim`]: every leaf it found, those [`report_leaves`] does not keep
/// included, with the strongest status among them, which [`report_leaves`] settles at the
/// horizon.
fn search_claim(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    circularities: &[&ReachabilityClaim],
    options: ProofOptions,
    solver: &dyn SmtSolver,
    mut fresh_counter: FreshCounter,
    unexplored: &mut Unexplored,
) -> Result<ProofResult, ProofError> {
    let mut initial = claim.lhs.clone();
    // The claim's left-hand side states its own definedness. One that depends on an impure
    // application in an operand a conditional never evaluates is not restated; simplifying the
    // state, which reaches the same operand, is the unsupported-hook outcome.
    let initial_definedness = ceil_term(definition, &initial.term).unwrap_or_default();
    extend_unique(&mut initial.constraints, initial_definedness);
    let mut pending = VecDeque::from([ProofState::initial(initial)]);
    let mut leaves = Vec::new();
    // The claim's universals are fixed for the whole proof, including those that the path
    // has overwritten and that no longer occur in the current state; only the destination's
    // existentials may be quantified when a coverage condition is complemented.
    let claim_universals = variables_of_claim(claim)
        .difference(&claim.existentials)
        .cloned()
        .collect::<BTreeSet<_>>();
    let mut explored_states = 0;
    // The destination every implication check matches against: the claim's right-hand side with
    // its ground subterms simplified, once, at the first check (`prepare_destinations`).
    let mut destinations = None;
    let timeout_controller = StepTimeoutController::new(StepTimeoutOptions {
        manual: options.step_timeout,
        moving_average: options.moving_average_timeout,
    });
    // A stop observed after a leaf's outcome was decided, while the leaf was refined; the
    // leaf keeps its outcome and every exit names the stop (`forgone_refinement_stop`).
    let mut forgone_stop = None;
    // The depth of the `max_counterexamples`-th shallowest leaf that is not proven found so far
    // ([`horizon`]); the depths of the `max_counterexamples` shallowest such leaves, deepest on
    // top.
    let mut horizon_depth = None;
    let mut shallowest_unproven =
        std::collections::BinaryHeap::with_capacity(options.max_counterexamples + 1);
    // The leaves that are not proven found so far, which end a depth-first search.
    let mut unproven_found = 0;
    // Record a leaf. A leaf that is not proven may lower the horizon, and the states deeper than
    // it are set aside: no leaf below them is as shallow as the horizon.
    macro_rules! record_leaf {
        ($leaf:expr) => {{
            let leaf: ProofLeaf = $leaf;
            let unproven = !is_proven(&leaf);
            if unproven && options.search_order == ProofSearchOrder::DepthFirst {
                // Depth-first, the first-found strategy: the proof ends at its
                // `max_counterexamples`-th leaf that is not proven, wherever it is.
                unproven_found += 1;
                leaves.push(leaf);
                if unproven_found >= options.max_counterexamples {
                    return Ok(finish_explored(
                        leaves,
                        explored_states,
                        pending.len() as u64,
                        forgone_stop,
                    ));
                }
            } else if unproven {
                shallowest_unproven.push(leaf.depth);
                if shallowest_unproven.len() > options.max_counterexamples {
                    shallowest_unproven.pop();
                }
                let lowered = (shallowest_unproven.len() == options.max_counterexamples)
                    .then(|| shallowest_unproven.peek().copied())
                    .flatten();
                if let Some(depth) = lowered
                    && horizon_depth != lowered
                {
                    horizon_depth = lowered;
                    let before = pending.len();
                    pending.retain(|state: &ProofState| state.depth <= depth);
                    unexplored.beyond_horizon += (before - pending.len()) as u64;
                }
                leaves.push(leaf);
            } else {
                leaves.push(leaf);
            }
        }};
    }
    // Note, at a stop, the least depth of the states it leaves unexplored: `pending`, and the
    // state being explored when `$state` is given.
    macro_rules! note_stopped {
        ($($state:expr)?) => {{
            unexplored.stop_exit = true;
            unexplored.forgone = forgone_stop.is_some();
            unexplored.least_stopped_depth = pending
                .iter()
                .map(|state: &ProofState| state.depth)
                $(.chain(std::iter::once($state.depth)))?
                .min();
        }};
    }
    // Every queued state is a rewrite or claim successor at depth + 1. Complete rewrite
    // remainders and implication remainders are classified without entering the frontier.
    // Invariant: `pending` holds the unexpanded states; `leaves` only grows; pops are counted.
    'states: while let Some(mut state) = match options.search_order {
        ProofSearchOrder::BreadthFirst => pending.pop_front(),
        ProofSearchOrder::DepthFirst => pending.pop_back(),
    } {
        // No step has begun: whatever stopped, the state stays unexplored and the proof ends.
        if let Err(stop) = stop::check() {
            note_stopped!(state);
            return Ok(finish_stopped(
                leaves,
                explored_states,
                pending.len() as u64 + 1,
                stop.into_cause(),
            ));
        }
        explored_states += 1;
        measure::bump(Counter::ProofStatesExplored);
        let mut step_timer = timeout_controller.begin_step();
        // Publish a stop of this state's step as `proof_stop` decides; never falls through.
        macro_rules! publish_stop {
            ($cause:expr) => {{
                let cause: StopCause = $cause;
                match proof_stop(&cause, &mut step_timer) {
                    ProofStop::Leaf => {
                        record_leaf!(state.leaf(ProofLeafOutcome::Stopped(cause)));
                        continue 'states;
                    }
                    ProofStop::LeafAndFinish => {
                        note_stopped!();
                        leaves.push(state.leaf(ProofLeafOutcome::Stopped(cause.clone())));
                        return Ok(finish_stopped(
                            leaves,
                            explored_states,
                            pending.len() as u64,
                            cause,
                        ));
                    }
                    ProofStop::Finish => {
                        note_stopped!(state);
                        return Ok(finish_stopped(
                            leaves,
                            explored_states,
                            pending.len() as u64 + 1,
                            cause,
                        ));
                    }
                }
            }};
        }
        // Poll for a stop between two phases of the state's step and publish it; no stop is
        // alive at a poll, since every phase's own stop is published before it.
        macro_rules! finish_if_interrupted {
            () => {
                if let Err(stop) = stop::check() {
                    publish_stop!(stop.into_cause());
                }
            };
        }
        // Record a leaf built by `externalise_leaf` or `stuck_leaf`, which refine an outcome that
        // is already decided, then poll for the stop that refinement may have forgone. A leaf the
        // refinement proved (an empty state under `allow_vacuous`) rests on no missing answer, nor
        // does a split part the refinement showed empty, which is no leaf.
        macro_rules! record_refined_leaf {
            ($leaf:expr) => {{
                let leaf: Option<ProofLeaf> = $leaf;
                if let Some(leaf) = leaf {
                    if !is_proven(&leaf) {
                        forgone_stop = forgone_stop.or_else(forgone_refinement_stop);
                    }
                    record_leaf!(leaf);
                }
            }};
        }
        // The leaf of `stuck_leaf` for `$stuck`, recorded; a stop of its certification ends this
        // state's step, and `$stuck` is the state it publishes.
        macro_rules! record_stuck_leaf {
            ($stuck:expr, $evidence:expr) => {{
                let stuck: ProofState = $stuck;
                match stuck_leaf(
                    definition,
                    stuck.clone(),
                    $evidence,
                    claim.mode,
                    &fresh_counter,
                    options,
                    solver,
                ) {
                    Ok(leaf) => record_refined_leaf!(leaf),
                    Err(stop) => {
                        state = stuck;
                        publish_stop!(stop.into_cause());
                    }
                }
            }};
        }
        // A state that denotes no state, found by its normalization: when a rule step produced
        // it, it is no successor of that step, and its instances are the step's undefined step
        // where no other candidate takes them (`proof_undefined_step`); otherwise, or when the
        // configuration the step was taken from has no instance, its emptiness is graded by what
        // the state is (`vacuous_outcome`): `Vacuous` for a successor.
        macro_rules! record_bottom {
            ($contradicted_total:expr) => {{
                let contradicted_total: Option<Box<ContradictedTotal>> = $contradicted_total;
                match proof_undefined_step(
                    definition,
                    &state,
                    contradicted_total.clone(),
                    options,
                    solver,
                ) {
                    Ok(ProofUndefined::Leaves(undefined)) => {
                        for undefined in undefined {
                            if let Some(leaf) = undefined.leaf(options) {
                                record_leaf!(leaf);
                            }
                        }
                    }
                    Ok(ProofUndefined::Covered) => {}
                    Ok(ProofUndefined::NoInstance) => {
                        if let Some(outcome) =
                            vacuous_outcome(&state, options, ProofLeafOutcome::Vacuous)
                        {
                            record_leaf!(
                                state
                                    .leaf(outcome)
                                    .with_contradicted_total(contradicted_total)
                            );
                        }
                    }
                    Err(stop) => publish_stop!(stop.into_cause()),
                }
                continue 'states;
            }};
        }
        finish_if_interrupted!();
        // A point either phase stopped at without raising it is polled (`polled_phase`): the
        // state's normal form may differ between the readings, so the state stops there unless
        // the phase refutes it, which holds in every reading.
        let simplified_constraints = match polled_phase(
            &state.pattern.term,
            || {
                simplify_predicates_with_solver(
                    definition,
                    &state.pattern.constraints,
                    &[],
                    SimplificationOptions::keep_partial(options.max_simplification_iterations),
                    solver,
                )
            },
            |constraints| predicates_truth(constraints) == Truth::False,
        ) {
            Ok(simplified_constraints) => simplified_constraints,
            Err(stop) => publish_stop!(stop.into_cause()),
        };
        finish_if_interrupted!();
        state.pattern.constraints = match simplified_constraints {
            Ok(constraints) => constraints,
            Err(error) => {
                record_leaf!(state.leaf(ProofLeafOutcome::Indeterminate(
                    ProofIndeterminateReason::Simplification(error),
                )));
                continue;
            }
        };
        if predicates_truth(&state.pattern.constraints) == Truth::False {
            record_bottom!(None);
        }
        let simplified = match polled_phase(
            &state.pattern.term,
            || {
                simplify_with_solver(
                    definition,
                    &state.pattern.term,
                    &state.pattern.constraints,
                    SimplificationOptions::keep_partial(options.max_simplification_iterations),
                    solver,
                )
            },
            conjoins_bottom,
        ) {
            Ok(simplified) => simplified,
            Err(stop) => publish_stop!(stop.into_cause()),
        };
        finish_if_interrupted!();
        let simplified = match simplified {
            Ok(simplified) => simplified.into_parts(),
            Err(error) => {
                record_leaf!(state.leaf(ProofLeafOutcome::Indeterminate(
                    ProofIndeterminateReason::Simplification(error),
                )));
                continue;
            }
        };
        let contradicted_total = simplified.contradicted_total;
        state.pattern.term = simplified.term;
        extend_unique(
            &mut state.pattern.constraints,
            simplified.conditions.into_predicates(),
        );
        state.trace.extend(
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

        let emptiness = match state_is_bottom(&state, solver) {
            Ok(emptiness) => emptiness,
            Err(stop) => publish_stop!(stop.into_cause()),
        };
        match emptiness {
            Refutation::Refuted => record_bottom!(contradicted_total),
            // The state has an instance, and so has every state on its trace.
            Refutation::NotRefuted => state.emptiness_undecided = None,
            // Whether the state is empty rests on the point: the branch ends here, in every
            // vacuity mode, since an empty state's grading (`vacuous_outcome`) holds only in
            // the readings where it is empty.
            Refutation::Undecided(UndecidedCause::Point(point)) => {
                record_leaf!(state.leaf(ProofLeafOutcome::Indeterminate(
                    ProofIndeterminateReason::EmptinessOpenPoint { points: point },
                )));
                continue;
            }
            Refutation::Undecided(UndecidedCause::Solver(error)) => {
                if state
                    .emptiness_undecided
                    .as_ref()
                    .is_some_and(|undecided| undecided.implies_emptiness_of(&state.pattern))
                {
                    // The state is empty only where the state on its trace whose emptiness is
                    // undecided is, whose record already stands for it.
                } else if empty_state_holds(&state, options) {
                    // An empty state would be proven or no leaf: the branch is explored as if the
                    // state had an instance, and only a proven leaf below it stands.
                    state.emptiness_undecided = Some(UndecidedEmptiness {
                        error,
                        constraints: state.pattern.constraints.clone(),
                    });
                } else {
                    // An empty state would be a failure (`Vacuous`, or a step's undefined step),
                    // and one with an instance is explored, which may prove it: neither reading
                    // may stand for the state, which ends undecided with the solver's answer.
                    record_leaf!(state.leaf(ProofLeafOutcome::Indeterminate(
                        ProofIndeterminateReason::Emptiness(error),
                    )));
                    continue;
                }
            }
        }

        let mut current_target_refuted = None;
        let mut implication_remainder = None;
        if state.depth >= options.min_depth {
            if destinations.is_none() {
                destinations = match prepare_destinations(definition, claim, options, solver) {
                    Ok(prepared) => Some(prepared),
                    Err(stop) => publish_stop!(stop.into_cause()),
                };
            }
            let destinations = destinations
                .as_deref()
                .expect("prepared above")
                .iter()
                .zip(&claim.rhs)
                .map(|(checked, written)| Consequent { checked, written })
                .collect::<Vec<_>>();
            measure::bump(Counter::ProofImplicationChecks);
            let implication = match check_disjunctive_implication_of(
                definition,
                &state.pattern,
                &destinations,
                &claim.existentials,
                SimplificationOptions {
                    max_iterations: options.max_simplification_iterations,
                    ..SimplificationOptions::default()
                },
                solver,
            ) {
                Ok(implication) => implication,
                // The check stopped (it ran out of this thread's stack, say): the state cannot be
                // decided here, and `proof_stop` decides whether the rest of the proof can be.
                Err(stop) => publish_stop!(stop.into_cause()),
            };
            finish_if_interrupted!();
            // A destination whose match fails only at two Float values whose separation rests
            // on a reading no evaluation here takes (`head::ReadingPair`) is matched in some
            // reading and not in another: the check is undecided at this state, which ends the
            // branch as the `Coverage::Undecided` arm below argues, rather than the proof.
            let implication = match implication {
                Err(crate::implication::ImplicationError::UndecidedMatch(
                    crate::matching::UndecidedReason::ReadingPair(_),
                )) => Coverage::Undecided,
                implication => implication.map_err(ProofError::Implication)?,
            };
            current_target_refuted = match implication {
                Coverage::PartialCoverage { .. } | Coverage::ConditionRefuted { .. } => {
                    Some(TargetRefuted::OnPart)
                }
                Coverage::TermMismatch => Some(TargetRefuted::ByTerm),
                Coverage::Covered(_)
                | Coverage::Vacuous
                | Coverage::Contingent(_)
                | Coverage::Undecided => None,
            };
            match implication {
                Coverage::Covered(bindings) => {
                    record_leaf!(state.leaf(ProofLeafOutcome::Proven(bindings.into())));
                    continue;
                }
                Coverage::Vacuous => {
                    record_bottom!(None);
                }
                // Only a coverage condition says which part of the state already lies in the
                // destination, so only its complement is the uncovered part. A refuted
                // destination condition covers none of the state: its report (bindings and
                // predicates) has no complement, and the whole state takes the arms below.
                // A coverage condition splits the state into the covered part, which needs no
                // leaf, and the uncovered part. When the uncovered part is shown empty, the
                // destination covers every configuration of the state, which is a proven leaf.
                Coverage::PartialCoverage { coverage, .. } | Coverage::Contingent(coverage) => {
                    let uncovered = match uncovered_remainder(
                        definition,
                        &state.pattern,
                        claim,
                        &claim_universals,
                        &coverage,
                        options,
                        solver,
                    ) {
                        Ok(uncovered) => uncovered,
                        Err(stop) => publish_stop!(stop.into_cause()),
                    };
                    finish_if_interrupted!();
                    let Some(remainder) = uncovered else {
                        record_leaf!(state.leaf(ProofLeafOutcome::Proven(coverage.to_condition())));
                        continue;
                    };
                    implication_remainder = Some(remainder);
                }
                Coverage::ConditionRefuted { .. } | Coverage::TermMismatch => {}
                // The destination's term matched the state's (a mismatch is `TermMismatch`)
                // and its obligations were neither shown to hold nor refuted on any part of the
                // state. The branch ends here, at this state.
                //
                // The claim is an all-path (or one-path) weak-reachability claim: an instance
                // satisfies it when it is in the destination, or when it has successors and
                // every (some) successor satisfies it. An undecided check does not split the
                // state into the instances in the destination and the rest, so the prover may
                // either continue with the whole state or stop. Stopping is sound: the leaf is
                // `Indeterminate`, and `finish` proves a claim only when every leaf is proven or
                // trusted, so ending a branch here never yields a proof. It hides no
                // refutation either: no leaf below this state could be certified, because its
                // trace would carry no complement of this destination
                // (`ProofState::path_certifiable`).
                //
                // Continuing could prove the claim only by showing that every instance,
                // including those already in the destination here, reaches it again through a
                // later step or a circularity. That needs a destination that recurs along the
                // run and is decided at the recurrence, or a circularity that applies after it.
                // A destination that describes one point of the run is not reached again, and on
                // a semantics that does not terminate, continuing spends the depth and breadth
                // budget and reports that bound instead of the state where the check was lost
                // (`an_undecided_destination_ends_its_branch_although_it_recurs_decided`).
                Coverage::Undecided => {
                    record_refined_leaf!(externalise_leaf(
                        definition,
                        state,
                        ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication),
                        options,
                        solver,
                    ));
                    continue;
                }
            }
        }

        if state.depth < options.min_depth {
            state.destination_undecided = true;
        }

        if let Some(remainder) = implication_remainder {
            // This is the part of the current state not covered by the destination,
            // not a new proof state. Continue the same iteration with the complement
            // attached so that rewriting gets a chance to make progress. Re-enqueuing
            // it would immediately repeat the same implication check forever.
            state = state.remaining(remainder);
        }

        // A symbolic continuation can include a terminal instance (its K tail is empty)
        // beside instances that can still move. Preserve the existing exact terminal-instance
        // refutation before branching on that continuation. A failed certification says
        // nothing about future reachability: discard its refinement and continue this state.
        if current_target_refuted == Some(TargetRefuted::OnPart) && state.path_certifiable() {
            let candidate = crate::diagnostic::attempt(
                || {
                    stuck_leaf(
                        definition,
                        state.clone(),
                        StuckEvidence::StepNotRun,
                        claim.mode,
                        &fresh_counter,
                        options,
                        solver,
                    )
                },
                |result| matches!(result, Ok(Some(leaf)) if leaf.certified),
            );
            match candidate {
                Ok(Some(leaf)) if leaf.certified => {
                    record_leaf!(leaf);
                    continue;
                }
                Ok(_) => {}
                Err(stop) => publish_stop!(stop.into_cause()),
            }
        }

        if let ProofStateKind::Remaining(undecided) = state.kind.clone() {
            let outcome = match undecided {
                Some(UndecidedStep::Indeterminate(reason) | UndecidedStep::Incomplete(reason)) => {
                    ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(reason))
                }
                Some(UndecidedStep::Simplification(error)) => {
                    ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(error))
                }
                None => {
                    record_stuck_leaf!(state, StuckEvidence::StepNotRun);
                    continue;
                }
            };
            record_refined_leaf!(externalise_leaf(
                definition, state, outcome, options, solver
            ));
            continue;
        }

        if state.depth >= options.max_depth {
            record_refined_leaf!(externalise_leaf(
                definition,
                state,
                ProofLeafOutcome::DepthBound,
                options,
                solver,
            ));
            continue;
        }

        let mut claim_indeterminate = None;
        if state.depth > 0 {
            let mut claim_transition = None;
            for candidate in circularities {
                if claim.mode == ReachabilityMode::AllPath
                    && candidate.mode == ReachabilityMode::OnePath
                {
                    continue;
                }
                let transition = match apply_claim(
                    definition,
                    candidate,
                    &state.pattern,
                    options,
                    solver,
                    &mut fresh_counter,
                ) {
                    Ok(transition) => transition,
                    Err(stop) => publish_stop!(stop.into_cause()),
                };
                finish_if_interrupted!();
                match transition {
                    ClaimApplication::NotApplicable => {}
                    ClaimApplication::Indeterminate(reason) => {
                        claim_indeterminate.get_or_insert_with(|| {
                            ProofIndeterminateReason::Claim {
                                claim_id: candidate.attributes.unique_id.clone(),
                                reason,
                            }
                        });
                    }
                    transition @ ClaimApplication::Applied { .. } => {
                        claim_transition = Some((candidate, transition));
                        break;
                    }
                }
            }
            if let Some((candidate, transition)) = claim_transition {
                match transition {
                    ClaimApplication::Applied {
                        patterns,
                        remainder,
                    } => {
                        if extend_frontier(
                            &mut pending,
                            patterns.into_iter().map(|pattern| {
                                state.clone().claimed(
                                    pattern,
                                    candidate.attributes.label.clone(),
                                    candidate.attributes.unique_id.clone(),
                                )
                            }),
                            options.breadth_limit,
                            horizon_depth,
                            &mut unexplored.beyond_horizon,
                        ) {
                            return Ok(finish_at_breadth_limit(
                                definition,
                                leaves,
                                pending,
                                explored_states,
                                forgone_stop,
                                options,
                                solver,
                            ));
                        }
                        // The sub-case the claim did not cover stays at the same depth and
                        // continues through the other claims and the semantics, exactly like
                        // the remainder of a partially applicable rule.
                        if let Some(remainder) = remainder
                            && extend_frontier(
                                &mut pending,
                                std::iter::once(state.remaining(*remainder)),
                                options.breadth_limit,
                                horizon_depth,
                                &mut unexplored.beyond_horizon,
                            )
                        {
                            return Ok(finish_at_breadth_limit(
                                definition,
                                leaves,
                                pending,
                                explored_states,
                                forgone_stop,
                                options,
                                solver,
                            ));
                        }
                    }
                    ClaimApplication::Indeterminate(_) | ClaimApplication::NotApplicable => {
                        unreachable!()
                    }
                }
                continue;
            }
        }

        // A term mismatch shows every instance of the state outside the destination
        // (`MatchResult::Failed`), as a refuted condition does, so the state's terminal instance
        // is tried there too, once no claim applied to the state, so that a trusted claim the
        // proof assumes is never refuted. Most states of a path mismatch the destination, so only
        // the terminal instance is tried, and only when the state has one: a state with no
        // successor at all is certified by the step that follows (`RewriteResult::Stuck`).
        if current_target_refuted == Some(TargetRefuted::ByTerm)
            && claim_indeterminate.is_none()
            && state.path_certifiable()
        {
            let candidate = crate::diagnostic::attempt(
                || {
                    terminal_instance_leaf(
                        definition,
                        &state,
                        claim.mode,
                        &fresh_counter,
                        options,
                        solver,
                    )
                },
                |result| matches!(result, Ok(Some(leaf)) if leaf.certified),
            );
            match candidate {
                Ok(Some(leaf)) if leaf.certified => {
                    record_refined_leaf!(Some(leaf));
                    continue;
                }
                Ok(_) => {}
                Err(stop) => publish_stop!(stop.into_cause()),
            }
        }

        let simplification =
            SimplificationOptions::keep_partial(options.max_simplification_iterations);
        let stepped = match claim.mode {
            // Once the trace may have dropped a successor, no later step can make it certifiable
            // again, so the step no longer asks.
            ReachabilityMode::OnePath if state.alternative_discarded => {
                rewrite_step_sequential_with_options(
                    definition,
                    &state.pattern,
                    &mut fresh_counter,
                    simplification,
                    solver,
                )
                .map(|rewritten| (rewritten, true))
            }
            ReachabilityMode::OnePath => rewrite_step_sequential_tracking_dropped(
                definition,
                &state.pattern,
                &mut fresh_counter,
                simplification,
                solver,
            ),
            ReachabilityMode::AllPath => rewrite_step_with_options(
                definition,
                &state.pattern,
                &mut fresh_counter,
                simplification,
                solver,
            )
            .map(|rewritten| (rewritten, false)),
        };
        let (rewritten, dropped) = match stepped {
            Ok(stepped) => stepped,
            Err(stop) => publish_stop!(stop.into_cause()),
        };
        finish_if_interrupted!();
        if dropped
            && matches!(
                rewritten,
                RewriteResult::Finished(_) | RewriteResult::Branch { .. }
            )
        {
            state.alternative_discarded = true;
        }
        match rewritten {
            RewriteResult::Finished(applied) => {
                if extend_frontier(
                    &mut pending,
                    state.successors(vec![applied], false, 0, StepUndefinedness::default()),
                    options.breadth_limit,
                    horizon_depth,
                    &mut unexplored.beyond_horizon,
                ) {
                    return Ok(finish_at_breadth_limit(
                        definition,
                        leaves,
                        pending,
                        explored_states,
                        forgone_stop,
                        options,
                        solver,
                    ));
                }
            }
            RewriteResult::Branch {
                branches,
                remainder,
                trivial,
                ..
            } => {
                // The instances the step itself left without a defined successor (its trivial
                // entries) are parts of its undefined step, with those of the candidates whose
                // successors normalize to `\bottom`: one undefined step, whose instances fail the
                // claim, as any instance with no successor does. With such entries the
                // candidates are normalized here, so that the undefined step is decided once;
                // otherwise each successor decides it if it turns out to denote no state.
                let depth = state.depth + 1;
                let offset = trivial.len();
                let mut parts = Vec::new();
                for (index, entry) in trivial.iter().enumerate() {
                    match entry_undefined_part(
                        definition,
                        options.max_simplification_iterations,
                        solver,
                        index,
                        entry,
                        depth,
                    ) {
                        Ok(Some(part)) => parts.push(part),
                        Ok(None) => {}
                        Err(stop) => publish_stop!(stop.into_cause()),
                    }
                }
                finish_if_interrupted!();
                let has_remainder = remainder.is_some();
                let successors = if parts.is_empty() {
                    state.successors(branches, has_remainder, offset, Default::default())
                } else {
                    let mut defined = Vec::with_capacity(branches.len());
                    for (candidate, applied) in branches.into_iter().enumerate() {
                        let rule = applied.observing_rule();
                        let undefined = match successor_undefinedness(
                            definition,
                            &applied.pattern,
                            &applied.before.constraints,
                            simplification,
                            solver,
                            None,
                        ) {
                            Ok(undefined) => undefined,
                            Err(stop) => publish_stop!(stop.into_cause()),
                        };
                        match undefined {
                            Some(undefined) => parts.push(UndefinedPart::candidate(
                                offset + candidate,
                                &applied.before,
                                &applied.pattern,
                                &applied.unique_id,
                                &applied.label,
                                rule,
                                undefined.halt(depth),
                                Vec::new(),
                                applied.remainder_simplifications.clone(),
                            )),
                            None => defined.push(applied),
                        }
                    }
                    let built = defined
                        .iter()
                        .map(|applied| applied.pattern.clone())
                        .collect::<Vec<_>>();
                    let others = !built.is_empty() || has_remainder;
                    let decision = decide_undefined_step(
                        definition,
                        options.max_simplification_iterations,
                        solver,
                        parts,
                        &built.iter().collect::<Vec<_>>(),
                        others,
                        &mut crate::diagnostic::PathDiagnostics::new_request(),
                    );
                    let reported = matches!(decision, Ok(UndefinedDecision::Groups(..)));
                    match decision {
                        Ok(UndefinedDecision::Groups(groups, _)) => {
                            for group in groups {
                                if let Some(leaf) = state.undefined_group(group).leaf(options) {
                                    record_leaf!(leaf);
                                }
                            }
                        }
                        Ok(UndefinedDecision::Covered) => {}
                        Ok(UndefinedDecision::NoInstance) => {
                            // Nothing is dropped: no instance is left without a defined candidate
                            // or a remainder to take it.
                            debug_assert!(
                                built.is_empty() && !has_remainder,
                                "an undefined step with no instance leaves no defined candidate and no remainder"
                            );
                            if let Some(outcome) =
                                vacuous_outcome(&state, options, ProofLeafOutcome::Vacuous)
                            {
                                record_leaf!(state.clone().leaf(outcome));
                            }
                            continue;
                        }
                        Err(stop) => publish_stop!(stop.into_cause()),
                    }
                    finish_if_interrupted!();
                    let count = defined.len();
                    state.successors(
                        defined,
                        has_remainder,
                        offset,
                        StepUndefinedness::decided(offset, count, reported),
                    )
                };
                let mut successors = successors;
                if let Some(remainder) = remainder {
                    successors.push(state.clone().rewrite_remaining(remainder));
                }
                if extend_frontier(
                    &mut pending,
                    successors,
                    options.breadth_limit,
                    horizon_depth,
                    &mut unexplored.beyond_horizon,
                ) {
                    return Ok(finish_at_breadth_limit(
                        definition,
                        leaves,
                        pending,
                        explored_states,
                        forgone_stop,
                        options,
                        solver,
                    ));
                }
            }
            RewriteResult::Stuck(_) => {
                let outcome = if let Some(reason) = claim_indeterminate {
                    ProofLeafOutcome::Indeterminate(reason)
                } else {
                    record_stuck_leaf!(state, StuckEvidence::StepStuck);
                    continue;
                };
                record_refined_leaf!(externalise_leaf(
                    definition, state, outcome, options, solver
                ));
            }
            RewriteResult::Trivial(_, applications) => {
                let contradicted_total = applications
                    .into_iter()
                    .find_map(|application| application.contradicted_total);
                // The step's result: a successor that denotes no state.
                state.depth += 1;
                state.origin = StateOrigin::Successor;
                state.trace.push(TraceEntry {
                    depth: state.depth,
                    kind: TraceKind::Rewrite,
                    label: None,
                    unique_id: "trivial".into(),
                });
                if let Some(outcome) = vacuous_outcome(&state, options, ProofLeafOutcome::Trivial) {
                    record_leaf!(
                        state
                            .leaf(outcome)
                            .with_contradicted_total(contradicted_total)
                    );
                }
            }
            RewriteResult::Vacuous(_) => {
                if let Some(outcome) = vacuous_outcome(&state, options, ProofLeafOutcome::Vacuous) {
                    record_leaf!(state.leaf(outcome));
                }
            }
            RewriteResult::Indeterminate { reason, .. } => {
                record_refined_leaf!(externalise_leaf(
                    definition,
                    state,
                    ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(reason)),
                    options,
                    solver,
                ));
            }
            RewriteResult::Simplification { error, .. } => {
                record_refined_leaf!(externalise_leaf(
                    definition,
                    state,
                    ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
                        error
                    )),
                    options,
                    solver,
                ));
            }
        }
    }

    Ok(finish_explored(leaves, explored_states, 0, forgone_stop))
}

/// The claim's destinations in the form every implication check of its proof matches against
/// them: each with its maximal ground subterms that a simplification would evaluate simplified
/// under no assumption, and the conditions of those simplifications conjoined to its constraints
/// (`simplify::simplify_ground_subterms`).
///
/// Every check of the proof simplifies the same destinations under its state's constraints
/// (`implication::Destination::prepare`). A ground subterm denotes the same element on every
/// valuation, so its simplification needs no path condition and holds under each: it is taken
/// once here and not again at every check, where an unevaluated ground application written in the
/// claim (KEVM's `#computeValidJumpDests` of the program, say) would otherwise be evaluated anew.
/// The destination this gives denotes the same set as the claim's on every valuation.
///
/// Each check is handed both forms (`implication::Consequent`): it simplifies the prepared form
/// under the state's constraints, which leaves the simplified ground subterms as they are (a
/// value, or a normal form the simplifier has marked) and applies whatever those constraints add,
/// path-condition replacements included, also when the prepared form carries the evaluated mark;
/// it keeps a destination unsimplified only where the written form carries the mark, and a failed
/// simplification keeps the written form, as before. A ground subterm is prepared only when its
/// simplification decided every condition and attempt it met, each on a closed formula, so a
/// check under consistent constraints that reaches the same decisions takes the same steps on it.
/// What can differ from a check of the written form is exactly this: a ground subterm's steps no
/// longer share the check's iteration budget with the rest of the destination (the budget counts
/// the steps that are not determined ground function steps), so a check whose written destination
/// would exhaust it only through its ground parts now completes; the conditions of the ground
/// parts come first among the conditions the check conjoins; and where a state's constraints keep
/// the solver from reaching a decision about a ground term that it reaches with none (an unknown
/// answer beside those constraints, or constraints that are inconsistent), the check holds the
/// normal form that decision gives, where the written form's simplification would stop at the
/// undecided step or, for a simplification lemma, try a lower one, which can give another normal
/// form of the same value. The destination denotes the same set in every case, so no verdict
/// changes its meaning.
///
/// The proof prepares them at its first check, with the check's options, so that a proof that
/// makes no check simplifies nothing more than before; a stop is returned for that check's state,
/// and nothing is kept, so the next checking state prepares them again.
fn prepare_destinations(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Vec<Pattern>> {
    let options = SimplificationOptions {
        max_iterations: options.max_simplification_iterations,
        ..SimplificationOptions::default()
    };
    claim
        .rhs
        .iter()
        .map(|destination| {
            let (term, conditions) = crate::simplify::simplify_ground_subterms(
                definition,
                &destination.term,
                options,
                solver,
            )?;
            let mut constraints = destination.constraints.clone();
            extend_unique(&mut constraints, conditions);
            Ok(Pattern { term, constraints })
        })
        .collect()
}

/// Queue `states`, setting aside (and counting in `beyond_horizon`) those deeper than
/// `horizon`; whether the frontier now exceeds the breadth limit.
fn extend_frontier(
    pending: &mut VecDeque<ProofState>,
    states: impl IntoIterator<Item = ProofState>,
    breadth_limit: Option<usize>,
    horizon: Option<u64>,
    beyond_horizon: &mut u64,
) -> bool {
    for state in states {
        if horizon.is_some_and(|horizon| state.depth > horizon) {
            *beyond_horizon += 1;
        } else {
            pending.push_back(state);
        }
    }
    breadth_limit.is_some_and(|limit| pending.len() > limit)
}

/// The result of a proof whose frontier exceeded the breadth limit: every pending state is a
/// `BreadthBound` leaf. Their normalisation is a refinement, so a stop it forgoes is polled after
/// it, as the loop does for its own refined leaves.
fn finish_at_breadth_limit(
    definition: &BackendDefinition,
    mut leaves: Vec<ProofLeaf>,
    pending: VecDeque<ProofState>,
    explored_states: u64,
    forgone_stop: Option<StopCause>,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> ProofResult {
    let unexplored_states = pending.len() as u64;
    leaves.extend(pending.into_iter().filter_map(|state| {
        externalise_leaf(
            definition,
            state,
            ProofLeafOutcome::BreadthBound,
            options,
            solver,
        )
    }));
    // `unexplored_states > 0`, so a stop named here never comes with a `Proven` status.
    let forgone_stop = forgone_stop.or_else(forgone_refinement_stop);
    finish_explored(leaves, explored_states, unexplored_states, forgone_stop)
}

/// Externalise a proof leaf in the simplifier's normal form (`rewrite::simplify_leaf_pattern`).
///
/// The leaves simplified are the states the proof could not close: `Stuck`, `DepthBound`,
/// `BreadthBound`, and `Indeterminate` for a reason other than a simplification failure. A
/// proven, trusted, trivial, vacuous, or stopped leaf is reported as it stands. A constraint
/// set that simplifies to `\bottom` is an empty state and takes the outcome the loop head gives
/// one ([`vacuous_outcome`]), which is no leaf (`None`) for a split part. When the
/// simplification fails, an `Indeterminate` leaf keeps its pattern and reason; any other leaf
/// reports the failure as a failed loop-head simplification does. A stop keeps the decided
/// outcome with the unsimplified pattern.
fn externalise_leaf(
    definition: &BackendDefinition,
    mut state: ProofState,
    outcome: ProofLeafOutcome,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Option<ProofLeaf> {
    let externalised = match &outcome {
        ProofLeafOutcome::Stuck | ProofLeafOutcome::DepthBound | ProofLeafOutcome::BreadthBound => {
            true
        }
        ProofLeafOutcome::Indeterminate(reason) => {
            !matches!(reason, ProofIndeterminateReason::Simplification(_))
        }
        ProofLeafOutcome::Proven(_)
        | ProofLeafOutcome::Trusted
        | ProofLeafOutcome::Trivial
        | ProofLeafOutcome::Vacuous
        | ProofLeafOutcome::Stopped(_) => false,
    };
    if !externalised {
        return Some(state.leaf(outcome));
    }
    let leaf = match simplify_leaf_pattern(
        definition,
        &state.pattern,
        options.max_simplification_iterations,
        solver,
        state.depth,
        &mut state.trace,
    ) {
        Ok(Ok(simplified)) if predicates_truth(&simplified.pattern.constraints) == Truth::False => {
            state.pattern = simplified.pattern;
            let outcome = vacuous_outcome(&state, options, ProofLeafOutcome::Vacuous)?;
            state.leaf(outcome)
        }
        Ok(Ok(simplified)) => {
            state.pattern = simplified.pattern;
            state.leaf(outcome)
        }
        Ok(Err(_)) if matches!(outcome, ProofLeafOutcome::Indeterminate(_)) => state.leaf(outcome),
        Ok(Err(error)) => state.leaf(ProofLeafOutcome::Indeterminate(
            ProofIndeterminateReason::Simplification(error),
        )),
        Err(stop) => {
            // Kept outcome: the decided one, with the unsimplified pattern, which denotes the
            // same configurations; the normalisation only refines the outcome (into `Vacuous`,
            // or `Proven` under `allow_vacuous`). A stop of the request or of the solver's
            // prelude stays raised: the proof polls it after the refinement
            // (`forgone_refinement_stop`) to name it in `ProofResult::stopped`, and a `Stuck`
            // leaf's certification observes it again at its first solver query. A passed step
            // deadline or an exhausted stack ends this state's step, whose outcome is decided.
            stop.forgo_refinement();
            state.leaf(outcome)
        }
    };
    Some(leaf)
}

/// Whether the rewrite step on a `Stuck` leaf is already known to have no successor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StuckEvidence {
    /// The rewrite step on this state returned `RewriteResult::Stuck`.
    StepStuck,
    /// The search stopped the state without rewriting it: a rewrite
    /// remainder on which no rule applied.
    StepNotRun,
}

/// The leaf of a state the search stops as `Stuck`, certified when it refutes the claim.
///
/// A leaf `(t, φ)` stands for the configurations `σ(t)` with `σ ⊨ φ`, where `σ` also fixes the
/// claim's universals. It refutes the claim when one such configuration is reached from the
/// left-hand side on every path the definition allows, never passes through the destination,
/// and has no successor. The leaf is certified only when all of these hold:
///
/// - (a) No successor: the rewrite step on the leaf returns `RewriteResult::Stuck`. A state the
///   search stopped without rewriting it is stepped once here, and certified only if that step
///   is stuck.
/// - (b) The trace follows every path: an all-path claim, or a one-path trace on which no step
///   may have dropped a successor (`ProofState::alternative_discarded`). Every configuration on
///   such a trace has exactly the successors the search kept, so the path to the leaf is the
///   only path from its start, and a one-path claim fails there as an all-path claim would.
///
/// (a) and (d) may instead hold of one instance of the leaf, `empty_computation_instance`: the
/// refutation needs one configuration, and an instance's configurations are the leaf's.
/// - (c) No circularity or trusted claim on the trace (`TraceKind::Claim`): a claim step
///   summarises paths without following them.
/// - (d) The leaf is non-empty outside the destination: its term contains no function
///   application or conjunction of terms, and its constraints, which carry the complement of
///   every destination coverage condition on the trace, together with the definedness of its
///   term are satisfiable by a query whose translation is exact (`smt::translation_exactness`), or
///   are true syntactically, and every free variable has an inhabited sort
///   (`implication::Instance::shown`, shared with the complete implication policy).
///   Those complements say "outside the destination" only if every state on the trace had its
///   implication check run and decided (`ProofState::destination_undecided`): a skipped check
///   leaves no complement, and the configurations that continued past it may have reached the
///   destination there. An undecided check ends its branch as `Indeterminate(Implication)`, so
///   no trace continues past one.
///
/// Every other `Stuck` leaf reports `ProofStatus::Failed`.
///
/// A stop of the certification is returned: a certification decided from a missing answer
/// could certify a refutation that does not hold, so the state's step ends with the stop.
/// A split part that externalisation shows empty is no leaf (`None`, [`vacuous_outcome`]).
fn stuck_leaf(
    definition: &BackendDefinition,
    state: ProofState,
    evidence: StuckEvidence,
    mode: ReachabilityMode,
    fresh_counter: &FreshCounter,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Option<ProofLeaf>> {
    let path_certifiable = state.path_certifiable();
    let Some(mut leaf) =
        externalise_leaf(definition, state, ProofLeafOutcome::Stuck, options, solver)
    else {
        return Ok(None);
    };
    let refutes = |instance: &Pattern, evidence: StuckEvidence| -> Stoppable<bool> {
        Ok(leaf_is_nonempty(definition, instance, solver)?
            && (evidence == StuckEvidence::StepStuck
                || has_no_successor(
                    definition,
                    instance,
                    mode,
                    fresh_counter.clone(),
                    options,
                    solver,
                )?))
    };
    leaf.certified = leaf.outcome == ProofLeafOutcome::Stuck
        && path_certifiable
        && (refutes(&leaf.pattern, evidence)?
            || match empty_computation_instance(definition, &leaf.pattern) {
                Some(instance) => refutes(&instance, StuckEvidence::StepNotRun)?,
                None => false,
            });
    Ok(Some(leaf))
}

/// How the destination check showed the current state outside the destination.
#[derive(Clone, Copy, Eq, PartialEq)]
enum TargetRefuted {
    /// A refuted condition or match obligation: on the whole state, or on the part a coverage
    /// condition leaves uncovered (`Coverage::ConditionRefuted`, `Coverage::PartialCoverage`).
    OnPart,
    /// The destination's term does not match the state's (`Coverage::TermMismatch`).
    ByTerm,
}

/// The certified `Stuck` leaf of the terminal instance ([`empty_computation_instance`]) of
/// `state`, a state the destination check showed wholly outside the destination and to which no
/// claim applies, when that instance refutes the claim: it is non-empty and has no successor.
/// The leaf is the instance, the configurations that refute the claim, not the state, most of
/// whose configurations have successors. `None` when the state has no such instance or the
/// instance does not refute it.
///
/// This is [`stuck_leaf`]'s certification through the instance, conditions (a) and (d) shown of
/// the instance and (b), (c) of the path (`ProofState::path_certifiable`, checked by the caller),
/// without its attempt on the whole state, whose rewrite step the search takes next anyway. The
/// instance is a subset of the state, so it lies outside the destination as the state does. A
/// claim the proof may apply (a trusted one is an assumption) applies to no instance of it
/// either: a claim is not applicable only where its match fails or its unification has no
/// solution, each of which holds of every instance of the state. The cost is one satisfiability
/// query and one rewrite step on the instance, and the leaf's normalisation when it is
/// certified. A stop of either is returned.
fn terminal_instance_leaf(
    definition: &BackendDefinition,
    state: &ProofState,
    mode: ReachabilityMode,
    fresh_counter: &FreshCounter,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Option<ProofLeaf>> {
    let Some(instance) = empty_computation_instance(definition, &state.pattern) else {
        return Ok(None);
    };
    if !(leaf_is_nonempty(definition, &instance, solver)?
        && has_no_successor(
            definition,
            &instance,
            mode,
            fresh_counter.clone(),
            options,
            solver,
        )?)
    {
        return Ok(None);
    }
    let witness = ProofState {
        pattern: instance,
        ..state.clone()
    };
    let Some(mut leaf) = externalise_leaf(
        definition,
        witness,
        ProofLeafOutcome::Stuck,
        options,
        solver,
    ) else {
        return Ok(None);
    };
    leaf.certified = leaf.outcome == ProofLeafOutcome::Stuck;
    Ok(Some(leaf))
}

/// The instance of `pattern` that binds every variable of sort `K` to the empty computation
/// `.K`, or `None` when `pattern` has no such variable (or the definition no `.K`).
///
/// Conditions (a) and (d) of [`stuck_leaf`] ask for one configuration of the leaf, not all of
/// them. A leaf whose `<k>` cell ends in the frame variable of a claim written with `...` has
/// successors, since the frame may hold more code, yet its configurations with nothing left to
/// run may have none. The instance is a subset of the leaf and is reached along the same trace
/// from the matching instance of the left-hand side, so (a) and (d) established on it certify the
/// leaf. The choice of `.K` is a witness, not an assumption: when the instance still rewrites,
/// is empty, or is not decided exactly, the leaf is not certified by it.
fn empty_computation_instance(
    definition: &BackendDefinition,
    pattern: &Pattern,
) -> Option<Pattern> {
    let computations = pattern
        .term
        .attributes()
        .variables
        .iter()
        .cloned()
        .chain(
            pattern
                .constraints
                .iter()
                .flat_map(crate::rule::Predicate::free_variables),
        )
        .filter(|variable| variable.sort.is_builtin(BuiltinSort::K))
        .collect::<BTreeSet<_>>();
    if computations.is_empty() {
        return None;
    }
    let dotk = definition.symbols().get(WellKnownSymbol::DotK.as_str())?;
    if !dotk.sort_variables.is_empty() || !dotk.argument_sorts.is_empty() {
        return None;
    }
    let empty = Term::application(Arc::clone(dotk), Vec::new(), Vec::new());
    let substitution = computations
        .into_iter()
        .map(|variable| (variable, empty.clone()))
        .collect::<Substitution>();
    #[expect(
        clippy::disallowed_methods,
        reason = "a nullary constructor substituted for variables; a constructor application denotes an element"
    )]
    Some(Pattern {
        term: substitute(&pattern.term, &substitution),
        constraints: substitute_predicates(&pattern.constraints, &substitution),
    })
}

/// Condition (d) of [`stuck_leaf`]; a stop of the solver's query is returned.
fn leaf_is_nonempty(
    definition: &BackendDefinition,
    pattern: &Pattern,
    solver: &dyn SmtSolver,
) -> Stoppable<bool> {
    // An unevaluated function application, an equation-head application that its equations may
    // still rewrite, or a macro or alias application may denote a value that the destination
    // match would have accepted, so the leaf's configurations are known only for a term built
    // from free constructors.
    let mut constructors_only = true;
    pattern.term.visit_symbols(&mut |symbol| {
        constructors_only &= symbol.attributes.head_role() == HeadRole::FreeConstructor;
    });
    Ok(constructors_only && Instance::shown(definition, pattern, &[], solver)?.is_some())
}

/// Condition (a) of [`stuck_leaf`] for a state the search stopped without rewriting it. The
/// step runs on a copy of the fresh-name counter: its successors, if any, are discarded. A stop
/// of the step is returned.
fn has_no_successor(
    definition: &BackendDefinition,
    pattern: &Pattern,
    mode: ReachabilityMode,
    mut fresh_counter: FreshCounter,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<bool> {
    let simplification = SimplificationOptions::keep_partial(options.max_simplification_iterations);
    let rewritten = match mode {
        ReachabilityMode::OnePath => rewrite_step_sequential_with_options(
            definition,
            pattern,
            &mut fresh_counter,
            simplification,
            solver,
        ),
        ReachabilityMode::AllPath => rewrite_step_with_options(
            definition,
            pattern,
            &mut fresh_counter,
            simplification,
            solver,
        ),
    }?;
    Ok(matches!(rewritten, RewriteResult::Stuck(_)))
}

/// Whether `leaf` is a counterexample: a certified refutation of the claim ([`stuck_leaf`]).
fn is_counterexample(leaf: &ProofLeaf) -> bool {
    leaf.certified && leaf.outcome == ProofLeafOutcome::Stuck
}

/// The horizon: the depth of the `max_counterexamples`-th shallowest of the leaves that are not
/// proven at `depths`, or `None` when there are fewer.
///
/// The search explores every state at most this deep and no other. A state's successors and
/// split parts are never shallower than it, so a leaf at most this deep lies below states at
/// most this deep only, and every such leaf is found whatever order the states are taken in;
/// the states set aside are deeper, and so are their leaves. Leaves found later can only lower
/// the horizon, so the one the search ends with is the depth of the `max_counterexamples`-th
/// shallowest leaf that is not proven of the whole search tree, and the leaves it keeps
/// ([`report_leaves`]) are those of that tree down to it, whatever order the search took its
/// states in.
fn horizon(depths: &[u64], max_counterexamples: usize) -> Option<u64> {
    if depths.len() < max_counterexamples {
        return None;
    }
    let mut depths = depths.to_vec();
    let (_, depth, _) = depths.select_nth_unstable(max_counterexamples - 1);
    Some(*depth)
}

#[derive(Clone)]
struct ProofState {
    pattern: Pattern,
    depth: u64,
    /// How the state was reached, for the report: the steps, claim applications and splits on
    /// its path, and the equations its normalizations applied. It is never read for a verdict;
    /// what the state is (the claim's left-hand side, a successor, or a split part) is `origin`.
    trace: Vec<TraceEntry>,
    /// What the state's configurations are, which decides what its emptiness means
    /// ([`vacuous_outcome`]).
    origin: StateOrigin,
    kind: ProofStateKind,
    /// A one-path step on this trace may have dropped a successor of a configuration it covered:
    /// an overlapping rule of equal priority, a second collection match, or a rule whose
    /// right-hand side stands for several successors (`rewrite_step_sequential_tracking_dropped`).
    alternative_discarded: bool,
    /// Some state on this trace was not shown outside the destination: its implication check
    /// was skipped (below the minimum depth). Part of its configurations may then have satisfied
    /// the claim there, before the path went on. A check that ran and was undecided ends its
    /// branch instead (`Coverage::Undecided` in [`prove_claim`]), so no path goes on past one.
    destination_undecided: bool,
    /// Set when some state on this trace was not shown to have an instance or to have none, and
    /// an empty state there would have been proven or no leaf (its emptiness is checked in
    /// [`search_claim`]). Every state below it has its instances among that state's, so if it
    /// was empty, the branch holds whatever is found below; only a proven leaf holds under both
    /// readings, and a leaf graded otherwise is undecided ([`ProofState::leaf`]). A later state
    /// shown to have an instance clears it, since so has every state above it.
    emptiness_undecided: Option<UndecidedEmptiness>,
    /// The rule step that produced this state, for the undefined step it is when it turns out
    /// to denote no state ([`proof_undefined_step`]); `None` for a state no rule step produced.
    producer: Option<std::rc::Rc<ProofProducer>>,
}

/// A state on a proof's trace whose emptiness the solver left undecided, and which would have
/// been a proven leaf or no leaf were it empty ([`ProofState::emptiness_undecided`]).
#[derive(Clone)]
struct UndecidedEmptiness {
    /// The solver's answer on the state's constraints.
    error: SmtError,
    /// The state's constraints.
    constraints: Vec<crate::rule::Predicate>,
}

impl UndecidedEmptiness {
    /// Whether a state below the recorded one is empty only where the recorded state is: every
    /// constraint of `pattern` is one of the recorded state's, so each instance of the recorded
    /// state satisfies them. An empty `pattern` then makes the recorded state empty, which
    /// holds the branch, so the emptiness of `pattern` adds nothing undecided to it.
    fn implies_emptiness_of(&self, pattern: &Pattern) -> bool {
        pattern
            .constraints
            .iter()
            .all(|constraint| self.constraints.contains(constraint))
    }
}

/// The rule step that produced a proof state: the state it was taken from, the candidate whose
/// successor the state is, the step's other applied candidates, whether it left a remainder,
/// and what its successors have decided about its undefined step, shared among them.
struct ProofProducer {
    parent: ProofState,
    candidate: Sibling,
    siblings: Vec<Sibling>,
    has_remainder: bool,
    undefined: std::rc::Rc<std::cell::RefCell<StepUndefinedness>>,
}

/// What a step's undefined step has come to so far ([`proof_undefined_step`]).
///
/// A decision splits the step's candidates into parts, whose instances it reports where no
/// candidate counted defined takes them, and candidates counted defined, whose instances it
/// excludes. A candidate's normalization within the decision is not its proof state's: the
/// state goes on to a satisfiability check of its whole constraint and to the destination
/// check, either of which can show it denotes no state. A candidate counted defined whose state
/// then denotes no state is no successor either, and its instances were excluded from every
/// earlier decision; it takes its own decision, against the candidates still counted defined.
#[derive(Clone, Debug, Default)]
struct StepUndefinedness {
    /// The candidates still counted defined; `None` until the step's first decision.
    defined: Option<std::collections::BTreeSet<usize>>,
    /// Whether a decision of the step reported an instance.
    reported: bool,
}

impl StepUndefinedness {
    /// A step whose undefined step was decided within it, counting every one of its `count`
    /// successors (numbered from `offset`) defined; `reported` says whether it found instances.
    fn decided(offset: usize, count: usize, reported: bool) -> Self {
        Self {
            defined: Some((offset..offset + count).collect()),
            reported,
        }
    }
}

#[derive(Clone)]
enum ProofStateKind {
    Rewritable,
    Remaining(Option<UndecidedStep>),
}

/// What a proof state's configurations are, relative to the claim's left-hand side.
///
/// A state's emptiness means something different for each ([`vacuous_outcome`]), so the
/// provenance is recorded where the state is built, and never inferred from its depth or trace:
/// normalizing a state appends the equations it applied to the trace without changing the
/// configurations the state denotes, and a split appends a remainder entry without being a step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StateOrigin {
    /// The claim's left-hand side, before or after normalization: exactly the configurations the
    /// claim is about.
    Initial,
    /// A successor of a step: a rule step's result, a claim application's right-hand side, or a
    /// group of a step's undefined step.
    Successor,
    /// A part of a state that one of the prover's case splits set aside: the part a destination
    /// did not cover, the part a claim did not apply to, or the part no rule of a step took.
    /// Its configurations are those of the state it was split from that the other side of the
    /// split did not take.
    Split,
}

impl ProofState {
    /// The proof state of the claim's left-hand side `pattern`.
    fn initial(pattern: Pattern) -> Self {
        Self {
            pattern,
            depth: 0,
            trace: Vec::new(),
            origin: StateOrigin::Initial,
            kind: ProofStateKind::Rewritable,
            alternative_discarded: false,
            destination_undecided: false,
            emptiness_undecided: None,
            producer: None,
        }
    }

    /// The leaf of this state with `outcome`. Under an undecided emptiness on its trace
    /// (`emptiness_undecided`), an outcome that says the branch fails (`Stuck`, `Trivial`,
    /// `Vacuous`) rests on that state having an instance, since if it had none the branch would
    /// hold: the leaf is undecided instead, and a `Stuck` one is never certified. A proven or
    /// trusted outcome holds either way, and an undecided, stopped or bounded one claims nothing
    /// that an empty state would contradict, so those stay.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn leaf(self, outcome: ProofLeafOutcome) -> ProofLeaf {
        let outcome = match (outcome, &self.emptiness_undecided) {
            (
                ProofLeafOutcome::Stuck | ProofLeafOutcome::Trivial | ProofLeafOutcome::Vacuous,
                Some(undecided),
            ) => ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Emptiness(
                undecided.error.clone(),
            )),
            (
                outcome @ (ProofLeafOutcome::Stuck
                | ProofLeafOutcome::Trivial
                | ProofLeafOutcome::Vacuous
                | ProofLeafOutcome::Proven(_)
                | ProofLeafOutcome::Trusted
                | ProofLeafOutcome::DepthBound
                | ProofLeafOutcome::BreadthBound
                | ProofLeafOutcome::Stopped(_)
                | ProofLeafOutcome::Indeterminate(_)),
                _,
            ) => outcome,
        };
        ProofLeaf {
            pattern: self.pattern,
            depth: self.depth,
            trace: self.trace,
            outcome,
            certified: false,
            contradicted_total: None,
        }
    }

    /// Conditions (b), (c) and the trace part of (d) of [`stuck_leaf`], which depend only on
    /// how the search reached this state.
    fn path_certifiable(&self) -> bool {
        !self.alternative_discarded
            && !self.destination_undecided
            && !self
                .trace
                .iter()
                .any(|entry| entry.kind == TraceKind::Claim)
    }

    fn rewritten(mut self, applied: crate::rewrite::AppliedRule) -> Self {
        self.producer = None;
        self.origin = StateOrigin::Successor;
        for simplification in &applied.remainder_simplifications {
            self.trace.extend(
                simplification
                    .applied_rules
                    .iter()
                    .cloned()
                    .map(|unique_id| TraceEntry {
                        depth: self.depth,
                        kind: TraceKind::Simplification,
                        label: None,
                        unique_id,
                    }),
            );
        }
        self.depth += 1;
        self.trace.push(TraceEntry {
            depth: self.depth,
            kind: TraceKind::Rewrite,
            label: applied.label,
            unique_id: applied.unique_id,
        });
        self.pattern = applied.pattern;
        self.kind = ProofStateKind::Rewritable;
        self
    }

    fn claimed(mut self, pattern: Pattern, label: Option<String>, unique_id: String) -> Self {
        self.producer = None;
        self.origin = StateOrigin::Successor;
        self.depth += 1;
        self.trace.push(TraceEntry {
            depth: self.depth,
            kind: TraceKind::Claim,
            label,
            unique_id,
        });
        self.pattern = pattern;
        self.kind = ProofStateKind::Rewritable;
        self
    }

    /// The part `remainder` of this state that a split set aside. It is a `Split` whatever this
    /// state is: its configurations are this state's that the other side of the split did not
    /// take, so its emptiness says that side took every one of them.
    fn remaining(mut self, remainder: crate::rewrite::RemainderBranch) -> Self {
        self.producer = None;
        self.origin = StateOrigin::Split;
        self.trace.push(TraceEntry {
            depth: self.depth,
            kind: TraceKind::Remainder,
            label: None,
            unique_id: remainder.rule_ids.join(","),
        });
        for simplification in &remainder.simplifications {
            self.trace.extend(
                simplification
                    .applied_rules
                    .iter()
                    .cloned()
                    .map(|unique_id| TraceEntry {
                        depth: self.depth,
                        kind: TraceKind::Simplification,
                        label: None,
                        unique_id,
                    }),
            );
        }
        self.pattern = remainder.pattern;
        self
    }

    fn rewrite_remaining(mut self, remainder: crate::rewrite::RemainderBranch) -> Self {
        self.kind = ProofStateKind::Remaining(remainder.indeterminate.clone());
        self.remaining(remainder)
    }

    /// The successors of the step `self` took, one per applied candidate, each knowing the
    /// others for its undefined step; `offset` is the number of the step's trivial entries,
    /// which come first among its candidates, and `undefined` what the step already decided
    /// about its undefined step.
    fn successors(
        &self,
        branches: Vec<crate::rewrite::AppliedRule>,
        has_remainder: bool,
        offset: usize,
        undefined: StepUndefinedness,
    ) -> Vec<ProofState> {
        let parent = ProofState {
            producer: None,
            ..self.clone()
        };
        let candidates = branches
            .iter()
            .enumerate()
            .map(|(index, applied)| Sibling::of(offset + index, applied))
            .collect::<Vec<_>>();
        let undefined = std::rc::Rc::new(std::cell::RefCell::new(undefined));
        branches
            .into_iter()
            .zip(&candidates)
            .map(|(applied, candidate)| {
                let siblings = candidates
                    .iter()
                    .filter(|sibling| sibling.index != candidate.index)
                    .cloned()
                    .collect();
                let mut successor = parent.clone().rewritten(applied);
                successor.producer = Some(std::rc::Rc::new(ProofProducer {
                    parent: parent.clone(),
                    candidate: candidate.clone(),
                    siblings,
                    has_remainder,
                    undefined: undefined.clone(),
                }));
                successor
            })
            .collect()
    }

    /// The proof state of one group of a step's undefined step taken from `self`: the
    /// configuration under the group's conditions, one rewrite step below, on the path through
    /// the remainder simplifications its first part went through, naming that part's rule.
    ///
    /// Its outcome is the group's halt ([`UndefinedLeaf::outcome`]): `Trivial` for a group whose
    /// instances were not shown empty, `Indeterminate` for one whose emptiness was left undecided
    /// (`rewrite::execute`'s `undecided_part_halt`). A group whose emptiness the solver left
    /// undecided (an `Indeterminate` halt with the solver's answer) is no undefined step:
    /// whether its instances exist is not known, so its leaf is that state, not stepped, ending
    /// `Indeterminate` with the halt's reason, never `Trivial` and never read by the vacuity
    /// policy. One left undecided at an open point is the state one step below, naming the
    /// part's rule, ending `Indeterminate` at the point.
    fn undefined_group(&self, group: UndefinedGroup) -> UndefinedLeaf {
        let mut undefined = ProofState {
            producer: None,
            origin: StateOrigin::Successor,
            ..self.clone()
        };
        for simplification in &group.remainder_simplifications {
            undefined.trace.extend(
                simplification
                    .applied_rules
                    .iter()
                    .cloned()
                    .map(|unique_id| TraceEntry {
                        depth: self.depth,
                        kind: TraceKind::Simplification,
                        label: None,
                        unique_id,
                    }),
            );
        }
        if let HaltReason::Indeterminate(reason) = &group.halt
            && !matches!(reason, IndeterminateReason::OpenPoint { .. })
        {
            let outcome =
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(reason.clone()));
            undefined.pattern = group.pattern;
            return UndefinedLeaf {
                state: undefined,
                outcome,
                contradicted_total: None,
            };
        }
        let (rule_id, label, contradicted_total, outcome) = match group.halt {
            HaltReason::Trivial {
                rule_id,
                label,
                contradicted_total,
                ..
            } => (
                rule_id,
                label,
                contradicted_total,
                ProofLeafOutcome::Trivial,
            ),
            HaltReason::Indeterminate(reason) => {
                let rule_id = match &reason {
                    IndeterminateReason::OpenPoint { rule_id, .. }
                    | IndeterminateReason::Match { rule_id, .. }
                    | IndeterminateReason::Instantiation { rule_id, .. }
                    | IndeterminateReason::Requires { rule_id, .. }
                    | IndeterminateReason::Smt { rule_id, .. }
                    | IndeterminateReason::UnstatedFact { rule_id, .. } => Some(rule_id.clone()),
                    IndeterminateReason::SurvivingMacroOrAlias { .. }
                    | IndeterminateReason::Remainder { .. } => None,
                };
                (
                    rule_id,
                    None,
                    None,
                    ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(reason)),
                )
            }
            HaltReason::Stopped(_)
            | HaltReason::Stuck
            | HaltReason::Vacuous { .. }
            | HaltReason::Branch { .. }
            | HaltReason::CutPointRule { .. }
            | HaltReason::TerminalRule { .. }
            | HaltReason::StopUndecided { .. }
            | HaltReason::ProbeDifference { .. }
            | HaltReason::ProbeDone { .. }
            | HaltReason::ProbeMark { .. }
            | HaltReason::DepthBound { .. }
            | HaltReason::BreadthBound
            | HaltReason::WorkBound
            | HaltReason::Simplification(_) => (None, None, None, ProofLeafOutcome::Trivial),
        };
        undefined.pattern = group.pattern;
        undefined.depth += 1;
        undefined.trace.push(TraceEntry {
            depth: undefined.depth,
            kind: TraceKind::Rewrite,
            label,
            unique_id: rule_id.unwrap_or_else(|| "trivial".into()),
        });
        UndefinedLeaf {
            state: undefined,
            outcome,
            contradicted_total,
        }
    }
}

/// One group of a step's undefined step as a proof leaf ([`ProofState::undefined_group`]).
struct UndefinedLeaf {
    state: ProofState,
    /// `Trivial`, or `Indeterminate` where the group's emptiness was left undecided: its query
    /// needed a reading of a hookless literal and took none, or the solver did not decide it.
    /// Such a group may have no instance, so a `Trivial` leaf would fail the claim on instances
    /// that may not exist.
    outcome: ProofLeafOutcome,
    contradicted_total: Option<Box<ContradictedTotal>>,
}

impl UndefinedLeaf {
    /// The leaf this group records, if any. A `Trivial` group is graded by the vacuity policy
    /// ([`vacuous_outcome`]); an undecided one keeps its `Indeterminate` outcome whatever the
    /// policy, so that no reading-dependent group becomes `Proven`.
    fn leaf(self, options: ProofOptions) -> Option<ProofLeaf> {
        let outcome = if self.outcome == ProofLeafOutcome::Trivial {
            vacuous_outcome(&self.state, options, ProofLeafOutcome::Trivial)?
        } else {
            self.outcome
        };
        Some(
            self.state
                .leaf(outcome)
                .with_contradicted_total(self.contradicted_total),
        )
    }
}

enum ClaimApplication {
    NotApplicable,
    /// The claim's right-hand sides on the covered sub-case, plus the uncovered sub-case when
    /// the claim matched only under a condition on the subject.
    Applied {
        patterns: Vec<Pattern>,
        // Boxed: a remainder branch is far larger than the other variants.
        remainder: Option<Box<RemainderBranch>>,
    },
    Indeterminate(ClaimIndeterminateReason),
}

/// Apply `claim` to `subject` as a circularity.
///
/// A match whose collection pairs were solved by one instance at a non-free head
/// (`CollectionSolution::instance`) binds the claim's variables so that its left-hand side
/// is the subject's term, but another instance may do so too. A claim is applied as an
/// implication from its left-hand side, so one instance justifies the application: the covered
/// sub-case, where the claim's conditions hold at this instance, reaches the claim's right-hand
/// side under its bindings, and the rest of the subject stays a state to prove, which is sound
/// whatever covers it. What rests on the bindings being the only ones is every verdict that the
/// claim does not apply (a clash, a false match condition or `requires`, a refuted coverage, a
/// remainder of an earlier application): the search reads it as leaving the state to the
/// semantics alone, and grades the state stuck or tries its terminal instance on that reading.
/// Under an instance each such verdict is withheld as undecided, naming the head's missing
/// injectivity. Another instance differs from the one taken only in its open variables
/// (`matching::TakenInstance::open`); where the claim reads none of them (each occurs once in
/// its left-hand side and nowhere else, [`claim_unread_variables`]), every instance gives the
/// same conditions and the same right-hand sides, so the verdicts stand as at a forced match.
fn apply_claim(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    subject: &Pattern,
    options: ProofOptions,
    solver: &dyn SmtSolver,
    fresh_counter: &mut FreshCounter,
) -> Stoppable<ClaimApplication> {
    let mut instance = None;
    let mut overloaded = None;
    // A point the application's work stopped at without raising it (a definedness fold, a
    // solver's domain, an apartness not taken) is polled, as a rule attempt's is
    // (`rewrite::apply::apply_rule_reporting`): what the application decided may differ between
    // the readings, so it is withheld at the point, except a claim that does not apply, which
    // rests on the rest of the work and holds in every reading.
    let (application, stopped) = crate::open_point::polled(
        || {
            apply_claim_noting_instance(
                definition,
                claim,
                subject,
                options,
                solver,
                fresh_counter,
                &mut instance,
                &mut overloaded,
            )
        },
        |application| matches!(application, Ok(ClaimApplication::NotApplicable)),
    );
    let application = match (application?, stopped) {
        (
            raised @ ClaimApplication::Indeterminate(ClaimIndeterminateReason::Simplification(
                SimplificationError::OpenPoint { .. },
            )),
            _,
        ) => raised,
        (_, Some(points)) => ClaimApplication::Indeterminate(
            ClaimIndeterminateReason::Simplification(SimplificationError::OpenPoint {
                points,
                term: subject.term.clone(),
            }),
        ),
        (application, None) => application,
    };
    Ok(match (application, instance, overloaded) {
        (ClaimApplication::NotApplicable, Some(head), _) => ClaimApplication::Indeterminate(
            ClaimIndeterminateReason::UnstatedFact(crate::matching::MissingFact::Injectivity(head)),
        ),
        // A match through two applications of one production of a ruled overload family binds
        // what suffices; that the claim applies under no other bindings is the production's
        // injectivity at uncovered arguments (kk:t407-overload-uncovered). The not-applicable
        // verdict rests on it, so the row is asked (`open_point::separates_overload_family`):
        // a default-mode proof in a family closed under meets reads it, records the reading and
        // keeps the verdict; otherwise the verdict is withheld at the point, which a strict
        // proof reports as `open(overload-uncovered-arguments)`. An applied claim rests on its
        // bindings' sufficiency alone and asks nothing.
        (ClaimApplication::NotApplicable, None, Some(steps))
            if !crate::open_point::separates_overload_family(steps) =>
        {
            ClaimApplication::Indeterminate(ClaimIndeterminateReason::Simplification(
                crate::simplify::SimplificationError::OpenPoint {
                    points: crate::open_point::OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into(),
                    term: subject.term.clone(),
                },
            ))
        }
        (application, _, _) => application,
    })
}

/// [`apply_claim`], recording in `instance` the head of the instance its match took, if any, and
/// in `overloaded`, where its match decomposed through an overloaded production whose open
/// variables the claim reads, whether every family so decomposed is closed under meets
/// (`matching::OverloadedDecomposition::read_family`).
#[allow(clippy::too_many_arguments)]
fn apply_claim_noting_instance(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    subject: &Pattern,
    options: ProofOptions,
    solver: &dyn SmtSolver,
    fresh_counter: &mut FreshCounter,
    instance: &mut Option<crate::term::Name>,
    overloaded: &mut Option<crate::open_point::OverloadSteps>,
) -> Stoppable<ClaimApplication> {
    use crate::matching::OverloadedDecomposition;
    let claim = freshen_claim(claim, subject, fresh_counter);
    let claim_variables = variables_of_claim(&claim);
    let unread = claim_unread_variables(&claim);
    // The claim's initial match withholds a match by one instance at a non-free head: a pair the
    // matcher leaves open is recovered and unified below, which keeps it as a condition
    // equivalent to the pair, the exact answer. Taking an instance where no exact answer exists
    // is open work (krust-proof-initial-instance): the initial match takes an instance only once
    // the proof can hold the non-instance cases as a withheld remainder, which a
    // `ClaimApplication::Applied` remainder is not (it is a state to prove like any other).
    let mut decomposition = None;
    let matched = match_terms_noting_overloads(
        MatchMode::Rewrite,
        definition,
        &claim.lhs.term,
        &subject.term,
        &mut decomposition,
    );
    OverloadedDecomposition::merge_read(
        overloaded,
        OverloadedDecomposition::read_family(decomposition.as_ref(), &unread),
    );
    // A match the matcher could not decide leaves the claim's applicability open: some instance
    // of the claim may apply, so it is not read as not applicable.
    let undecided = || -> Stoppable<ClaimApplication> {
        Ok(ClaimApplication::Indeterminate(
            ClaimIndeterminateReason::Match {
                substitution: Substitution::new(),
                remainder: vec![(claim.lhs.term.clone(), subject.term.clone())],
            },
        ))
    };
    // A circularity holding an out-of-range machine-integer literal applies under the reading
    // `residue`, which a default-mode proof records where it may apply; where its match fails,
    // leaving it unapplied assumes nothing (`crate::literal`).
    if !matches!(matched, MatchResult::Failed(_)) && crate::literal::withheld(&claim.open_literals)
    {
        return undecided();
    }
    // So does one whose `requires` or `ensures` reads `requires-predicate-at-bool` or
    // `requires-of-several-values-or`, under `can-evaluate-to-true`
    // (`ReachabilityClaim::requires_reads`, `ensures_reads`): the instances it covers are those
    // that reading selects, and what it gives is the destination that reading states.
    if !matches!(matched, MatchResult::Failed(_))
        && claim
            .requires_reads
            .union(claim.ensures_reads)
            .answer(true)
            .is_some_and(|(_, answer)| answer != crate::open_point::Answer::Read)
    {
        return undecided();
    }
    // So does one that rests on readings the frontend took in writing it
    // (`ReachabilityClaim::frontend_readings`): it states what it states under them only.
    if !matches!(matched, MatchResult::Failed(_))
        && crate::open_point::unread_start_reading(&claim.frontend_readings).is_some()
    {
        return undecided();
    }
    let matched = match matched {
        MatchResult::Success(substitution) => MatchSolution::new(substitution),
        MatchResult::Failed(_) => return Ok(ClaimApplication::NotApplicable),
        MatchResult::Undecided(_) => return undecided(),
        MatchResult::Indeterminate {
            substitution,
            remainder,
        } => {
            let mut decomposition = None;
            let recovered = recover_indeterminate_match(
                definition,
                &claim.lhs.term.attributes().variables,
                substitution,
                remainder,
                &subject.constraints,
                SimplificationOptions {
                    max_iterations: options.max_simplification_iterations,
                    ..SimplificationOptions::default()
                },
                solver,
                &mut decomposition,
            );
            OverloadedDecomposition::merge_read(
                overloaded,
                OverloadedDecomposition::read_family(decomposition.as_ref(), &unread),
            );
            let recovered = match recovered? {
                Ok(recovered) => recovered,
                Err(error) => {
                    return Ok(ClaimApplication::Indeterminate(
                        ClaimIndeterminateReason::Simplification(error),
                    ));
                }
            };
            match recovered {
                RecoveredMatch::Failed(_) => return Ok(ClaimApplication::NotApplicable),
                RecoveredMatch::Undecided(_) => return undecided(),
                RecoveredMatch::Matched {
                    solution,
                    remainder,
                } if remainder.is_empty() => solution,
                RecoveredMatch::Matched {
                    solution,
                    remainder,
                } => {
                    // A symbolic subject can still be covered by the claim on the sub-case
                    // where the unresolved pairs unify. Those equalities become the match
                    // condition; their complement is the remainder the claim leaves behind.
                    match unify_from(definition, solution, remainder) {
                        MatchUnification::Unified(matched) => matched,
                        MatchUnification::Bottom(_) => return Ok(ClaimApplication::NotApplicable),
                        MatchUnification::Unsupported {
                            solution,
                            remainder,
                        } => {
                            // Collection pairs are beyond the syntactic unifier; solve them as
                            // rule application does (rewrite.rs recover_general_unification),
                            // accepting a unique solution. An empty set is a refutation: the
                            // solver leaves undecided what it could not continue past a
                            // solution by one instance.
                            let solutions = solve_collection_pairs_in_definition(
                                MatchMode::Rewrite,
                                definition,
                                solution.substitution().clone(),
                                &remainder,
                                None,
                            );
                            if crate::stop::check_cancelled() {
                                crate::stop::check()?;
                            }
                            match solutions.as_deref() {
                                Some([]) => return Ok(ClaimApplication::NotApplicable),
                                Some([collection]) => {
                                    // One solution by one instance is the claim's match at
                                    // that instance ([`apply_claim`]).
                                    //
                                    // Soundness of a `ClaimApplication::Applied` with remainder
                                    // `None` reached from here: where Lσ = S as patterns (L the
                                    // claim's left side, S the subject), σ binds only the
                                    // claim's variables, and the equality holds syntactically or
                                    // by the collection laws the text states, S is exactly an
                                    // instance of L. The claim then gives Rσ and S is fully
                                    // covered, so no remainder is owed; another instance σ'
                                    // only adds conclusions that are also true. Here the pairs
                                    // are solved in `MatchMode::Rewrite`, which binds the
                                    // pattern's variables only (the claim's: the subject stays
                                    // rigid), so σ binds no subject variable; conditions the
                                    // solution keeps are conjoined to the match, and their
                                    // complement is the remainder still to prove below.
                                    //
                                    // "An instance gives sufficiency, never coverage" holds
                                    // where the bindings constrain the subject: unification
                                    // binding the subject's variables, or a symbolic
                                    // configuration at the initial match. That case is left
                                    // withholding (ticket krust-proof-initial-instance).
                                    *instance = collection
                                        .instance
                                        .as_ref()
                                        .and_then(|taken| taken.read_head(&unread));
                                    OverloadedDecomposition::merge_read(
                                        overloaded,
                                        OverloadedDecomposition::read_family(
                                            collection.overloaded.as_ref(),
                                            &unread,
                                        ),
                                    );
                                    let mut matched = MatchSolution::from_parts(
                                        collection.matched.substitution().clone(),
                                        solution.into_parts().1,
                                    );
                                    matched
                                        .conjoin(collection.matched.conditions().iter().cloned());
                                    match collection_unification_definedness(
                                        definition,
                                        &remainder,
                                        matched.substitution(),
                                    ) {
                                        Ok(definedness) => matched.conjoin(definedness),
                                        Err(outcome) => {
                                            return Ok(ClaimApplication::Indeterminate(
                                                ClaimIndeterminateReason::Simplification(
                                                    outcome.into(),
                                                ),
                                            ));
                                        }
                                    }
                                    matched
                                }
                                _ => {
                                    return Ok(ClaimApplication::Indeterminate(
                                        ClaimIndeterminateReason::Match {
                                            substitution: solution.substitution().clone(),
                                            remainder,
                                        },
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    };
    let (mut substitution, match_conditions) =
        match bind_subject_variables(definition, &claim, matched) {
            Ok(matched) => matched.into_parts(),
            Err(outcome) => {
                return Ok(ClaimApplication::Indeterminate(
                    ClaimIndeterminateReason::Simplification(outcome.into()),
                ));
            }
        };
    let simplification = SimplificationOptions {
        max_iterations: options.max_simplification_iterations,
        ..SimplificationOptions::default()
    };
    // Every instance of the subject satisfies its constraints with their definedness stated and
    // the definedness of its term (I7): the claim's condition is stated and decided under these
    // facts, so a `⌈t⌉` the subject already implies is neither restated nor left open.
    let subject_knowledge = pattern_knowledge(definition, subject);
    let mut match_conditions = match simplify_predicates_with_solver(
        definition,
        &match_conditions,
        &subject_knowledge,
        simplification,
        solver,
    )? {
        Ok(conditions) => conditions,
        Err(error) => {
            return Ok(ClaimApplication::Indeterminate(
                ClaimIndeterminateReason::Simplification(error),
            ));
        }
    };
    if predicates_truth(&match_conditions) == Truth::False {
        return Ok(ClaimApplication::NotApplicable);
    }

    // The instantiated `requires` is `⊥` wherever one of its atoms is over an undefined term, so
    // the claim does not apply there (I1): state that definedness before the condition is
    // simplified or decided, since a solver reads a partial function as a total operation.
    let mut match_knowledge = subject_knowledge.to_vec();
    extend_unique(&mut match_knowledge, match_conditions.clone());
    let requires = match instantiate_constraints(&claim.lhs.constraints, &substitution)
        .with_definedness(definition, &match_knowledge)
    {
        Ok(requires) => requires,
        Err(outcome) => {
            return Ok(ClaimApplication::Indeterminate(
                ClaimIndeterminateReason::Simplification(outcome.into()),
            ));
        }
    };
    let requires = match simplify_predicates_with_solver(
        definition,
        &requires,
        &match_knowledge,
        simplification,
        solver,
    )? {
        Ok(requires) => requires,
        Err(error) => {
            return Ok(ClaimApplication::Indeterminate(
                ClaimIndeterminateReason::Simplification(error),
            ));
        }
    };
    if predicates_truth(&requires) == Truth::False {
        return Ok(ClaimApplication::NotApplicable);
    }

    let unbound = claim_variables
        .into_iter()
        .filter(|variable| !substitution.contains_key(variable))
        .collect::<BTreeSet<_>>();
    let (defined, requires) =
        extract_substitution_for(&requires, &unbound, definition.sort_graph());
    substitution = compose(&defined, &substitution);
    // A claim variable bound by an equation of the requires denotes a defined element, so its
    // value's definedness stays among the conditions the claim applies under (I2).
    match_conditions =
        match eliminate_bindings(definition, &match_conditions, &defined, &subject_knowledge) {
            Ok(conditions) => conditions,
            Err(outcome) => {
                return Ok(ClaimApplication::Indeterminate(
                    ClaimIndeterminateReason::Simplification(outcome.into()),
                ));
            }
        };
    match_conditions = match simplify_predicates_with_solver(
        definition,
        &match_conditions,
        &subject_knowledge,
        simplification,
        solver,
    )? {
        Ok(conditions) => conditions,
        Err(error) => {
            return Ok(ClaimApplication::Indeterminate(
                ClaimIndeterminateReason::Simplification(error),
            ));
        }
    };
    if predicates_truth(&match_conditions) == Truth::False {
        return Ok(ClaimApplication::NotApplicable);
    }
    let mut match_knowledge = subject_knowledge.to_vec();
    extend_unique(&mut match_knowledge, match_conditions.clone());
    let requires = match eliminate_bindings(definition, &requires, &defined, &match_knowledge) {
        Ok(requires) => requires,
        Err(outcome) => {
            return Ok(ClaimApplication::Indeterminate(
                ClaimIndeterminateReason::Simplification(outcome.into()),
            ));
        }
    };
    let requires = match simplify_predicates_with_solver(
        definition,
        &requires,
        &match_knowledge,
        simplification,
        solver,
    )? {
        Ok(requires) => requires,
        Err(error) => {
            return Ok(ClaimApplication::Indeterminate(
                ClaimIndeterminateReason::Simplification(error),
            ));
        }
    };
    if predicates_truth(&requires) == Truth::False {
        return Ok(ClaimApplication::NotApplicable);
    }

    // Conditions the path already satisfies do not narrow it. Every other match or requires
    // predicate describes the covered sub-case; their joint complement is the claim remainder.
    let mut conditions = match_conditions;
    extend_unique(&mut conditions, requires);
    conditions.retain(|condition| {
        predicates_truth(std::slice::from_ref(condition)) == Truth::Unknown
            && !subject.constraints.contains(condition)
            && !subject_knowledge.contains(condition)
    });
    if !conditions.is_empty() {
        // A stop leaves the claim's coverage without an answer, so the application has none.
        match solver.check_predicates(&subject_knowledge, &Substitution::new(), &conditions)? {
            Ok(validity) => match validity {
                Validity::Valid => conditions.clear(),
                Validity::Refuted | Validity::InconsistentGroundTruth => {
                    return Ok(ClaimApplication::NotApplicable);
                }
                // The claim covers the part where its conditions hold; the complement below is
                // the remainder. The split is sound for any answer.
                Validity::Contingent => {}
                Validity::Unknown(reason) => {
                    return Ok(ClaimApplication::Indeterminate(
                        ClaimIndeterminateReason::Smt(SmtError::Unknown(reason)),
                    ));
                }
            },
            // Without a solver the conditions stay undecided and the same split applies.
            Err(SmtError::Unavailable) => {}
            Err(error) => {
                return Ok(ClaimApplication::Indeterminate(
                    ClaimIndeterminateReason::Smt(error),
                ));
            }
        }
    }

    let complement = if conditions.is_empty() {
        None
    } else {
        let condition = quantify_introduced_variables(subject, conditions.clone());
        let negated =
            crate::simplify::normalize_predicate(crate::rule::Predicate::Not(Arc::new(condition)));
        if conjunctively_contains_alpha_equivalent(&subject.constraints, &negated) {
            // This subject is the remainder of an earlier application of the same claim.
            return Ok(ClaimApplication::NotApplicable);
        }
        Some(negated)
    };
    // The remainder denotes the subject's states the claim does not apply to: the subject under
    // the negated application condition. When that condition is unsatisfiable under the
    // subject's knowledge, the remainder denotes no state: the claim covers the whole subject,
    // and the remainder is dropped instead of becoming a bottom successor for the vacuity check
    // to reject.
    let complement = match complement {
        Some(negated) => {
            let unsatisfiable = remainder_is_unsatisfiable(
                definition,
                &subject_knowledge,
                &negated,
                simplification,
                solver,
            )?;
            (!unsatisfiable).then_some(negated)
        }
        None => None,
    };
    let mut covered_knowledge = subject.constraints.clone();
    extend_unique(&mut covered_knowledge, conditions);

    let remainder = complement.map(|complement| {
        let mut constraints = subject.constraints.clone();
        extend_unique(&mut constraints, vec![complement]);
        RemainderBranch {
            pattern: Pattern {
                term: subject.term.clone(),
                constraints,
            },
            rule_ids: vec![format!("claim:{}", claim.attributes.unique_id)],
            effects: Vec::new(),
            simplifications: Vec::new(),
            indeterminate: None,
            written: Vec::new(),
            diagnostics: Vec::new(),
            observations: Vec::new(),
        }
    });
    let mut patterns = Vec::with_capacity(claim.rhs.len());
    for rhs in &claim.rhs {
        let mut constraints = covered_knowledge.clone();
        // An equivalence (I1): the successor states the definedness its constraints imply, so
        // later decisions on it do not read a partial term as total.
        let rhs_constraints = match instantiate_constraints(&rhs.constraints, &substitution)
            .with_definedness(definition, &constraints)
        {
            Ok(rhs_constraints) => rhs_constraints,
            Err(outcome) => {
                return Ok(ClaimApplication::Indeterminate(
                    ClaimIndeterminateReason::Simplification(outcome.into()),
                ));
            }
        };
        extend_unique(&mut constraints, rhs_constraints);
        patterns.push(Pattern {
            term: substitute(&rhs.term, &substitution),
            constraints,
        });
    }
    Ok(ClaimApplication::Applied {
        patterns,
        remainder: remainder.map(Box::new),
    })
}

/// Whether a split part, the subject under `negated` (the negated, quantified condition of the
/// other side of the split: a claim's match condition, or a destination's coverage condition),
/// is shown empty. It is when that condition simplifies to false or the solver refutes it
/// together with `subject_knowledge`, the subject's `pattern_knowledge`; an undecided or
/// unavailable solver, or a failed simplification, keeps it. A stop (a cancelled request, a
/// passed step deadline, a failed solver prelude or an exhausted stack) is returned instead:
/// keeping the remainder would turn a missing answer into a state the split does not cover.
fn remainder_is_unsatisfiable(
    definition: &BackendDefinition,
    subject_knowledge: &[crate::rule::Predicate],
    negated: &crate::rule::Predicate,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<bool> {
    // The stop is returned before the fallback sees the result, which it matches on the
    // failure layer only.
    let simplified = match simplify_predicates_with_solver(
        definition,
        std::slice::from_ref(negated),
        subject_knowledge,
        options,
        solver,
    )? {
        Ok(simplified) => simplified,
        Err(_) => return Ok(false),
    };
    if predicates_truth(&simplified) == Truth::False {
        return Ok(true);
    }
    let mut constraints = subject_knowledge.to_vec();
    extend_unique(&mut constraints, simplified);
    Ok(matches!(
        solver.is_sat(&constraints, &Substitution::new())?,
        Ok(Satisfiability::Unsat)
    ))
}

/// Unification may bind variables of the subject rather than of the claim. Such bindings are
/// conditions on the subject, not part of the claim's instantiation: keep them as equalities
/// (with the definedness of the bound value) and drop them from the substitution, as rule
/// application does for configuration variables.
/// The conditions leave under the remaining substitution of claim variables ([`MatchSolution`]):
/// they were gathered while the unifier and the collection solver still bound claim variables,
/// and the claim's right-hand side and requires are instantiated by that substitution, which
/// uses its bindings up.
fn bind_subject_variables(
    definition: &BackendDefinition,
    claim: &ReachabilityClaim,
    matched: MatchSolution,
) -> Result<MatchSolution, crate::deferred::DeferredOutcome> {
    let (mut substitution, mut conditions) = matched.into_parts();
    let claim_variables = variables_of_claim(claim);
    let bound = substitution
        .iter()
        .filter(|(variable, _)| !claim_variables.contains(*variable))
        .map(|(variable, value)| (variable.clone(), value.clone()))
        .collect::<Vec<_>>();
    for (variable, value) in bound {
        substitution.remove(&variable);
        extend_unique(
            &mut conditions,
            vec![crate::rule::Predicate::Equals(
                Term::variable(variable),
                value.clone(),
            )],
        );
        if !matches!(value.kind(), TermKind::Variable(_)) {
            extend_unique(&mut conditions, ceil_term(definition, &value)?);
        }
    }
    Ok(MatchSolution::from_parts(substitution, conditions))
}

fn variables_of_claim(claim: &ReachabilityClaim) -> BTreeSet<crate::term::Variable> {
    claim
        .lhs
        .term
        .attributes()
        .variables
        .iter()
        .cloned()
        .chain(
            claim
                .lhs
                .constraints
                .iter()
                .flat_map(crate::rule::Predicate::free_variables),
        )
        .chain(claim.rhs.iter().flat_map(|rhs| {
            rhs.term.attributes().variables.iter().cloned().chain(
                rhs.constraints
                    .iter()
                    .flat_map(crate::rule::Predicate::free_variables),
            )
        }))
        .chain(claim.existentials.iter().cloned())
        .collect()
}

/// The variables of `claim`'s left-hand side term whose binding no part of the claim reads: each
/// occurs once in that term and nowhere in its `requires`, its right-hand sides or their
/// constraints, or its existentials (`rule::variables_once_and_unread`). A claim states no
/// concreteness, so none is constrained otherwise.
fn claim_unread_variables(claim: &ReachabilityClaim) -> BTreeSet<crate::term::Variable> {
    let mut read = claim.existentials.clone();
    crate::rule::collect_all_variables(&claim.lhs.constraints, &mut read);
    for rhs in &claim.rhs {
        read.extend(rhs.term.attributes().variables.iter().cloned());
        crate::rule::collect_all_variables(&rhs.constraints, &mut read);
    }
    crate::rule::variables_once_and_unread(&claim.lhs.term, &read, |_| false)
}

/// ```toml algorithm-site
/// id = "backend.fresh.variables"
/// role = "part"
/// sites = ["freshen_claim"]
/// ```
fn freshen_claim(
    claim: &ReachabilityClaim,
    subject: &Pattern,
    fresh_counter: &mut FreshCounter,
) -> ReachabilityClaim {
    let mut names = subject
        .term
        .attributes()
        .variables
        .iter()
        .map(|variable| variable.name.clone())
        .collect::<BTreeSet<_>>();
    for predicate in &subject.constraints {
        names.extend(
            predicate
                .free_variables()
                .into_iter()
                .map(|variable| variable.name),
        );
    }
    let variables = variables_of_claim(claim);
    let mut renaming = Substitution::new();
    for variable in variables {
        let name = fresh_counter.mint(&variable.name, FreshMarker::Claim, &mut names);
        renaming.insert(variable.clone(), Term::variable(variable.with_name(name)));
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "a renaming to fresh variables; a variable denotes an element"
    )]
    let rename_pattern = |pattern: &Pattern| Pattern {
        term: substitute(&pattern.term, &renaming),
        constraints: substitute_predicates(&pattern.constraints, &renaming),
    };
    ReachabilityClaim {
        lhs: rename_pattern(&claim.lhs),
        rhs: claim.rhs.iter().map(rename_pattern).collect(),
        existentials: claim
            .existentials
            .iter()
            .map(|variable| {
                let renamed = renaming
                    .get(variable)
                    .expect("every claim variable is refreshed");
                let crate::term::TermKind::Variable(variable) = renamed.kind() else {
                    unreachable!("claim variables are renamed to variables")
                };
                variable.clone()
            })
            .collect(),
        mode: claim.mode,
        attributes: claim.attributes.clone(),
        unstated: claim.unstated.clone(),
        open_literals: claim.open_literals.clone(),
        requires_reads: claim.requires_reads,
        ensures_reads: claim.ensures_reads,
        frontend_readings: claim.frontend_readings.clone(),
    }
}

/// The status `leaf` gives the claim on its own, `None` for a proven or trusted leaf.
#[deny(clippy::wildcard_enum_match_arm)]
fn leaf_status(leaf: &ProofLeaf) -> Option<ProofStatus> {
    match leaf.outcome {
        ProofLeafOutcome::Proven(_) | ProofLeafOutcome::Trusted => None,
        ProofLeafOutcome::Stuck if leaf.certified => Some(ProofStatus::Disproved),
        ProofLeafOutcome::Stuck | ProofLeafOutcome::Trivial | ProofLeafOutcome::Vacuous => {
            Some(ProofStatus::Failed)
        }
        ProofLeafOutcome::Stopped(_) | ProofLeafOutcome::Indeterminate(_) => {
            Some(ProofStatus::Indeterminate)
        }
        ProofLeafOutcome::DepthBound => Some(ProofStatus::DepthBound),
        ProofLeafOutcome::BreadthBound => Some(ProofStatus::BreadthBound),
    }
}

/// The precedence of a status among a proof's leaves, strongest first ([`ProofStatus`]).
#[deny(clippy::wildcard_enum_match_arm)]
const fn precedence(status: ProofStatus) -> u8 {
    match status {
        ProofStatus::Disproved => 0,
        ProofStatus::Failed => 1,
        ProofStatus::Indeterminate => 2,
        ProofStatus::DepthBound => 3,
        ProofStatus::BreadthBound => 4,
        ProofStatus::Proven => 5,
    }
}

/// The status of a proof whose leaves are `leaves`: the strongest status among them
/// ([`ProofStatus`]). A function of the set of leaves, never of their order.
fn finish(leaves: Vec<ProofLeaf>, explored_states: u64, unexplored_states: u64) -> ProofResult {
    let strongest = leaves
        .iter()
        .filter_map(leaf_status)
        .min_by_key(|status| precedence(*status));
    let status = match strongest {
        Some(status) => status,
        None if unexplored_states > 0 => ProofStatus::Indeterminate,
        None => ProofStatus::Proven,
    };
    ProofResult {
        status,
        leaves,
        explored_states,
        unexplored_states,
        stopped: None,
        settled: true,
        provided_hooks: crate::provided_hooks::ProvidedHooks::new(),
        readings: Vec::new(),
        start_defined_where: Vec::new(),
    }
}

/// Settle `result`, the search's: its status, whether a stop could still change it
/// ([`ProofResult::settled`]), and the leaves it reports: every leaf of a proven claim, in the
/// order the search found them; otherwise the `max_counterexamples` first leaves that are not
/// proven, then every proven one, each in the order of [`LeafKey`], among the leaves no deeper
/// than the horizon ([`horizon`]) and every counterexample.
///
/// A counterexample (a certified refutation) is a fact about the claim: one the search found
/// makes the claim `Disproved`, and is reported, however deep it lies. Without one, the status
/// is the strongest among the leaves no deeper than the horizon. The other leaves the search
/// found past the horizon are those the order of its states reached before it lowered the
/// horizon, so they decide nothing and are not reported. A depth-first search has no horizon: it
/// ended at its `max_counterexamples`-th leaf that is not proven, and its leaves stand as found.
/// Of the leaves that are not proven, the canonical key is built only for those whose status and
/// depth tie with the last one kept.
///
/// A found counterexample settles the status. Otherwise a stop leaves it open when it left a
/// state unexplored at most as deep as the horizon (any state, without one), which may still add
/// a leaf there, or when a stop was forgone while a leaf was refined, since the leaf keeps an
/// outcome its refinement might have changed.
fn report_leaves(
    result: &mut ProofResult,
    unexplored: &Unexplored,
    options: ProofOptions,
    names: &RequestNames,
) {
    let max_counterexamples = options.max_counterexamples;
    result.unexplored_states += unexplored.beyond_horizon;
    let refuted = result.leaves.iter().any(is_counterexample);
    let horizon = match options.search_order {
        ProofSearchOrder::BreadthFirst => horizon(
            &result
                .leaves
                .iter()
                .filter(|leaf| !is_proven(leaf))
                .map(|leaf| leaf.depth)
                .collect::<Vec<_>>(),
            max_counterexamples,
        ),
        ProofSearchOrder::DepthFirst => None,
    };
    let forgone = unexplored.forgone || (result.stopped.is_some() && !unexplored.stop_exit);
    let left_open = unexplored
        .least_stopped_depth
        .is_some_and(|stopped| horizon.is_none_or(|horizon| stopped <= horizon));
    result.settled = refuted || !(forgone || left_open);
    if let Some(horizon) = horizon {
        result
            .leaves
            .retain(|leaf| leaf.depth <= horizon || is_counterexample(leaf));
        result.status = result
            .leaves
            .iter()
            .filter_map(leaf_status)
            .min_by_key(|status| precedence(*status))
            .expect("the horizon is the depth of a leaf that is not proven");
    }
    if result.status != ProofStatus::Proven {
        select_leaves(result, max_counterexamples, names);
    }
}

/// Keep the `max_counterexamples` first leaves of `result` that are not proven, then every proven
/// leaf, each in the order of [`LeafKey`].
fn select_leaves(result: &mut ProofResult, max_counterexamples: usize, names: &RequestNames) {
    let (proven, unproven): (Vec<_>, Vec<_>) = std::mem::take(&mut result.leaves)
        .into_iter()
        .partition(is_proven);
    let mut candidates = unproven
        .into_iter()
        .filter_map(|leaf| {
            let status = leaf_status(&leaf)?;
            Some(((precedence(status), leaf.depth), leaf))
        })
        .collect::<Vec<_>>();
    candidates.sort_by_key(|(coarse, _)| *coarse);
    if let Some((cutoff, _)) = candidates.get(max_counterexamples - 1) {
        let cutoff = *cutoff;
        candidates.retain(|(coarse, _)| *coarse <= cutoff);
    }
    let mut keyed = candidates
        .into_iter()
        .map(|(_, leaf)| (LeafKey::of(&leaf, names), leaf))
        .collect::<Vec<_>>();
    keyed.sort_by(|(left, _), (right, _)| left.cmp(right));
    keyed.truncate(max_counterexamples);
    let mut proven = proven
        .into_iter()
        .map(|leaf| (LeafKey::of(&leaf, names), leaf))
        .collect::<Vec<_>>();
    proven.sort_by(|(left, _), (right, _)| left.cmp(right));
    result.leaves = keyed
        .into_iter()
        .chain(proven)
        .map(|(_, leaf)| leaf)
        .collect();
}

/// The order in which [`report_leaves`] reports leaves: by the status
/// each gives the claim, strongest first; then shallowest first; then by outcome; then by the
/// leaf's pattern up to the names the search minted ([`RequestNames::state_key`]), which depend
/// on the order it took states in; then by the rule and claim steps of the leaf's path. Each part
/// is a function of the leaf as a node of the search tree, not of when the search reached it.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct LeafKey {
    precedence: u8,
    depth: u64,
    outcome: u8,
    term: Term,
    constraints: Vec<crate::rule::Predicate>,
    path: Vec<(u8, String)>,
}

impl LeafKey {
    fn of(leaf: &ProofLeaf, names: &RequestNames) -> Self {
        let state = names.state_key(&leaf.pattern);
        Self {
            precedence: leaf_status(leaf).map_or(precedence(ProofStatus::Proven), precedence),
            depth: leaf.depth,
            outcome: outcome_order(&leaf.outcome),
            term: state.term,
            constraints: state.constraints,
            path: leaf
                .trace
                .iter()
                .filter_map(|entry| match entry.kind {
                    TraceKind::Rewrite => Some((0, entry.unique_id.clone())),
                    TraceKind::Claim => Some((1, entry.unique_id.clone())),
                    TraceKind::Simplification | TraceKind::Remainder => None,
                })
                .collect(),
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
const fn outcome_order(outcome: &ProofLeafOutcome) -> u8 {
    match outcome {
        ProofLeafOutcome::Stuck => 0,
        ProofLeafOutcome::Trivial => 1,
        ProofLeafOutcome::Vacuous => 2,
        ProofLeafOutcome::Indeterminate(_) => 3,
        ProofLeafOutcome::Stopped(_) => 4,
        ProofLeafOutcome::DepthBound => 5,
        ProofLeafOutcome::BreadthBound => 6,
        ProofLeafOutcome::Proven(_) => 7,
        ProofLeafOutcome::Trusted => 8,
    }
}

/// [`finish`] for an exploration that ended early because it stopped with `cause`.
fn finish_stopped(
    leaves: Vec<ProofLeaf>,
    explored_states: u64,
    unexplored_states: u64,
    cause: StopCause,
) -> ProofResult {
    ProofResult {
        stopped: Some(cause),
        ..finish(leaves, explored_states, unexplored_states)
    }
}

/// [`finish`] for an exploration that ended without a stop of its own: every state was explored
/// or a bound was reached. `forgone_stop` is a stop observed while a decided leaf was refined.
fn finish_explored(
    leaves: Vec<ProofLeaf>,
    explored_states: u64,
    unexplored_states: u64,
    forgone_stop: Option<StopCause>,
) -> ProofResult {
    match forgone_stop {
        Some(cause) => finish_stopped(leaves, explored_states, unexplored_states, cause),
        None => finish(leaves, explored_states, unexplored_states),
    }
}

/// Poll, after a decided leaf was refined (normalised by [`externalise_leaf`], certified by
/// [`stuck_leaf`]), for a stop that refinement may have forgone. The normalisation keeps the
/// leaf's outcome when it stops. A cancelled request or a failed solver prelude keeps its signal
/// raised, so this poll mints its stop again, and the proof names it in [`ProofResult::stopped`]
/// at whichever exit comes next; a stop arriving after the refinement is also observed, which
/// only names a stop the result may not depend on. A passed step deadline ends only the step of
/// the state just recorded, whose outcome is decided, so it is dismissed; so are an exhausted
/// stack and a hook module's exhausted resource, which end no more than a step.
#[deny(clippy::wildcard_enum_match_arm)]
fn forgone_refinement_stop() -> Option<StopCause> {
    let stop = stop::check().err()?;
    match stop.cause() {
        StopCause::Cancelled | StopCause::PollBound(_) | StopCause::SolverPrelude(_) => {
            Some(stop.into_cause())
        }
        StopCause::Deadline(_) | StopCause::StackExhausted(_) | StopCause::HookExhausted { .. } => {
            stop.forgo_refinement();
            None
        }
    }
}

/// What the proof does with a state whose step stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ProofStop {
    /// The state is a `Stopped` leaf, and the proof goes on with the other states.
    Leaf,
    /// The state is a `Stopped` leaf, and the proof ends.
    LeafAndFinish,
    /// The proof ends, and the state stays unexplored.
    Finish,
}

/// Publish a stop of the state's step. The step produced no answer, so its duration measures no
/// step and is not recorded. A passed step deadline ends the proof after recording the state,
/// whose step ran out of its time; an exhausted stack, or a hook module's exhausted resource,
/// stops the state being stepped only, and the rest of the proof can still be decided; a cancelled request or a failed solver prelude ends
/// every remaining state, so the proof ends with the state unexplored.
#[deny(clippy::wildcard_enum_match_arm)]
fn proof_stop(cause: &StopCause, step_timer: &mut StepTimer<'_>) -> ProofStop {
    step_timer.discard_measurement();
    match cause {
        StopCause::Deadline(_) => ProofStop::LeafAndFinish,
        StopCause::StackExhausted(_) | StopCause::HookExhausted { .. } => ProofStop::Leaf,
        // A spent bound of polls ends every remaining state as a cancellation does; only an
        // execution counts one (`stop::counting_run_polls`).
        StopCause::Cancelled | StopCause::PollBound(_) | StopCause::SolverPrelude(_) => {
            ProofStop::Finish
        }
    }
}

fn is_proven(leaf: &ProofLeaf) -> bool {
    matches!(
        leaf.outcome,
        ProofLeafOutcome::Proven(_) | ProofLeafOutcome::Trusted
    )
}

/// What a proof state that denotes no state comes to ([`proof_undefined_step`]).
enum ProofUndefined {
    /// The undefined step of the step that produced it: its groups' leaves, `Trivial` or, where
    /// a group's emptiness was left undecided, `Indeterminate` ([`ProofState::undefined_group`]).
    Leaves(Vec<UndefinedLeaf>),
    /// No instance is left undefined: another candidate or the remainder takes every instance,
    /// or an earlier decision of the step already reported its instances.
    Covered,
    /// The configuration the step was taken from has no instance, or no rule step produced the
    /// state: it is `Vacuous`.
    NoInstance,
}

/// `state`, which its normalization showed to denote no state: when a rule step produced it, it
/// is no successor of that step, an all-path claim has no path through it, and its instances
/// are the step's undefined step where no other candidate takes them, decided as an execution
/// decides it ([`decide_undefined_step`]).
///
/// The first successor of a step to find this decides for the step, after normalizing the
/// step's other candidates: those shown undefined are parts with it, the others are counted
/// defined ([`StepUndefinedness`]). A later successor that was a part is covered: its instances
/// are in that decision. A later successor that was counted defined had its instances excluded
/// from every decision so far, so it takes its own decision, excluded by the candidates still
/// counted defined; the instances it reports are disjoint from every earlier decision's, and an
/// instance on which every candidate that applies denotes no state is reported by the decision
/// of the last of them to be found so.
fn proof_undefined_step(
    definition: &BackendDefinition,
    state: &ProofState,
    contradicted_total: Option<Box<ContradictedTotal>>,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<ProofUndefined> {
    let Some(producer) = &state.producer else {
        return Ok(ProofUndefined::NoInstance);
    };
    let candidate = &producer.candidate;
    let earlier = producer.undefined.borrow().clone();
    if let Some(defined) = &earlier.defined
        && !defined.contains(&candidate.index)
    {
        return Ok(ProofUndefined::Covered);
    }
    let depth = producer.parent.depth + 1;
    let halt = HaltReason::Trivial {
        depth,
        rule_id: None,
        label: None,
        obligation: crate::rule::Predicate::False,
        contradicted_total,
    };
    let mut parts = vec![candidate.part(halt)];
    let mut diagnostics = crate::diagnostic::PathDiagnostics::new_request();
    let defined = match &earlier.defined {
        Some(defined) => producer
            .siblings
            .iter()
            .filter(|sibling| defined.contains(&sibling.index))
            .collect::<Vec<_>>(),
        None => {
            let mut defined = Vec::with_capacity(producer.siblings.len());
            sibling_undefined_parts(
                definition,
                options.max_simplification_iterations,
                solver,
                None,
                &producer.siblings,
                depth,
                &mut parts,
                &mut defined,
                &mut diagnostics,
            )?;
            defined
        }
    };
    // An earlier decision's instances are accounted for, so this one finding none is no sign
    // that the configuration has no instance.
    let others = producer.has_remainder || !defined.is_empty() || earlier.reported;
    let decision = decide_undefined_step(
        definition,
        options.max_simplification_iterations,
        solver,
        parts,
        &defined
            .iter()
            .map(|sibling| sibling.built())
            .collect::<Vec<_>>(),
        others,
        &mut diagnostics,
    )?;
    *producer.undefined.borrow_mut() = StepUndefinedness {
        defined: Some(defined.iter().map(|sibling| sibling.index).collect()),
        reported: earlier.reported || matches!(decision, UndefinedDecision::Groups(..)),
    };
    Ok(match decision {
        UndefinedDecision::Groups(groups, _) => ProofUndefined::Leaves(
            groups
                .into_iter()
                .map(|group| producer.parent.undefined_group(group))
                .collect(),
        ),
        UndefinedDecision::Covered => ProofUndefined::Covered,
        UndefinedDecision::NoInstance => ProofUndefined::NoInstance,
    })
}

/// Whether the state's constraints are shown unsatisfiable ([`Refutation::Refuted`]), shown
/// satisfiable, or left undecided ([`Refutation::Undecided`]). A stop of the solver's query is
/// returned, never read as "not bottom", which would keep the state from a missing answer; an
/// undecided answer is not read as "not bottom" either. A query not posed because it needs a
/// reading of a hookless literal the work does not take is undecided at that point
/// ([`UndecidedCause::Point`]): the readings that take it may refute the state, so keeping it
/// as a state with instances would give it a step (an undefined one, a `Failed` claim) those
/// readings do not have.
fn state_is_bottom(state: &ProofState, solver: &dyn SmtSolver) -> Stoppable<Refutation> {
    solver_refutation(solver, &state.pattern.constraints)
}

/// Whether `state`, were it empty, would be a proven leaf or no leaf, so that its branch holds
/// whether it is empty or not when it holds with an instance. That is [`vacuous_outcome`]'s
/// grade, except for a state a rule step produced: its emptiness is that step's undefined step
/// ([`proof_undefined_step`]), a decision shared with its siblings that is not taken unless the
/// state is shown empty, and whose leaves may be failures; such a state does not count.
fn empty_state_holds(state: &ProofState, options: ProofOptions) -> bool {
    state.producer.is_none()
        && matches!(
            vacuous_outcome(state, options, ProofLeafOutcome::Vacuous),
            None | Some(ProofLeafOutcome::Proven(_))
        )
}

/// The leaf of a state shown to denote no configuration, decided by what the state is
/// (`ProofState::origin`) and never by its depth or trace; `None` when the state is no leaf.
///
/// - The claim's left-hand side (`Initial`, before or after its normalization, which applies
///   equalities and states definedness the left-hand side already implies): the claim is about no
///   configuration, so it holds vacuously and the leaf is proven.
/// - A successor (`Successor`): it has no instance because the path's own conditions contradict
///   each other or its step is undefined; that is reported as `cause` rather than counted as a
///   proof, unless the caller allows vacuous proofs.
/// - A split part (`Split`): the parts of a split partition the state split, so an empty part
///   means the other side took every configuration. No path ends here and there is nothing for
///   the vacuity policy to reject, whatever `allow_vacuous` says: the part is no leaf.
#[deny(clippy::wildcard_enum_match_arm)]
fn vacuous_outcome(
    state: &ProofState,
    options: ProofOptions,
    cause: ProofLeafOutcome,
) -> Option<ProofLeafOutcome> {
    let proven = || {
        ProofLeafOutcome::Proven(ImplicationCondition {
            predicates: vec![crate::rule::Predicate::False],
            substitution: Substitution::new(),
            witnesses: Substitution::new(),
        })
    };
    match state.origin {
        StateOrigin::Initial => Some(proven()),
        StateOrigin::Successor if options.allow_vacuous => Some(proven()),
        StateOrigin::Successor => Some(cause),
        StateOrigin::Split => None,
    }
}

fn extend_unique(left: &mut Vec<crate::rule::Predicate>, right: Vec<crate::rule::Predicate>) {
    for predicate in right {
        if !left.contains(&predicate) {
            left.push(predicate);
        }
    }
}

/// The part of `pattern` a destination does not cover: `pattern` under the complement of the
/// coverage condition (`complement_implication_condition`), recorded as a remainder of the
/// destination's check. `None` when that part is shown empty ([`remainder_is_unsatisfiable`]
/// under the pattern's knowledge): the destination then covers every configuration of
/// `pattern`. The check comes before the part is stepped, since an empty part that is stepped
/// would yield successors that denote no state, which the vacuity policy rejects as paths whose
/// own conditions contradict each other. A stop of the check is returned.
fn uncovered_remainder(
    definition: &BackendDefinition,
    pattern: &Pattern,
    claim: &ReachabilityClaim,
    universals: &BTreeSet<crate::term::Variable>,
    coverage: &CoverageCondition,
    options: ProofOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Option<RemainderBranch>> {
    let complement = complement_implication_condition(pattern, universals, coverage);
    let knowledge = pattern_knowledge(definition, pattern);
    if remainder_is_unsatisfiable(
        definition,
        &knowledge,
        &complement,
        SimplificationOptions {
            max_iterations: options.max_simplification_iterations,
            ..SimplificationOptions::default()
        },
        solver,
    )? {
        return Ok(None);
    }
    let mut constraints = pattern.constraints.clone();
    extend_unique(&mut constraints, vec![complement]);
    Ok(Some(RemainderBranch {
        pattern: Pattern {
            term: pattern.term.clone(),
            constraints,
        },
        rule_ids: vec![format!("destination:{}", claim.attributes.unique_id)],
        effects: Vec::new(),
        simplifications: Vec::new(),
        indeterminate: None,
        written: Vec::new(),
        diagnostics: Vec::new(),
        observations: Vec::new(),
    }))
}

/// The part of `pattern` that `coverage` does not cover: `¬∃E. covered`, where `covered` is the
/// predicate that holds exactly on the covered part ([`CoverageCondition::covered`]) and `E` are
/// its variables that are neither in the state nor among the claim's `universals`.
/// A universal stays free even when the current state no longer mentions it: it names the
/// same value in every state of the proof, so quantifying it would turn "the initial value
/// differs" into `⊥` and drop the uncovered part.
fn complement_implication_condition(
    pattern: &Pattern,
    universals: &BTreeSet<crate::term::Variable>,
    coverage: &CoverageCondition,
) -> crate::rule::Predicate {
    let mut covered = coverage.covered();
    let in_scope = pattern
        .term
        .attributes()
        .variables
        .iter()
        .cloned()
        .chain(
            pattern
                .constraints
                .iter()
                .flat_map(crate::rule::Predicate::free_variables),
        )
        .chain(universals.iter().cloned())
        .collect::<BTreeSet<_>>();
    // Outermost first in order of first occurrence, so the binders' order depends on where the
    // variables occur, not on their names.
    let introduced = crate::rewrite::free_variables_by_first_occurrence(&covered)
        .into_iter()
        .filter(|variable| !in_scope.contains(variable))
        .collect::<Vec<_>>();
    for variable in introduced.into_iter().rev() {
        covered = crate::rule::Predicate::Exists(variable, Arc::new(covered));
    }
    crate::simplify::normalize_predicate(crate::rule::Predicate::Not(Arc::new(covered)))
}

#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests {
    use std::{thread, time::Duration};

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::{
        diagnostic::{self, BackendDiagnostic},
        implication::check_disjunctive_implication_with_existentials,
        simplify::BudgetSubject,
        smt::{NoSolver, Satisfiability},
        tests::kompiled::with_constructor_axioms,
        timeout::StepTimeoutMode,
    };

    struct SlowSolver;

    impl SmtSolver for SlowSolver {
        fn is_sat(
            &self,
            _predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            thread::sleep(Duration::from_millis(5));
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            thread::sleep(Duration::from_millis(5));
            Ok(Ok(Validity::Contingent))
        }
    }

    #[derive(Clone, Debug)]
    struct FixedSolver {
        satisfiability: Result<Satisfiability, SmtError>,
        validity: Result<Validity, SmtError>,
    }

    impl SmtSolver for FixedSolver {
        fn is_sat(
            &self,
            _predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(self.satisfiability.clone())
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(self.validity.clone())
        }
    }

    struct NonemptyUnsatSolver;

    impl SmtSolver for NonemptyUnsatSolver {
        fn is_sat(
            &self,
            predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(Ok(if predicates.is_empty() {
                Satisfiability::Sat
            } else {
                Satisfiability::Unsat
            }))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(Validity::Contingent))
        }
    }

    fn definition(rules: &str, claims: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                symbol a{{}}() : SortS{{}} [constructor{{}}()]
                symbol b{{}}() : SortS{{}} [constructor{{}}()]
                symbol c{{}}() : SortS{{}} [constructor{{}}()]
                alias weakExistsFinally{{S}}(S) : S
                    where weakExistsFinally{{S}}(@X:S) := @X:S []
                alias weakAlwaysFinally{{S}}(S) : S
                    where weakAlwaysFinally{{S}}(@X:S) := @X:S []
                {rules}
                {claims}
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&with_constructor_axioms(syntax), "MAIN")
            .expect("definition should internalize")
    }

    fn claim_with_label<'a>(
        definition: &'a BackendDefinition,
        label: &str,
    ) -> &'a ReachabilityClaim {
        definition
            .reachability_claims()
            .iter()
            .find(|claim| claim.attributes.label.as_deref() == Some(label))
            .unwrap_or_else(|| panic!("claim {label:?} should be indexed"))
    }

    /// A definition with a partial `divInt` (no `total` attribute, no ceil equation), so that
    /// `10 /Int Y` is undefined at `Y = 0`.
    #[cfg(feature = "z3")]
    fn partial_claim_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortState{} []
                symbol pair{}(SortInt{}, SortInt{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
                hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
            endmodule []"#,
        )
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// A one-path claim `lhs ∧ requires ⇒ rhs` over `partial_claim_definition`.
    #[cfg(feature = "z3")]
    fn partial_claim(
        definition: &BackendDefinition,
        lhs: &str,
        requires: &str,
        rhs: &str,
    ) -> ReachabilityClaim {
        let requires = crate::rule::Predicate::Equals(
            term(definition, r#"\dv{SortBool{}}("true")"#),
            term(definition, requires),
        );
        ReachabilityClaim {
            lhs: Pattern {
                term: term(definition, lhs),
                constraints: vec![requires],
            },
            rhs: vec![Pattern {
                term: term(definition, rhs),
                constraints: Vec::new(),
            }],
            existentials: BTreeSet::new(),
            mode: crate::claim::ReachabilityMode::OnePath,
            attributes: crate::claim::ClaimAttributes {
                label: Some("partial".into()),
                unique_id: "partial".into(),
                trusted: false,
                source: None,
                location: None,
                sentence: 0,
            },
            unstated: None,
            open_literals: Vec::new(),
            requires_reads: crate::rule::RequiresReads::default(),
            ensures_reads: crate::rule::RequiresReads::default(),
            frontend_readings: Vec::new(),
        }
    }

    /// Ported from the probe `cbc07_probe_claim_requires_over_a_partial_term` (P3).
    /// At `Y = 0` the claim's instantiated `requires` `10 /Int Y <=Int 10 /Int Y +Int 1` denotes
    /// `⊥` (I1), so the claim does not apply to `pair(0, 1)`: those instances must stay in the
    /// remainder rather than leave the proof unexamined.
    #[cfg(feature = "z3")]
    #[test]
    fn a_claim_requires_over_a_partial_term_leaves_its_undefined_instances() {
        let definition = partial_claim_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let claim = partial_claim(
            &definition,
            r#"pair{}(X:SortInt{}, \dv{SortInt{}}("1"))"#,
            r#"leInt{}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), addInt{}(divInt{}(\dv{SortInt{}}("10"), X:SortInt{}), \dv{SortInt{}}("1")))"#,
            r#"pair{}(X:SortInt{}, \dv{SortInt{}}("2"))"#,
        );
        let subject = Pattern {
            term: term(&definition, r#"pair{}(Y:SortInt{}, \dv{SortInt{}}("1"))"#),
            constraints: Vec::new(),
        };
        let mut fresh = crate::fresh::FreshCounter::default();
        let application = apply_claim(
            &definition,
            &claim,
            &subject,
            ProofOptions::default(),
            &solver,
            &mut fresh,
        )
        .expect("no stop is armed");
        let ClaimApplication::Applied {
            patterns,
            remainder,
        } = application
        else {
            panic!("the claim should apply to the defined instances");
        };
        assert_eq!(patterns.len(), 1, "{patterns:#?}");
        let remainder = remainder.expect("the instances where 10 /Int Y is undefined remain");
        assert_eq!(remainder.pattern.term, subject.term);
        let mut constraints = remainder.pattern.constraints.clone();
        constraints.push(crate::rule::Predicate::Equals(
            term(&definition, "Y:SortInt{}"),
            term(&definition, r#"\dv{SortInt{}}("0")"#),
        ));
        assert_eq!(
            solver.is_sat(&constraints, &Substitution::new()),
            Ok(Ok(Satisfiability::Sat)),
            "the remainder must admit Y = 0: {:#?}",
            remainder.pattern.constraints
        );
    }

    /// Ported from the probe `cbc07_probe_claim_subject_term_defines` (I7).
    /// The subject `pair(Y, 10 /Int Y)` is empty where `10 /Int Y` is undefined, so `⌈10 /Int Y⌉`
    /// holds on every instance and the claim covers the whole subject.
    #[cfg(feature = "z3")]
    #[test]
    fn a_claim_on_a_subject_whose_term_defines_the_partial_term_leaves_no_remainder() {
        let definition = partial_claim_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let claim = partial_claim(
            &definition,
            r#"pair{}(X:SortInt{}, Z:SortInt{})"#,
            r#"leInt{}(Z:SortInt{}, addInt{}(Z:SortInt{}, \dv{SortInt{}}("1")))"#,
            r#"done{}()"#,
        );
        let subject = Pattern {
            term: term(
                &definition,
                r#"pair{}(Y:SortInt{}, divInt{}(\dv{SortInt{}}("10"), Y:SortInt{}))"#,
            ),
            constraints: Vec::new(),
        };
        let mut fresh = crate::fresh::FreshCounter::default();
        let application = apply_claim(
            &definition,
            &claim,
            &subject,
            ProofOptions::default(),
            &solver,
            &mut fresh,
        )
        .expect("no stop is armed");
        let ClaimApplication::Applied {
            patterns,
            remainder,
        } = application
        else {
            panic!("the claim should apply");
        };
        assert_eq!(patterns.len(), 1, "{patterns:#?}");
        assert!(remainder.is_none(), "{remainder:#?}");
    }

    /// A map of `SortKey` keys to `SortS` values in `mapState`, `w` and `v` constructors around
    /// the values, `f` a declared function and `g` a constructor. The map is the library's Map,
    /// its element at `(KItem, KItem)` (kk:t405-hook-attribute [ruling.kore] (2)), keys and values
    /// injected into `KItem`: K's text states its binding and concatenation
    /// (kk:t36-map-concat), and the tests are about the claim's instances, not about a map of a
    /// sort of the text's own.
    fn instance_claim_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortKItem{} []
                sort SortKey{} [hasDomainValues{}()]
                sort SortS{} []
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortKey{}, SortKItem{}}(X:SortKey{})))
                    [subsort{SortKey{}, SortKItem{}}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortS{}, SortKItem{}}(X:SortS{})))
                    [subsort{SortS{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
                symbol c{}() : SortS{} [constructor{}(), functional{}()]
                symbol d{}() : SortS{} [constructor{}(), functional{}()]
                symbol w{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol v{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortS{}) : SortS{} [function{}(), functional{}(), no-evaluators{}()]
                symbol mapState{}(SortMap{}) : SortState{} [constructor{}(), functional{}(), injective{}()]
                symbol done{}(SortS{}) : SortState{} [constructor{}(), functional{}(), injective{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        BackendDefinition::internalize(&with_constructor_axioms(syntax), "MAIN")
            .expect("definition should internalize")
    }

    /// The one-path claim `mapState(K |-> w(head(X)) REST) => done(X)`, `requires X = d` where
    /// `refuted`.
    fn instance_claim(
        definition: &BackendDefinition,
        head: &str,
        refuted: bool,
    ) -> ReachabilityClaim {
        let requires = refuted.then_some(("X:SortS{}", "d{}()"));
        instance_claim_reading(definition, head, requires, "done{}(X:SortS{})")
    }

    /// The one-path claim `mapState(K |-> w(head(X)) REST) => rhs`, `requires left = right`
    /// where `requires` names the two sides.
    fn instance_claim_reading(
        definition: &BackendDefinition,
        head: &str,
        requires: Option<(&str, &str)>,
        rhs: &str,
    ) -> ReachabilityClaim {
        let constraints = requires
            .map(|(left, right)| {
                crate::rule::Predicate::Equals(term(definition, left), term(definition, right))
            })
            .into_iter()
            .collect();
        ReachabilityClaim {
            lhs: Pattern {
                term: term(
                    definition,
                    &format!(
                        "mapState{{}}(mapConcat{{}}(mapItem{{}}(K:SortKItem{{}}, inj{{SortS{{}}, SortKItem{{}}}}(w{{}}({head}{{}}(X:SortS{{}})))), REST:SortMap{{}}))"
                    ),
                ),
                constraints,
            },
            rhs: vec![Pattern {
                term: term(definition, rhs),
                constraints: Vec::new(),
            }],
            existentials: BTreeSet::new(),
            mode: crate::claim::ReachabilityMode::OnePath,
            attributes: crate::claim::ClaimAttributes {
                label: Some("instance".into()),
                unique_id: "instance".into(),
                trusted: false,
                source: None,
                location: None,
                sentence: 0,
            },
            unstated: None,
            open_literals: Vec::new(),
            requires_reads: crate::rule::RequiresReads::default(),
            ensures_reads: crate::rule::RequiresReads::default(),
            frontend_readings: Vec::new(),
        }
    }

    /// A claim whose left-hand side meets the state only by one instance at a non-free head:
    /// `mapState(K |-> w(f(X)) REST)` against `mapState(k1 |-> w(f(a)) k2 |-> v(c))`. The claim's
    /// match solves the map pair without narrowing, so the open `f(X) = f(a)` has no exact answer
    /// and is matched by the instance `X = a` (the `k2` entry clashes at `w` against `v`, so the
    /// instance is the one solution). The state is that instance of the left-hand side, so the
    /// claim applies and reaches `done(a)`, covering the state. Where the claim's `requires X = d`
    /// is false at that instance, it refutes only the instance: another `X` with `f(X) = f(a)` may
    /// satisfy it, so the verdict is the withheld `UnstatedFact(Injectivity(f))`, not
    /// `NotApplicable`. Contrast: through the constructor `g`, `X = a` is forced, the claim
    /// applies alike, and the false `requires` is `NotApplicable`.
    #[test]
    fn a_claim_matched_by_one_instance_withholds_its_not_applicable_verdict() {
        let definition = instance_claim_definition();
        for head in ["f", "g"] {
            let subject = Pattern {
                term: term(
                    &definition,
                    &format!(
                        r#"mapState{{}}(mapConcat{{}}(mapItem{{}}(inj{{SortKey{{}}, SortKItem{{}}}}(\dv{{SortKey{{}}}}("k1")), inj{{SortS{{}}, SortKItem{{}}}}(w{{}}({head}{{}}(a{{}}())))), mapItem{{}}(inj{{SortKey{{}}, SortKItem{{}}}}(\dv{{SortKey{{}}}}("k2")), inj{{SortS{{}}, SortKItem{{}}}}(v{{}}(c{{}}())))))"#
                    ),
                ),
                constraints: Vec::new(),
            };
            let apply = |refuted: bool| {
                let mut fresh = crate::fresh::FreshCounter::default();
                apply_claim(
                    &definition,
                    &instance_claim(&definition, head, refuted),
                    &subject,
                    ProofOptions::default(),
                    &NoSolver,
                    &mut fresh,
                )
                .expect("no stop is armed")
            };
            let ClaimApplication::Applied {
                patterns,
                remainder,
            } = apply(false)
            else {
                panic!("{head}: the claim applies at its instance");
            };
            assert_eq!(
                patterns
                    .iter()
                    .map(|pattern| &pattern.term)
                    .collect::<Vec<_>>(),
                vec![&term(&definition, "done{}(a{}())")],
                "{head}: {patterns:#?}"
            );
            assert!(remainder.is_none(), "{head}: {remainder:#?}");

            let verdict = match apply(true) {
                ClaimApplication::Applied { .. } => "applied".to_owned(),
                ClaimApplication::NotApplicable => "not applicable".to_owned(),
                ClaimApplication::Indeterminate(reason) => format!("{reason:?}"),
            };
            let expected = if head == "f" {
                format!(
                    "{:?}",
                    ClaimIndeterminateReason::UnstatedFact(
                        crate::matching::MissingFact::Injectivity("f".into())
                    )
                )
            } else {
                "not applicable".to_owned()
            };
            assert_eq!(verdict, expected, "{head}");
        }
    }

    /// The instance `X = a` of `mapState(K |-> w(f(X)) REST)` at `mapState(k1 |-> w(f(a)) k2 |->
    /// v(c))` differs from another instance only in `X`; `K = k1` and `REST` are bound by the
    /// entry the solution places. The claim `... => done(d) requires K = k2` reads no `X`: every
    /// instance gives the same false `requires`, so the false `requires` is `NotApplicable`, as at
    /// a forced match, and names no missing injectivity. Contrast: `... => done(X) requires K = k2`
    /// reads `X` in its right-hand side, and its false `requires` is still withheld as
    /// `UnstatedFact(Injectivity(f))` (as is `requires X = d`,
    /// `a_claim_matched_by_one_instance_withholds_its_not_applicable_verdict`).
    #[test]
    fn a_claim_reading_no_variable_another_instance_binds_is_refuted_at_its_instance() {
        let definition = instance_claim_definition();
        let subject = Pattern {
            term: term(
                &definition,
                r#"mapState{}(mapConcat{}(mapItem{}(inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("k1")), inj{SortS{}, SortKItem{}}(w{}(f{}(a{}())))), mapItem{}(inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("k2")), inj{SortS{}, SortKItem{}}(v{}(c{}())))))"#,
            ),
            constraints: Vec::new(),
        };
        let verdict = |requires: Option<(&str, &str)>, rhs: &str| {
            let mut fresh = crate::fresh::FreshCounter::default();
            match apply_claim(
                &definition,
                &instance_claim_reading(&definition, "f", requires, rhs),
                &subject,
                ProofOptions::default(),
                &NoSolver,
                &mut fresh,
            )
            .expect("no stop is armed")
            {
                ClaimApplication::Applied { patterns, .. } => format!(
                    "applied {:?}",
                    patterns
                        .iter()
                        .map(|pattern| &pattern.term)
                        .collect::<Vec<_>>()
                ),
                ClaimApplication::NotApplicable => "not applicable".to_owned(),
                ClaimApplication::Indeterminate(reason) => format!("{reason:?}"),
            }
        };
        let key = (
            "K:SortKItem{}",
            r#"inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("k2"))"#,
        );
        assert_eq!(
            verdict(None, "done{}(d{}())"),
            format!("applied {:?}", vec![&term(&definition, "done{}(d{}())")]),
        );
        assert_eq!(verdict(Some(key), "done{}(d{}())"), "not applicable");
        assert_eq!(
            verdict(Some(key), "done{}(X:SortS{})"),
            format!(
                "{:?}",
                ClaimIndeterminateReason::UnstatedFact(crate::matching::MissingFact::Injectivity(
                    "f".into()
                ))
            ),
        );
    }

    fn claim_requires_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                symbol middle{}(SortInt{}) : SortState{} [constructor{}()]
                symbol end{}(SortInt{}) : SortState{} [constructor{}()]
                symbol f{}(SortInt{}) : SortInt{} [function{}()]
                symbol opaque{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), no-evaluators{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortInt{}, R}(
                        f{}(X:SortInt{}),
                        \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}())
                    )
                ) [label{}("identity-f"), simplification{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    middle{}(X:SortInt{})
                ) [label{}("start")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(middle{}(X:SortInt{}), \top{SortState{}}()),
                    end{}(X:SortInt{})
                ) [label{}("finish")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(N:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(end{}(f{}(N:SortInt{})))
                ) [label{}("goal")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(
                        middle{}(Y:SortInt{}),
                        \equals{SortInt{}, SortState{}}(
                            Z:SortInt{},
                            f{}(Y:SortInt{})
                        )
                    ),
                    weakAlwaysFinally{SortState{}}(end{}(Z:SortInt{}))
                ) [label{}("defines-z"), trusted{}()]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(
                        middle{}(Y:SortInt{}),
                        \equals{SortInt{}, SortState{}}(
                            opaque{}(Y:SortInt{}),
                            \dv{SortInt{}}("0")
                        )
                    ),
                    weakAlwaysFinally{SortState{}}(end{}(Y:SortInt{}))
                ) [label{}("guarded"), trusted{}()]
            endmodule []"#,
        )
        .expect("claim requires definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("claim requires definition should internalize")
    }

    fn term(definition: &BackendDefinition, source: &str) -> Term {
        let syntax = parse_pattern(source).expect("term should parse");
        definition
            .internalize_term(&syntax, &[])
            .expect("term should internalize")
    }

    fn prove_claim(
        definition: &BackendDefinition,
        claim: &ReachabilityClaim,
        options: ProofOptions,
        solver: &dyn SmtSolver,
    ) -> Result<ProofResult, ProofError> {
        let circularities = definition.reachability_claims().iter().collect::<Vec<_>>();
        super::prove_claim(definition, claim, &circularities, options, solver)
    }

    #[test]
    fn complements_disjunctive_destination_coverage_branchwise() {
        let definition = definition("", "");
        let x = term(&definition, "X:SortS{}");
        let first = crate::rule::Predicate::Equals(x.clone(), term(&definition, "a{}()"));
        let second = crate::rule::Predicate::Equals(x.clone(), term(&definition, "b{}()"));
        let pattern = Pattern {
            term: x,
            constraints: Vec::new(),
        };

        assert_eq!(
            complement_implication_condition(
                &pattern,
                &BTreeSet::new(),
                &CoverageCondition::of_obligations(vec![crate::rule::Predicate::Or(
                    vec![first.clone(), second.clone(),].into()
                )]),
            ),
            crate::rule::Predicate::And(
                vec![
                    crate::rule::Predicate::Not(Arc::new(first)),
                    crate::rule::Predicate::Not(Arc::new(second)),
                ]
                .into()
            ),
        );
    }

    /// A claim universal `X` that the path overwrote occurs only in the coverage condition
    /// `X = a`. The uncovered part is the states where the initial `X` differs, `¬(X = a)`;
    /// quantifying `X` would give `¬∃X. X = a`, which is `⊥` and loses that part.
    #[test]
    fn complement_keeps_a_claim_universal_absent_from_the_state_free() {
        let definition = definition("", "");
        let x = term(&definition, "X:SortS{}");
        let crate::term::TermKind::Variable(universal) = x.kind() else {
            unreachable!("X parses as a variable")
        };
        let covered = crate::rule::Predicate::Equals(x.clone(), term(&definition, "a{}()"));
        let pattern = Pattern {
            term: term(&definition, "b{}()"),
            constraints: Vec::new(),
        };
        let condition = CoverageCondition::of_obligations(vec![covered.clone()]);

        assert_eq!(
            complement_implication_condition(
                &pattern,
                &BTreeSet::from([universal.clone()]),
                &condition,
            ),
            crate::rule::Predicate::Not(Arc::new(covered.clone())),
        );
        // A destination existential is still quantified.
        assert_eq!(
            complement_implication_condition(&pattern, &BTreeSet::new(), &condition),
            crate::rule::Predicate::Not(Arc::new(crate::rule::Predicate::Exists(
                universal.clone(),
                Arc::new(covered),
            ))),
        );
    }

    /// A trivial (empty) successor is a leaf the vacuity policy rejects: the claim fails, but
    /// no configuration of the leaf refutes it. Only a certified stuck leaf disproves the claim,
    /// and it takes precedence over every other leaf; an uncertified one fails the claim ahead
    /// of an indeterminate leaf.
    #[test]
    fn finish_reserves_disproved_for_a_certified_stuck_leaf() {
        let definition = definition("", "");
        let leaf = |outcome: ProofLeafOutcome, certified: bool| ProofLeaf {
            pattern: Pattern {
                term: term(&definition, "a{}()"),
                constraints: Vec::new(),
            },
            depth: 1,
            trace: Vec::new(),
            outcome,
            certified,
            contradicted_total: None,
        };
        let status = |leaves: Vec<ProofLeaf>| finish(leaves, 1, 0).status;
        let indeterminate = || {
            leaf(
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication),
                false,
            )
        };

        assert_eq!(
            status(vec![leaf(ProofLeafOutcome::Trivial, false)]),
            ProofStatus::Failed
        );
        assert_eq!(
            status(vec![leaf(ProofLeafOutcome::Vacuous, false)]),
            ProofStatus::Failed
        );
        assert_eq!(
            status(vec![indeterminate(), leaf(ProofLeafOutcome::Stuck, false)]),
            ProofStatus::Failed
        );
        assert_eq!(
            status(vec![
                leaf(ProofLeafOutcome::Trivial, false),
                indeterminate(),
                leaf(ProofLeafOutcome::Stuck, true),
            ]),
            ProofStatus::Disproved
        );
        assert_eq!(
            status(vec![
                indeterminate(),
                leaf(ProofLeafOutcome::DepthBound, false)
            ]),
            ProofStatus::Indeterminate
        );
    }

    /// A found counterexample settles the status and is reported however deep it lies; without
    /// one, a stop leaves the status settled exactly when the state it left unexplored cannot add
    /// a leaf as deep as the horizon and no refinement forwent a stop.
    #[test]
    fn a_stopped_proof_is_settled_only_where_the_states_it_left_cannot_change_its_status() {
        let definition = definition("", "");
        let leaf = |outcome: ProofLeafOutcome, certified: bool, depth: u64| ProofLeaf {
            pattern: Pattern {
                term: term(&definition, "a{}()"),
                constraints: Vec::new(),
            },
            depth,
            trace: Vec::new(),
            outcome,
            certified,
            contradicted_total: None,
        };
        let names = RequestNames::default();
        let settle =
            |leaves: Vec<ProofLeaf>, stopped: Option<u64>, forgone: bool, max_counterexamples| {
                let mut result = finish(leaves, 1, u64::from(stopped.is_some()));
                report_leaves(
                    &mut result,
                    &Unexplored {
                        beyond_horizon: 0,
                        least_stopped_depth: stopped,
                        stop_exit: stopped.is_some(),
                        forgone,
                    },
                    ProofOptions {
                        max_counterexamples,
                        ..ProofOptions::default()
                    },
                    &names,
                );
                (
                    result.status,
                    result.settled,
                    result
                        .leaves
                        .iter()
                        .map(|leaf| leaf.depth)
                        .collect::<Vec<_>>(),
                )
            };
        let failed = |depth| leaf(ProofLeafOutcome::Stuck, false, depth);
        let refuted = |depth| leaf(ProofLeafOutcome::Stuck, true, depth);

        assert_eq!(
            settle(vec![failed(1)], None, false, 1),
            (ProofStatus::Failed, true, vec![1])
        );
        // Deeper than the horizon (depth 1): no leaf it adds is reported.
        assert_eq!(
            settle(vec![failed(1)], Some(2), false, 1),
            (ProofStatus::Failed, true, vec![1])
        );
        // As deep as the horizon: it may add a stronger leaf there.
        assert_eq!(
            settle(vec![failed(1)], Some(1), false, 1),
            (ProofStatus::Failed, false, vec![1])
        );
        // No horizon yet (one leaf of two): any state may add a leaf.
        assert_eq!(
            settle(vec![failed(1)], Some(5), false, 2),
            (ProofStatus::Failed, false, vec![1])
        );
        // A refinement forwent a stop: the leaf it refined might have come out otherwise.
        assert_eq!(
            settle(vec![failed(1)], None, true, 1),
            (ProofStatus::Failed, false, vec![1])
        );
        // A counterexample stands, whatever the stop left or forwent.
        assert_eq!(
            settle(vec![refuted(2)], Some(1), true, 2),
            (ProofStatus::Disproved, true, vec![2])
        );
        // Past the horizon a counterexample still disproves the claim, and is reported first.
        assert_eq!(
            settle(vec![failed(1), refuted(2)], None, false, 1),
            (ProofStatus::Disproved, true, vec![2])
        );
    }

    /// spec-rule-application def032: the trusted claim `mid(Y -Int 1) => end(Y)` unifies with
    /// `mid(X)` under the condition `X = Y + -1` whose complement, once the claim variable `Y`
    /// is quantified, is `\not(\exists Y. X = Y + -1)`: unsatisfiable over the integers. The
    /// remainder then denotes no state, so the claim covers the whole subject and the proof
    /// holds; an unsatisfiable remainder must not surface as a vacuous leaf that fails the proof.
    #[cfg(feature = "z3")]
    #[test]
    fn prunes_an_unsatisfiable_claim_remainder_instead_of_reporting_it_vacuous() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortS{} []
                hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                symbol start{}(SortInt{}) : SortS{} [constructor{}()]
                symbol mid{}(SortInt{}) : SortS{} [constructor{}()]
                symbol end{}(SortInt{}) : SortS{} [constructor{}()]
                alias weakExistsFinally{S}(S) : S
                    where weakExistsFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(X:SortInt{}), \top{SortS{}}()),
                    mid{}(X:SortInt{})
                ) [label{}("start")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(start{}(X:SortInt{}), \top{SortS{}}()),
                    weakExistsFinally{SortS{}}(
                        \exists{SortS{}}(
                            Z:SortInt{},
                            \and{SortS{}}(end{}(Z:SortInt{}), \top{SortS{}}())
                        )
                    )
                ) [label{}("main")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(
                        mid{}(plusInt{}(Y:SortInt{}, \dv{SortInt{}}("-1"))),
                        \top{SortS{}}()
                    ),
                    weakExistsFinally{SortS{}}(
                        \and{SortS{}}(end{}(Y:SortInt{}), \top{SortS{}}())
                    )
                ) [label{}("shift"), trusted{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "main"),
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert!(
            !result
                .leaves
                .iter()
                .any(|leaf| matches!(leaf.outcome, ProofLeafOutcome::Vacuous)),
            "{result:#?}"
        );
        assert!(
            !result.leaves.iter().any(|leaf| leaf
                .trace
                .iter()
                .any(|entry| entry.kind == TraceKind::Remainder
                    && entry.unique_id.starts_with("claim:"))),
            "the unsatisfiable remainder must be pruned, not explored: {result:#?}"
        );
        assert!(
            result
                .leaves
                .iter()
                .any(|leaf| leaf.trace.iter().any(|entry| {
                    entry.kind == TraceKind::Claim && entry.label.as_deref() == Some("shift")
                })),
            "{result:#?}"
        );
    }

    /// Reduced from regression-new set_unification (host ratchet runs 13 to 26): the trusted
    /// claim's left-hand side `SetItem(I) F'` unifies with the subject `SetItem(I) F` by binding
    /// the subject frame `F` to the claim frame `F'`. The claim's successors are the states of
    /// its right-hand side under that unifier, so the right-hand side takes the unifier's whole
    /// substitution and the successor keeps the binding of the subject's variable as a
    /// condition: the subject's variables are free in the state, and the binding is what
    /// relates the claim frame to the subject's frame. The successor is then expressed over the
    /// subject's frame, which the outer claim's destination `?_ F` covers. Dropping the binding
    /// leaves the freshened claim frame unconstrained next to the subject frame, a successor
    /// with an arbitrary frame, and refutes the outer claim.
    #[cfg(feature = "z3")]
    #[test]
    fn applies_a_subject_variable_binding_to_the_claim_successor() {
        // The claim excludes `I in F`, where the `start` step's result set is undefined.
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                sort SortS{} []
                sort SortCfg{} []
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortInt{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
                hooked-symbol setIn{}(SortInt{}, SortSet{}) : SortBool{}
                    [function{}(), total{}(), hook{}("SET.in")]
                symbol start{}(SortInt{}) : SortS{} [constructor{}()]
                symbol mid{}(SortInt{}) : SortS{} [constructor{}()]
                symbol end{}() : SortS{} [constructor{}()]
                symbol cfg{}(SortS{}, SortSet{}) : SortCfg{} [constructor{}()]
                alias weakExistsFinally{S}(S) : S
                    where weakExistsFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortCfg{}}(
                    \and{SortCfg{}}(cfg{}(start{}(I:SortInt{}), F:SortSet{}), \top{SortCfg{}}()),
                    cfg{}(mid{}(I:SortInt{}), setConcat{}(setItem{}(I:SortInt{}), F:SortSet{}))
                ) [label{}("start")]
                claim{} \implies{SortCfg{}}(
                    \and{SortCfg{}}(
                        cfg{}(start{}(I:SortInt{}), F:SortSet{}),
                        \equals{SortBool{}, SortCfg{}}(
                            setIn{}(I:SortInt{}, F:SortSet{}),
                            \dv{SortBool{}}("false")
                        )
                    ),
                    weakExistsFinally{SortCfg{}}(
                        \exists{SortCfg{}}(
                            G:SortSet{},
                            \and{SortCfg{}}(
                                cfg{}(end{}(), setConcat{}(G:SortSet{}, F:SortSet{})),
                                \top{SortCfg{}}()
                            )
                        )
                    )
                ) [label{}("main")]
                claim{} \implies{SortCfg{}}(
                    \and{SortCfg{}}(
                        cfg{}(mid{}(J:SortInt{}), setConcat{}(setItem{}(J:SortInt{}), H:SortSet{})),
                        \top{SortCfg{}}()
                    ),
                    weakExistsFinally{SortCfg{}}(
                        \exists{SortCfg{}}(
                            G:SortSet{},
                            \and{SortCfg{}}(
                                cfg{}(
                                    end{}(),
                                    setConcat{}(
                                        setItem{}(J:SortInt{}),
                                        setConcat{}(G:SortSet{}, H:SortSet{})
                                    )
                                ),
                                \top{SortCfg{}}()
                            )
                        )
                    )
                ) [label{}("finish"), trusted{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        for leaf in &result.leaves {
            assert!(
                leaf.pattern
                    .term
                    .attributes()
                    .variables
                    .iter()
                    .all(|variable| !variable.name.starts_with("H!")),
                "the claim successor must be expressed over the subject frame F, not the claim frame H: {leaf:#?}"
            );
        }
    }

    #[cfg(feature = "z3")]
    #[test]
    fn proves_a_destination_covered_by_complementary_branches() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                alias weakExistsFinally{S}(S) : S
                    where weakExistsFinally{S}(@X:S) := @X:S []
                claim{} \implies{SortInt{}}(
                    \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}()),
                    weakExistsFinally{SortInt{}}(
                        \or{SortInt{}}(
                            \and{SortInt{}}(
                                X:SortInt{},
                                \equals{SortInt{}, SortInt{}}(
                                    X:SortInt{},
                                    \dv{SortInt{}}("0")
                                )
                            ),
                            \and{SortInt{}}(
                                X:SortInt{},
                                \not{SortInt{}}(
                                    \equals{SortInt{}, SortInt{}}(
                                        X:SortInt{},
                                        \dv{SortInt{}}("0")
                                    )
                                )
                            )
                        )
                    )
                ) [label{}("complementary")]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven);
        assert_eq!(result.explored_states, 1);
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                outcome: ProofLeafOutcome::Proven(_),
                ..
            }]
        ));
    }

    #[cfg(feature = "z3")]
    #[test]
    fn closes_the_remainder_after_exhaustive_constructor_case_analysis() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                sort SortT{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
                symbol total{}(SortS{}) : SortT{} [constructor{}()]
                symbol end{}() : SortT{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \or{SortS{}}(
                    a{}(), b{}(), c{}(), \bottom{SortS{}}()
                ) [constructor{}()]
                axiom{} \rewrites{SortT{}}(
                    \and{SortT{}}(total{}(a{}()), \top{SortT{}}()),
                    end{}()
                ) [label{}("a")]
                axiom{} \rewrites{SortT{}}(
                    \and{SortT{}}(total{}(b{}()), \top{SortT{}}()),
                    end{}()
                ) [label{}("b")]
                axiom{} \rewrites{SortT{}}(
                    \and{SortT{}}(total{}(c{}()), \top{SortT{}}()),
                    end{}()
                ) [label{}("c")]
                claim{} \implies{SortT{}}(
                    \and{SortT{}}(total{}(X:SortS{}), \top{SortT{}}()),
                    weakAlwaysFinally{SortT{}}(end{}())
                ) [label{}("total")]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert_eq!(result.explored_states, 4);
        assert_eq!(result.unexplored_states, 0);
    }

    #[test]
    fn simplifies_function_patterns_while_applying_claims() {
        let definition = definition(
            r#"
            symbol start{}(SortS{}) : SortS{} [constructor{}()]
            symbol state{}(SortS{}, SortS{}) : SortS{} [constructor{}()]
            symbol identity{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    identity{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("identity"), simplification{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(start{}(X:SortS{}), \top{SortS{}}()),
                state{}(X:SortS{}, X:SortS{})
            ) [label{}("start")]
            "#,
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(start{}(a{}()), \top{SortS{}}()),
                weakAlwaysFinally{SortS{}}(c{}())
            ) [label{}("main")]
            claim{} \implies{SortS{}}(
                \and{SortS{}}(
                    state{}(identity{}(N:SortS{}), N:SortS{}),
                    \top{SortS{}}()
                ),
                weakAlwaysFinally{SortS{}}(c{}())
            ) [label{}("circularity"), trusted{}()]
            "#,
        );

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "main"),
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert_eq!(result.explored_states, 3);
        assert_eq!(result.unexplored_states, 0);
    }

    #[test]
    fn claim_requires_defining_an_unbound_variable_is_a_substitution() {
        let definition = claim_requires_definition();
        let x = Term::variable(crate::term::Variable::new(
            "X",
            crate::term::Sort::simple("SortInt"),
        ));
        let subject = Pattern {
            term: term(&definition, "middle{}(X:SortInt{})"),
            constraints: Vec::new(),
        };
        let mut fresh = crate::fresh::FreshCounter::default();

        let ClaimApplication::Applied {
            patterns,
            remainder: None,
        } = apply_claim(
            &definition,
            claim_with_label(&definition, "defines-z"),
            &subject,
            ProofOptions::default(),
            &NoSolver,
            &mut fresh,
        )
        .expect("no stop is armed")
        else {
            panic!("the defining requires equality should instantiate the claim");
        };
        let [successor] = patterns.as_slice() else {
            panic!("expected one claim successor, found {patterns:?}");
        };
        assert_eq!(successor.term, term(&definition, "end{}(X:SortInt{})"));
        assert!(successor.constraints.is_empty());
        assert_eq!(
            successor.term.attributes().variables.to_btree_set(),
            BTreeSet::from([match x.kind() {
                TermKind::Variable(variable) => variable.clone(),
                _ => unreachable!("the test term is a variable"),
            }])
        );
    }

    #[test]
    fn claim_with_undecidable_requires_narrows() {
        let definition = claim_requires_definition();
        let subject = Pattern {
            term: term(&definition, "middle{}(X:SortInt{})"),
            constraints: Vec::new(),
        };
        let expected = crate::rule::Predicate::Equals(
            term(&definition, "opaque{}(X:SortInt{})"),
            term(&definition, r#"\dv{SortInt{}}("0")"#),
        );
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };

        for solver in [&solver as &dyn SmtSolver, &NoSolver as &dyn SmtSolver] {
            let mut fresh = crate::fresh::FreshCounter::default();
            let ClaimApplication::Applied {
                patterns,
                remainder: Some(remainder),
            } = apply_claim(
                &definition,
                claim_with_label(&definition, "guarded"),
                &subject,
                ProofOptions::default(),
                solver,
                &mut fresh,
            )
            .expect("no stop is armed")
            else {
                panic!("an undecidable requires should split the covered sub-case");
            };
            let [successor] = patterns.as_slice() else {
                panic!("expected one claim successor, found {patterns:?}");
            };
            assert_eq!(successor.term, term(&definition, "end{}(X:SortInt{})"));
            assert_eq!(successor.constraints, vec![expected.clone()]);
            assert_eq!(remainder.pattern.term, subject.term);
            assert_eq!(
                remainder.pattern.constraints,
                vec![crate::rule::Predicate::Not(Arc::new(expected.clone()))]
            );
        }
    }

    #[test]
    fn solver_unknown_on_claim_requires_stays_indeterminate() {
        let definition = claim_requires_definition();
        let subject = Pattern {
            term: term(&definition, "middle{}(X:SortInt{})"),
            constraints: Vec::new(),
        };
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Unknown("timeout".into())),
        };
        let mut fresh = crate::fresh::FreshCounter::default();

        assert!(matches!(
            apply_claim(
                &definition,
                claim_with_label(&definition, "guarded"),
                &subject,
                ProofOptions::default(),
                &solver,
                &mut fresh,
            ).expect("no stop is armed"),
            ClaimApplication::Indeterminate(ClaimIndeterminateReason::Smt(
                SmtError::Unknown(reason)
            )) if reason == "timeout"
        ));
    }

    #[test]
    fn proves_a_claim_whose_existential_is_defined_by_an_obligation() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}() : SortState{} [constructor{}()]
                symbol done{}(SortInt{}) : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(), \top{SortState{}}()),
                    done{}(\dv{SortInt{}}("5"))
                ) [label{}("step")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(
                        \exists{SortState{}}(
                            C:SortInt{},
                            \and{SortState{}}(
                                done{}(\dv{SortInt{}}("5")),
                                \equals{SortInt{}, SortState{}}(
                                    C:SortInt{},
                                    \dv{SortInt{}}("5")
                                )
                            )
                        )
                    )
                ) [label{}("existential-obligation")]
            endmodule []"#,
        )
        .expect("existential claim should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("existential claim should internalize");

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert_eq!(result.explored_states, 2);
        assert_eq!(result.unexplored_states, 0);
    }

    /// `done(7)` refutes `∃N. done(N) ∧ N = 8`: the match binds `N := 7` and the obligation
    /// `7 = 8` is false, so no part of the state lies in the destination. The refutation's
    /// condition holds that binding and no predicate; the whole state must stay the leaf, never
    /// the complement of that condition (which is bottom and would read as a vacuous branch).
    #[test]
    fn a_refuted_destination_condition_leaves_the_whole_state_stuck() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}() : SortState{} [constructor{}()]
                symbol done{}(SortInt{}) : SortState{} [constructor{}()]
                symbol held{}(SortInt{}) : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(), \top{SortState{}}()),
                    done{}(\dv{SortInt{}}("7"))
                ) [label{}("step")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(
                        \exists{SortState{}}(
                            N:SortInt{},
                            \and{SortState{}}(
                                done{}(N:SortInt{}),
                                \equals{SortInt{}, SortState{}}(
                                    N:SortInt{},
                                    \dv{SortInt{}}("8")
                                )
                            )
                        )
                    )
                ) [label{}("after-a-step")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(held{}(\dv{SortInt{}}("7")), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(
                        \exists{SortState{}}(
                            N:SortInt{},
                            \and{SortState{}}(
                                held{}(N:SortInt{}),
                                \equals{SortInt{}, SortState{}}(
                                    N:SortInt{},
                                    \dv{SortInt{}}("8")
                                )
                            )
                        )
                    )
                ) [label{}("at-the-start")]
            endmodule []"#,
        )
        .expect("refuted destination claims should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("refuted destination claims should internalize");
        let stuck_state = Pattern {
            term: term(&definition, r#"done{}(\dv{SortInt{}}("7"))"#),
            constraints: Vec::new(),
        };

        let claim = claim_with_label(&definition, "after-a-step");
        let refutation = check_disjunctive_implication_with_existentials(
            &definition,
            &stuck_state,
            &claim.rhs,
            &claim.existentials,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("no stop is armed")
        .expect("the destination check should run");
        let Coverage::ConditionRefuted { report, .. } = &refutation else {
            panic!("a refutation reports the match it refuted: {refutation:#?}");
        };
        let condition = report.condition();
        assert!(condition.predicates.is_empty(), "{refutation:#?}");
        assert!(
            !condition.substitution.is_empty() || !condition.witnesses.is_empty(),
            "{refutation:#?}"
        );

        // Each claim's left-hand side matches only its own states, so neither claim can serve
        // as a circularity for the other.
        let held_state = Pattern {
            term: term(&definition, r#"held{}(\dv{SortInt{}}("7"))"#),
            constraints: Vec::new(),
        };
        for (label, depth, stuck_state) in [
            ("after-a-step", 1, &stuck_state),
            ("at-the-start", 0, &held_state),
        ] {
            for allow_vacuous in [false, true] {
                let options = ProofOptions {
                    allow_vacuous,
                    ..ProofOptions::default()
                };
                let result = prove_claim(
                    &definition,
                    claim_with_label(&definition, label),
                    options,
                    &NoSolver,
                )
                .expect("claim should execute");

                assert_eq!(
                    result.status,
                    ProofStatus::Disproved,
                    "{label}: {result:#?}"
                );
                let [leaf] = result.leaves.as_slice() else {
                    panic!("{label}: expected one leaf, found {result:#?}");
                };
                assert_eq!(
                    leaf.outcome,
                    ProofLeafOutcome::Stuck,
                    "{label}: {result:#?}"
                );
                assert_eq!(leaf.depth, depth, "{label}: {result:#?}");
                assert_eq!(&leaf.pattern, stuck_state, "{label}: {result:#?}");
            }
        }
    }

    /// Refutes an obligation that is a single equation, answers every other obligation as
    /// contingent, and every satisfiability query as `Sat`. For the claim of
    /// [`a_refuted_binding_of_a_variable_state_leaves_the_whole_state_uncovered`] the only
    /// equation obligation is the destination's `0 = X` under `X >Int 0`, which is refuted: no
    /// positive integer is `0`, and the state `X >Int 0` has instances.
    struct RefutesEquationSolver;

    impl SmtSolver for RefutesEquationSolver {
        fn is_sat(
            &self,
            _predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(match checked {
                [crate::rule::Predicate::Equals(..)] => Validity::Refuted,
                _ => Validity::Contingent,
            }))
        }
    }

    fn variable_state_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                claim{} \implies{SortInt{}}(
                    \and{SortInt{}}(
                        X:SortInt{},
                        \equals{SortBool{}, SortInt{}}(
                            gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")
                        )
                    ),
                    weakAlwaysFinally{SortInt{}}(\dv{SortInt{}}("0"))
                ) [label{}("positive-reaches-zero")]
            endmodule []"#,
        )
        .expect("variable state definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("variable state definition should internalize")
    }

    /// `X ∧ X >Int 0 ⇒ ◇ 0` is false in a definition without rules: every instance is a
    /// positive integer, none is `0`, and none rewrites. The destination match leaves the
    /// obligation `0 = X`, which the state's constraint refutes, so no instance is covered and
    /// the uncovered part is the whole state, `X ∧ X >Int 0 ∧ ¬(0 = X)`. That equation binds the
    /// state's own variable; the uncovered part is the complement of every obligation the
    /// covered instances satisfy, the binding included. Dropping it from the complement would
    /// leave `¬⊤ = ⊥`, an empty remainder that vacuity closes although no instance reached `0`.
    fn assert_a_refuted_binding_leaves_the_whole_state_uncovered(solver: &dyn SmtSolver) {
        let definition = variable_state_definition();
        let claim = claim_with_label(&definition, "positive-reaches-zero");
        let variable = term(&definition, "X:SortInt{}");
        for allow_vacuous in [true, false] {
            let options = ProofOptions {
                allow_vacuous,
                ..ProofOptions::default()
            };
            let result =
                prove_claim(&definition, claim, options, solver).expect("claim should execute");
            let label = format!("allow_vacuous {allow_vacuous}");

            assert_ne!(result.status, ProofStatus::Proven, "{label}: {result:#?}");
            assert!(
                !result.leaves.iter().any(|leaf| matches!(
                    leaf.outcome,
                    ProofLeafOutcome::Proven(_) | ProofLeafOutcome::Vacuous
                )),
                "{label}: {result:#?}"
            );
            let [leaf] = result.leaves.as_slice() else {
                panic!("{label}: expected one leaf, found {result:#?}");
            };
            assert_eq!(
                leaf.outcome,
                ProofLeafOutcome::Stuck,
                "{label}: {result:#?}"
            );
            assert_eq!(leaf.pattern.term, variable, "{label}: {result:#?}");
            assert!(
                !leaf
                    .pattern
                    .constraints
                    .contains(&crate::rule::Predicate::False),
                "{label}: {result:#?}"
            );
        }
    }

    #[test]
    fn a_refuted_binding_of_a_variable_state_leaves_the_whole_state_uncovered() {
        assert_a_refuted_binding_leaves_the_whole_state_uncovered(&RefutesEquationSolver);
    }

    #[test]
    #[cfg(feature = "z3")]
    fn a_refuted_binding_of_a_variable_state_leaves_the_whole_state_uncovered_under_z3() {
        let definition = variable_state_definition();
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        assert_a_refuted_binding_leaves_the_whole_state_uncovered(&solver);
    }

    #[test]
    #[cfg(feature = "z3")]
    fn checks_implication_before_classifying_a_rewrite_remainder_as_stuck() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                symbol b{}() : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        start{}(X:SortInt{}),
                        \equals{SortInt{}, SortState{}}(
                            X:SortInt{},
                            \dv{SortInt{}}("0")
                        )
                    ),
                    b{}()
                ) [label{}("guarded")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(
                        \or{SortState{}}(
                            b{}(),
                            \and{SortState{}}(
                                start{}(X:SortInt{}),
                                \not{SortState{}}(
                                    \equals{SortInt{}, SortState{}}(
                                        X:SortInt{},
                                        \dv{SortInt{}}("0")
                                    )
                                )
                            )
                        )
                    )
                ) [label{}("remainder-covered")]
            endmodule []"#,
        )
        .expect("remainder implication probe should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("remainder implication probe should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "remainder-covered"),
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert!(
            result
                .leaves
                .iter()
                .all(|leaf| matches!(leaf.outcome, ProofLeafOutcome::Proven(_))),
            "{result:#?}"
        );
    }

    /// A destination obligation that holds on part of the state splits it: the uncovered part
    /// continues and, having no successor, is a stuck leaf (disproved) carrying the failing
    /// condition. An unknown solver answer establishes no part, so the leaf stays indeterminate.
    #[test]
    fn a_contingent_destination_splits_the_state_and_an_unknown_one_does_not() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                symbol other{}() : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(other{}(), \top{SortState{}}()),
                    other{}()
                ) [label{}("unrelated")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(
                        \and{SortState{}}(
                            start{}(X:SortInt{}),
                            \equals{SortInt{}, SortState{}}(
                                X:SortInt{},
                                \dv{SortInt{}}("0")
                            )
                        )
                    )
                ) [label{}("contingent")]
            endmodule []"#,
        )
        .expect("contingent destination probe should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("contingent destination probe should internalize");
        let claim = claim_with_label(&definition, "contingent");
        let covered = crate::rule::Predicate::Equals(
            term(&definition, "X:SortInt{}"),
            term(&definition, r#"\dv{SortInt{}}("0")"#),
        );

        let contingent = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };
        let result = prove_claim(&definition, claim, ProofOptions::default(), &contingent)
            .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Disproved, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert_eq!(leaf.outcome, ProofLeafOutcome::Stuck, "{result:#?}");
        assert!(
            leaf.pattern
                .constraints
                .contains(&crate::rule::Predicate::Not(Arc::new(covered))),
            "{result:#?}"
        );

        let unknown = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Unknown("timeout".into())),
        };
        let result = prove_claim(&definition, claim, ProofOptions::default(), &unknown)
            .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert_eq!(
            leaf.outcome,
            ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication),
            "{result:#?}"
        );
    }

    /// A destination reached through a match remainder (`start(X)` against `start(0)`) is
    /// classified like any other obligation. A contingent one closes the covered part and hands
    /// the rest to the rewrite step, whatever the stuck check says: here the rest takes the rule
    /// to b(), and its certified terminal leaf is at depth 1.
    /// An undecided one leaves the state indeterminate instead of a stuck complement that is not
    /// shown non-empty.
    #[test]
    fn a_match_remainder_obligation_is_classified_like_any_other() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                symbol idle{}(SortInt{}) : SortState{} [constructor{}()]
                symbol b{}() : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    b{}()
                ) [label{}("step")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(start{}(\dv{SortInt{}}("0")))
                ) [label{}("rewritable")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(idle{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(idle{}(\dv{SortInt{}}("0")))
                ) [label{}("terminal")]
            endmodule []"#,
        )
        .expect("remainder destination probe should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("remainder destination probe should internalize");
        // The remainder obligation is the destination's value equal to the state's.
        let covered = crate::rule::Predicate::Equals(
            term(&definition, r#"\dv{SortInt{}}("0")"#),
            term(&definition, "X:SortInt{}"),
        );

        let contingent = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "rewritable"),
            ProofOptions {
                ..ProofOptions::default()
            },
            &contingent,
        )
        .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Disproved, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert_eq!(leaf.outcome, ProofLeafOutcome::Stuck, "{result:#?}");
        assert_eq!(leaf.depth, 1, "{result:#?}");
        assert_eq!(leaf.pattern.term, term(&definition, "b{}()"), "{result:#?}");
        assert!(
            leaf.pattern
                .constraints
                .contains(&crate::rule::Predicate::Not(Arc::new(covered.clone()))),
            "{result:#?}"
        );

        let unknown = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Unknown("timeout".into())),
        };
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "terminal"),
            ProofOptions::default(),
            &unknown,
        )
        .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert_eq!(
            leaf.outcome,
            ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication),
            "{result:#?}"
        );
    }

    /// The proof an undecided destination gives up. The destination `start(0)` matches the
    /// left-hand side `start(X)` with the obligation `X = 0`, which the solver leaves undecided;
    /// the only rule takes every `start(X)` to `start(0)`, where the destination recurs and is
    /// decided without the solver. Continuing past `start(X)` would prove the claim at depth 1;
    /// the branch ends at `start(X)` instead, indeterminate, because a destination met and not
    /// decided ends its branch whatever a later state would decide.
    #[test]
    fn an_undecided_destination_ends_its_branch_although_it_recurs_decided() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    start{}(\dv{SortInt{}}("0"))
                ) [label{}("reset")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(start{}(\dv{SortInt{}}("0")))
                ) [label{}("recurrent")]
            endmodule []"#,
        )
        .expect("recurrent destination probe should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("recurrent destination probe should internalize");
        let claim = claim_with_label(&definition, "recurrent");
        let unknown = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Unknown("timeout".into())),
        };
        let check = |state: &str| {
            check_disjunctive_implication_with_existentials(
                &definition,
                &Pattern {
                    term: term(&definition, state),
                    constraints: Vec::new(),
                },
                &claim.rhs,
                &claim.existentials,
                SimplificationOptions::default(),
                &unknown,
            )
            .expect("no stop is armed")
            .expect("the destination check should run")
        };
        // Undecided at the first match, decided at the recurrence.
        assert_eq!(check("start{}(X:SortInt{})"), Coverage::Undecided);
        assert!(
            matches!(
                check(r#"start{}(\dv{SortInt{}}("0"))"#),
                Coverage::Covered(_)
            ),
            "the recurrence should be decided"
        );

        let result = prove_claim(
            &definition,
            claim,
            ProofOptions {
                max_depth: 8,
                ..ProofOptions::default()
            },
            &unknown,
        )
        .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert_eq!(
            leaf.outcome,
            ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication),
            "{result:#?}"
        );
        assert_eq!(leaf.depth, 0, "{result:#?}");
        assert_eq!(
            leaf.pattern.term,
            term(&definition, "start{}(X:SortInt{})"),
            "{result:#?}"
        );
    }

    /// A destination on a cycle that stays undecided ends the search at its first match, the
    /// state where the check was lost, instead of at the depth bound: `run(X)` steps to itself
    /// forever and matches the destination `run(0)` with the undecided obligation `X = 0` at
    /// every step, and the claim's own left-hand side `start(X)` never applies there as a
    /// circularity.
    #[test]
    fn an_undecided_destination_on_a_cycle_ends_at_its_first_match() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                symbol run{}(SortInt{}) : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    run{}(X:SortInt{})
                ) [label{}("enter")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(run{}(X:SortInt{}), \top{SortState{}}()),
                    run{}(X:SortInt{})
                ) [label{}("spin")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(run{}(\dv{SortInt{}}("0")))
                ) [label{}("cyclic")]
            endmodule []"#,
        )
        .expect("cyclic destination probe should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("cyclic destination probe should internalize");
        let unknown = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Unknown("timeout".into())),
        };
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "cyclic"),
            ProofOptions {
                max_depth: 6,
                ..ProofOptions::default()
            },
            &unknown,
        )
        .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert_eq!(
            leaf.outcome,
            ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Implication),
            "{result:#?}"
        );
        assert_eq!(leaf.depth, 1, "{result:#?}");
        assert_eq!(
            leaf.pattern.term,
            term(&definition, "run{}(X:SortInt{})"),
            "{result:#?}"
        );
    }

    /// A disjunctive destination whose consequents together cover only part of the state splits
    /// it the same way. The part where `X = 0` is already at the second consequent and closes; the
    /// rest takes the `X =/= 0` rule to `b()`. Rewriting the whole state instead would send the
    /// `X = 0` part to the stuck `c()`, although the claim holds.
    #[test]
    #[cfg(feature = "z3")]
    fn a_contingent_disjunctive_destination_closes_the_covered_part() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                symbol start{}(SortInt{}) : SortState{} [constructor{}()]
                symbol b{}() : SortState{} [constructor{}()]
                symbol c{}() : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        start{}(X:SortInt{}),
                        \not{SortState{}}(
                            \equals{SortInt{}, SortState{}}(
                                X:SortInt{},
                                \dv{SortInt{}}("0")
                            )
                        )
                    ),
                    b{}()
                ) [label{}("nonzero")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        start{}(X:SortInt{}),
                        \equals{SortInt{}, SortState{}}(
                            X:SortInt{},
                            \dv{SortInt{}}("0")
                        )
                    ),
                    c{}()
                ) [label{}("zero")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                    weakAlwaysFinally{SortState{}}(
                        \or{SortState{}}(
                            b{}(),
                            \and{SortState{}}(
                                start{}(X:SortInt{}),
                                \equals{SortInt{}, SortState{}}(
                                    X:SortInt{},
                                    \dv{SortInt{}}("0")
                                )
                            )
                        )
                    )
                ) [label{}("disjunctive-contingent")]
            endmodule []"#,
        )
        .expect("disjunctive contingent destination probe should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("disjunctive contingent destination probe should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "disjunctive-contingent"),
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert!(
            result
                .leaves
                .iter()
                .all(|leaf| matches!(leaf.outcome, ProofLeafOutcome::Proven(_))),
            "{result:#?}"
        );
    }

    const NON_TERMINATING_SIMPLIFIER: &str = r#"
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
    "#;

    #[test]
    fn rewrite_budget_exhaustion_is_not_a_proof_simplification_error() {
        let rules = format!(
            r#"
            {NON_TERMINATING_SIMPLIFIER}
            axiom{{}} \rewrites{{SortS{{}}}}(
                \and{{SortS{{}}}}(
                    a{{}}(),
                    \equals{{SortS{{}}, SortS{{}}}}(
                        expand{{}}(a{{}}()),
                        a{{}}()
                    )
                ),
                b{{}}()
            ) [label{{}}("conditional")]
            "#
        );
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "c", false);
        let definition = definition(&rules, &claims);

        let (result, diagnostics) = diagnostic::collect(|| {
            prove_claim(
                &definition,
                &definition.reachability_claims()[0],
                ProofOptions {
                    max_simplification_iterations: 1,
                    ..ProofOptions::default()
                },
                &NoSolver,
            )
        });
        let result = result.expect("budget exhaustion should remain a proof outcome");

        assert!(
            result.leaves.iter().all(|leaf| !matches!(
                leaf.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
                    SimplificationError::IterationLimit { .. }
                        | SimplificationError::PredicateIterationLimit { .. }
                ))
            )),
            "{result:#?}"
        );
        assert!(diagnostics.iter().any(|diagnostic| matches!(
            diagnostic,
            BackendDiagnostic::SimplificationBudgetExhausted {
                limit: 1,
                subject: BudgetSubject::Predicates,
            }
        )));
    }

    #[test]
    fn claim_requires_simplification_failure_keeps_its_identity() {
        let claims = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(
                    a{}(),
                    \equals{SortS{}, SortS{}}(
                        expand{}(a{}()),
                        a{}()
                    )
                ),
                weakAlwaysFinally{SortS{}}(c{}())
            ) [label{}("conditional-claim")]
        "#;
        let definition = definition(NON_TERMINATING_SIMPLIFIER, claims);
        let subject = Pattern {
            term: term(&definition, "a{}()"),
            constraints: Vec::new(),
        };
        let mut fresh = crate::fresh::FreshCounter::default();

        let result = apply_claim(
            &definition,
            &definition.reachability_claims()[0],
            &subject,
            ProofOptions {
                max_simplification_iterations: 1,
                ..ProofOptions::default()
            },
            &NoSolver,
            &mut fresh,
        )
        .expect("no stop is armed");

        assert!(matches!(
            result,
            ClaimApplication::Indeterminate(ClaimIndeterminateReason::Simplification(
                SimplificationError::IterationLimit { .. }
                    | SimplificationError::PredicateIterationLimit { .. }
            ))
        ));
    }

    /// A simplification failure while a lower priority group rewrites the remainder of a
    /// productive group is the same failure as one in the first group: the remainder's leaf
    /// reports the simplification error, not a rewrite indeterminacy.
    #[test]
    fn lower_group_simplification_failure_on_the_remainder_keeps_its_identity() {
        let rules = r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            sort SortIOInt{} []
            symbol opaque{}() : SortBool{} [function{}(), total{}(), no-evaluators{}()]
            symbol isIOInt{}(SortIOInt{}) : SortBool{}
                [function{}(), total{}(), no-evaluators{}()]
            hooked-symbol getc{}(SortInt{}) : SortIOInt{}
                [function{}(), total{}(), hook{}("IO.getc")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    a{}(),
                    \equals{SortBool{}, SortS{}}(opaque{}(), \dv{SortBool{}}("true"))
                ),
                c{}()
            ) [label{}("first"), priority{}("10")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    a{}(),
                    \equals{SortBool{}, SortS{}}(
                        isIOInt{}(getc{}(\dv{SortInt{}}("0"))),
                        \dv{SortBool{}}("true")
                    )
                ),
                b{}()
            ) [label{}("lower-error"), priority{}("50")]
        "#;
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "c", false);
        let definition = definition(rules, &claims);
        // The first group's condition is undecided and its remainder satisfiable, so the step
        // branches to the destination and hands the remainder to the lower group, whose
        // condition needs a hook that has no console to read.
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &solver,
        )
        .expect("the proof should run");

        assert!(
            result.leaves.iter().any(|leaf| matches!(
                &leaf.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Simplification(
                    SimplificationError::UnsupportedHook { hook, .. }
                )) if hook == "IO.getc"
            )),
            "{result:#?}"
        );
        assert!(
            result.leaves.iter().all(|leaf| !matches!(
                leaf.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(_))
            )),
            "{result:#?}"
        );
    }

    #[cfg(feature = "z3")]
    #[test]
    fn proves_map_construction_under_antecedent_definedness() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortKey{} []
                sort SortValue{} [hasDomainValues{}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortState{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol start{}(SortKey{}, SortMap{}) : SortState{} [constructor{}()]
                symbol done{}(SortMap{}) : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        start{}(KEY:SortKey{}, MAP:SortMap{}),
                        \top{SortState{}}()
                    ),
                    done{}(
                        mapConcat{}(
                            mapItem{}(KEY:SortKey{}, \dv{SortValue{}}("new")),
                            MAP:SortMap{}
                        )
                    )
                ) [label{}("insert")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(
                        start{}(
                            X:SortKey{},
                            mapConcat{}(
                                mapItem{}(Y:SortKey{}, \dv{SortValue{}}("old")),
                                REST:SortMap{}
                            )
                        ),
                        \top{SortState{}}()
                    ),
                    weakAlwaysFinally{SortState{}}(
                        done{}(
                            mapConcat{}(
                                mapItem{}(X:SortKey{}, \dv{SortValue{}}("new")),
                                mapConcat{}(
                                    mapItem{}(Y:SortKey{}, \dv{SortValue{}}("old")),
                                    REST:SortMap{}
                                )
                            )
                        )
                    )
                ) [label{}("map-definedness")]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        // The step's result `X |-> "new" Y |-> "old" REST` is undefined where `X` is a key of the
        // antecedent's map: the claim fails there, and holds on every other instance.
        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Failed, "{result:#?}");
        assert!(
            result.leaves.iter().all(|leaf| matches!(
                leaf.outcome,
                ProofLeafOutcome::Proven(_) | ProofLeafOutcome::Trivial
            )),
            "{result:#?}"
        );

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions {
                allow_vacuous: true,
                ..ProofOptions::default()
            },
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven);
        assert_eq!(result.unexplored_states, 0);
    }

    const A_TO_B: &str = r#"
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(a{}(), \top{SortS{}}()),
            \and{SortS{}}(b{}(), \top{SortS{}}())
        ) [label{}("a-to-b")]
    "#;

    #[test]
    fn unselected_claims_are_not_circularities() {
        let definition = definition(
            r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                b{}()
            ) [label{}("a-to-b")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(b{}(), \top{SortS{}}()),
                c{}()
            ) [label{}("b-to-c")]
            symbol d{}() : SortS{} [constructor{}()]
            "#,
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                weakAlwaysFinally{SortS{}}(d{}())
            ) [label{}("ca")]
            claim{} \implies{SortS{}}(
                \and{SortS{}}(b{}(), \top{SortS{}}()),
                weakAlwaysFinally{SortS{}}(d{}())
            ) [label{}("cb")]
            "#,
        );

        let isolated = [claim_with_label(&definition, "ca")];
        let result = super::prove_claim(
            &definition,
            claim_with_label(&definition, "ca"),
            &isolated,
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Disproved, "{result:#?}");
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                pattern: Pattern { term: stuck, .. },
                outcome: ProofLeafOutcome::Stuck,
                ..
            }] if stuck == &term(&definition, "c{}()")
        ));

        let circularities = definition.reachability_claims().iter().collect::<Vec<_>>();
        let batch = super::prove_claim(
            &definition,
            claim_with_label(&definition, "ca"),
            &circularities,
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("batch claim should execute");
        assert_eq!(batch.status, ProofStatus::Proven, "{batch:#?}");
        assert!(batch.leaves[0].trace.iter().any(|entry| {
            entry.kind == TraceKind::Claim && entry.label.as_deref() == Some("cb")
        }));
    }

    const A_TO_B_AND_C: &str = r#"
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(a{}(), \top{SortS{}}()),
            \and{SortS{}}(b{}(), \top{SortS{}}())
        ) [label{}("a-to-b")]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(a{}(), \top{SortS{}}()),
            \and{SortS{}}(c{}(), \top{SortS{}}())
        ) [label{}("a-to-c")]
    "#;

    const START_CASE_SPLIT: &str = r#"
        symbol start{}(SortS{}) : SortS{} [constructor{}()]
        symbol good{}() : SortS{} [constructor{}()]
        symbol bad{}() : SortS{} [constructor{}()]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(
                start{}(X:SortS{}),
                \equals{SortS{}, SortS{}}(X:SortS{}, a{}())
            ),
            good{}()
        ) [label{}("start-to-good")]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(
                start{}(X:SortS{}),
                \not{SortS{}}(
                    \equals{SortS{}, SortS{}}(X:SortS{}, a{}())
                )
            ),
            bad{}()
        ) [label{}("start-to-bad")]
    "#;

    fn start_claim(mode: ReachabilityMode, destination: &str) -> String {
        let modality = match mode {
            ReachabilityMode::OnePath => "weakExistsFinally",
            ReachabilityMode::AllPath => "weakAlwaysFinally",
        };
        format!(
            r#"claim{{}} \implies{{SortS{{}}}}(
                \and{{SortS{{}}}}(start{{}}(X:SortS{{}}), \top{{SortS{{}}}}()),
                {modality}{{SortS{{}}}}(
                    \and{{SortS{{}}}}({destination}{{}}(), \top{{SortS{{}}}}())
                )
            ) [label{{}}("case-split-{destination}")]"#
        )
    }

    #[test]
    fn one_path_case_split_must_close_every_branch() {
        let claims = [
            start_claim(ReachabilityMode::OnePath, "good"),
            start_claim(ReachabilityMode::AllPath, "good"),
        ]
        .join("\n");
        let definition = definition(START_CASE_SPLIT, &claims);
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };

        for claim in definition.reachability_claims() {
            let result = prove_claim(
                &definition,
                claim,
                ProofOptions {
                    max_counterexamples: 2,
                    ..ProofOptions::default()
                },
                &solver,
            )
            .expect("case-split claim should execute");

            // `bad()` under `¬(X = a())` is not certified: the sort of `X` and the constructor
            // `a()` have no SMT translation, so its non-emptiness is only satisfiable modulo
            // abstraction (and the one-path trace may have dropped an alternative).
            assert_eq!(result.status, ProofStatus::Failed, "{result:#?}");
            assert!(result.leaves.iter().any(|leaf| {
                leaf.outcome == ProofLeafOutcome::Stuck
                    && leaf.pattern.term == term(&definition, "bad{}()")
            }));
        }
    }

    #[test]
    fn one_path_applies_overlapping_rules_sequentially() {
        let claims = [
            modal_claim(ReachabilityMode::OnePath, "a", "b", false),
            modal_claim(ReachabilityMode::OnePath, "a", "c", false),
        ]
        .join("\n");
        let definition = definition(A_TO_B_AND_C, &claims);

        // Overlapping equal-priority rules are applied in declaration order, each to the
        // remainder of the previous one; a-to-b consumes the concrete subject, so a-to-c is
        // never applied.
        let first = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-b"),
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("first overlapping claim should execute");
        assert_eq!(first.status, ProofStatus::Proven, "{first:#?}");
        assert_eq!(first.explored_states, 2);
        assert!(matches!(
            first.leaves.as_slice(),
            [ProofLeaf { trace, .. }]
                if matches!(trace.as_slice(), [TraceEntry {
                    kind: TraceKind::Rewrite,
                    label: Some(label),
                    ..
                }] if label == "a-to-b")
        ));

        let second = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-c"),
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("second overlapping claim should execute");
        // The claim is true (a-to-c reaches `c`), so the stuck `b` the sequential step reaches
        // fails the proof without disproving the claim.
        assert_eq!(second.status, ProofStatus::Failed, "{second:#?}");
        assert!(second.leaves.iter().all(|leaf| {
            leaf.trace
                .iter()
                .all(|entry| entry.label.as_deref() != Some("a-to-c"))
        }));
    }

    #[test]
    fn one_path_counterexample_limit_applies() {
        let rules = r#"
            symbol d{}() : SortS{} [constructor{}()]
            symbol e{}() : SortS{} [constructor{}()]
            symbol start{}(SortS{}) : SortS{} [constructor{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    start{}(X:SortS{}),
                    \equals{SortS{}, SortS{}}(X:SortS{}, a{}())
                ),
                b{}()
            ) [label{}("start-a")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    start{}(X:SortS{}),
                    \equals{SortS{}, SortS{}}(X:SortS{}, b{}())
                ),
                c{}()
            ) [label{}("start-b")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    start{}(X:SortS{}),
                    \and{SortS{}}(
                        \not{SortS{}}(
                            \equals{SortS{}, SortS{}}(X:SortS{}, a{}())
                        ),
                        \not{SortS{}}(
                            \equals{SortS{}, SortS{}}(X:SortS{}, b{}())
                        )
                    )
                ),
                d{}()
            ) [label{}("start-other")]
        "#;
        let claims = start_claim(ReachabilityMode::OnePath, "e");
        let definition = definition(rules, &claims);
        let solver = FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        };

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions {
                max_counterexamples: 2,
                ..ProofOptions::default()
            },
            &solver,
        )
        .expect("counterexample-limited claim should execute");

        // The three stuck leaves, none certified, are at depth 1, the horizon of two leaves that
        // are not proven: every state at that depth is explored, and the two leaves reported are
        // the first two in the canonical order.
        assert_eq!(result.status, ProofStatus::Failed, "{result:#?}");
        assert_eq!(
            result
                .leaves
                .iter()
                .map(|leaf| (leaf.outcome.clone(), leaf.pattern.term.clone()))
                .collect::<Vec<_>>(),
            [
                (ProofLeafOutcome::Stuck, term(&definition, "b{}()")),
                (ProofLeafOutcome::Stuck, term(&definition, "c{}()")),
            ],
            "{result:#?}"
        );
        assert_eq!(result.unexplored_states, 0, "{result:#?}");
    }

    const A_TO_A: &str = r#"
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(a{}(), \top{SortS{}}()),
            \and{SortS{}}(a{}(), \top{SortS{}}())
        ) [label{}("a-loop")]
    "#;

    const A_TO_BOTTOM: &str = r#"
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(a{}(), \top{SortS{}}()),
            \bottom{SortS{}}()
        ) [label{}("a-to-bottom")]
    "#;

    fn modal_claim(mode: ReachabilityMode, left: &str, right: &str, trusted: bool) -> String {
        let modality = match mode {
            ReachabilityMode::OnePath => "weakExistsFinally",
            ReachabilityMode::AllPath => "weakAlwaysFinally",
        };
        let mode_label = match mode {
            ReachabilityMode::OnePath => "one",
            ReachabilityMode::AllPath => "all",
        };
        let attributes = if trusted {
            format!("label{{}}(\"{mode_label}-{left}-{right}\"), trusted{{}}()")
        } else {
            format!("label{{}}(\"{mode_label}-{left}-{right}\")")
        };
        format!(
            r#"claim{{}} \implies{{SortS{{}}}}(
                \and{{SortS{{}}}}(\top{{SortS{{}}}}(), {left}{{}}()),
                {modality}{{SortS{{}}}}(
                    \and{{SortS{{}}}}({right}{{}}(), \top{{SortS{{}}}}())
                )
            ) [{attributes}]"#
        )
    }

    #[test]
    fn bottom_rewrites_are_vacuous_unless_allowed() {
        for mode in [ReachabilityMode::OnePath, ReachabilityMode::AllPath] {
            let claims = modal_claim(mode, "a", "b", false);
            let definition = definition(A_TO_BOTTOM, &claims);
            let claim = &definition.reachability_claims()[0];

            let rejected =
                prove_claim(&definition, claim, ProofOptions::default(), &NoSolver).unwrap();
            assert_eq!(rejected.status, ProofStatus::Failed, "{rejected:#?}");
            assert!(matches!(
                rejected.leaves.as_slice(),
                [ProofLeaf {
                    depth: 1,
                    trace,
                    outcome: ProofLeafOutcome::Trivial,
                    ..
                }] if matches!(trace.as_slice(), [TraceEntry {
                    depth: 1,
                    kind: TraceKind::Rewrite,
                    label: None,
                    unique_id,
                }] if unique_id == "trivial")
            ));

            let allowed = prove_claim(
                &definition,
                claim,
                ProofOptions {
                    allow_vacuous: true,
                    ..ProofOptions::default()
                },
                &NoSolver,
            )
            .unwrap();
            assert_eq!(allowed.status, ProofStatus::Proven, "{allowed:#?}");
            assert!(matches!(
                allowed.leaves.as_slice(),
                [ProofLeaf {
                    depth: 1,
                    outcome: ProofLeafOutcome::Proven(ImplicationCondition {
                        predicates,
                        ..
                    }),
                    ..
                }] if predicates == &[crate::rule::Predicate::False]
            ));
        }
    }

    /// `a-to-bottom` has no result for `a`, but its sibling of the same priority takes `a` to
    /// `c`: every instance of `a` has a defined successor, so no instance ends in an undefined
    /// step, and the all-path claim holds without accepting vacuous branches.
    #[test]
    fn a_bottom_result_that_a_sibling_covers_is_not_a_leaf() {
        let rules = r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                \and{SortS{}}(b{}(), \bottom{SortS{}}())
            ) [label{}("a-to-bottom")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                c{}()
            ) [label{}("a-to-c")]
        "#;
        // The one-path step tries `a-to-bottom` first; its instances, which it leaves without a
        // result, are offered to `a-to-c`, which gives them one.
        for mode in [ReachabilityMode::AllPath, ReachabilityMode::OnePath] {
            let claims = modal_claim(mode, "a", "c", false);
            let definition = definition(rules, &claims);
            let claim = &definition.reachability_claims()[0];

            let proven = prove_claim(
                &definition,
                claim,
                ProofOptions {
                    max_counterexamples: 2,
                    ..ProofOptions::default()
                },
                &NoSolver,
            )
            .unwrap();
            assert_eq!(proven.status, ProofStatus::Proven, "{mode:?}: {proven:#?}");
            assert!(
                !proven
                    .leaves
                    .iter()
                    .any(|leaf| matches!(leaf.outcome, ProofLeafOutcome::Trivial)),
                "{mode:?}: {proven:#?}"
            );
        }
    }

    /// A bottom result is offered only to the rules of its own priority: a lower-priority rule
    /// is blocked where the bottom rule applies, so the one-path claim fails as the all-path
    /// claim does.
    #[test]
    fn a_bottom_result_is_not_offered_to_a_lower_priority() {
        let rules = r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                \and{SortS{}}(b{}(), \bottom{SortS{}}())
            ) [label{}("a-to-bottom")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                c{}()
            ) [label{}("a-to-c"), priority{}("60")]
        "#;
        for mode in [ReachabilityMode::AllPath, ReachabilityMode::OnePath] {
            let claims = modal_claim(mode, "a", "c", false);
            let definition = definition(rules, &claims);
            let claim = &definition.reachability_claims()[0];
            let failed =
                prove_claim(&definition, claim, ProofOptions::default(), &NoSolver).unwrap();
            assert_eq!(failed.status, ProofStatus::Failed, "{mode:?}: {failed:#?}");
            assert!(
                matches!(
                    failed.leaves.as_slice(),
                    [ProofLeaf {
                        outcome: ProofLeafOutcome::Trivial,
                        ..
                    }]
                ),
                "{mode:?}: {failed:#?}"
            );
        }
    }

    #[test]
    fn smt_unsat_state_after_a_step_is_vacuous() {
        let rules = r#"
            symbol opaque{}() : SortS{} [function{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    a{}(),
                    \equals{SortS{}, SortS{}}(opaque{}(), a{}())
                ),
                b{}()
            ) [label{}("a-to-b-under-opaque-condition")]
        "#;
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "c", false);
        let definition = definition(rules, &claims);
        let claim = &definition.reachability_claims()[0];

        let rejected = prove_claim(
            &definition,
            claim,
            ProofOptions::default(),
            &NonemptyUnsatSolver,
        )
        .unwrap();
        assert_eq!(rejected.status, ProofStatus::Failed, "{rejected:#?}");
        assert!(matches!(
            rejected.leaves.as_slice(),
            [ProofLeaf {
                depth: 1,
                outcome: ProofLeafOutcome::Vacuous,
                ..
            }]
        ));

        let allowed = prove_claim(
            &definition,
            claim,
            ProofOptions {
                allow_vacuous: true,
                ..ProofOptions::default()
            },
            &NonemptyUnsatSolver,
        )
        .unwrap();
        assert_eq!(allowed.status, ProofStatus::Proven, "{allowed:#?}");
        assert!(matches!(
            allowed.leaves.as_slice(),
            [ProofLeaf {
                depth: 1,
                outcome: ProofLeafOutcome::Proven(ImplicationCondition {
                    predicates,
                    ..
                }),
                ..
            }] if predicates == &[crate::rule::Predicate::False]
        ));
    }

    #[test]
    fn inconsistent_antecedent_is_accepted_at_depth_zero_including_smt_unsat() {
        let claims = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\bottom{SortS{}}(), a{}()),
                weakAlwaysFinally{SortS{}}(
                    \and{SortS{}}(b{}(), \top{SortS{}}())
                )
            ) [label{}("false-antecedent")]
        "#;
        let syntactic_definition = definition("", claims);
        let claim = &syntactic_definition.reachability_claims()[0];

        let result = prove_claim(
            &syntactic_definition,
            claim,
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Proven);
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                outcome: ProofLeafOutcome::Proven(ImplicationCondition { predicates, .. }),
                ..
            }] if predicates == &[crate::rule::Predicate::False]
        ));

        let claims = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(
                    a{}(),
                    \equals{SortS{}, SortS{}}(opaque{}(), a{}())
                ),
                weakAlwaysFinally{SortS{}}(b{}())
            ) [label{}("smt-unsat-antecedent")]
        "#;
        let definition = definition("symbol opaque{}() : SortS{} [function{}()]", claims);
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "smt-unsat-antecedent"),
            ProofOptions::default(),
            &NonemptyUnsatSolver,
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                depth: 0,
                outcome: ProofLeafOutcome::Proven(ImplicationCondition {
                    predicates,
                    ..
                }),
                ..
            }] if predicates == &[crate::rule::Predicate::False]
        ));
    }

    /// The proven `\bottom` leaf of an empty claim left-hand side.
    fn is_vacuous_proof(outcome: &ProofLeafOutcome) -> bool {
        matches!(
            outcome,
            ProofLeafOutcome::Proven(ImplicationCondition { predicates, .. })
                if predicates == &[crate::rule::Predicate::False]
        )
    }

    /// A state of the given origin, depth and trace over `a{}()`, with the constraint `\bottom`.
    fn empty_state(
        definition: &BackendDefinition,
        origin: StateOrigin,
        depth: u64,
        trace: Vec<TraceEntry>,
    ) -> ProofState {
        let mut state = ProofState::initial(Pattern {
            term: term(definition, "a{}()"),
            constraints: vec![crate::rule::Predicate::False],
        });
        state.origin = origin;
        state.depth = depth;
        state.trace = trace;
        state
    }

    /// An empty state's verdict is a function of what the state is, never of its depth or of the
    /// equations and splits its trace reports (CS-10-1). The claim's left-hand side is proven
    /// whatever its normalization recorded; a successor is rejected unless vacuous results are
    /// allowed; a split part is no leaf, so a split at depth 0 with an empty trace is never taken
    /// for the left-hand side and proven.
    #[test]
    fn vacuous_outcome_is_decided_by_the_state_origin_not_its_trace() {
        let definition = definition("", "");
        let simplification = TraceEntry {
            depth: 0,
            kind: TraceKind::Simplification,
            label: None,
            unique_id: "some-equation".into(),
        };
        for allow_vacuous in [false, true] {
            let options = ProofOptions {
                allow_vacuous,
                ..ProofOptions::default()
            };
            for depth in [0, 1] {
                for trace in [Vec::new(), vec![simplification.clone()]] {
                    let label = format!("allow_vacuous {allow_vacuous}, depth {depth}, {trace:?}");
                    let outcome = |origin| {
                        vacuous_outcome(
                            &empty_state(&definition, origin, depth, trace.clone()),
                            options,
                            ProofLeafOutcome::Vacuous,
                        )
                    };
                    assert!(
                        outcome(StateOrigin::Initial)
                            .is_some_and(|outcome| is_vacuous_proof(&outcome)),
                        "{label}"
                    );
                    let successor = outcome(StateOrigin::Successor).expect("a successor is a leaf");
                    if allow_vacuous {
                        assert!(is_vacuous_proof(&successor), "{label}: {successor:?}");
                    } else {
                        assert_eq!(successor, ProofLeafOutcome::Vacuous, "{label}");
                    }
                    assert_eq!(outcome(StateOrigin::Split), None, "{label}");
                }
            }
        }
    }

    /// A group of a step's undefined step whose emptiness was left undecided (the halt
    /// `decide_undefined_step` gives a part whose query needed a reading of a hookless literal
    /// and took none) has instances in some readings and none in others: its leaf, one step
    /// below, is `Indeterminate` at the point, naming the part's rule, and accepting vacuous
    /// results does not make it `Proven`. The contrast is the same group decided non-empty
    /// (a `Trivial` halt): a `Trivial` leaf, or `Proven(False)` where vacuous results are allowed.
    #[test]
    fn an_undecided_group_of_an_undefined_step_is_an_indeterminate_leaf() {
        let definition = definition("", "");
        let parent = ProofState::initial(Pattern {
            term: term(&definition, "a{}()"),
            constraints: Vec::new(),
        });
        let leaf = |halt: HaltReason, allow_vacuous: bool| {
            parent
                .undefined_group(UndefinedGroup {
                    pattern: parent.pattern.clone(),
                    halt,
                    remainder_simplifications: Vec::new(),
                })
                .leaf(ProofOptions {
                    allow_vacuous,
                    ..ProofOptions::default()
                })
                .expect("a successor is a leaf")
        };
        let undecided = IndeterminateReason::OpenPoint {
            rule_id: "drop".into(),
            points: crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL.into(),
            at: crate::rewrite::OpenPointAt::Step,
        };
        let trivial = HaltReason::Trivial {
            depth: 1,
            rule_id: Some("drop".into()),
            label: None,
            obligation: crate::rule::Predicate::True,
            contradicted_total: None,
        };
        let names_the_rule = |leaf: &ProofLeaf| {
            leaf.depth == 1
                && matches!(
                    leaf.trace.as_slice(),
                    [TraceEntry { depth: 1, kind: TraceKind::Rewrite, unique_id, .. }]
                        if unique_id == "drop"
                )
        };
        for allow_vacuous in [false, true] {
            let left_open = leaf(HaltReason::Indeterminate(undecided.clone()), allow_vacuous);
            assert_eq!(
                left_open.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(
                    undecided.clone()
                )),
                "allow_vacuous {allow_vacuous}"
            );
            assert!(names_the_rule(&left_open), "{left_open:#?}");
            assert_eq!(
                leaf_status(&left_open),
                Some(ProofStatus::Indeterminate),
                "allow_vacuous {allow_vacuous}"
            );
            let decided = leaf(trivial.clone(), allow_vacuous);
            assert!(names_the_rule(&decided), "{decided:#?}");
            if allow_vacuous {
                assert!(is_vacuous_proof(&decided.outcome), "{decided:#?}");
            } else {
                assert_eq!(decided.outcome, ProofLeafOutcome::Trivial);
            }
        }
    }

    /// Externalising a leaf normalizes it for display, which may apply equations and show the
    /// leaf empty; the empty leaf takes the outcome its origin gives, however the trace grew. A
    /// depth-bound left-hand side (`--depth 0`) shown empty there is proven, not `Vacuous`.
    #[test]
    fn an_externalised_empty_leaf_takes_the_outcome_of_its_origin() {
        let definition = definition(
            r#"
            symbol f{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                f{}(), \and{SortS{}}(a{}(), \top{SortS{}}())
            )) [label{}("f-is-a"), simplification{}()]
            "#,
            "",
        );
        let normalized = TraceEntry {
            depth: 0,
            kind: TraceKind::Simplification,
            label: None,
            unique_id: "f-is-a".into(),
        };
        for allow_vacuous in [false, true] {
            let options = ProofOptions {
                allow_vacuous,
                ..ProofOptions::default()
            };
            let externalise = |origin| {
                let mut state = empty_state(&definition, origin, 0, vec![normalized.clone()]);
                state.pattern.term = term(&definition, "f{}()");
                externalise_leaf(
                    &definition,
                    state,
                    ProofLeafOutcome::DepthBound,
                    options,
                    &NoSolver,
                )
            };
            let initial = externalise(StateOrigin::Initial).expect("the left-hand side is a leaf");
            assert!(is_vacuous_proof(&initial.outcome), "{initial:#?}");
            assert_eq!(initial.depth, 0);
            let successor = externalise(StateOrigin::Successor).expect("a successor is a leaf");
            if allow_vacuous {
                assert!(is_vacuous_proof(&successor.outcome), "{successor:#?}");
            } else {
                assert_eq!(
                    successor.outcome,
                    ProofLeafOutcome::Vacuous,
                    "{successor:#?}"
                );
            }
            assert!(externalise(StateOrigin::Split).is_none());
        }
    }

    /// `f() ∧ opaque() = a()` denotes no configuration when the solver refutes its constraint, so
    /// the claim holds vacuously, as `a() ∧ opaque() = a()` does in
    /// `inconsistent_antecedent_is_accepted_at_depth_zero_including_smt_unsat`. Normalizing the
    /// left-hand side applies `f() = a()` before the solver is asked, which records the equation
    /// in the trace; an equality changes no configuration the state denotes, so the verdict is
    /// the same (CS-10-1).
    #[test]
    fn an_initial_state_normalized_by_an_equation_and_refuted_by_smt_is_proven() {
        let claims = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(
                    f{}(),
                    \equals{SortS{}, SortS{}}(opaque{}(), a{}())
                ),
                weakAlwaysFinally{SortS{}}(b{}())
            ) [label{}("normalized-smt-unsat-antecedent")]
        "#;
        let definition = definition(
            r#"
            symbol opaque{}() : SortS{} [function{}()]
            symbol f{}() : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                f{}(), \and{SortS{}}(a{}(), \top{SortS{}}())
            )) [label{}("f-is-a"), simplification{}()]
            "#,
            claims,
        );
        let claim = claim_with_label(&definition, "normalized-smt-unsat-antecedent");
        for allow_vacuous in [false, true] {
            let result = prove_claim(
                &definition,
                claim,
                ProofOptions {
                    allow_vacuous,
                    ..ProofOptions::default()
                },
                &NonemptyUnsatSolver,
            )
            .unwrap();
            assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
            let [leaf] = result.leaves.as_slice() else {
                panic!("expected one leaf, found {result:#?}");
            };
            assert_eq!(leaf.depth, 0, "{result:#?}");
            assert!(is_vacuous_proof(&leaf.outcome), "{result:#?}");
            // The case the test is about: the left-hand side's normalization applied an equation.
            assert!(
                leaf.trace
                    .iter()
                    .any(|entry| entry.kind == TraceKind::Simplification),
                "{result:#?}"
            );
        }
    }

    /// Refutes every query that holds a negation, anywhere in a conjunction, and finds every
    /// condition contingent: the complement of a destination's or a rule's condition is empty,
    /// while the condition itself is not decided.
    struct ComplementUnsatSolver;

    fn holds_a_negation(predicate: &crate::rule::Predicate) -> bool {
        match predicate {
            crate::rule::Predicate::Not(_) => true,
            crate::rule::Predicate::And(conjuncts) => conjuncts.iter().any(holds_a_negation),
            _ => false,
        }
    }

    impl SmtSolver for ComplementUnsatSolver {
        fn is_sat(
            &self,
            predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(Ok(if predicates.iter().any(holds_a_negation) {
                Satisfiability::Unsat
            } else {
                Satisfiability::Sat
            }))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(Validity::Contingent))
        }
    }

    /// `a()` reaches `a() ∧ opaque() = a()` where the destination's condition holds, and the
    /// solver shows its complement empty: the destination covers every configuration of `a()`.
    /// The part it does not cover is empty and is no state to step or to leave stuck; the claim
    /// is proven by the covered state (CS-10-1).
    #[test]
    fn an_empty_uncovered_destination_part_leaves_the_state_proven() {
        let claims = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                weakAlwaysFinally{SortS{}}(
                    \and{SortS{}}(a{}(), \equals{SortS{}, SortS{}}(opaque{}(), a{}()))
                )
            ) [label{}("contingent-destination")]
        "#;
        let definition = definition(
            "symbol opaque{}() : SortS{} [function{}(), total{}()]",
            claims,
        );
        let claim = claim_with_label(&definition, "contingent-destination");
        for allow_vacuous in [false, true] {
            let result = prove_claim(
                &definition,
                claim,
                ProofOptions {
                    allow_vacuous,
                    ..ProofOptions::default()
                },
                &ComplementUnsatSolver,
            )
            .unwrap();
            let label = format!("allow_vacuous {allow_vacuous}");
            assert_eq!(result.status, ProofStatus::Proven, "{label}: {result:#?}");
            assert!(
                result
                    .leaves
                    .iter()
                    .all(|leaf| matches!(leaf.outcome, ProofLeafOutcome::Proven(_))
                        && !is_vacuous_proof(&leaf.outcome)),
                "{label}: {result:#?}"
            );
        }
    }

    /// Answers the first query that holds a negation `Sat`, and refutes every later one; every
    /// condition is contingent. It stands for a solver whose first answer about a split part
    /// came from a translation too weak to refute it, while a later normalization shows it
    /// empty.
    #[derive(Default)]
    struct LateComplementUnsatSolver {
        negations: std::sync::atomic::AtomicUsize,
    }

    impl SmtSolver for LateComplementUnsatSolver {
        fn is_sat(
            &self,
            predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            if !predicates.iter().any(holds_a_negation) {
                return Ok(Ok(Satisfiability::Sat));
            }
            let earlier = self
                .negations
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            Ok(Ok(if earlier == 0 {
                Satisfiability::Sat
            } else {
                Satisfiability::Unsat
            }))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(Validity::Contingent))
        }
    }

    /// The rule takes `a()` to `b()` where `opaque() = a()`; the step keeps the part where the
    /// condition fails, `a() ∧ ¬(opaque() = a())`, on a `Sat` answer, and that part is shown
    /// empty only at the next state's normalization. Then the rule took every configuration of
    /// `a()`: the empty part is no path whose conditions contradict each other, so it is no
    /// `Vacuous` leaf, and the claim is proven by the rule's successor (CS-10-1).
    #[test]
    fn a_rewrite_remainder_shown_empty_later_is_no_vacuous_leaf() {
        let rules = r#"
            symbol opaque{}() : SortS{} [function{}(), total{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    a{}(),
                    \equals{SortS{}, SortS{}}(opaque{}(), a{}())
                ),
                b{}()
            ) [label{}("a-to-b-under-opaque-condition")]
        "#;
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "b", false);
        let definition = definition(rules, &claims);
        let claim = &definition.reachability_claims()[0];
        for allow_vacuous in [false, true] {
            let result = prove_claim(
                &definition,
                claim,
                ProofOptions {
                    allow_vacuous,
                    ..ProofOptions::default()
                },
                &LateComplementUnsatSolver::default(),
            )
            .unwrap();
            assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
            assert!(
                !result
                    .leaves
                    .iter()
                    .any(|leaf| is_vacuous_proof(&leaf.outcome)
                        || leaf.outcome == ProofLeafOutcome::Vacuous),
                "{result:#?}"
            );
        }
    }

    /// `pick` is a function with `pick(a) = b` and `pick(b) = c`; `a` rewrites to `b`, `b` to
    /// `c`, `start(X)` to `state(X, b)` and `go(X)` to `triple(X, b, c)`. The claims' destinations apply `pick` to ground
    /// arguments, which the proof simplifies once (`prepare_destinations`).
    const GROUND_DESTINATIONS: &str = r#"
        symbol pick{}(SortS{}) : SortS{} [function{}(), total{}()]
        symbol start{}(SortS{}) : SortS{} [constructor{}()]
        symbol state{}(SortS{}, SortS{}) : SortS{} [constructor{}()]
        symbol go{}(SortS{}) : SortS{} [constructor{}()]
        symbol triple{}(SortS{}, SortS{}, SortS{}) : SortS{} [constructor{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortS{}, R}(pick{}(a{}()), \and{SortS{}}(b{}(), \top{SortS{}}()))
        ) [label{}("pick-a"), simplification{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortS{}, R}(pick{}(b{}()), \and{SortS{}}(c{}(), \top{SortS{}}()))
        ) [label{}("pick-b"), simplification{}()]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(a{}(), \top{SortS{}}()),
            \and{SortS{}}(b{}(), \top{SortS{}}())
        ) [label{}("a-to-b")]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(b{}(), \top{SortS{}}()),
            \and{SortS{}}(c{}(), \top{SortS{}}())
        ) [label{}("b-to-c")]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(start{}(X:SortS{}), \top{SortS{}}()),
            \and{SortS{}}(state{}(X:SortS{}, b{}()), \top{SortS{}}())
        ) [label{}("start")]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(go{}(X:SortS{}), \top{SortS{}}()),
            \and{SortS{}}(triple{}(X:SortS{}, b{}(), c{}()), \top{SortS{}}())
        ) [label{}("go")]
    "#;

    fn ground_destination_claim(label: &str, left: &str, right: &str) -> String {
        format!(
            r#"claim{{}} \implies{{SortS{{}}}}(
                \and{{SortS{{}}}}(\top{{SortS{{}}}}(), {left}),
                weakAlwaysFinally{{SortS{{}}}}(\and{{SortS{{}}}}({right}, \top{{SortS{{}}}}()))
            ) [label{{}}("{label}")]"#
        )
    }

    /// A ground application in a destination is matched at its value, the one its equations give,
    /// at every check: a state is in the destination exactly when it is that value. Each claim's
    /// proof reaches its destination at the depth of the value's first state, and not before, so a
    /// value other than the equations' (another claim's, or the application kept unevaluated)
    /// would prove it at another depth or not at all.
    #[test]
    fn a_ground_application_in_a_destination_is_matched_at_its_value_at_every_check() {
        let claims = [
            ground_destination_claim("to-pick-a", "a{}()", "pick{}(a{}())"),
            ground_destination_claim("to-pick-b", "a{}()", "pick{}(b{}())"),
            ground_destination_claim("to-pick-pick-a", "a{}()", "pick{}(pick{}(a{}()))"),
            ground_destination_claim(
                "start-to-pick-a",
                "start{}(X:SortS{})",
                "state{}(X:SortS{}, pick{}(a{}()))",
            ),
            ground_destination_claim(
                "start-to-pick-b",
                "start{}(X:SortS{})",
                "state{}(X:SortS{}, pick{}(b{}()))",
            ),
            ground_destination_claim(
                "go-to-pick-a-pick-b",
                "go{}(X:SortS{})",
                "triple{}(X:SortS{}, pick{}(a{}()), pick{}(b{}()))",
            ),
            ground_destination_claim(
                "go-to-pick-b-pick-a",
                "go{}(X:SortS{})",
                "triple{}(X:SortS{}, pick{}(b{}()), pick{}(a{}()))",
            ),
        ]
        .join("\n");
        let definition = definition(GROUND_DESTINATIONS, &claims);
        let prove = |label| {
            super::prove_claim(
                &definition,
                claim_with_label(&definition, label),
                &[],
                ProofOptions::default(),
                &NoSolver,
            )
            .expect("claim should execute")
        };
        for (label, depth) in [("to-pick-a", 1), ("to-pick-b", 2), ("to-pick-pick-a", 2)] {
            let result = prove(label);
            assert_eq!(result.status, ProofStatus::Proven, "{label}: {result:#?}");
            let depths = result
                .leaves
                .iter()
                .map(|leaf| leaf.depth)
                .collect::<Vec<_>>();
            assert_eq!(depths, [depth], "{label}: {result:#?}");
        }
        let result = prove("start-to-pick-a");
        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        // `state(X, b)` has no successor and is not `state(X, c)`.
        let result = prove("start-to-pick-b");
        assert_ne!(result.status, ProofStatus::Proven, "{result:#?}");
        // Each of two ground applications beside a variable at its own value: `triple(X, b, c)`
        // is `triple(X, pick(a), pick(b))` and not `triple(X, pick(b), pick(a))`.
        let result = prove("go-to-pick-a-pick-b");
        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        let result = prove("go-to-pick-b-pick-a");
        assert_ne!(result.status, ProofStatus::Proven, "{result:#?}");
    }

    /// The destinations a proof matches against are the claim's with its ground subterms replaced
    /// by their values: `pick(a)` and `pick(pick(a))` by `b` and `c`, each occurrence; a subterm
    /// with a variable, `pick(X)`, is kept for each check to simplify under its state's
    /// constraints, and so is the variable under the ground application's parent.
    #[test]
    fn a_proof_prepares_its_destinations_by_simplifying_their_ground_subterms() {
        let claims = [ground_destination_claim(
            "mixed",
            "start{}(X:SortS{})",
            "state{}(state{}(pick{}(X:SortS{}), pick{}(a{}())), \
             state{}(pick{}(pick{}(a{}())), pick{}(a{}())))",
        )]
        .join("\n");
        let definition = definition(GROUND_DESTINATIONS, &claims);
        let destinations = prepare_destinations(
            &definition,
            claim_with_label(&definition, "mixed"),
            ProofOptions::default(),
            &NoSolver,
        )
        .expect("no stop");
        let expected = term(
            &definition,
            r#"state{}(state{}(pick{}(X:SortS{}), b{}()), state{}(c{}(), b{}()))"#,
        );
        assert_eq!(destinations.len(), 1);
        assert_eq!(destinations[0].term, expected);
        assert_eq!(
            destinations[0].constraints,
            claim_with_label(&definition, "mixed").rhs[0].constraints
        );
    }

    /// GAP K17: a proof records its destination's clean simplification under each state's
    /// constraints (`simplify::normal_forms`), and a later check under equal constraints is
    /// served it: `go(X)` and its successor `triple(X, b, c)` are checked against
    /// `triple(X, drop(X), c)` under the same constraints, and `drop(X)`, which a prepared
    /// destination keeps (it has a variable), is simplified to `b` at the first check only. The
    /// result is the one the proof reaches with nothing recorded, and every served simplification
    /// equals a new one (`check-normal-forms`).
    #[test]
    fn a_proof_simplifies_its_destination_once_under_equal_constraints() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "go-to-drop",
            "go{}(X:SortS{})",
            "triple{}(X:SortS{}, drop{}(X:SortS{}), c{}())",
        )]);
        let prove = || {
            let before = measure::snapshot();
            let result = super::prove_claim(
                &definition,
                claim_with_label(&definition, "go-to-drop"),
                &[],
                ProofOptions::default(),
                &NoSolver,
            )
            .expect("claim should execute");
            let delta = measure::snapshot().delta(&before);
            (
                result,
                delta.get(Counter::SimplifyNormalFormsRecorded),
                delta.get(Counter::SimplifyNormalFormsServed),
            )
        };
        let (result, recorded, served) = prove();
        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert_eq!((recorded, served), (1, 1), "{result:#?}");
        let (without, recorded, served) =
            crate::simplify::normal_forms::without_normal_forms(prove);
        assert_eq!((recorded, served), (0, 0));
        assert_eq!(without, result);
    }

    /// GAP K17 part b: `h(X) = a` under `hcond(X)`, which the solver leaves undecided on
    /// decided answers (every satisfiability check `Sat`, every validity check `Contingent`, as on
    /// KEVM's `#bufStrict`), so `h(X)` is neither evaluated nor marked. The configuration
    /// `cfg(_, h(X))` steps `a` to `b` to `c` (whose rule ensures `flag()`) to `d`, carrying the
    /// same node `h(X)`; the destination `cfg(d, T)` does not hold it. With the condition memo
    /// set aside, each step's simplification of the configuration enters `h(X)` again, and the
    /// proof's record of normal forms serves it under the path condition it was recorded under:
    /// `hcond(X)` is decided once under the claim's constraints and once under those with
    /// `flag()`, where with nothing recorded it is decided at every step. The result is the one
    /// the proof reaches with the memo on and with nothing recorded.
    #[test]
    fn a_configuration_subterm_left_undecided_is_decided_once_per_path_condition_across_steps() {
        /// Every satisfiability check `Sat`, every validity check `Contingent`.
        struct Contingent;
        impl SmtSolver for Contingent {
            fn is_sat(
                &self,
                _predicates: &[crate::rule::Predicate],
                _substitution: &Substitution,
            ) -> Stoppable<Result<Satisfiability, SmtError>> {
                Ok(Ok(Satisfiability::Sat))
            }

            fn check_predicates(
                &self,
                _known: &[crate::rule::Predicate],
                _substitution: &Substitution,
                _checked: &[crate::rule::Predicate],
            ) -> Stoppable<Result<Validity, SmtError>> {
                Ok(Ok(Validity::Contingent))
            }
        }
        let rules = r#"
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            symbol hcond{}(SortS{}) : SortBool{} [function{}(), total{}()]
            symbol flag{}() : SortBool{} [function{}(), total{}()]
            symbol h{}(SortS{}) : SortS{} [function{}(), total{}()]
            symbol d{}() : SortS{} [constructor{}()]
            symbol cfg{}(SortS{}, SortS{}) : SortS{} [constructor{}()]
            axiom{R} \implies{R}(
                \equals{SortBool{}, R}(hcond{}(X:SortS{}), \dv{SortBool{}}("true")),
                \equals{SortS{}, R}(h{}(X:SortS{}), \and{SortS{}}(a{}(), \top{SortS{}}()))
            ) [label{}("h-if-hcond"), simplification{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(cfg{}(a{}(), T:SortS{}), \top{SortS{}}()),
                \and{SortS{}}(cfg{}(b{}(), T:SortS{}), \top{SortS{}}())
            ) [label{}("a-b")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(cfg{}(b{}(), T:SortS{}), \top{SortS{}}()),
                \and{SortS{}}(
                    cfg{}(c{}(), T:SortS{}),
                    \equals{SortBool{}, SortS{}}(flag{}(), \dv{SortBool{}}("true"))
                )
            ) [label{}("b-c")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(cfg{}(c{}(), T:SortS{}), \top{SortS{}}()),
                \and{SortS{}}(cfg{}(d{}(), T:SortS{}), \top{SortS{}}())
            ) [label{}("c-d")]
        "#;
        let claim = r#"claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), cfg{}(a{}(), h{}(X:SortS{}))),
                weakAlwaysFinally{SortS{}}(
                    \exists{SortS{}}(
                        T:SortS{},
                        \and{SortS{}}(cfg{}(d{}(), T:SortS{}), \top{SortS{}}())
                    )
                )
            ) [label{}("carry")]"#;
        let definition = definition(rules, claim);
        // `h-if-hcond` is the definition's only equation, so its attempts are the decisions of
        // `hcond(X)` (the served-simplification check's own work is not counted).
        let prove = || {
            let before = measure::snapshot();
            let result = super::prove_claim(
                &definition,
                claim_with_label(&definition, "carry"),
                &[],
                ProofOptions::default(),
                &Contingent,
            )
            .expect("claim should execute");
            let delta = measure::snapshot().delta(&before);
            (
                result,
                delta.get(Counter::SimplifyEquationAttempts),
                delta.get(Counter::SimplifyNormalFormsSubtermServed),
            )
        };
        let (memo_on, _, _) = prove();
        let (result, decided, served) = crate::simplify::without_condition_memo(prove);
        let (fresh, decided_fresh, served_fresh) = crate::simplify::without_condition_memo(|| {
            crate::simplify::normal_forms::without_normal_forms(prove)
        });
        assert_eq!(result, memo_on);
        assert_eq!(fresh, memo_on);
        assert!(served > 0 && served_fresh == 0, "{served} {served_fresh}");
        // With nothing recorded, the configuration's simplification decides `hcond(X)` each time:
        // at `a`, at `b`, at `c` when the step from `b`, which leaves instances without a
        // successor, normalizes its candidate, and at the state `c`, which the proof explores
        // since it is as deep as that `Trivial` leaf (the horizon; `d` is deeper). With the
        // record, at `a` (the claim's constraints) and at the step's `c` (with `flag()`); `b`'s,
        // and the state `c`'s under the same constraints as the step's, are served.
        assert_eq!((decided, decided_fresh), (2, 4), "{result:#?}");
    }

    /// Beside [`GROUND_DESTINATIONS`]: `undef` is a partial function with no equation, which `drop`
    /// discards; `ite`, `andThenBool`, `orElseBool` and `log` are `KEQUAL.ite`, `BOOL.andThen`,
    /// `BOOL.orElse` and `IO.logString`; `isb(b)` is `true`; `sel(X)` is `b` where the function
    /// `opaque()`, which has no equation, is `a`, and otherwise, by a lower lemma, `c`; `expand`
    /// rewrites `expand(X)` to `expand(expand(X))`, so its simplification exhausts any budget.
    const PREPARED_DESTINATION_CASES: &str = r#"
        hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
        hooked-symbol ite{}(SortBool{}, SortS{}, SortS{}) : SortS{}
            [function{}(), total{}(), hook{}("KEQUAL.ite")]
        symbol holds{}(SortBool{}) : SortS{} [constructor{}()]
        symbol undef{}() : SortS{} [function{}()]
        symbol opaque{}() : SortS{} [function{}(), total{}()]
        symbol sel{}(SortS{}) : SortS{} [function{}(), total{}()]
        symbol isb{}(SortS{}) : SortBool{} [function{}(), total{}()]
        hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
            [function{}(), total{}(), hook{}("BOOL.andThen")]
        hooked-symbol orElseBool{}(SortBool{}, SortBool{}) : SortBool{}
            [function{}(), total{}(), hook{}("BOOL.orElse")]
        sort SortK{} []
        symbol dotk{}() : SortK{} [constructor{}()]
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-symbol log{}(SortString{}) : SortK{} [function{}(), total{}(), hook{}("IO.logString")]
        symbol logged{}(SortS{}, SortK{}) : SortS{} [constructor{}()]
        axiom{R} \implies{R}(
            \equals{SortS{}, R}(opaque{}(), a{}()),
            \equals{SortS{}, R}(sel{}(X:SortS{}), \and{SortS{}}(b{}(), \top{SortS{}}()))
        ) [label{}("sel-if-opaque-a"), simplification{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortS{}, R}(sel{}(X:SortS{}), \and{SortS{}}(c{}(), \top{SortS{}}()))
        ) [label{}("sel-otherwise"), simplification{}("60")]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortBool{}, R}(isb{}(b{}()), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))
        ) [label{}("isb-b"), simplification{}()]
        symbol drop{}(SortS{}) : SortS{} [function{}(), total{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortS{}, R}(drop{}(X:SortS{}), \and{SortS{}}(b{}(), \top{SortS{}}()))
        ) [label{}("drop"), simplification{}()]
    "#;

    fn prepared_destination_definition(claims: &[String]) -> BackendDefinition {
        definition(
            &format!(
                "{GROUND_DESTINATIONS}{PREPARED_DESTINATION_CASES}{NON_TERMINATING_SIMPLIFIER}"
            ),
            &claims.join("\n"),
        )
    }

    fn prepared(definition: &BackendDefinition, label: &str, options: ProofOptions) -> Pattern {
        let destinations = prepare_destinations(
            definition,
            claim_with_label(definition, label),
            options,
            &NoSolver,
        )
        .expect("no stop");
        let [destination] = destinations.as_slice() else {
            panic!("one destination: {destinations:#?}");
        };
        destination.clone()
    }

    /// A ground subterm whose simplification conjoins a condition: `drop(undef())` is `b` where
    /// `undef()` is defined, so the prepared destination is `state(X, b)` with that definedness
    /// among its constraints, and a state `state(X, b)` is not shown in it, since nothing defines
    /// `undef()`. Without the condition the destination would hold every `state(X, b)`.
    #[test]
    fn a_prepared_destination_keeps_the_conditions_of_its_ground_subterms() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "start-to-drop-undef",
            "start{}(X:SortS{})",
            "state{}(X:SortS{}, drop{}(undef{}()))",
        )]);
        let claim = claim_with_label(&definition, "start-to-drop-undef");
        let destination = prepared(&definition, "start-to-drop-undef", ProofOptions::default());
        assert_eq!(
            destination.term,
            term(&definition, "state{}(X:SortS{}, b{}())")
        );
        assert!(
            destination.constraints.len() > claim.rhs[0].constraints.len(),
            "{destination:#?}"
        );
        let result =
            super::prove_claim(&definition, claim, &[], ProofOptions::default(), &NoSolver)
                .expect("claim should execute");
        assert_ne!(result.status, ProofStatus::Proven, "{result:#?}");
    }

    /// The operands `#if` does not evaluate are not entered: in `state(ite(B, b, pick(a)),
    /// ite(B, pick(a), c))` the deciding operand `B` is symbolic, so both `pick(a)` stay as
    /// written (simplifying one could diverge where the conditional guards a recursion), while
    /// the `pick(a)` beside them is prepared.
    #[test]
    fn a_prepared_destination_leaves_the_operands_a_conditional_does_not_evaluate() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "under-ite",
            "holds{}(B:SortBool{})",
            "state{}(state{}(ite{}(B:SortBool{}, b{}(), pick{}(a{}())), \
             ite{}(B:SortBool{}, pick{}(a{}()), c{}())), pick{}(a{}()))",
        )]);
        let destination = prepared(&definition, "under-ite", ProofOptions::default());
        assert_eq!(
            destination.term,
            term(
                &definition,
                "state{}(state{}(ite{}(B:SortBool{}, b{}(), pick{}(a{}())), \
                 ite{}(B:SortBool{}, pick{}(a{}()), c{}())), b{}())"
            )
        );
    }

    /// Of `ite`, `andThenBool` and `orElseBool` the walk enters exactly the deciding operand: a
    /// ground deciding operand `isb(pick(a))` is prepared to `true`, and every other operand stays
    /// as written, also beside a literal deciding operand, where `ite(true, X, pick(a))` keeps the
    /// `pick(a)` the conditional discards.
    #[test]
    fn a_prepared_destination_enters_exactly_the_deciding_operand_of_a_conditional() {
        let written = "state{}(state{}(holds{}(andThenBool{}(P:SortBool{}, isb{}(pick{}(a{}())))), \
                       holds{}(orElseBool{}(isb{}(pick{}(a{}())), P:SortBool{}))), \
                       state{}(ite{}(isb{}(pick{}(a{}())), X:SortS{}, pick{}(a{}())), \
                       ite{}(\\dv{SortBool{}}(\"true\"), X:SortS{}, pick{}(a{}()))))";
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "deciding-operands",
            "state{}(X:SortS{}, holds{}(P:SortBool{}))",
            written,
        )]);
        let destination = prepared(&definition, "deciding-operands", ProofOptions::default());
        assert_eq!(
            destination.term,
            term(
                &definition,
                "state{}(state{}(holds{}(andThenBool{}(P:SortBool{}, isb{}(pick{}(a{}())))), \
                 holds{}(orElseBool{}(\\dv{SortBool{}}(\"true\"), P:SortBool{}))), \
                 state{}(ite{}(\\dv{SortBool{}}(\"true\"), X:SortS{}, pick{}(a{}())), \
                 ite{}(\\dv{SortBool{}}(\"true\"), X:SortS{}, pick{}(a{}()))))"
            )
        );
    }

    /// A ground subterm whose simplification leaves a condition undecided is kept as written:
    /// `sel(a)`'s first lemma needs `opaque() = a`, which nothing decides without assumptions,
    /// and a lemma does not block, so the lower lemma would give `c` there, where a state whose
    /// constraints state `opaque() = a` would give `b`. Each check simplifies `sel(a)` under its
    /// own constraints instead.
    #[test]
    fn a_prepared_destination_keeps_a_ground_subterm_with_an_undecided_lemma() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "to-sel",
            "start{}(X:SortS{})",
            "state{}(X:SortS{}, sel{}(a{}()))",
        )]);
        let destination = prepared(&definition, "to-sel", ProofOptions::default());
        assert_eq!(destination, claim_with_label(&definition, "to-sel").rhs[0]);
    }

    /// A ground subterm whose simplification performs a builtin effect is kept as written:
    /// `log("hi")` is the effect of logging, which the preparation does not take in the checks'
    /// place.
    #[test]
    fn a_prepared_destination_keeps_an_effect_as_written() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "to-log",
            "start{}(X:SortS{})",
            r#"logged{}(X:SortS{}, log{}(\dv{SortString{}}("hi")))"#,
        )]);
        let destination = prepared(&definition, "to-log", ProofOptions::default());
        assert_eq!(destination, claim_with_label(&definition, "to-log").rhs[0]);
    }

    /// A ground subterm whose simplification fails is kept as written: `expand(a())` exhausts
    /// a budget of one iteration, and the prepared destination is the claim's.
    #[test]
    fn a_prepared_destination_keeps_a_ground_subterm_whose_simplification_fails() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "to-expand",
            "start{}(X:SortS{})",
            "state{}(X:SortS{}, expand{}(a{}()))",
        )]);
        let options = ProofOptions {
            max_simplification_iterations: 1,
            ..ProofOptions::default()
        };
        let destination = prepared(&definition, "to-expand", options);
        assert_eq!(
            destination,
            claim_with_label(&definition, "to-expand").rhs[0]
        );
    }

    /// A destination that its preparation evaluates whole, `state(X, pick(a))` to `state(X, b)`,
    /// is still simplified under each state's constraints, as the claim's form is: under `X = a`
    /// the check substitutes `a` for `X` and matches `state(a, b)` itself, so the proven leaf's
    /// condition holds no binding of the universal `X`. Keeping the prepared form unsimplified
    /// because it carries the evaluated mark would match `X` as a binding obligation instead.
    #[test]
    fn a_destination_evaluated_by_its_preparation_is_simplified_at_each_check() {
        let definition = prepared_destination_definition(&[ground_destination_claim(
            "bound-start",
            r#"\and{SortS{}}(start{}(X:SortS{}), \equals{SortS{}, SortS{}}(X:SortS{}, a{}()))"#,
            "state{}(X:SortS{}, pick{}(a{}()))",
        )]);
        let claim = claim_with_label(&definition, "bound-start");
        let destination = prepared(&definition, "bound-start", ProofOptions::default());
        assert!(destination.term.attributes().evaluated, "{destination:#?}");
        let result =
            super::prove_claim(&definition, claim, &[], ProofOptions::default(), &NoSolver)
                .expect("claim should execute");
        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        let conditions = result
            .leaves
            .iter()
            .map(|leaf| match &leaf.outcome {
                ProofLeafOutcome::Proven(condition) => condition.clone(),
                outcome => panic!("a proven leaf: {outcome:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(
            conditions,
            [ImplicationCondition {
                predicates: Vec::new(),
                substitution: Substitution::new(),
                witnesses: Substitution::new(),
            }],
            "{result:#?}"
        );
    }

    #[test]
    fn proves_direct_and_rewritten_reachability() {
        let claims = [
            modal_claim(ReachabilityMode::OnePath, "a", "a", false),
            modal_claim(ReachabilityMode::OnePath, "a", "b", false),
        ]
        .join("\n");
        let definition = definition(A_TO_B, &claims);

        let direct = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-a"),
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();
        let rewritten = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-b"),
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();

        assert_eq!(direct.status, ProofStatus::Proven);
        assert_eq!(direct.leaves[0].depth, 0);
        assert_eq!(rewritten.status, ProofStatus::Proven);
        assert_eq!(rewritten.leaves[0].depth, 1);
    }

    fn optional_indeterminate_claims(
        extra_rules: &str,
        include_applicable_claim: bool,
    ) -> BackendDefinition {
        let rules = format!(
            r#"
            symbol opaque{{}}() : SortS{{}} [function{{}}()]
            axiom{{}} \rewrites{{SortS{{}}}}(
                \and{{SortS{{}}}}(a{{}}(), \top{{SortS{{}}}}()),
                b{{}}()
            ) [label{{}}("a-to-b")]
            {extra_rules}
            "#
        );
        let applicable = if include_applicable_claim {
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(
                    b{}(),
                    \and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())
                ),
                weakAlwaysFinally{SortS{}}(c{}())
            ) [label{}("applicable-third"), trusted{}()]
            "#
        } else {
            ""
        };
        let claims = format!(
            r#"
            claim{{}} \implies{{SortS{{}}}}(
                \and{{SortS{{}}}}(a{{}}(), \top{{SortS{{}}}}()),
                weakAlwaysFinally{{SortS{{}}}}(c{{}}())
            ) [label{{}}("main")]
            claim{{}} \implies{{SortS{{}}}}(
                \and{{SortS{{}}}}(
                    b{{}}(),
                    \equals{{SortS{{}}, SortS{{}}}}(opaque{{}}(), a{{}}())
                ),
                weakAlwaysFinally{{SortS{{}}}}(c{{}}())
            ) [label{{}}("indeterminate-second"), trusted{{}}()]
            {applicable}
            "#
        );
        definition(&rules, &claims)
    }

    /// A solver that shows every constraint satisfiable and decides no validity, under which the
    /// claim `indeterminate-second`'s requires is undecided while every state has an instance.
    fn satisfiable() -> FixedSolver {
        FixedSolver {
            satisfiability: Ok(Satisfiability::Sat),
            validity: Ok(Validity::Contingent),
        }
    }

    /// Without a solver, the part of `b()` that `indeterminate-second` applies to (where its
    /// requires `opaque() = a()` holds) is not shown to have an instance. Empty, that successor
    /// would be a vacuous path, rejected without `allow_vacuous`; with an instance it goes on,
    /// so the proof is undecided at it, with the missing solver as its cause.
    fn assert_undecided_claim_successor_without_a_solver(definition: &BackendDefinition) {
        let result = prove_claim(
            definition,
            claim_with_label(definition, "main"),
            ProofOptions {
                max_counterexamples: 2,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();
        assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        assert!(
            result.leaves.iter().any(|leaf| {
                leaf.outcome
                    == ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Emptiness(
                        SmtError::Unavailable,
                    ))
                    && leaf.trace.iter().any(|entry| {
                        entry.kind == TraceKind::Claim
                            && entry.label.as_deref() == Some("indeterminate-second")
                    })
            }),
            "{result:#?}"
        );
    }

    #[test]
    fn later_applicable_claim_wins_over_an_indeterminate_candidate() {
        let definition = optional_indeterminate_claims("", true);

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "main"),
            ProofOptions::default(),
            &satisfiable(),
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert!(result.leaves.iter().any(|leaf| {
            leaf.trace.iter().any(|entry| {
                entry.kind == TraceKind::Claim
                    && entry.label.as_deref() == Some("indeterminate-second")
            })
        }));
        assert!(result.leaves.iter().any(|leaf| {
            leaf.trace.iter().any(|entry| {
                entry.kind == TraceKind::Claim && entry.label.as_deref() == Some("applicable-third")
            })
        }));
        assert_undecided_claim_successor_without_a_solver(&definition);
    }

    #[test]
    fn ordinary_rewriting_continues_past_an_indeterminate_claim() {
        let definition = optional_indeterminate_claims(
            r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(b{}(), \top{SortS{}}()),
                c{}()
            ) [label{}("b-to-c")]
            "#,
            false,
        );

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "main"),
            ProofOptions::default(),
            &satisfiable(),
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        assert!(result.leaves.iter().any(|leaf| {
            leaf.trace
                .iter()
                .any(|entry| entry.label.as_deref() == Some("b-to-c"))
        }));
        assert_undecided_claim_successor_without_a_solver(&definition);
    }

    #[test]
    fn undecidable_claim_requires_splits_covered_and_stuck_remainder() {
        let definition = optional_indeterminate_claims("", false);

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "main"),
            // A limit of two leaves that are not proven: with only the stuck leaf at depth 1 the
            // search sets no horizon, so the proven leaf at depth 2 is reported too.
            ProofOptions {
                max_counterexamples: 2,
                ..ProofOptions::default()
            },
            &satisfiable(),
        )
        .unwrap();
        assert_undecided_claim_successor_without_a_solver(&definition);

        let requires = crate::rule::Predicate::Equals(
            term(&definition, "opaque{}()"),
            term(&definition, "a{}()"),
        );
        // `opaque()` is partial, and the equality with the defined `a()` is `⊥` where it is
        // undefined, so the instantiated requires is stated as `⌈opaque()⌉ ∧ opaque() = a()`
        // (I1): the equality already implies `⌈opaque()⌉`, so this is the same condition.
        let definedness = crate::rule::Predicate::Ceil(term(&definition, "opaque{}()"));
        let condition =
            crate::rule::Predicate::And(vec![definedness.clone(), requires.clone()].into());
        // The stuck `b()` carries `¬(⌈opaque()⌉ ∧ opaque() = a())`, whose satisfiability rests on
        // the abstracted `opaque()`: the leaf fails the claim without certifying a refutation.
        assert_eq!(result.status, ProofStatus::Failed, "{result:#?}");
        assert!(
            result.leaves.iter().any(|leaf| {
                leaf.pattern.term == term(&definition, "c{}()")
                    && leaf.pattern.constraints.contains(&requires)
                    && leaf.pattern.constraints.contains(&definedness)
                    && matches!(leaf.outcome, ProofLeafOutcome::Proven(_))
                    && leaf.trace.iter().any(|entry| {
                        entry.kind == TraceKind::Claim
                            && entry.label.as_deref() == Some("indeterminate-second")
                    })
            }),
            "{result:#?}"
        );
        assert!(result.leaves.iter().any(|leaf| {
            leaf.pattern.term == term(&definition, "b{}()")
                && leaf
                    .pattern
                    .constraints
                    .contains(&crate::rule::Predicate::Not(Arc::new(condition.clone())))
                && matches!(leaf.outcome, ProofLeafOutcome::Stuck)
                && leaf
                    .trace
                    .iter()
                    .any(|entry| entry.kind == TraceKind::Remainder)
        }));
        assert_eq!(result.explored_states, 4);
        assert_eq!(result.unexplored_states, 0);
    }

    #[test]
    fn reports_stuck_and_depth_bounded_claims_separately() {
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "b", false);
        let stuck_definition = definition("", &claims);
        let bounded_definition = definition(A_TO_B, &claims);

        let stuck = prove_claim(
            &stuck_definition,
            &stuck_definition.reachability_claims()[0],
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();
        let bounded = prove_claim(
            &bounded_definition,
            &bounded_definition.reachability_claims()[0],
            ProofOptions {
                max_depth: 0,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();

        assert_eq!(stuck.status, ProofStatus::Disproved);
        assert_eq!(bounded.status, ProofStatus::DepthBound);
    }

    /// Cancels the request at its first query and polls for a stop before answering, as a
    /// solver polls before each attempt, so under the cancelled request that query and every
    /// later one return the cancellation's stop.
    struct CancellingSolver(crate::stop::CancellationToken);

    impl SmtSolver for CancellingSolver {
        fn is_sat(
            &self,
            _predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            self.0.cancel();
            crate::stop::check()?;
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            self.0.cancel();
            crate::stop::check()?;
            Ok(Ok(Validity::Contingent))
        }
    }

    #[test]
    fn a_cancelled_request_ends_the_proof_and_names_the_stop_once() {
        let claims = modal_claim(ReachabilityMode::OnePath, "a", "a", false);
        let definition = definition("", &claims);
        let claim = claim_with_label(&definition, "one-a-a");

        // Cancelled before the proof starts: the loop head observes it.
        let token = crate::stop::CancellationToken::new();
        token.cancel();
        let before = token
            .scope(|| prove_claim(&definition, claim, ProofOptions::default(), &NoSolver))
            .unwrap();
        // Cancelled by the solver during the state's step: the poll after the phase observes it.
        let token = crate::stop::CancellationToken::new();
        let during = token
            .scope(|| {
                prove_claim(
                    &definition,
                    claim,
                    ProofOptions::default(),
                    &CancellingSolver(token.clone()),
                )
            })
            .unwrap();

        for (result, explored) in [(&before, 0), (&during, 1)] {
            // The stop is named once, with its cause, by the result: the state being explored
            // stays unexplored and is no leaf, so no verdict is taken from its missing answer.
            assert_eq!(result.stopped, Some(StopCause::Cancelled), "{result:#?}");
            assert!(result.leaves.is_empty(), "{result:#?}");
            assert_eq!(result.explored_states, explored, "{result:#?}");
            assert_eq!(result.unexplored_states, 1, "{result:#?}");
            assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        }
    }

    /// Answers every query as satisfiable or contingent until its `at`-th query, where it cancels
    /// the request; it polls for a stop before answering, as a solver polls before each attempt,
    /// so under the cancelled request that query and every later one return the cancellation's
    /// stop. Counts the queries it was asked.
    struct CancelAtQuery {
        token: crate::stop::CancellationToken,
        at: usize,
        queries: std::sync::atomic::AtomicUsize,
    }

    impl CancelAtQuery {
        fn new(token: crate::stop::CancellationToken, at: usize) -> Self {
            Self {
                token,
                at,
                queries: std::sync::atomic::AtomicUsize::new(0),
            }
        }

        /// Counts this query, cancelling the request from the `at`-th on, and polls for a stop.
        fn poll(&self) -> Stoppable<()> {
            let query = self
                .queries
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst)
                + 1;
            if query >= self.at {
                self.token.cancel();
            }
            crate::stop::check()
        }
    }

    impl SmtSolver for CancelAtQuery {
        fn is_sat(
            &self,
            _predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            self.poll()?;
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            self.poll()?;
            Ok(Ok(Validity::Contingent))
        }
    }

    /// `state(f(X), f(Y))`, where `f(Z) = Z` only under `Z >Int 0`: simplifying the state asks
    /// the solver about that condition for each argument in turn, and the simplifier polls the
    /// cancellation between them. So every normalisation of a leaf's pattern queries the solver
    /// and then polls, and a cancellation raised by its first query ends it.
    fn refined_leaf_definition(rules: &str, destination: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                sort SortState{{}} []
                symbol state{{}}(SortInt{{}}, SortInt{{}}) : SortState{{}} [constructor{{}}()]
                symbol done{{}}() : SortState{{}} [constructor{{}}()]
                symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
                alias {destination}{{S}}(S) : S
                    where {destination}{{S}}(@X:S) := @X:S []
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}(
                            gtInt{{}}(X0:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                            \dv{{SortBool{{}}}}("true")
                        ),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, Z:SortInt{{}}), \top{{R}}())
                    ),
                    \equals{{SortInt{{}}, R}}(
                        f{{}}(X0:SortInt{{}}),
                        \and{{SortInt{{}}}}(Z:SortInt{{}}, \top{{SortInt{{}}}}())
                    )
                ) [label{{}}("f-positive")]
                {rules}
                claim{{}} \implies{{SortState{{}}}}(
                    \and{{SortState{{}}}}(
                        \top{{SortState{{}}}}(),
                        state{{}}(f{{}}(X:SortInt{{}}), f{{}}(Y:SortInt{{}}))
                    ),
                    {destination}{{SortState{{}}}}(
                        \and{{SortState{{}}}}(done{{}}(), \top{{SortState{{}}}}())
                    )
                ) [label{{}}("refined")]
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    #[test]
    fn a_cancellation_during_a_decided_leafs_refinement_is_named_once_by_the_result() {
        const TWO_SUCCESSORS: &str = r#"
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(state{}(X:SortInt{}, Y:SortInt{}), \top{SortState{}}()),
                \and{SortState{}}(state{}(Y:SortInt{}, X:SortInt{}), \top{SortState{}}())
            ) [label{}("swap")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(state{}(X:SortInt{}, Y:SortInt{}), \top{SortState{}}()),
                \and{SortState{}}(state{}(X:SortInt{}, X:SortInt{}), \top{SortState{}}())
            ) [label{}("copy")]
        "#;
        // Each proof ends with an empty frontier after its last leaf was refined: a `DepthBound`
        // leaf (the exit after the loop), a `Stuck` leaf normalised and then certified, and the
        // `BreadthBound` leaves of the two successors that exceed the breadth limit.
        let no_rules = refined_leaf_definition("", "weakExistsFinally");
        let breadth_bound = refined_leaf_definition(TWO_SUCCESSORS, "weakAlwaysFinally");
        let cases = [
            (
                "depth bound",
                &no_rules,
                ProofOptions {
                    max_depth: 0,
                    ..ProofOptions::default()
                },
                ProofLeafOutcome::DepthBound,
            ),
            (
                "stuck",
                &no_rules,
                ProofOptions::default(),
                ProofLeafOutcome::Stuck,
            ),
            (
                "breadth bound",
                &breadth_bound,
                ProofOptions {
                    breadth_limit: Some(1),
                    ..ProofOptions::default()
                },
                ProofLeafOutcome::BreadthBound,
            ),
        ];
        // The probe is a solver query made while a decided leaf is refined. Refining the leaf
        // decides again the conditions its step decided, under the same inputs, which the
        // proof's memo serves without a query (`simplify::ConditionMemo`); without it, they
        // are queried again, and a cancellation can arrive there.
        crate::simplify::without_condition_memo(|| {
            for (name, definition, options, decided) in cases {
                let claim = claim_with_label(definition, "refined");
                let uncancelled =
                    CancelAtQuery::new(crate::stop::CancellationToken::new(), usize::MAX);
                let complete = prove_claim(definition, claim, options, &uncancelled).unwrap();
                assert_eq!(complete.stopped, None, "{name}: {complete:#?}");
                assert!(
                    !complete.leaves.is_empty()
                        && complete.leaves.iter().all(|leaf| leaf.outcome == decided),
                    "{name}: {complete:#?}"
                );
                let queries = uncancelled
                    .queries
                    .load(std::sync::atomic::Ordering::SeqCst);
                // Cancel at every query the proof makes, so that some cancellation arrives while a
                // leaf whose outcome is decided is being refined.
                let mut cancelled_after_a_decision = 0;
                for at in 1..=queries {
                    let token = crate::stop::CancellationToken::new();
                    let solver = CancelAtQuery::new(token.clone(), at);
                    let result = token
                        .scope(|| prove_claim(definition, claim, options, &solver))
                        .unwrap();
                    // The stop is named once, by the result, whether states remain or not; a leaf
                    // keeps the outcome decided before the cancellation arrived.
                    assert_eq!(
                        result.stopped,
                        Some(StopCause::Cancelled),
                        "{name}, cancelled at query {at}: {result:#?}"
                    );
                    assert!(
                        result.leaves.iter().all(|leaf| leaf.outcome == decided),
                        "{name}, cancelled at query {at}: {result:#?}"
                    );
                    assert_ne!(result.status, ProofStatus::Proven, "{name}: {result:#?}");
                    if !result.leaves.is_empty() {
                        cancelled_after_a_decision += 1;
                    }
                }
                assert!(cancelled_after_a_decision > 0, "{name}: {queries} queries");
            }
        });
    }

    /// `pair(Int, Int)` with `f(Z) = Z` only under `Z >Int 0`, so that simplifying `f(X)` asks the
    /// solver about `X >Int 0` and then polls for a stop.
    fn conditional_identity_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortState{} []
                symbol pair{}(SortInt{}, SortInt{}) : SortState{} [constructor{}()]
                symbol f{}(SortInt{}) : SortInt{} [function{}()]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortBool{}, R}(
                            gtInt{}(X0:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")
                        ),
                        \and{R}(\in{SortInt{}, R}(X0:SortInt{}, Z:SortInt{}), \top{R}())
                    ),
                    \equals{SortInt{}, R}(
                        f{}(X0:SortInt{}),
                        \and{SortInt{}}(Z:SortInt{}, \top{SortInt{}}())
                    )
                ) [label{}("f-positive")]
            endmodule []"#,
        )
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// The remainder of a claim application is kept or pruned from an answer about it; a stop
    /// before that answer is returned with its cause, never taken for "satisfiable".
    #[test]
    fn a_stop_during_the_remainder_check_is_returned_instead_of_keeping_the_remainder() {
        let definition = conditional_identity_definition();
        let x = term(&definition, "X:SortInt{}");
        let negated = crate::rule::Predicate::Not(Arc::new(crate::rule::Predicate::Equals(
            term(&definition, "f{}(X:SortInt{})"),
            x,
        )));
        let options = SimplificationOptions::default();
        let check = || {
            remainder_is_unsatisfiable(&definition, &[], &negated, options, &NoSolver)
                .map_err(crate::stop::Stop::into_cause)
        };

        assert_eq!(check(), Ok(false));
        let token = crate::stop::CancellationToken::new();
        token.cancel();
        assert_eq!(token.scope(check), Err(StopCause::Cancelled));
    }

    /// `state(X)` with two rules of one priority: `positive` rewrites it to `done` where
    /// `X >Int 0`, and `undefined` rewrites it to `\bottom`. The step is a `Branch` with `done` as
    /// its successor and one trivial entry, whose instances `not (X >Int 0)` have an undefined
    /// step; `undefined_step_state` asks the solver whether that set is empty.
    fn undefined_step_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortState{} []
                symbol state{}(SortInt{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        state{}(X:SortInt{}),
                        \equals{SortBool{}, SortState{}}(
                            gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")
                        )
                    ),
                    done{}()
                ) [label{}("positive")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(state{}(X:SortInt{}), \top{SortState{}}()),
                    \bottom{SortState{}}()
                ) [label{}("undefined")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(\top{SortState{}}(), state{}(X:SortInt{})),
                    weakAlwaysFinally{SortState{}}(
                        \and{SortState{}}(done{}(), \top{SortState{}}())
                    )
                ) [label{}("undefined-step")]
            endmodule []"#;
        let syntax = parse_definition(source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// Answers every query as satisfiable or contingent, except its satisfiability query number
    /// `stop_at` (from 0) about a predicate that mentions `gtInt`, which stops: with `request`,
    /// it cancels that token, the request's, and polls for a stop, as a solver polls before each
    /// attempt; without, it returns a stop of its own that no later poll observes. Counts those
    /// queries.
    struct StopsAtBottomCheck {
        request: Option<crate::stop::CancellationToken>,
        stops: bool,
        stop_at: usize,
        bottom_checks: std::sync::atomic::AtomicUsize,
    }

    impl SmtSolver for StopsAtBottomCheck {
        fn is_sat(
            &self,
            predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            if format!("{predicates:?}").contains("gtInt")
                && self
                    .bottom_checks
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst)
                    == self.stop_at
                && self.stops
            {
                match &self.request {
                    Some(request) => request.cancel(),
                    None => {
                        let own = crate::stop::CancellationToken::new();
                        own.cancel();
                        own.scope(crate::stop::check)?;
                    }
                }
            }
            crate::stop::check()?;
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            crate::stop::check()?;
            Ok(Ok(Validity::Contingent))
        }
    }

    /// A stop of `undefined_step_state`'s bottom check (the site that read a cancelled query as
    /// "not bottom") leaves no `Trivial` leaf. The loop no longer re-reads the request's flag
    /// after the phase, so the check itself returns the stop: whether the request's token was
    /// cancelled before the check answered, or the check's query stopped for a cause no later
    /// poll observes. So does a stop of the step's own emptiness test of the same instances,
    /// which it asks before it reads rule-blocks-with-undefined-result there
    /// (`step::blocking_entry`), the query before the bottom check.
    #[test]
    fn a_stop_before_the_undefined_step_bottom_check_leaves_no_trivial_leaf() {
        let definition = undefined_step_definition();
        let claim = claim_with_label(&definition, "undefined-step");
        let solver = |request, stops, stop_at| StopsAtBottomCheck {
            request,
            stops,
            stop_at,
            bottom_checks: std::sync::atomic::AtomicUsize::new(0),
        };

        // Control: the undefined instances are not shown empty, so they are a `Trivial` leaf.
        // The proof's first satisfiability query about `gtInt` is the step's emptiness test of
        // those instances, and their bottom check the second. The proof goes on to the `done`
        // successor, as deep as that leaf (the horizon), whose constraint `gtInt(X, 0)` the
        // loop and the destination check query twice more.
        let unstopped = solver(None, false, 0);
        let control = prove_claim(&definition, claim, ProofOptions::default(), &unstopped).unwrap();
        assert_eq!(control.stopped, None, "{control:#?}");
        assert!(
            control
                .leaves
                .iter()
                .any(|leaf| leaf.outcome == ProofLeafOutcome::Trivial),
            "{control:#?}"
        );
        assert_eq!(
            unstopped
                .bottom_checks
                .load(std::sync::atomic::Ordering::SeqCst),
            4
        );

        for (request, stop_at) in [
            (Some(crate::stop::CancellationToken::new()), 1),
            (None, 1),
            (Some(crate::stop::CancellationToken::new()), 0),
            (None, 0),
        ] {
            let token = request.clone().unwrap_or_default();
            let stopping = solver(request, true, stop_at);
            let result = token
                .scope(|| prove_claim(&definition, claim, ProofOptions::default(), &stopping))
                .unwrap();
            assert_eq!(result.stopped, Some(StopCause::Cancelled), "{result:#?}");
            assert!(
                !result
                    .leaves
                    .iter()
                    .any(|leaf| leaf.outcome == ProofLeafOutcome::Trivial),
                "{result:#?}"
            );
            assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
        }
    }

    /// Cancels the request at a query that mentions `gtInt` and polls for a stop before answering,
    /// as a solver polls before each attempt, so under the cancelled request that query and every
    /// later one return the cancellation's stop; answers every other query as satisfiable or
    /// contingent. Counts the `gtInt` queries.
    struct CancelOnCondition {
        token: crate::stop::CancellationToken,
        cancels: bool,
        condition_queries: std::sync::atomic::AtomicUsize,
    }

    impl CancelOnCondition {
        fn poll(&self, predicates: &[&[crate::rule::Predicate]]) -> Stoppable<()> {
            if format!("{predicates:?}").contains("gtInt") {
                self.condition_queries
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if self.cancels {
                    self.token.cancel();
                }
            }
            crate::stop::check()
        }
    }

    impl SmtSolver for CancelOnCondition {
        fn is_sat(
            &self,
            predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            self.poll(&[predicates])?;
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            self.poll(&[known, checked])?;
            Ok(Ok(Validity::Contingent))
        }
    }

    /// A cancellation that arrives inside the implication check reaches the check's result as a
    /// stop; the proof publishes it as `stopped`, as it does every cancellation, and does not
    /// fail with a `ProofError`. Only the destination's obligation `f(X) = X` mentions `gtInt`,
    /// so the solver cancels while the implication check simplifies that obligation.
    /// A claim whose constraints have no definedness-explicit form is refused, not proven, and
    /// keeps its refusal when it is renamed apart for an application as a circularity.
    #[test]
    fn a_refused_claim_is_not_proven_and_its_renaming_keeps_the_refusal() {
        let definition = conditional_identity_definition();
        let state = term(&definition, "pair{}(X:SortInt{}, Y:SortInt{})");
        let claim = ReachabilityClaim {
            lhs: Pattern {
                term: state.clone(),
                constraints: Vec::new(),
            },
            rhs: vec![Pattern {
                term: state.clone(),
                constraints: Vec::new(),
            }],
            existentials: BTreeSet::new(),
            mode: ReachabilityMode::AllPath,
            attributes: crate::claim::ClaimAttributes {
                label: Some("refused".into()),
                unique_id: "refused".into(),
                trusted: false,
                source: None,
                location: None,
                sentence: 0,
            },
            unstated: Some(crate::definition::UnstatedDefinedness::TermReadAsPredicate),
            open_literals: Vec::new(),
            requires_reads: crate::rule::RequiresReads::default(),
            ensures_reads: crate::rule::RequiresReads::default(),
            frontend_readings: Vec::new(),
        };
        let refused = super::prove_claim(
            &definition,
            &claim,
            &[],
            ProofOptions::default(),
            &crate::smt::NoSolver,
        );
        assert!(
            matches!(
                refused,
                Err(ProofError::UnstatedDefinedness(
                    crate::definition::UnstatedDefinedness::TermReadAsPredicate
                ))
            ),
            "{refused:?}"
        );
        let subject = Pattern {
            term: state,
            constraints: Vec::new(),
        };
        let renamed = freshen_claim(&claim, &subject, &mut crate::fresh::FreshCounter::default());
        assert_eq!(renamed.unstated, claim.unstated);
    }

    #[test]
    fn a_cancellation_during_the_implication_check_is_published_as_the_proofs_stop() {
        let definition = conditional_identity_definition();
        let state = term(&definition, "pair{}(X:SortInt{}, Y:SortInt{})");
        let claim = ReachabilityClaim {
            lhs: Pattern {
                term: state.clone(),
                constraints: Vec::new(),
            },
            rhs: vec![Pattern {
                term: state,
                constraints: vec![crate::rule::Predicate::Equals(
                    term(&definition, "f{}(X:SortInt{})"),
                    term(&definition, "X:SortInt{}"),
                )],
            }],
            existentials: BTreeSet::new(),
            mode: ReachabilityMode::OnePath,
            attributes: crate::claim::ClaimAttributes {
                label: Some("conditional-identity".into()),
                unique_id: "conditional-identity".into(),
                trusted: false,
                source: None,
                location: None,
                sentence: 0,
            },
            unstated: None,
            open_literals: Vec::new(),
            requires_reads: crate::rule::RequiresReads::default(),
            ensures_reads: crate::rule::RequiresReads::default(),
            frontend_readings: Vec::new(),
        };
        let prove = |cancels| {
            let token = crate::stop::CancellationToken::new();
            let solver = CancelOnCondition {
                token: token.clone(),
                cancels,
                condition_queries: std::sync::atomic::AtomicUsize::new(0),
            };
            let result = token.scope(|| {
                super::prove_claim(&definition, &claim, &[], ProofOptions::default(), &solver)
            });
            let queries = solver
                .condition_queries
                .load(std::sync::atomic::Ordering::SeqCst);
            (result, queries, token.is_cancelled())
        };

        let (uncancelled, queries, _) = prove(false);
        let uncancelled = uncancelled.expect("the uncancelled proof ends");
        assert_eq!(uncancelled.stopped, None, "{uncancelled:#?}");
        assert!(queries > 0, "the implication check asks about `gtInt`");

        let (cancelled, _, was_cancelled) = prove(true);
        assert!(was_cancelled);
        let cancelled = cancelled.expect("a cancellation is the proof's stop, not its error");
        assert_eq!(
            cancelled.stopped,
            Some(StopCause::Cancelled),
            "{cancelled:#?}"
        );
        assert!(cancelled.leaves.is_empty(), "{cancelled:#?}");
        assert_eq!(
            cancelled.status,
            ProofStatus::Indeterminate,
            "{cancelled:#?}"
        );
    }

    #[test]
    fn discards_a_proof_step_that_exceeds_its_manual_timeout() {
        let claims = modal_claim(ReachabilityMode::OnePath, "a", "a", false);
        let definition = definition("", &claims);

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-a"),
            ProofOptions {
                step_timeout: Some(Duration::from_millis(1)),
                ..ProofOptions::default()
            },
            &SlowSolver,
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Indeterminate);
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                outcome: ProofLeafOutcome::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(timeout))),
                ..
            }] if *timeout == Duration::from_millis(1)
        ));
        assert_eq!(
            result.stopped,
            Some(StopCause::Deadline(StepTimeoutMode::Manual(
                Duration::from_millis(1)
            )))
        );
    }

    #[test]
    fn interrupts_native_hook_evaluation_at_the_step_deadline() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortState{} []
                hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.pow")]
                symbol state{}(SortInt{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                alias weakExistsFinally{S}(S) : S
                    where weakExistsFinally{S}(@X:S) := @X:S []
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(
                        \top{SortState{}}(),
                        state{}(
                            pow{}(
                                \dv{SortInt{}}("2"),
                                \dv{SortInt{}}("10")
                            )
                        )
                    ),
                    weakExistsFinally{SortState{}}(
                        \and{SortState{}}(done{}(), \top{SortState{}}())
                    )
                ) [label{}("native-hook-timeout")]
            endmodule []"#,
        )
        .expect("native hook claim should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("native hook claim should internalize");

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions {
                step_timeout: Some(Duration::ZERO),
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .expect("timeout should be a proof outcome");

        assert_eq!(result.status, ProofStatus::Indeterminate);
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                outcome: ProofLeafOutcome::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(timeout))),
                ..
            }] if timeout.is_zero()
        ));
        assert_eq!(
            result.stopped,
            Some(StopCause::Deadline(StepTimeoutMode::Manual(Duration::ZERO)))
        );
    }

    #[test]
    fn interrupts_an_equation_loop_at_the_step_deadline() {
        // `spin(X) = spin(s(X))` never reaches a value, calls no hook and never reaches a term
        // twice; with no iteration bound only the step deadline ends the loop-head
        // simplification.
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortT{} []
                sort SortState{} []
                symbol a{}() : SortT{} [constructor{}(), total{}()]
                symbol b{}() : SortT{} [constructor{}(), total{}()]
                symbol s{}(SortT{}) : SortT{} [constructor{}(), total{}()]
                symbol spin{}(SortT{}) : SortInt{} [function{}()]
                symbol state{}(SortInt{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                alias weakExistsFinally{S}(S) : S
                    where weakExistsFinally{S}(@X:S) := @X:S []
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortT{}, R}(X0:SortT{}, Y:SortT{}), \top{R}())),
                    \equals{SortInt{}, R}(spin{}(X0:SortT{}), \and{SortInt{}}(spin{}(s{}(Y:SortT{})), \top{SortInt{}}()))
                ) [label{}("spin-s")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(\top{SortState{}}(), state{}(spin{}(a{}()))),
                    weakExistsFinally{SortState{}}(
                        \and{SortState{}}(done{}(), \top{SortState{}}())
                    )
                ) [label{}("equation-loop-timeout")]
            endmodule []"#,
        )
        .expect("equation loop claim should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("equation loop claim should internalize");
        let step_timeout = Duration::from_millis(50);
        let (sender, receiver) = std::sync::mpsc::channel();
        thread::spawn(move || {
            let result = prove_claim(
                &definition,
                &definition.reachability_claims()[0],
                ProofOptions {
                    max_simplification_iterations: usize::MAX,
                    step_timeout: Some(step_timeout),
                    ..ProofOptions::default()
                },
                &NoSolver,
            );
            let _ = sender.send(result);
        });

        let result = receiver
            .recv_timeout(Duration::from_secs(120))
            .expect("the step deadline should end the equation loop")
            .expect("timeout should be a proof outcome");

        assert_eq!(result.status, ProofStatus::Indeterminate);
        assert!(matches!(
            result.leaves.as_slice(),
            [ProofLeaf {
                outcome: ProofLeafOutcome::Stopped(StopCause::Deadline(StepTimeoutMode::Manual(timeout))),
                ..
            }] if *timeout == step_timeout
        ));
        assert_eq!(
            result.stopped,
            Some(StopCause::Deadline(StepTimeoutMode::Manual(step_timeout)))
        );
    }

    #[test]
    fn accepts_trusted_claims_without_exploration() {
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "b", true);
        let definition = definition("", &claims);

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Proven);
        assert_eq!(result.explored_states, 0);
        assert!(matches!(
            result.leaves[0].outcome,
            ProofLeafOutcome::Trusted
        ));
    }

    #[test]
    fn distinguishes_existential_and_universal_rewrite_paths() {
        // a-to-b is declared first, so the one-path proof follows it; the all-path proof
        // explores the a-to-c path as well and finds it stuck at c.
        let claims = [
            modal_claim(ReachabilityMode::OnePath, "a", "b", false),
            modal_claim(ReachabilityMode::AllPath, "a", "b", false),
        ]
        .join("\n");
        let definition = definition(A_TO_B_AND_C, &claims);

        let one_path = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-b"),
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();
        let all_path = prove_claim(
            &definition,
            claim_with_label(&definition, "all-a-b"),
            ProofOptions {
                max_counterexamples: 2,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();

        assert_eq!(one_path.status, ProofStatus::Proven);
        assert_eq!(one_path.explored_states, 2);
        assert!(one_path.leaves.iter().all(|leaf| {
            leaf.trace
                .iter()
                .all(|entry| entry.label.as_deref() != Some("a-to-c"))
        }));
        // The stuck `c` first, then the proven `b`.
        assert_eq!(all_path.status, ProofStatus::Disproved);
        assert!(
            matches!(all_path.leaves.as_slice(), [stuck, proven]
                if stuck.outcome == ProofLeafOutcome::Stuck
                    && stuck.certified
                    && stuck.pattern.term == term(&definition, "c{}()")
                    && matches!(proven.outcome, ProofLeafOutcome::Proven(_))),
            "{all_path:#?}"
        );
        assert_eq!(all_path.unexplored_states, 0);
    }

    #[test]
    fn circularities_use_only_claims_at_least_as_strong_as_the_goal() {
        for (goal_mode, lemma_mode, expected) in [
            (
                ReachabilityMode::OnePath,
                ReachabilityMode::AllPath,
                ProofStatus::Proven,
            ),
            (
                ReachabilityMode::AllPath,
                ReachabilityMode::OnePath,
                ProofStatus::Disproved,
            ),
        ] {
            let claims = [
                modal_claim(goal_mode, "a", "c", false),
                modal_claim(lemma_mode, "b", "c", true),
            ]
            .join("\n");
            let definition = definition(A_TO_B, &claims);
            let goal = &definition.reachability_claims()[0];
            let result = prove_claim(&definition, goal, ProofOptions::default(), &NoSolver)
                .expect("claim should execute");
            let lemma_label = format!(
                "{}-b-c",
                if lemma_mode == ReachabilityMode::AllPath {
                    "all"
                } else {
                    "one"
                }
            );
            assert_eq!(
                result.status, expected,
                "{goal_mode:?} with {lemma_mode:?}: {result:#?}"
            );
            assert_eq!(
                result
                    .leaves
                    .iter()
                    .any(|leaf| leaf.trace.iter().any(|entry| {
                        entry.kind == TraceKind::Claim
                            && entry.label.as_deref() == Some(lemma_label.as_str())
                    })),
                expected == ProofStatus::Proven,
            );
        }
    }

    #[test]
    fn limits_live_breadth_and_collected_counterexamples() {
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "c", false);
        let definition = definition(A_TO_B_AND_C, &claims);
        let claim = &definition.reachability_claims()[0];

        let breadth_limited = prove_claim(
            &definition,
            claim,
            ProofOptions {
                breadth_limit: Some(1),
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();
        assert_eq!(breadth_limited.status, ProofStatus::BreadthBound);
        assert_eq!(breadth_limited.explored_states, 1);
        assert_eq!(breadth_limited.unexplored_states, 2);
        // Both pending states are `BreadthBound` leaves; one is reported, the first in the
        // canonical order of leaves, and both when two are asked for.
        assert!(
            matches!(breadth_limited.leaves.as_slice(), [leaf]
                if leaf.outcome == ProofLeafOutcome::BreadthBound
                    && leaf.pattern.term == term(&definition, "b{}()")),
            "{breadth_limited:#?}"
        );
        let both = prove_claim(
            &definition,
            claim,
            ProofOptions {
                breadth_limit: Some(1),
                max_counterexamples: 2,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();
        assert_eq!(
            both.leaves
                .iter()
                .map(|leaf| (leaf.outcome.clone(), leaf.pattern.term.clone()))
                .collect::<Vec<_>>(),
            [
                (ProofLeafOutcome::BreadthBound, term(&definition, "b{}()")),
                (ProofLeafOutcome::BreadthBound, term(&definition, "c{}()")),
            ]
        );

        // The default limit of one leaf that is not proven: the stuck b leaf at depth 1 is the
        // horizon, and the search explores every state at most that deep, so the c path too:
        // the counterexample is reported first, then the proven c.
        let limited = prove_claim(&definition, claim, ProofOptions::default(), &NoSolver).unwrap();
        assert_eq!(limited.status, ProofStatus::Disproved);
        assert!(
            matches!(limited.leaves.as_slice(), [stuck, proven]
                if stuck.certified
                    && stuck.pattern.term == term(&definition, "b{}()")
                    && proven.pattern.term == term(&definition, "c{}()")),
            "{limited:#?}"
        );
        assert_eq!(limited.unexplored_states, 0);
    }

    /// A computation `kseq(go(), T)` with a value cell: `go` consumes the item and writes `b`,
    /// and `more` consumes one more `go` under `b`. The claim says `c` is written; no step writes
    /// it.
    const TERMINAL_INSTANCE: &str = r#"
        sort SortK{} []
        sort SortKItem{} []
        symbol dotk{}() : SortK{} [constructor{}()]
        symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}()]
        symbol go{}() : SortKItem{} [constructor{}()]
        symbol cfg{}(SortK{}, SortS{}) : SortS{} [constructor{}()]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(cfg{}(kseq{}(go{}(), T:SortK{}), a{}()), \top{SortS{}}()),
            \and{SortS{}}(cfg{}(T:SortK{}, b{}()), \top{SortS{}}())
        ) [label{}("go")]
        axiom{} \rewrites{SortS{}}(
            \and{SortS{}}(cfg{}(kseq{}(go{}(), T:SortK{}), b{}()), \top{SortS{}}()),
            \and{SortS{}}(cfg{}(T:SortK{}, b{}()), \top{SortS{}}())
        ) [label{}("more")]
    "#;

    const NEVER_C: &str = r#"
        claim{} \implies{SortS{}}(
            \and{SortS{}}(\top{SortS{}}(), cfg{}(kseq{}(go{}(), T:SortK{}), a{}())),
            weakAlwaysFinally{SortS{}}(\and{SortS{}}(cfg{}(T:SortK{}, c{}()), \top{SortS{}}()))
        ) [label{}("never-c")]
    "#;

    /// After `go`, the state `cfg(T, b())` mismatches the destination `cfg(T, c())` at the
    /// constructors `b` and `c`, under every instance of `T`: no instance is in the destination.
    /// It still has successors (where `T` holds another `go`), so it is no dead end, but its
    /// terminal instance `cfg(.K, b())` has none: the claim is disproved at depth 1, with that
    /// instance as the leaf. Without the certification at a term mismatch the claim is
    /// indeterminate (the narrowing of `T` is undecided without a solver).
    #[test]
    fn a_term_mismatch_certifies_the_terminal_instance_of_a_symbolic_state() {
        let definition = definition(TERMINAL_INSTANCE, NEVER_C);
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "never-c"),
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();
        assert_eq!(result.status, ProofStatus::Disproved, "{result:#?}");
        let [leaf] = result.leaves.as_slice() else {
            panic!("expected one leaf, found {result:#?}");
        };
        assert!(leaf.certified, "{leaf:#?}");
        assert_eq!(leaf.depth, 1, "{leaf:#?}");
        assert_eq!(
            leaf.pattern.term,
            term(&definition, "cfg{}(dotk{}(), b{}())"),
            "{leaf:#?}"
        );
    }

    /// With the trusted claim `cfg(.K, b()) => cfg(.K, c())`, the terminal instance of
    /// `cfg(T, b())` reaches the destination by an assumption of the proof, so it refutes nothing:
    /// the claim applies to the state where `T` is `.K`, and no leaf is certified, whatever else
    /// the claim comes to.
    #[test]
    fn a_trusted_claim_on_the_terminal_instance_keeps_it_from_refuting_the_claim() {
        let trusted = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), cfg{}(dotk{}(), b{}())),
                weakAlwaysFinally{SortS{}}(\and{SortS{}}(cfg{}(dotk{}(), c{}()), \top{SortS{}}()))
            ) [label{}("empty-b-reaches-c"), trusted{}()]
        "#;
        let definition = definition(TERMINAL_INSTANCE, &format!("{NEVER_C}{trusted}"));
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "never-c"),
            ProofOptions {
                max_depth: 4,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();
        assert_ne!(result.status, ProofStatus::Disproved, "{result:#?}");
        assert!(
            result.leaves.iter().all(|leaf| !leaf.certified),
            "{result:#?}"
        );
    }

    /// `start(N)` steps to `start(N - 1)` by either of two rules while `N > 0`, so its search tree
    /// below `start(40)` has `2^40` states at depth 40, each the stuck `start(0)`, a certified
    /// refutation of `start(40) => c()`. Depth-first, the first-found strategy, ends at its first
    /// leaf that is not proven: 41 states, where a horizon of depth 40 would explore all of them.
    #[test]
    fn a_depth_first_proof_ends_at_its_first_leaf_that_is_not_proven() {
        let rules = r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
            hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
            symbol start{}(SortInt{}) : SortS{} [constructor{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    start{}(N:SortInt{}),
                    \equals{SortBool{}, SortS{}}(
                        gtInt{}(N:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                \and{SortS{}}(start{}(subInt{}(N:SortInt{}, \dv{SortInt{}}("1"))), \top{SortS{}}())
            ) [label{}("down-one")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    start{}(N:SortInt{}),
                    \equals{SortBool{}, SortS{}}(
                        gtInt{}(N:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                    )
                ),
                \and{SortS{}}(start{}(subInt{}(N:SortInt{}, \dv{SortInt{}}("1"))), \top{SortS{}}())
            ) [label{}("down-two")]
        "#;
        let claims = r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(\top{SortS{}}(), start{}(\dv{SortInt{}}("40"))),
                weakAlwaysFinally{SortS{}}(\and{SortS{}}(c{}(), \top{SortS{}}()))
            ) [label{}("forty")]
        "#;
        let definition = definition(rules, claims);
        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "forty"),
            ProofOptions {
                search_order: ProofSearchOrder::DepthFirst,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();
        assert_eq!(result.status, ProofStatus::Disproved, "{result:#?}");
        assert_eq!(result.explored_states, 41, "{result:#?}");
        assert!(
            matches!(result.leaves.as_slice(), [leaf] if leaf.certified && leaf.depth == 40),
            "{result:#?}"
        );
    }

    #[test]
    fn rejects_a_zero_counterexample_limit() {
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "b", false);
        let definition = definition("", &claims);
        assert_eq!(
            prove_claim(
                &definition,
                &definition.reachability_claims()[0],
                ProofOptions {
                    max_counterexamples: 0,
                    ..ProofOptions::default()
                },
                &NoSolver,
            ),
            Err(ProofError::ZeroCounterexampleLimit)
        );
        assert_eq!(
            ProofError::ZeroCounterexampleLimit.to_string(),
            "the counterexample limit is 0, and a proof needs a limit of at least 1"
        );
    }

    #[test]
    fn supports_breadth_first_and_depth_first_proof_search() {
        let rules = r#"
            symbol d{}() : SortS{} [constructor{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()), b{}()
            ) [label{}("a-to-b")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()), d{}()
            ) [label{}("a-to-d")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(b{}(), \top{SortS{}}()), c{}()
            ) [label{}("b-to-c")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(d{}(), \top{SortS{}}()), c{}()
            ) [label{}("d-to-c")]
        "#;
        let claims = modal_claim(ReachabilityMode::AllPath, "a", "c", false);
        let definition = definition(rules, &claims);
        let claim = &definition.reachability_claims()[0];

        let breadth_first = prove_claim(
            &definition,
            claim,
            ProofOptions {
                search_order: ProofSearchOrder::BreadthFirst,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();
        let depth_first = prove_claim(
            &definition,
            claim,
            ProofOptions {
                search_order: ProofSearchOrder::DepthFirst,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();

        assert_eq!(breadth_first.status, ProofStatus::Proven);
        assert_eq!(depth_first.status, ProofStatus::Proven);
        assert_eq!(breadth_first.explored_states, 5);
        assert_eq!(depth_first.explored_states, 5);
        assert_ne!(breadth_first.leaves[0].trace, depth_first.leaves[0].trace);
    }

    #[test]
    fn a_refuted_current_target_continues_to_a_semantic_terminal() {
        let claims = r#"claim{} \implies{SortS{}}(
            \and{SortS{}}(\top{SortS{}}(), a{}()),
            weakExistsFinally{SortS{}}(
                \and{SortS{}}(a{}(), \bottom{SortS{}}())
            )
        ) [label{}("one-a-a")]"#;
        let definition = definition(A_TO_B, claims);

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "one-a-a"),
            ProofOptions::default(),
            &NoSolver,
        )
        .unwrap();

        // `a` has the one successor `b`, which has none and is outside the empty destination:
        // the only path from `a` never reaches it, so the one-path claim is refuted.
        assert_eq!(result.status, ProofStatus::Disproved);
        assert_eq!(result.explored_states, 2);
        assert_eq!(result.leaves[0].depth, 1);
        assert!(result.leaves[0].certified);
    }

    #[test]
    fn applies_guarded_claim_circularities_only_after_a_semantic_step() {
        let claims = modal_claim(ReachabilityMode::OnePath, "a", "b", false);
        let definition = definition(A_TO_A, &claims);

        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions {
                max_depth: 3,
                ..ProofOptions::default()
            },
            &NoSolver,
        )
        .unwrap();

        assert_eq!(result.status, ProofStatus::Proven);
        assert_eq!(result.leaves[0].depth, 2);
        assert_eq!(
            result.leaves[0]
                .trace
                .iter()
                .map(|entry| entry.kind)
                .collect::<Vec<_>>(),
            vec![TraceKind::Rewrite, TraceKind::Claim]
        );
    }

    #[test]
    #[cfg(feature = "z3")]
    fn applies_a_partially_matching_claim_and_closes_its_remainder_by_rules() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortV{} []
                sort SortS{} []
                symbol va{}() : SortV{} [constructor{}()]
                symbol vb{}() : SortV{} [constructor{}()]
                symbol vc{}() : SortV{} [constructor{}()]
                axiom{} \or{SortV{}}(
                    va{}(), vb{}(), vc{}(), \bottom{SortV{}}()
                ) [constructor{}()]
                symbol init{}(SortV{}) : SortS{} [constructor{}()]
                symbol start{}(SortV{}) : SortS{} [constructor{}()]
                symbol done{}() : SortS{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(init{}(X:SortV{}), \top{SortS{}}()),
                    start{}(X:SortV{})
                ) [label{}("init")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(vb{}()), \top{SortS{}}()),
                    done{}()
                ) [label{}("b")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(vc{}()), \top{SortS{}}()),
                    done{}()
                ) [label{}("c")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(init{}(X:SortV{}), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(done{}())
                ) [label{}("main")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(start{}(va{}()), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(done{}())
                ) [label{}("a-case"), trusted{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");

        let result = prove_claim(
            &definition,
            claim_with_label(&definition, "main"),
            ProofOptions::default(),
            &solver,
        )
        .expect("claim should execute");

        assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
        let claimed = result
            .leaves
            .iter()
            .find(|leaf| {
                leaf.trace.iter().any(|entry| {
                    entry.kind == TraceKind::Claim && entry.label.as_deref() == Some("a-case")
                })
            })
            .expect("the trusted claim covers the `va` sub-case");
        assert!(claimed.pattern.constraints.iter().any(|predicate| {
            matches!(predicate, crate::rule::Predicate::Equals(left, _)
                if matches!(left.kind(), TermKind::Variable(_)))
        }));
        assert!(result.leaves.iter().any(|leaf| {
            leaf.trace.iter().any(|entry| {
                entry.kind == TraceKind::Remainder && entry.unique_id.starts_with("claim:")
            })
        }));
        assert_eq!(result.unexplored_states, 0);
    }

    #[cfg(feature = "z3")]
    fn overlapping_claim_remainder_definition(
        mode: ReachabilityMode,
        reverse_claims: bool,
        include_summary_rules: bool,
        include_d_rule: bool,
        include_initial_step: bool,
    ) -> BackendDefinition {
        let modality = match mode {
            ReachabilityMode::OnePath => "weakExistsFinally",
            ReachabilityMode::AllPath => "weakAlwaysFinally",
        };
        let initial = if include_initial_step {
            "init{}(X:SortInt{})"
        } else {
            "start{}(X:SortInt{})"
        };
        let init_rule = include_initial_step.then_some(
            r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(init{}(X:SortInt{}), \top{SortS{}}()),
                    start{}(X:SortInt{})
                ) [label{}("init")]
            "#,
        );
        let d_rule = include_d_rule.then_some(
            r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        start{}(\dv{SortInt{}}("3")),
                        \top{SortS{}}()
                    ),
                    done{}()
                ) [label{}("d-case")]
            "#,
        );
        let ab_rule = r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        start{}(X:SortInt{}),
                        \or{SortS{}}(
                            \equals{SortInt{}, SortS{}}(
                                X:SortInt{}, \dv{SortInt{}}("0")
                            ),
                            \equals{SortInt{}, SortS{}}(
                                X:SortInt{}, \dv{SortInt{}}("1")
                            ),
                            \bottom{SortS{}}()
                        )
                    ),
                    done{}()
                ) [label{}("ab-semantics")]
            "#;
        let bc_rule = r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        start{}(X:SortInt{}),
                        \or{SortS{}}(
                            \equals{SortInt{}, SortS{}}(
                                X:SortInt{}, \dv{SortInt{}}("1")
                            ),
                            \equals{SortInt{}, SortS{}}(
                                X:SortInt{}, \dv{SortInt{}}("2")
                            ),
                            \bottom{SortS{}}()
                        )
                    ),
                    done{}()
                ) [label{}("bc-semantics")]
            "#;
        let summary_rules = include_summary_rules.then(|| {
            if reverse_claims {
                format!("{bc_rule}\n{ab_rule}")
            } else {
                format!("{ab_rule}\n{bc_rule}")
            }
        });
        let ab = format!(
            r#"
                claim{{}} \implies{{SortS{{}}}}(
                    \and{{SortS{{}}}}(
                        start{{}}(X:SortInt{{}}),
                        \or{{SortS{{}}}}(
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("0")
                            ),
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("1")
                            ),
                            \bottom{{SortS{{}}}}()
                        )
                    ),
                    {modality}{{SortS{{}}}}(done{{}}())
                ) [label{{}}("ab"), trusted{{}}()]
            "#,
        );
        let bc = format!(
            r#"
                claim{{}} \implies{{SortS{{}}}}(
                    \and{{SortS{{}}}}(
                        start{{}}(X:SortInt{{}}),
                        \or{{SortS{{}}}}(
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("1")
                            ),
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("2")
                            ),
                            \bottom{{SortS{{}}}}()
                        )
                    ),
                    {modality}{{SortS{{}}}}(done{{}}())
                ) [label{{}}("bc"), trusted{{}}()]
            "#,
        );
        let summaries = if reverse_claims {
            format!("{bc}\n{ab}")
        } else {
            format!("{ab}\n{bc}")
        };
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                sort SortS{{}} []
                symbol init{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}()]
                symbol start{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}()]
                symbol done{{}}() : SortS{{}} [constructor{{}}()]
                alias weakExistsFinally{{S}}(S) : S
                    where weakExistsFinally{{S}}(@X:S) := @X:S []
                alias weakAlwaysFinally{{S}}(S) : S
                    where weakAlwaysFinally{{S}}(@X:S) := @X:S []
                {init_rule}
                {summary_rules}
                {d_rule}
                claim{{}} \implies{{SortS{{}}}}(
                    \and{{SortS{{}}}}(
                        {initial},
                        \or{{SortS{{}}}}(
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("0")
                            ),
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("1")
                            ),
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("2")
                            ),
                            \equals{{SortInt{{}}, SortS{{}}}}(
                                X:SortInt{{}}, \dv{{SortInt{{}}}}("3")
                            ),
                            \bottom{{SortS{{}}}}()
                        )
                    ),
                    {modality}{{SortS{{}}}}(done{{}}())
                ) [label{{}}("main")]
                {summaries}
            endmodule []"#,
            init_rule = init_rule.unwrap_or_default(),
            summary_rules = summary_rules.as_deref().unwrap_or_default(),
            d_rule = d_rule.unwrap_or_default(),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    #[test]
    #[cfg(feature = "z3")]
    fn overlapping_claim_remainders_preserve_coverage_in_both_modes_and_orders() {
        for mode in [ReachabilityMode::OnePath, ReachabilityMode::AllPath] {
            for reverse_claims in [false, true] {
                let definition =
                    overlapping_claim_remainder_definition(mode, reverse_claims, true, true, true);
                let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
                let result = prove_claim(
                    &definition,
                    claim_with_label(&definition, "main"),
                    ProofOptions::default(),
                    &solver,
                )
                .expect("claim should execute");

                assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
                // Claims are tried in declaration order; the first covers its guarded sub-case
                // and its complement reaches the second.
                let (first, second) = if reverse_claims {
                    ("bc", "ab")
                } else {
                    ("ab", "bc")
                };
                assert!(
                    result.leaves.iter().all(|leaf| {
                        matches!(
                            leaf.trace.first(),
                            Some(TraceEntry {
                                kind: TraceKind::Rewrite,
                                label: Some(label),
                                ..
                            }) if label == "init"
                        )
                    }),
                    "every proof branch must start with semantic progress: {result:#?}"
                );
                assert!(
                    result
                        .leaves
                        .iter()
                        .any(|leaf| leaf.trace.iter().any(|entry| {
                            entry.kind == TraceKind::Claim && entry.label.as_deref() == Some(first)
                        })),
                    "the first summary must cover its guarded sub-case: {result:#?}"
                );
                assert!(
                    result.leaves.iter().any(|leaf| {
                        matches!(
                            leaf.trace.as_slice(),
                            [
                                TraceEntry { kind: TraceKind::Rewrite, label: Some(init), .. },
                                TraceEntry { kind: TraceKind::Remainder, .. },
                                TraceEntry { kind: TraceKind::Claim, label: Some(claim), .. },
                            ] if init == "init" && claim == second
                        )
                    }),
                    "the first complement must reach the second summary: {result:#?}"
                );
                assert!(
                    result.leaves.iter().any(|leaf| {
                        matches!(
                            leaf.trace.as_slice(),
                            [
                                TraceEntry { kind: TraceKind::Rewrite, label: Some(init), .. },
                                TraceEntry { kind: TraceKind::Remainder, .. },
                                TraceEntry { kind: TraceKind::Remainder, .. },
                                TraceEntry { kind: TraceKind::Rewrite, label: Some(finish), .. },
                            ] if init == "init" && finish == "d-case"
                        )
                    }),
                    "the complement of both summaries must reach the d rule: {result:#?}"
                );
                assert!(
                    result.leaves.iter().all(|leaf| {
                        !leaf.trace.iter().any(|entry| {
                            entry.label.as_deref() == Some("ab-semantics")
                                || entry.label.as_deref() == Some("bc-semantics")
                        })
                    }),
                    "the main witness must exercise claims before summary rules: {result:#?}"
                );
            }
        }
    }

    #[test]
    #[cfg(feature = "z3")]
    fn overlapping_claim_summaries_are_independently_semantically_valid() {
        for mode in [ReachabilityMode::OnePath, ReachabilityMode::AllPath] {
            for reverse_claims in [false, true] {
                let definition =
                    overlapping_claim_remainder_definition(mode, reverse_claims, true, true, true);
                let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
                let mut claim = claim_with_label(&definition, "ab").clone();
                claim.attributes.trusted = false;
                let result =
                    super::prove_claim(&definition, &claim, &[], ProofOptions::default(), &solver)
                        .expect("claim should execute without circularities");

                assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
                assert!(
                    result.leaves.iter().all(|leaf| {
                        leaf.trace
                            .iter()
                            .all(|entry| entry.kind != TraceKind::Claim)
                            && leaf
                                .trace
                                .iter()
                                .any(|entry| entry.kind == TraceKind::Rewrite)
                    }),
                    "each summary must be proved from semantics alone: {result:#?}"
                );
            }
        }
    }

    #[test]
    #[cfg(feature = "z3")]
    fn overlapping_claim_remainders_require_complement_coverage_and_semantic_progress() {
        for mode in [ReachabilityMode::OnePath, ReachabilityMode::AllPath] {
            let without_d = overlapping_claim_remainder_definition(mode, false, true, false, true);
            let solver = crate::smt::Z3Solver::new(&without_d).expect("Z3 should initialize");
            let result = prove_claim(
                &without_d,
                claim_with_label(&without_d, "main"),
                ProofOptions::default(),
                &solver,
            )
            .expect("claim should execute");

            // Over the integers the uncovered `X` outside {0, 1, 2} is a certified refutation in
            // both modes: `init(3)` has the one successor `start(3)`, which has none, so no path
            // reaches `done`. The one-path trace follows a step on which one rule applies.
            let expected = ProofStatus::Disproved;
            assert_eq!(result.status, expected, "{result:#?}");
            assert!(
                result.leaves.iter().any(|leaf| {
                    matches!(leaf.outcome, ProofLeafOutcome::Stuck)
                        && leaf
                            .trace
                            .iter()
                            .filter(|entry| entry.kind == TraceKind::Remainder)
                            .count()
                            == 2
                }),
                "the uncovered d complement must remain visible: {result:#?}"
            );

            let without_progress =
                overlapping_claim_remainder_definition(mode, false, false, true, false);
            let solver =
                crate::smt::Z3Solver::new(&without_progress).expect("Z3 should initialize");
            let result = prove_claim(
                &without_progress,
                claim_with_label(&without_progress, "main"),
                ProofOptions::default(),
                &solver,
            )
            .expect("claim should execute");

            assert_eq!(result.status, expected, "{result:#?}");
            assert!(
                result.leaves.iter().all(|leaf| {
                    leaf.trace
                        .iter()
                        .all(|entry| entry.kind != TraceKind::Claim)
                }),
                "claims must remain unavailable before a semantic step: {result:#?}"
            );
        }
    }

    /// A refuted remainder obligation covers none of that input region. Its complement
    /// continues to rewriting under the ordinary proof policy.
    #[test]
    fn partial_destination_remainders_continue_to_semantic_steps() {
        let definition = definition(
            r#"
            symbol start{}(SortS{}) : SortS{} [constructor{}()]
            symbol done{}(SortS{}) : SortS{} [constructor{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(start{}(X:SortS{}), \top{SortS{}}()),
                done{}(X:SortS{})
            ) [label{}("step")]
            "#,
            r#"
            claim{} \implies{SortS{}}(
                \and{SortS{}}(start{}(X:SortS{}), \top{SortS{}}()),
                weakAlwaysFinally{SortS{}}(done{}(a{}()))
            ) [label{}("partial-destination")]
            "#,
        );

        /// Refutes the destination obligation `a() = X` and decides nothing else, so the
        /// complement `¬(a() = X)` that the uncovered part carries stays undecided.
        struct RefutesTheObligation;
        impl SmtSolver for RefutesTheObligation {
            fn is_sat(
                &self,
                _predicates: &[crate::rule::Predicate],
                _substitution: &Substitution,
            ) -> Stoppable<Result<Satisfiability, SmtError>> {
                Ok(Ok(Satisfiability::Sat))
            }

            fn check_predicates(
                &self,
                _known: &[crate::rule::Predicate],
                _substitution: &Substitution,
                checked: &[crate::rule::Predicate],
            ) -> Stoppable<Result<Validity, SmtError>> {
                Ok(Ok(match checked {
                    [crate::rule::Predicate::Equals(..)] => Validity::Refuted,
                    _ => Validity::Unknown("undecided".into()),
                }))
            }
        }
        let refuted = RefutesTheObligation;
        let result = prove_claim(
            &definition,
            &definition.reachability_claims()[0],
            ProofOptions::default(),
            &refuted,
        )
        .expect("claim should execute");

        // The terminal leaf is not a certified refutation: X has an untranslated sort.
        assert_eq!(result.status, ProofStatus::Failed);
        assert!(result.leaves.iter().any(|leaf| {
            leaf.trace
                .iter()
                .any(|entry| entry.kind == TraceKind::Remainder)
                && leaf.pattern.constraints.iter().any(|predicate| {
                    matches!(
                        predicate,
                        crate::rule::Predicate::Not(inner)
                            if matches!(inner.as_ref(), crate::rule::Predicate::Equals(..))
                    )
                })
        }));
    }

    /// `a() => wrap(f(partial(b())))` with `f(I) => I` and the claim `a() => c()`: the
    /// successor's loop head applies the equation and carries `\ceil(partial(b()))`, which the
    /// constructor `wrap` entails. The stuck leaf is externalised in the simplifier's normal
    /// form without the conjunct. The equation fires inside the rewrite step's result
    /// simplification, and the externalisation applies nothing, so the trace has no
    /// simplification entry.
    #[test]
    fn a_stuck_leaf_is_externalised_in_the_simplifier_normal_form() {
        let definition = definition(
            r#"
            symbol wrap{}(SortS{}) : SortS{} [constructor{}()]
            symbol partial{}(SortS{}) : SortS{} [function{}()]
            symbol f{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                f{}(I:SortS{}), \and{SortS{}}(I:SortS{}, \top{SortS{}}())
            )) [label{}("identity"), simplification{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                wrap{}(f{}(partial{}(b{}())))
            ) [label{}("step")]
            "#,
            &modal_claim(ReachabilityMode::AllPath, "a", "c", false),
        );
        let claim = &definition.reachability_claims()[0];
        let options = ProofOptions {
            max_counterexamples: 2,
            ..ProofOptions::default()
        };

        // `partial(b())` is an unevaluated function application: the leaf may be empty. The
        // step carries its definedness, so the instances where it is undefined are a leaf of
        // their own. Without a solver nothing shows that either part exists: the undefined
        // part's leaf is the state the step was taken from, `Indeterminate` for the missing
        // solver and naming the rule, never `Trivial`; the defined part, which an empty
        // successor would make a failure of the step and an instance makes stuck, is
        // `Indeterminate` for its emptiness, never `Stuck`.
        let unsolved =
            prove_claim(&definition, claim, options, &NoSolver).expect("the claim should execute");
        assert_eq!(unsolved.status, ProofStatus::Indeterminate, "{unsolved:#?}");
        assert!(
            unsolved.leaves.iter().any(|leaf| matches!(
                &leaf.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(
                    IndeterminateReason::Smt {
                        rule_id,
                        error: SmtError::Unavailable,
                    }
                )) if rule_id == "step"
            )),
            "{unsolved:#?}"
        );
        assert!(
            unsolved.leaves.iter().any(|leaf| leaf.outcome
                == ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Emptiness(
                    SmtError::Unavailable
                ))),
            "{unsolved:#?}"
        );

        // A solver that shows both parts satisfiable: the undefined part is a `Trivial` leaf,
        // and the defined one is stuck. Both are reported.
        let result = prove_claim(&definition, claim, options, &satisfiable())
            .expect("the claim should execute");
        assert_eq!(result.status, ProofStatus::Failed, "{result:#?}");
        let [first, second] = result.leaves.as_slice() else {
            panic!("expected two leaves, found {:?}", result.leaves);
        };
        let (leaf, undefined) = if first.outcome == ProofLeafOutcome::Stuck {
            (first, second)
        } else {
            (second, first)
        };
        assert_eq!(
            undefined.outcome,
            ProofLeafOutcome::Trivial,
            "{undefined:#?}"
        );
        assert_eq!(leaf.outcome, ProofLeafOutcome::Stuck);
        assert_eq!(
            leaf.pattern.term,
            term(&definition, "wrap{}(partial{}(b{}()))")
        );
        assert_eq!(leaf.pattern.constraints, Vec::new(), "{leaf:#?}");
        let simplification_ids = leaf
            .trace
            .iter()
            .filter(|entry| entry.kind == TraceKind::Simplification)
            .map(|entry| entry.unique_id.as_str())
            .collect::<Vec<_>>();
        assert_eq!(simplification_ids, Vec::<&str>::new());
    }

    /// Two constants of `SortK`, rules `start(X) => mid(X)`, `mid(a) => end`, `mid(b) => fin`,
    /// the false claim `main: start(X) => end`, and the true trusted lemma
    /// `mid(Y) /\ Y = a => end` whose `Y = a` is spelled with a binder named `binder`:
    /// `\not(\exists binder. binder = a /\ \not(binder = Y))`.
    fn claim_capture_definition(binder: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                sort SortK{{}} []
                sort SortS{{}} []
                symbol a{{}}() : SortK{{}} [constructor{{}}(), functional{{}}()]
                symbol b{{}}() : SortK{{}} [constructor{{}}(), functional{{}}()]
                axiom{{}} \or{{SortK{{}}}}(a{{}}(), b{{}}()) [constructor{{}}()]
                symbol start{{}}(SortK{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol mid{{}}(SortK{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol end{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol fin{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                alias weakAlwaysFinally{{S}}(S) : S
                    where weakAlwaysFinally{{S}}(@X:S) := @X:S []
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(start{{}}(X:SortK{{}}), \top{{SortS{{}}}}()),
                    \and{{SortS{{}}}}(mid{{}}(X:SortK{{}}), \top{{SortS{{}}}}())) [label{{}}("r-start")]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(mid{{}}(a{{}}()), \top{{SortS{{}}}}()),
                    \and{{SortS{{}}}}(end{{}}(), \top{{SortS{{}}}}())) [label{{}}("r-a")]
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}(mid{{}}(b{{}}()), \top{{SortS{{}}}}()),
                    \and{{SortS{{}}}}(fin{{}}(), \top{{SortS{{}}}}())) [label{{}}("r-b")]
                claim{{}} \implies{{SortS{{}}}}(
                    \and{{SortS{{}}}}(start{{}}(X:SortK{{}}), \top{{SortS{{}}}}()),
                    weakAlwaysFinally{{SortS{{}}}}(end{{}}())) [label{{}}("main")]
                claim{{}} \implies{{SortS{{}}}}(
                    \and{{SortS{{}}}}(mid{{}}(Y:SortK{{}}),
                        \not{{SortS{{}}}}(\exists{{SortS{{}}}}({binder}:SortK{{}},
                            \and{{SortS{{}}}}(
                                \equals{{SortK{{}}, SortS{{}}}}({binder}:SortK{{}}, a{{}}()),
                                \not{{SortS{{}}}}(
                                    \equals{{SortK{{}}, SortS{{}}}}({binder}:SortK{{}}, Y:SortK{{}})))))),
                    weakAlwaysFinally{{SortS{{}}}}(end{{}}())) [label{{}}("lemma"), trusted{{}}()]
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// The lemma's binder spelled `X`, the name of the subject's variable in `mid(X)`.
    /// Matching binds the lemma's `Y` to `X`, and the substitution into
    /// `\not(\exists X. X = a /\ \not(X = Y))` must rename the binder, or it captures the
    /// subject's `X`, the requires becomes `\top`, and the false claim is proven. Every
    /// spelling answers as the `W` control.
    #[test]
    fn a_claim_binder_named_like_a_subject_variable_captures_nothing() {
        fn status(binder: &str, solver: Option<&str>) -> ProofStatus {
            let definition = claim_capture_definition(binder);
            let lemma = claim_with_label(&definition, "lemma");
            let prove = |solver: &dyn SmtSolver| {
                super::prove_claim(
                    &definition,
                    claim_with_label(&definition, "main"),
                    &[lemma],
                    ProofOptions::default(),
                    solver,
                )
                .expect("the claim should execute")
                .status
            };
            match solver {
                None => prove(&NoSolver),
                #[cfg(feature = "z3")]
                Some(_) => {
                    prove(&crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize"))
                }
                #[cfg(not(feature = "z3"))]
                Some(_) => unreachable!("Z3 runs only with the z3 feature"),
            }
        }
        let control = status("W", None);
        assert_ne!(control, ProofStatus::Proven);
        assert_eq!(status("X", None), control);
        #[cfg(feature = "z3")]
        for binder in ["W", "X"] {
            assert_eq!(
                status(binder, Some("z3")),
                ProofStatus::Failed,
                "binder {binder}"
            );
        }
    }

    /// A solver that answers its satisfiability queries from a script, in order, and every
    /// query after the script with `then`; every validity query is `Contingent`. It records the
    /// constraints of each satisfiability query.
    struct ScriptedSolver {
        script: std::cell::RefCell<std::collections::VecDeque<Result<Satisfiability, SmtError>>>,
        then: Result<Satisfiability, SmtError>,
        queries: std::cell::RefCell<Vec<Vec<crate::rule::Predicate>>>,
    }

    impl ScriptedSolver {
        fn new(
            script: impl IntoIterator<Item = Result<Satisfiability, SmtError>>,
            then: Result<Satisfiability, SmtError>,
        ) -> Self {
            Self {
                script: std::cell::RefCell::new(script.into_iter().collect()),
                then,
                queries: std::cell::RefCell::new(Vec::new()),
            }
        }

        /// Whether every scripted answer was given.
        fn spent(&self) -> bool {
            self.script.borrow().is_empty()
        }
    }

    impl SmtSolver for ScriptedSolver {
        fn is_sat(
            &self,
            predicates: &[crate::rule::Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            self.queries.borrow_mut().push(predicates.to_vec());
            Ok(self
                .script
                .borrow_mut()
                .pop_front()
                .unwrap_or_else(|| self.then.clone()))
        }

        fn check_predicates(
            &self,
            _known: &[crate::rule::Predicate],
            _substitution: &Substitution,
            _checked: &[crate::rule::Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(Validity::Contingent))
        }
    }

    fn unknown(reason: &str) -> Result<Satisfiability, SmtError> {
        Ok(Satisfiability::Unknown(reason.into()))
    }

    /// Claims from `start(X) ∧ X > 0`, whose emptiness only the solver decides, over `rules`:
    /// `stuck` to `done()`, which no rule reaches from `start(X)` when there is none; `covered`
    /// to `start(X)` itself, which covers the left-hand side before any step.
    fn emptiness_definition(rules: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                sort SortState{{}} []
                symbol start{{}}(SortInt{{}}) : SortState{{}} [constructor{{}}()]
                symbol done{{}}() : SortState{{}} [constructor{{}}()]
                hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
                alias weakAlwaysFinally{{S}}(S) : S
                    where weakAlwaysFinally{{S}}(@X:S) := @X:S []
                {rules}
                claim{{}} \implies{{SortState{{}}}}(
                    \and{{SortState{{}}}}(
                        start{{}}(X:SortInt{{}}),
                        \equals{{SortBool{{}}, SortState{{}}}}(
                            \dv{{SortBool{{}}}}("true"),
                            gtInt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0"))
                        )
                    ),
                    weakAlwaysFinally{{SortState{{}}}}(\and{{SortState{{}}}}(done{{}}(), \top{{SortState{{}}}}()))
                ) [label{{}}("stuck")]
                claim{{}} \implies{{SortState{{}}}}(
                    \and{{SortState{{}}}}(
                        start{{}}(X:SortInt{{}}),
                        \equals{{SortBool{{}}, SortState{{}}}}(
                            \dv{{SortBool{{}}}}("true"),
                            gtInt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0"))
                        )
                    ),
                    weakAlwaysFinally{{SortState{{}}}}(
                        \and{{SortState{{}}}}(start{{}}(X:SortInt{{}}), \top{{SortState{{}}}}())
                    )
                ) [label{{}}("covered")]
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// The claim's left-hand side, whose emptiness the solver leaves undecided, has no
    /// successor and is not in the destination. Empty, it would hold vacuously; with an
    /// instance, it is stuck. The failure rests on the instance, so the leaf is undecided with
    /// the solver's answer, never a `Stuck` failure or refutation. The contrast: `Sat` shows the
    /// instance, so the stuck leaf refutes the claim; `Unsat` shows none, so it holds.
    #[test]
    fn a_failure_resting_on_an_undecided_emptiness_is_undecided() {
        let definition = emptiness_definition("");
        let claim = claim_with_label(&definition, "stuck");
        for (solver, error) in [
            (
                Box::new(ScriptedSolver::new([], unknown("left side"))) as Box<dyn SmtSolver>,
                SmtError::Unknown("left side".into()),
            ),
            (Box::new(NoSolver), SmtError::Unavailable),
        ] {
            let result = prove_claim(&definition, claim, ProofOptions::default(), solver.as_ref())
                .expect("claim should execute");
            assert_eq!(result.status, ProofStatus::Indeterminate, "{result:#?}");
            assert!(
                matches!(
                    result.leaves.as_slice(),
                    [ProofLeaf {
                        outcome: ProofLeafOutcome::Indeterminate(
                            ProofIndeterminateReason::Emptiness(found)
                        ),
                        certified: false,
                        ..
                    }] if *found == error
                ),
                "{error:?}: {result:#?}"
            );
        }
        let shown = prove_claim(
            &definition,
            claim,
            ProofOptions::default(),
            &ScriptedSolver::new([], Ok(Satisfiability::Sat)),
        )
        .expect("claim should execute");
        assert_eq!(shown.status, ProofStatus::Disproved, "{shown:#?}");
        assert!(
            matches!(
                shown.leaves.as_slice(),
                [ProofLeaf {
                    outcome: ProofLeafOutcome::Stuck,
                    certified: true,
                    ..
                }]
            ),
            "{shown:#?}"
        );
        let empty = prove_claim(
            &definition,
            claim,
            ProofOptions::default(),
            &ScriptedSolver::new([], Ok(Satisfiability::Unsat)),
        )
        .expect("claim should execute");
        assert_eq!(empty.status, ProofStatus::Proven, "{empty:#?}");
    }

    /// The claim's left-hand side, whose emptiness the solver leaves undecided, is in the
    /// destination. Empty, it would hold vacuously; with an instance, the destination covers it.
    /// Both readings prove it, so the undecided emptiness changes nothing: the leaf is proven,
    /// as it is when the solver shows the left-hand side non-empty (`Sat`) or empty (`Unsat`).
    #[test]
    fn a_proof_holding_under_both_readings_of_an_undecided_emptiness_stands() {
        let definition = emptiness_definition("");
        let claim = claim_with_label(&definition, "covered");
        for answer in [
            unknown("left side"),
            Err(SmtError::Unavailable),
            Ok(Satisfiability::Sat),
            Ok(Satisfiability::Unsat),
        ] {
            let solver = ScriptedSolver::new([], answer.clone());
            let result = prove_claim(&definition, claim, ProofOptions::default(), &solver)
                .expect("claim should execute");
            assert_eq!(
                result.status,
                ProofStatus::Proven,
                "{answer:?}: {result:#?}"
            );
            assert!(
                result.leaves.iter().all(is_proven),
                "{answer:?}: {result:#?}"
            );
        }
    }

    /// A successor whose emptiness the solver leaves undecided, under a proof that does not
    /// allow vacuous results. Empty, it would be a failure of the step (its undefined step, or
    /// a vacuous path); with an instance, it is in the destination and proves the claim. Neither
    /// reading may stand, so it is an undecided leaf with the solver's answer. The contrast:
    /// `Sat` on the successor proves the claim, although the left-hand side's emptiness is
    /// undecided, since an empty left-hand side holds too; `Unsat` on the successor, after `Sat`
    /// on the left-hand side, shows the successor empty, and the proof is not proven. The
    /// successor's constraints are the left-hand side's, so that an undecided emptiness of the
    /// left-hand side would stand for the successor's (`UndecidedEmptiness`): the successor's
    /// query is undecided only after the left-hand side's was decided.
    #[test]
    fn a_successor_with_an_undecided_emptiness_is_undecided_without_vacuous_results() {
        let definition = emptiness_definition(
            r#"
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                \and{SortState{}}(done{}(), \top{SortState{}}())
            ) [label{}("finish")]
            "#,
        );
        let claim = claim_with_label(&definition, "stuck");
        // The left-hand side's emptiness query, the query of its destination check, then the
        // successor's emptiness query; every later query is `Sat`.
        let run = |left: Result<Satisfiability, SmtError>,
                   successor: Result<Satisfiability, SmtError>| {
            let solver = ScriptedSolver::new(
                [left, Ok(Satisfiability::Sat), successor],
                Ok(Satisfiability::Sat),
            );
            let result = prove_claim(&definition, claim, ProofOptions::default(), &solver)
                .expect("claim should execute");
            assert!(solver.spent(), "{:#?}", solver.queries.borrow());
            result
        };
        let undecided = run(Ok(Satisfiability::Sat), unknown("successor"));
        assert_eq!(
            undecided.status,
            ProofStatus::Indeterminate,
            "{undecided:#?}"
        );
        assert!(
            matches!(
                undecided.leaves.as_slice(),
                [ProofLeaf {
                    outcome: ProofLeafOutcome::Indeterminate(
                        ProofIndeterminateReason::Emptiness(SmtError::Unknown(reason))
                    ),
                    depth: 1,
                    ..
                }] if reason == "successor"
            ),
            "{undecided:#?}"
        );
        let shown = run(unknown("left side"), Ok(Satisfiability::Sat));
        assert_eq!(shown.status, ProofStatus::Proven, "{shown:#?}");
        // Both undecided: the successor is empty only where the left-hand side is, which would
        // hold, so the proof stands.
        let implied = run(unknown("left side"), unknown("successor"));
        assert_eq!(implied.status, ProofStatus::Proven, "{implied:#?}");
        let empty = run(Ok(Satisfiability::Sat), Ok(Satisfiability::Unsat));
        assert_ne!(empty.status, ProofStatus::Proven, "{empty:#?}");
        assert!(
            !empty.leaves.iter().any(|leaf| matches!(
                leaf.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Emptiness(_))
            )),
            "{empty:#?}"
        );
    }

    /// The one-path proof's step of `start(X) ∧ X > 0` by two rules of one priority, `done`
    /// (`start(X) => done()`) and `other` (`start(X) => other()`), whose satisfiability queries
    /// `solver` answers in turn. The sequential step commits to the first rule that gives the
    /// configuration a successor, so before committing to the first it asks whether that
    /// successor has an instance: the later rule is the alternative it would drop.
    fn sequential_alternatives_step(solver: &dyn SmtSolver) -> RewriteResult {
        let definition = emptiness_definition(
            r#"
            symbol other{}() : SortState{} [constructor{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                \and{SortState{}}(done{}(), \top{SortState{}}())
            ) [label{}("done")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(start{}(X:SortInt{}), \top{SortState{}}()),
                \and{SortState{}}(other{}(), \top{SortState{}}())
            ) [label{}("other")]
            "#,
        );
        let pattern = claim_with_label(&definition, "stuck").lhs.clone();
        rewrite_step_sequential_with_options(
            &definition,
            &pattern,
            &mut FreshCounter::default(),
            SimplificationOptions::default(),
            solver,
        )
        .expect("the step does not stop")
    }

    /// The successor of the rule the step would commit to has constraints the solver leaves
    /// undecided: the successor is neither kept nor dropped, and the step ends `Indeterminate`,
    /// naming that rule and the solver's answer, for an `Unknown` and no solver alike. The
    /// contrast: `Sat` keeps that rule's successor; `Unsat` shows it empty, so the step gives it
    /// no successor and takes the other rule's.
    #[test]
    fn an_undecided_successor_ends_the_one_path_step_undecided() {
        let rule_of = |result: &RewriteResult| -> Vec<String> {
            match result {
                RewriteResult::Finished(applied) => vec![applied.unique_id.clone()],
                RewriteResult::Branch { branches, .. } => branches
                    .iter()
                    .map(|applied| applied.unique_id.clone())
                    .collect(),
                _ => Vec::new(),
            }
        };
        let mut committed = None;
        for (solver, error) in [
            (
                Box::new(ScriptedSolver::new([], unknown("successor"))) as Box<dyn SmtSolver>,
                SmtError::Unknown("successor".into()),
            ),
            (Box::new(NoSolver), SmtError::Unavailable),
        ] {
            let undecided = sequential_alternatives_step(solver.as_ref());
            let RewriteResult::Indeterminate {
                reason:
                    IndeterminateReason::Smt {
                        rule_id,
                        error: found,
                    },
                ..
            } = &undecided
            else {
                panic!("an undecided step: {undecided:#?}");
            };
            assert_eq!(*found, error, "{undecided:#?}");
            assert!(
                ["done", "other"].contains(&rule_id.as_str()),
                "{undecided:#?}"
            );
            assert_eq!(
                *committed.get_or_insert_with(|| rule_id.clone()),
                *rule_id,
                "{undecided:#?}"
            );
        }
        let committed = committed.expect("the step was run");
        let kept = sequential_alternatives_step(&ScriptedSolver::new([], Ok(Satisfiability::Sat)));
        assert_eq!(
            rule_of(&kept),
            std::slice::from_ref(&committed),
            "{kept:#?}"
        );
        // `Unsat` on the committed rule's successor only; the other rule's successor, which the
        // step does not ask about, is then the step's.
        let dropped = sequential_alternatives_step(&ScriptedSolver::new(
            [Ok(Satisfiability::Unsat)],
            Ok(Satisfiability::Sat),
        ));
        let taken = rule_of(&dropped);
        assert!(
            !taken.is_empty() && !taken.contains(&committed),
            "{dropped:#?}"
        );
    }
}
