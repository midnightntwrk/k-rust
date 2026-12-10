use std::collections::BTreeSet;
use std::fmt;

use kink_native::consistency::UnjoinedEquations;
use kink_patch::Withdrawal;

use crate::{MutantSelection, SelectionPolicy};

/// Campaign scheduling policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScheduleMode {
    /// Stop after the first killing test in manifest order.
    FirstKill,
    /// Run every selected test.
    Full,
}

/// Typed outcome of one declaration-scoped oracle slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OracleOutcome {
    /// Complete agreement.
    Agree,
    /// Complete semantic distinction; the only killing outcome.
    Distinguish,
    /// Two complete sides cannot be compared under the declaration; folds to
    /// `Error`, because more bounds never settle it.
    Incomparable,
    /// A declared time bound prevented a conclusion.
    Timeout,
    /// Incomplete/solver/bounded evidence prevented a conclusion.
    Unknown,
    /// Untrustworthy worker/backend/infrastructure result.
    Error,
}

/// Final candidate classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutantStatus {
    /// At least one oracle distinguished the mutant.
    Killed,
    /// Every selected oracle completed and agreed.
    Survived,
    /// The mutant compiled to the baseline's executable compiler output.
    Equivalent,
    /// kink did not admit the mutant for judging: validation or compilation rejected it, its
    /// lowering does not terminate, or kink's consistency gate
    /// ([`kink_native::consistency::admit_mutant`]) did not admit it
    /// ([`MutantScopeFailure::InconsistentMutant`], [`MutantScopeFailure::ConsistencyOpen`],
    /// [`MutantScopeFailure::PlainOneValue`]), or
    /// the campaign's stop names no rewrite rule of it ([`MutantScopeFailure::StopUnresolved`]).
    /// Reported as `not-admitted`, a name apart
    /// from the compile-stage [`MutantScopeFailure::Rejected`] that is one of its causes and
    /// from the generation stage's rejected origins.
    NotAdmitted,
    /// A time limit prevented a conclusion.
    Timeout,
    /// Another declared limit or indeterminate evidence prevented a conclusion.
    Unknown,
    /// Infrastructure, backend, worker or oracle-declaration failure.
    Error,
}

/// A failure that invalidates every test's evidence for one mutant.
///
/// It dominates every oracle outcome, including a kill: a distinction computed
/// against a rejected, unlowered or corrupted mutant says nothing about the
/// mutant that is reported. Only `Infrastructure` can arise after execution
/// began; every other kind stops the mutant before any test runs, so a plan
/// carrying one lists no tests.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutantScopeFailure {
    /// Compilation succeeded but produced equivalent executable output.
    EquivalentCompilation,
    /// Validation, lowering or backend compilation rejected the mutant.
    Rejected,
    /// Lowering or validation of the mutant does not terminate.
    LoweringNontermination,
    /// A declared time limit was reached while lowering the mutant.
    LoweringTimeLimit,
    /// A declared resource bound was reached while lowering the mutant.
    LoweringResourceLimit,
    /// Token representation admission refused the compiled side before execution (VI-T12).
    RepresentationRefused,
    /// The patch leaves unbacked a trusted claim that no removal takes away (a claim the patch
    /// writes, a lemma it edits or inserts, or an equation's `ensures`, `concrete`/`symbolic`
    /// restriction or hook agreement whose support it touched; [`Withdrawal::unsupported`]):
    /// no claim-free mutant exists, so none runs (re-pin R0c-fix-2).
    UnsupportedClaims,
    /// k-rust refuses to compile the mutant once the claims its edit leaves unbacked are removed
    /// (`stripped-claim-compile-failure`, re-pin R0c-fix-2): no claim-free mutant runs.
    StrippedClaimCompileFailure,
    /// The claim-free mutant is not shown to be a theory with models, and some pair is shown to
    /// differ (`inconsistent-mutant`, re-pin R0c-fix-3): k-rust's critical-pair check shows two
    /// equations of a symbol the edit can change to reach different terms, or to state different
    /// `ensures`, where both apply ([`MutantPlan::inconsistent_pairs`] names the pairs, at least
    /// one with `differs`; [`kink_native::consistency::Inconsistency::differs`]).
    /// [`MutantStatus::NotAdmitted`] like a compile failure: outside the score, never killed or
    /// survived.
    InconsistentMutant,
    /// The claim-free mutant is not shown to be a theory with models, and no pair is shown to
    /// differ (`consistency-open`): k-rust's critical-pair check could not decide some pair of
    /// equations of a symbol the edit can change (a condition neither refuted nor shown to hold, a
    /// shape the unifier does not decide, a join stopped or refused, a right-hand side the join
    /// does not read), reports an equation the evaluator never applies as written, puts an
    /// equation outside the check, or could not run ([`MutantPlan::inconsistent_pairs`] names
    /// them, none with `differs`). This is a limit of the check, not shown to be a slip in the
    /// mutation; no verdict is drawn. [`MutantStatus::NotAdmitted`] like
    /// [`Self::InconsistentMutant`]: outside the score, never killed or survived.
    ConsistencyOpen,
    /// The claim-free mutant declares a plain symbol that no written sentence states to have one
    /// value (`plain-one-value`; [`kink_native::plain`]): k-rust still reads every plain
    /// application as one value in places, so a run on the mutant may take a step its theory
    /// does not justify. [`MutantStatus::NotAdmitted`] like [`Self::InconsistentMutant`]:
    /// outside the score, never killed or survived.
    PlainOneValue,
    /// The baseline's full critical-pair check has a finding no `assume_joined` name assumes
    /// (`baseline-findings`, fz26 KINK-BASELINE-FINDINGS): the definition may identify any two
    /// ends kink compares, so no end of it is data (kink-native `data::data_ends`) and no
    /// comparison can kill. Every mutant of such a baseline is unknown, before it compiles.
    BaselineFindings,
    /// The claim-free mutant's findings outside the heads its edit can change are not the
    /// baseline's, by name and by the unique ids of their equations (`mutant-findings`, fz26
    /// KINK-BASELINE-FINDINGS): kink's consistency gate checks those heads only, on the premise
    /// that every other pair is the baseline's, and the difference shows the premise does not
    /// hold, so the mutant is unknown, never killed.
    MutantFindings,
    /// A name of the campaign's stop selects no rewrite rule of the claim-free mutant
    /// (`stop-unresolved`; `crate::Stop`): the edit dropped the label or made the rule an
    /// equation, so the observation the stop states is not defined on the mutant. It is not run
    /// without its stop, which would compare ends of two different observations.
    /// [`MutantStatus::NotAdmitted`]: outside the score, never killed or survived.
    StopUnresolved,
    /// The campaign's stop condition reads cells whose sorts the claim-free mutant declares
    /// otherwise than the baseline (`stop-condition-incompatible`; [`crate::Stop::with_when`]):
    /// a sort or symbol those cells reach, which both declare, is declared otherwise, or a
    /// subsort of a reached sort is new (`crate::condition`, "Reading a mutant's cells"). The
    /// condition's front end reads every side's cells with the baseline's declarations, so the
    /// mutant could be asked another question; it is not run under it.
    /// [`MutantStatus::NotAdmitted`]: outside the score, never killed or survived.
    StopConditionIncompatible,
    /// A name of a point class of the campaign's observation declaration selects no rewrite
    /// rule of the claim-free mutant (`point-unresolved`; [`crate::Observe`]): the edit deleted
    /// the rule, made it an equation or dropped its label. Positions are named by label, which is
    /// metadata, so the mutant is not run under the declaration, and no kill rests on an edit of a
    /// label (a mutation can state "this rule never fires" as `requires false`, which is judged).
    /// [`MutantStatus::NotAdmitted`]: outside the score, never killed or survived.
    PointUnresolved,
    /// The cells the campaign's observation declaration reads could hold a term that denotes
    /// another value on the claim-free mutant than on the baseline (`observation-incompatible`;
    /// [`crate::observation`]): a sort or symbol they reach is declared otherwise, is a free
    /// constructor on one side only, or the mutant does not trust its collection terms where the
    /// baseline does. Every element is read with the baseline's definition, so the mutant is not
    /// run under the declaration. [`MutantStatus::NotAdmitted`]: outside the score, never killed
    /// or survived.
    ObservationIncompatible,
    /// Infrastructure failure affecting the whole mutant, for example a
    /// backend that cannot be prepared for the validated mutant.
    Infrastructure,
}

impl MutantScopeFailure {
    /// Status of a mutant with this failure, whatever its oracles reported.
    #[must_use]
    pub const fn status(self) -> MutantStatus {
        match self {
            Self::EquivalentCompilation => MutantStatus::Equivalent,
            Self::Rejected
            | Self::LoweringNontermination
            | Self::InconsistentMutant
            | Self::ConsistencyOpen
            | Self::PlainOneValue
            | Self::StopUnresolved
            | Self::StopConditionIncompatible
            | Self::PointUnresolved
            | Self::ObservationIncompatible => MutantStatus::NotAdmitted,
            Self::LoweringTimeLimit => MutantStatus::Timeout,
            Self::LoweringResourceLimit
            | Self::RepresentationRefused
            | Self::UnsupportedClaims
            | Self::StrippedClaimCompileFailure
            | Self::BaselineFindings
            | Self::MutantFindings => MutantStatus::Unknown,
            Self::Infrastructure => MutantStatus::Error,
        }
    }

    /// Whether the mutant stopped before execution, so no test can have run.
    const fn precedes_execution(self) -> bool {
        !matches!(self, Self::Infrastructure)
    }
}

/// Why one test's mutant execution produced no operand for any of its slots.
///
/// Bounded or indeterminate evidence that still yields an operand belongs in
/// the slot outcome as `OracleSide::Unknown`, not here; a `Normal` side is
/// always complete evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutionFailureKind {
    /// The run could not decide how to proceed, for example a solver step.
    Indeterminate,
    /// A declared step, depth or other resource bound stopped the run.
    ResourceLimit,
    /// A declared wall-clock limit stopped the run.
    TimeLimit,
    /// The worker, backend or other infrastructure failed during the run.
    Infrastructure,
    /// The run counted a stop for lack of native stack (`stackStops`): its result can depend on
    /// the thread's stack and on other threads, so it is no evidence for any slot
    /// ([`kink_native::exclusion::Exclusion::StackStop`]).
    StackStop,
    /// The load of the side's definition counted a stop for lack of stack (discharge or
    /// critical-pair check), so the loaded theory is not a function of the definition
    /// ([`kink_native::exclusion::Exclusion::LoadStackStop`]).
    LoadStackStop,
    /// A leaf is an undefined step that falsifies a trusted `total` or `preserves-definedness`
    /// claim, or k-rust's `contradictedClaims` list of the run holds a record, observed by the run
    /// or by the load of its definition (re-pin adoption A-1): the definition is inconsistent there
    /// (re-pin decision 2, [`kink_native::exclusion::Exclusion::ContradictedClaim`]).
    ContradictedClaim,
    /// The definition, or the test's initial state, references a hook whose value k-rust
    /// chooses where the definition leaves it open (re-pin decision 1,
    /// [`kink_native::exclusion::Exclusion::ImplementationChosenHook`]).
    ImplementationChosenHook,
    /// The run read the definedness of an operand a short-circuiting backend may skip, on k-rust's
    /// `shortCircuitReadings` list of the run, at a place the static analysis does not clear, so
    /// its result can depend on a reading the definition leaves to the backend (re-pin decision 1,
    /// CF-03, [`kink_native::exclusion::Exclusion::ShortCircuitReading`]; the run's notes name the
    /// entries); or, judged without that list, the definition's analysis flags a rule.
    ShortCircuitReading,
    /// A leaf, or the run's `allowanceRefusals` list (re-pin adoption A-1), reports a hook refused
    /// for the process's memory allowance, a host property
    /// ([`kink_native::exclusion::Exclusion::AllowanceRefusal`]).
    AllowanceRefusal,
    /// The definition has a rule or equation condition that equates two terms, a gap of
    /// k-rust's answers when they may be undefined (re-pin R0c-fix-3,
    /// [`kink_native::exclusion::Exclusion::EqualsCondition`]).
    EqualsCondition,
    /// The run read a value the definition leaves open, on k-rust's `implementationChosenValues`
    /// list (re-pin adoption A-1,
    /// [`kink_native::exclusion::Exclusion::ImplementationChosenValue`]).
    ImplementationChosenValue,
    /// The run or its load left an application unevaluated as an unsupported hook, on k-rust's
    /// `unsupportedHooks` list (re-pin adoption A-1,
    /// [`kink_native::exclusion::Exclusion::UnsupportedHook`]).
    UnsupportedHook,
    /// The run went on past a step of a selected stop rule that had another successor, on
    /// k-rust's `passedStops` list, so its leaves need not be the ends of the truncated system
    /// its stop states ([`kink_native::exclusion::Exclusion::PassedStop`]).
    PassedStop,
    /// The run's watch refused it at a sentence of the text k-rust does not decide, named by its
    /// ticket (k-rust `UndecidedText`), at an end that does not rest on an open
    /// deferred-definedness atom: no final state is established, so it is no evidence for any
    /// slot, and no failure of the backend either
    /// ([`kink_native::exclusion::Exclusion::UndecidedText`]). One met only at such atoms is
    /// [`Self::ShortCircuitReading`].
    UndecidedText { ticket: &'static str },
    /// The run's stop condition ([`crate::Stop::with_when`]) was left undecided at an arrival,
    /// where a path then ended, or refused at one (its observation has no value at that stop
    /// state), or could not be asked: whether the run ended where the condition says is not
    /// known, so it is no evidence for any slot, on the mutant's side or the baseline's.
    StopCondition,
    /// kink's input check (kink-native `validate_test_initial_state`, the gate every baseline
    /// start passes) refused, on the mutant's definition, a start the mutant side was given in
    /// place of the test's own (a grammar mutant's parse of the program, PJ-34): the run was not
    /// made. A function of the start and the definition, but no evidence of the mutant's run or
    /// acceptance, since the gate is kink's fail-closed narrowing of what it runs, not the
    /// language's; so unknown, never a kill, an agreement or a host failure.
    InputGate,
    /// The run was stopped from outside it (kink-native `CancelHandle`, kink-native
    /// `ExecutionAdapterFailure::Cancelled`; kink-flow `run --jobs`: a worker's job placed after
    /// a kill its call found, which the call never reads). Where it ended is another thread's
    /// choice, not a function of the run's inputs, so it is no evidence of any kind, never a time
    /// limit; no session keeps it, and a session that made one is never adopted
    /// ([`crate::BaselineSession::with_cancel`]).
    Cancelled,
    /// A post-run analysis of the mutant's run (the feasibility of its leaves, the judgement of
    /// its ends, or a pair's judgement of the ends across the two definitions) spent its work
    /// bound (kink-native `ANALYSIS_POLLS`, `AnalysisScope`) before its answer, so the ends the
    /// comparison would read are not known: unknown, never a kill and never an agreement. The
    /// cut is a count of polls, independent of the host's speed (not shown to be a function of
    /// the question alone, as an invariant's work bound is not); an analysis the run's deadline
    /// cut is a [`Self::TimeLimit`] instead, as the clock is the host's.
    AnalysisBound,
}

impl ExecutionFailureKind {
    /// Status this failed test contributes to the inconclusive fold.
    #[must_use]
    pub const fn status(self) -> MutantStatus {
        match self {
            Self::Indeterminate
            | Self::ResourceLimit
            | Self::StackStop
            | Self::LoadStackStop
            | Self::ContradictedClaim
            | Self::ImplementationChosenHook
            | Self::ShortCircuitReading
            | Self::AllowanceRefusal
            | Self::EqualsCondition
            | Self::ImplementationChosenValue
            | Self::UnsupportedHook
            | Self::PassedStop
            | Self::UndecidedText { .. }
            | Self::StopCondition
            | Self::InputGate
            | Self::Cancelled
            | Self::AnalysisBound => MutantStatus::Unknown,
            Self::TimeLimit => MutantStatus::Timeout,
            Self::Infrastructure => MutantStatus::Error,
        }
    }

    /// The exclusion this failure stands for, when it is one: the run completed, but it is no
    /// evidence for any comparison.
    #[must_use]
    pub const fn exclusion(self) -> Option<kink_native::exclusion::Exclusion> {
        use kink_native::exclusion::Exclusion;
        Some(match self {
            Self::StackStop => Exclusion::StackStop,
            Self::LoadStackStop => Exclusion::LoadStackStop,
            Self::ContradictedClaim => Exclusion::ContradictedClaim,
            Self::ImplementationChosenHook => Exclusion::ImplementationChosenHook,
            Self::ShortCircuitReading => Exclusion::ShortCircuitReading,
            Self::AllowanceRefusal => Exclusion::AllowanceRefusal,
            Self::EqualsCondition => Exclusion::EqualsCondition,
            Self::ImplementationChosenValue => Exclusion::ImplementationChosenValue,
            Self::UnsupportedHook => Exclusion::UnsupportedHook,
            Self::PassedStop => Exclusion::PassedStop,
            Self::UndecidedText { ticket } => Exclusion::UndecidedText { ticket },
            Self::Indeterminate
            | Self::ResourceLimit
            | Self::TimeLimit
            | Self::Infrastructure
            | Self::StopCondition
            | Self::InputGate
            | Self::Cancelled
            | Self::AnalysisBound => {
                return None;
            }
        })
    }
}

impl From<kink_native::exclusion::Exclusion> for ExecutionFailureKind {
    fn from(exclusion: kink_native::exclusion::Exclusion) -> Self {
        use kink_native::exclusion::Exclusion;
        match exclusion {
            Exclusion::StackStop => Self::StackStop,
            Exclusion::LoadStackStop => Self::LoadStackStop,
            Exclusion::ContradictedClaim => Self::ContradictedClaim,
            Exclusion::ImplementationChosenHook => Self::ImplementationChosenHook,
            Exclusion::ShortCircuitReading => Self::ShortCircuitReading,
            Exclusion::AllowanceRefusal => Self::AllowanceRefusal,
            Exclusion::EqualsCondition => Self::EqualsCondition,
            Exclusion::ImplementationChosenValue => Self::ImplementationChosenValue,
            Exclusion::UnsupportedHook => Self::UnsupportedHook,
            Exclusion::PassedStop => Self::PassedStop,
            Exclusion::UndecidedText { ticket } => Self::UndecidedText { ticket },
        }
    }
}

/// What one test's mutant execution produced.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TestRun {
    /// The run produced operands; one outcome per declared oracle slot.
    Compared(Vec<OracleOutcome>),
    /// The run produced no operand, so no slot was compared.
    Failed(ExecutionFailureKind),
    /// The test was deliberately not run, because an earlier test of the same
    /// mutant killed it under `FirstKill`. It is valid only there, and only in
    /// the suffix after that kill; it carries no evidence.
    SkippedAfterKill,
}

impl TestRun {
    /// Whether any slot distinguished the mutant, which kills it.
    pub fn kills(&self) -> bool {
        matches!(self, Self::Compared(outcomes) if outcomes.contains(&OracleOutcome::Distinguish))
    }
}

/// One scheduled test and what its mutant execution produced.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TestPlan {
    /// Unique manifest test ID.
    pub test_id: String,
    /// Slot outcomes, or the failure that prevented them.
    pub run: TestRun,
}

/// One selected test of the campaign's test manifest.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ManifestTest {
    /// Unique manifest test ID.
    pub test_id: String,
    /// Number of declared oracle slots; at least one.
    pub slot_count: usize,
}

/// A mutant's position among its campaign's candidates. One candidate, and
/// so one patch, is one mutant, however many origins it folds.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MutantId(pub usize);

/// A mutation candidate ready for scheduling.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MutantPlan {
    /// Regenerated order under prioritize; none keeps manifest order.
    pub selection: Option<MutantSelection>,
    /// Mutant identity within its campaign.
    pub mutant_id: MutantId,
    /// Every manifest test in manifest order (or the recorded prioritize order), or none when a mutant-scope
    /// failure stopped the mutant before execution began. A mutant rejected,
    /// or whose lowering did not finish, never ran, so it must list none.
    /// Under `FirstKill`, the tests after the first killing test may end in a
    /// suffix of `SkippedAfterKill` entries; they are still listed, so a
    /// missing or reordered test is still refused.
    pub tests: Vec<TestPlan>,
    /// Failure invalidating every test's evidence; it decides the status.
    pub mutant_failure: Option<MutantScopeFailure>,
    /// The trusted claims removed from the mutant every test ran on, and those no removal takes
    /// away (which refuse the mutant, [`MutantScopeFailure::UnsupportedClaims`]); empty for a
    /// mutant stopped before the removal (rejected, refused or equivalent as written).
    pub claims: Withdrawal,
    /// The pairs of equations that refuse the mutant as [`MutantScopeFailure::InconsistentMutant`]
    /// (re-pin R0c-fix-3) or [`MutantScopeFailure::ConsistencyOpen`]; empty for every other
    /// mutant.
    pub inconsistent_pairs: Vec<UnjoinedEquations>,
}

/// One scheduled mutant result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MutantReport {
    /// Mutant identity.
    pub mutant_id: MutantId,
    /// Final closed classification.
    pub status: MutantStatus,
    /// Tests whose outcomes the status fold read, in plan order: every
    /// test under `Full`, and the prefix through the first killing test under
    /// `FirstKill`, or none when the plan lists no tests. The runner executes
    /// exactly these tests of a mutant it can run: under `FirstKill` it stops
    /// after the first killing test and plans the rest as `SkippedAfterKill`.
    /// A supplied plan may instead carry executed tests after the kill, which
    /// the fold does not read, so the report is the same either way.
    pub executed_test_ids: Vec<String>,
    /// Exact killing-test prefix or full list; empty unless `Killed`.
    pub killing_test_ids: Vec<String>,
    /// The plan suffix the fold did not read under first-kill, whether
    /// its tests ran or were planned as `SkippedAfterKill`.
    pub skipped_test_ids: Vec<String>,
    /// The plan's claim withdrawal, beside the candidate's canonical edits.
    pub claims: Withdrawal,
    /// The plan's pairs of equations not shown to join, when they refuse the mutant.
    pub inconsistent_pairs: Vec<UnjoinedEquations>,
}

/// Precedence of a status in the oracle fold; the fold keeps the maximum.
///
/// A kill stands on its own complete evidence, so it beats any inconclusive
/// outcome; complete agreement is what remains when nothing else was seen.
const fn fold_rank(status: MutantStatus) -> u8 {
    match status {
        MutantStatus::Survived => 0,
        MutantStatus::Unknown => 1,
        MutantStatus::Timeout => 2,
        MutantStatus::Error => 3,
        MutantStatus::Killed => 4,
        // Never produced by a slot or a failed test.
        MutantStatus::NotAdmitted | MutantStatus::Equivalent => 5,
    }
}

/// Status one compared slot contributes to the fold.
const fn slot_status(outcome: OracleOutcome) -> MutantStatus {
    match outcome {
        OracleOutcome::Agree => MutantStatus::Survived,
        OracleOutcome::Distinguish => MutantStatus::Killed,
        OracleOutcome::Incomparable | OracleOutcome::Error => MutantStatus::Error,
        OracleOutcome::Timeout => MutantStatus::Timeout,
        OracleOutcome::Unknown => MutantStatus::Unknown,
    }
}

fn fold(left: MutantStatus, right: MutantStatus) -> MutantStatus {
    if fold_rank(right) > fold_rank(left) {
        right
    } else {
        left
    }
}

fn invalid_manifest(detail: &str) -> CampaignFailure {
    CampaignFailure::new(CampaignFailureKind::InvalidManifest, detail)
}

/// Rejects an empty manifest, a repeated test, or a test without oracle slots.
pub(crate) fn check_manifest(manifest: &[ManifestTest]) -> Result<(), CampaignFailure> {
    let mut unique = BTreeSet::new();
    if manifest.is_empty()
        || !manifest
            .iter()
            .all(|test| test.slot_count > 0 && unique.insert(test.test_id.as_str()))
    {
        return Err(invalid_manifest(
            "the manifest must be nonempty, unique, and declare an oracle slot per test",
        ));
    }
    Ok(())
}

/// Rejects a manifest, or a plan that does not match it, before any fold.
///
/// A `SkippedAfterKill` entry is accepted only under `FirstKill` and after an
/// executed test that killed the mutant; anywhere else it is a
/// `FabricatedSkip`. An executed test after a skipped one is refused as not
/// matching the manifest, since the mutant stopped at the skip.
fn check_plan(
    plan: &MutantPlan,
    manifest: &[ManifestTest],
    schedule: ScheduleMode,
) -> Result<(), CampaignFailure> {
    check_manifest(manifest)?;
    if let Some(failure) = plan.mutant_failure {
        if plan.tests.is_empty() {
            return Ok(());
        }
        if failure.precedes_execution() {
            return Err(invalid_manifest(
                "a mutant rejected or not lowered cannot carry executed tests",
            ));
        }
    }
    if plan.tests.len() != manifest.len() {
        return Err(invalid_manifest(
            "mutant tests differ from the selected-test manifest",
        ));
    }
    let declared = manifest
        .iter()
        .map(|test| (test.test_id.as_str(), test))
        .collect::<std::collections::BTreeMap<_, _>>();
    let order = if let Some(selection) = &plan.selection {
        if !matches!(selection.policy, SelectionPolicy::Prioritize(_))
            || !selection.deselected.is_empty()
            || selection.order.len() != manifest.len()
            || selection
                .order
                .iter()
                .map(String::as_str)
                .collect::<BTreeSet<_>>()
                != declared.keys().copied().collect::<BTreeSet<_>>()
        {
            return Err(invalid_manifest(
                "prioritize must record a permutation without deselections",
            ));
        }
        selection
            .order
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
    } else {
        manifest
            .iter()
            .map(|test| test.test_id.as_str())
            .collect::<Vec<_>>()
    };
    let mut killed = false;
    let mut skipping = false;
    for (test, expected) in plan.tests.iter().zip(order) {
        if test.test_id != expected {
            return Err(invalid_manifest(
                "mutant tests differ from the selected-test manifest order",
            ));
        }
        let declared = declared[expected];
        match &test.run {
            TestRun::Compared(outcomes) => {
                if outcomes.len() != declared.slot_count {
                    return Err(invalid_manifest(
                        "compared outcomes differ from the declared oracle slots",
                    ));
                }
            }
            TestRun::Failed(_) => {}
            TestRun::SkippedAfterKill => {
                if schedule != ScheduleMode::FirstKill || !killed {
                    return Err(CampaignFailure::new(
                        CampaignFailureKind::FabricatedSkip,
                        "a test may be skipped only after a kill under first-kill",
                    ));
                }
                skipping = true;
                continue;
            }
        }
        if skipping {
            return Err(invalid_manifest(
                "a test skipped after a kill cannot be followed by an executed test",
            ));
        }
        killed |= test.run.kills();
    }
    Ok(())
}

/// Derives a deterministic schedule result without creating suffix work.
///
/// The plan must list every manifest test in order with one outcome per
/// declared slot, or no tests when a mutant-scope failure stopped the mutant
/// before execution; only an `Infrastructure` failure may accompany executed
/// tests. Under `FirstKill` the tests after the first kill may be planned as
/// `SkippedAfterKill`; the fold never reads past that kill, so the report is
/// the one the same plan with those tests executed derives. The status is one
/// fold with a single precedence: a mutant-scope failure, then any
/// distinguishing slot (killed), then error (including incomparable slots and
/// failed infrastructure runs), timeout and unknown, and complete agreement
/// (survived) only when nothing else was seen.
///
/// A contradicted claim (`Failed(ContradictedClaim)`, re-pin decision 2) is read per test, as
/// every other exclusion: it makes that test unknown and leaves a kill by another test standing
/// (Sebastien, 2026-10-17, "killing test only"). A kill is a `Distinguish`, which only a test
/// whose baseline and mutant runs are both complete and free of every exclusion gives (the
/// runner's `run_tests`). Where a claim is false only at inputs the killing test never touches,
/// weakening it there gives a definition that has models, and the killing test behaves the same
/// in all of them. So `FirstKill` reports `Full`'s status.
pub fn derive_mutant_report(
    plan: &MutantPlan,
    manifest: &[ManifestTest],
    schedule: ScheduleMode,
) -> Result<MutantReport, CampaignFailure> {
    check_plan(plan, manifest, schedule)?;

    let mut executed = Vec::new();
    let mut killing = Vec::new();
    let mut status = MutantStatus::Survived;
    for test in &plan.tests {
        if schedule == ScheduleMode::FirstKill && !killing.is_empty() {
            break;
        }
        let test_status = match &test.run {
            TestRun::Compared(outcomes) => outcomes
                .iter()
                .map(|outcome| slot_status(*outcome))
                .fold(MutantStatus::Survived, fold),
            TestRun::Failed(kind) => kind.status(),
            // `check_plan` admits a skip only after a kill, which has already
            // ended the first-kill fold, and never under `Full`.
            TestRun::SkippedAfterKill => break,
        };
        executed.push(test.test_id.clone());
        if test_status == MutantStatus::Killed {
            killing.push(test.test_id.clone());
        }
        status = fold(status, test_status);
    }
    if let Some(failure) = plan.mutant_failure {
        status = failure.status();
        killing.clear();
    }
    let skipped_test_ids = if plan.tests.is_empty() {
        manifest.iter().map(|test| test.test_id.clone()).collect()
    } else {
        plan.tests[executed.len()..]
            .iter()
            .map(|test| test.test_id.clone())
            .collect()
    };
    Ok(MutantReport {
        mutant_id: plan.mutant_id,
        status,
        executed_test_ids: executed,
        killing_test_ids: killing,
        skipped_test_ids,
        claims: plan.claims.clone(),
        inconsistent_pairs: plan.inconsistent_pairs.clone(),
    })
}

/// Baseline admission result, evaluated before mutant work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BaselineAdmission {
    /// Validation and every declaration-scoped gate succeeded.
    Accepted,
    /// IR/lowering/backend validation failed.
    Invalid,
    /// At least one baseline oracle gate rejected.
    OracleFailed,
    /// Admission could not produce trustworthy evidence.
    Error,
}

/// Enforces the baseline-before-mutants gate.
pub fn validate_baseline(admission: BaselineAdmission) -> Result<(), CampaignFailure> {
    match admission {
        BaselineAdmission::Accepted => Ok(()),
        BaselineAdmission::Invalid => Err(CampaignFailure::new(
            CampaignFailureKind::BaselineInvalid,
            "baseline validation rejected before mutant scoring",
        )),
        BaselineAdmission::OracleFailed => Err(CampaignFailure::new(
            CampaignFailureKind::BaselineOracleFailed,
            "a baseline declaration-scoped oracle gate rejected",
        )),
        BaselineAdmission::Error => Err(CampaignFailure::new(
            CampaignFailureKind::BaselineError,
            "baseline admission did not produce trustworthy evidence",
        )),
    }
}

/// Exact reduced score ratio.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rational {
    /// Reduced numerator.
    pub numerator: u64,
    /// Positive reduced denominator.
    pub denominator: u64,
}

/// Ratio over decided (`Killed`, `Survived`) mutants only. What it leaves out,
/// `Equivalent`, `NotAdmitted`, `Timeout`, `Unknown` and `Error` mutants and rejected origins, is counted by
/// [`crate::tally`]; show the tally beside the ratio.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Score {
    /// Number of killed mutants.
    pub killed: u64,
    /// Number of survived mutants.
    pub survived: u64,
    /// `killed + survived`.
    pub denominator: u64,
    /// Exact reduced score, or null when the denominator is zero.
    pub ratio: Option<Rational>,
}

/// Ratio over decided (`Killed`, `Survived`) mutants only. What it leaves out,
/// `Equivalent`, `NotAdmitted`, `Timeout`, `Unknown` and `Error` mutants and rejected origins, is counted by
/// [`crate::tally`]; show the tally beside the ratio.
#[must_use]
pub fn score(statuses: &[MutantStatus]) -> Score {
    let killed = statuses
        .iter()
        .filter(|status| **status == MutantStatus::Killed)
        .count() as u64;
    let survived = statuses
        .iter()
        .filter(|status| **status == MutantStatus::Survived)
        .count() as u64;
    let denominator = killed + survived;
    let ratio = if denominator == 0 {
        None
    } else {
        let divisor = gcd(killed, denominator);
        Some(Rational {
            numerator: killed / divisor,
            denominator: denominator / divisor,
        })
    };
    Score {
        killed,
        survived,
        denominator,
        ratio,
    }
}

const fn gcd(mut left: u64, mut right: u64) -> u64 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    if left == 0 { 1 } else { left }
}

/// Closed campaign failure classifications.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CampaignFailureKind {
    /// Manifest test/slot shape is invalid, or a plan does not match it.
    InvalidManifest,
    /// A campaign declaration names something the baseline does not have.
    InvalidDeclaration,
    /// The candidate generation was derived from another baseline than the campaign's.
    ForeignGeneration,
    /// A selected input was already marked skipped.
    FabricatedSkip,
    /// Baseline validation rejected.
    BaselineInvalid,
    /// Baseline oracle gate rejected.
    BaselineOracleFailed,
    /// Baseline admission had an infrastructure/backend failure.
    BaselineError,
}

/// Typed campaign failure with supplemental diagnostics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CampaignFailure {
    kind: CampaignFailureKind,
    detail: String,
    exclusion: Option<kink_native::exclusion::Exclusion>,
    unresolved_stop: Vec<String>,
    stop_condition: Option<String>,
}

impl CampaignFailure {
    pub(crate) fn new(kind: CampaignFailureKind, detail: impl Into<String>) -> Self {
        Self {
            kind,
            detail: detail.into(),
            exclusion: None,
            unresolved_stop: Vec::new(),
            stop_condition: None,
        }
    }

    /// A refusal of the campaign because the stop condition left the baseline run of test
    /// `test_id` no evidence (`reason`: the arrival it was undecided at, or its refusal;
    /// [`ExecutionFailureKind::StopCondition`]): a [`CampaignFailureKind::BaselineOracleFailed`],
    /// as an excluded baseline run is.
    pub(crate) fn stop_condition_refused(test_id: &str, reason: &str) -> Self {
        Self {
            stop_condition: Some(reason.to_owned()),
            ..Self::new(
                CampaignFailureKind::BaselineOracleFailed,
                format!(
                    "stop-condition: the baseline run of test {test_id} is no evidence: {reason}"
                ),
            )
        }
    }

    /// A refusal of the campaign because the names `unresolved` of its stop select no rewrite
    /// rule of the baseline (`crate::Stop`): the observation the stop states is not defined on
    /// the specification. An [`CampaignFailureKind::InvalidDeclaration`]: the declaration names
    /// something the baseline does not have.
    pub(crate) fn stop_unresolved(unresolved: Vec<String>) -> Self {
        Self {
            unresolved_stop: unresolved.clone(),
            ..Self::new(
                CampaignFailureKind::InvalidDeclaration,
                format!(
                    "stop-unresolved: {} on the baseline",
                    unresolved
                        .iter()
                        .map(|name| format!("`{name}` labels no rewrite rule"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )
        }
    }

    /// A refusal of the campaign because a baseline run is excluded ([`kink_native::exclusion`]).
    pub(crate) fn excluded(
        kind: CampaignFailureKind,
        exclusion: kink_native::exclusion::Exclusion,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            exclusion: Some(exclusion),
            ..Self::new(kind, detail)
        }
    }

    /// Decision-bearing classification.
    #[must_use]
    pub const fn kind(&self) -> CampaignFailureKind {
        self.kind
    }

    /// The exclusion of the baseline run that refused the campaign, when an exclusion did (its
    /// name is also in the detail). Diagnostic only: it decides nothing (re-pin adoption A-1b,
    /// so that kink-flow's cause names the exclusion rather than guessing from the leaves).
    #[must_use]
    pub const fn exclusion(&self) -> Option<kink_native::exclusion::Exclusion> {
        self.exclusion
    }

    /// The names of the campaign's stop that select no rewrite rule of the baseline, when that
    /// refused the campaign; empty otherwise.
    #[must_use]
    pub fn unresolved_stop(&self) -> &[String] {
        &self.unresolved_stop
    }

    /// Why the stop condition left a baseline run no evidence, when that refused the campaign
    /// (the arrival it was undecided at, or its refusal); `None` otherwise.
    #[must_use]
    pub fn stop_condition(&self) -> Option<&str> {
        self.stop_condition.as_deref()
    }
}

impl fmt::Display for CampaignFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{:?}: {}", self.kind, self.detail)
    }
}

impl std::error::Error for CampaignFailure {}
