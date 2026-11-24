//! The kill search with its outcome cache (flow README 5.4, 5.6 and 7.5): `kink-flow run`.
//!
//! One command admits the specification once and uses its one `NativeValidator` for the
//! result cache update and for every mutation. Per mutation, in the list's order:
//!
//! 1. Resolve it into one pinned patch (F-04); an `invalid-mutation` ends there. A mutation
//!    whose edit only weakens the specification (kink-patch `ClaimSupport::weakening`: it deletes
//!    equations of functions or lemmas, or replaces one by an instance of itself, a narrower
//!    pattern or `requires`) is `unkillable`
//!    there too, with reason `weakening`: every model of the specification is a model of the
//!    mutant, so no program can kill it, and nothing runs (kink27 R5-WEAKENING). It is decided
//!    after the `baseline-findings` check (before tier 1, a baseline with a finding no
//!    `[spec] assume_joined` name assumes makes every mutation with a program in O `unknown`),
//!    since the argument reads the baseline's normal forms as a model (fix round 1). When every
//!    edited sentence keeps its axiom (kind `valid-condition`: its `requires` adds only
//!    conjuncts that hold under every valuation of their variables, such as `isNat ( N:Nat )`),
//!    the mutant has exactly the specification's models, and the mutation is `equivalent` with
//!    reason [`VALID_CONDITION_REASON`] instead.
//! 2. Choose the programs O: the comparable programs of the up-to-date result cache, in
//!    `FLOW.toml`'s order. Every live call runs first the programs of the call whose cached
//!    coverage witnesses the mutant's edit, then the rest, each group in O's order (the search
//!    order C, README 5.6 step 3): once the mutant's claim-free side
//!    compiles, the runner gives its compiled edit as a ground program witnesses it
//!    (kink-campaign `CompiledEdit::for_ground_tests`: `CompiledEdit::between` of that side, the
//!    rule its coverage selection reads, or of the mutant as written when only definedness claims
//!    were withdrawn, whose withdrawal adds no witness through a ground program's coverage;
//!    `run_campaign_multi_ordered`), and a program witnesses
//!    it as [`witnesses`] says (applied, k-rust `applied`, for an axiom whose edit is confined to
//!    its right-hand side or `ensures`; matched, k-rust `matched`, for every other axiom of a
//!    site-local edit: a rewrite rule's `requires`, left-hand side or attribute, a deleted rewrite
//!    rule, an equation's `requires`; every program for an edit that is not site-local), and a
//!    program whose cached coverage is not complete witnesses every edit, since it covers only
//!    what its run explored before it stopped. The row's `witnesses` lists the witnessing
//!    programs of O, from a live call's compiled edit or, on a row tier 1 decides with no call,
//!    from the one the mutation's outcome file keeps ([`EditWitness`]); it is empty on the
//!    `no-comparable-program` row of an empty O, and otherwise null when there is neither. C is
//!    a function of the inputs: the witness set is computed from the compiled edit and the result
//!    records' coverage, both keyed facts, by the one predicate the live call and the tier-1 sort
//!    share. What is decided before any compile
//!    (tier 1, the compiles ahead) depends only on the set of programs in O, not on their
//!    order. Which program a call runs first changes which killing program it finds first and the
//!    cost, never a status while no `budget.time_ms` bound fires, in either profile: under Z3 every
//!    solver query is bounded by Z3 resource units (`[budget] smt_resource_limit`), so its
//!    answer does not depend on what a reused backend asked before ([`tier1_refusal`]; under a
//!    clock-bounded solver it could move a status between killed, unknown and survived, never
//!    to a false kill; review L2-1-tail-1 D1, D2).
//! 3. Tier 1 (README 7.5.3): the valid outcome records of the programs of O, under a key that
//!    names every input of the outcome (kink's build, the k-rust revision, the solver profile,
//!    the specification's execution digest, the budget, the oracles, the mutation's identity,
//!    the program digest and the program's baseline run digest) that serve the program's bound of
//!    polls (FB45-KINK: `max(work_factor × P, P_max)`, [`Search::poll_bound`]; a record names the
//!    bound its run was made under and serves the bounds under which a request makes that run,
//!    `outcomes::RunPolls::serves`), decide with no call
//!    ([`tier1_decision`]) when the killer the row must name is decided by them. Let k be the
//!    lock's killer of the mutation ([`crate::lock`]) when it names a program of O. A valid
//!    `killed` record of k decides: the killer is k. If k has no valid record, tier 1 does not
//!    decide: k must run. Otherwise the killer is the canonical one, the first killing program in
//!    C, and the records decide when every program of O has one (with no cached kill, the status
//!    is the fold over them: survived, or unknown when some record is), or when C is known from
//!    the compiled edit the outcome file keeps and every program before the first cached kill in
//!    C has a record (that kill is the killer), or when every program has a record and exactly one
//!    is a kill. With several cached kills, every program cached and no stored compiled edit, the
//!    row runs live as if no record were valid (the no-witness fallback; records are written with
//!    the edit, so this does not arise from the records this command writes). A cached unknown
//!    (CF-33d) is a function of the key ([`crate::outcomes`]), as an agreement is.
//! 4. Otherwise the mutant runs live. Tier 2: when k is a program of O with no valid record, one
//!    call runs k alone; if it kills, that is the verdict (`killer_source` `record`). Otherwise the
//!    canonical call runs every program of O without a valid record (k included), the programs
//!    that witness the compiled edit first, then the rest, each in O's order, so in C; when a
//!    cached kill exists and C is known (from k's call's compiled edit or the stored one), it takes
//!    only the programs before the first cached kill in C. That cut saves cost only: the killer is
//!    the earlier in C of the call's first kill and the first cached kill, since the call ran every
//!    program before its own first kill in C that had no record.
//! 5. Every status is `kink_campaign::derive_mutant_report` (schedule `FirstKill`) over the
//!    assembled plan: the valid records' cached outcomes in O's order, then the last live call's
//!    tests in their order, with that call's mutant-scope failure. kink-flow adds no fold and compares
//!    no terms: a mutation is killed only by a proved `Distinguish`, live from
//!    `run_campaign_multi` in this command or cached under an exactly matching key. A cached
//!    agreement is the fold's bottom, and a cached unknown is the outcome the cold call's test of
//!    that program gives, so the assembled status is the cold call's status; a live mutant-scope
//!    failure that precedes execution next to a cached record (which says the mutant ran) is the
//!    corpus error `outcome-conflict`. A live mutant-scope `Infrastructure` failure is not
//!    (flow F-16): the status is the live plan's alone (`error`), as a cold call gives it, and
//!    the cached records leave the plan and the row.
//! 6. After every call, each program's baseline row from that call is compared, by run
//!    digest, with its cached record. Any difference is a corpus error: the mutation gets the
//!    status `error` with reason `baseline-mismatch:<program id>` (or
//!    `baseline-count-mismatch`), nothing is written to tier 1 for it, and the run stops.
//! 7. After a verdict, every live test whose outcome is cacheable (killed, agree, or, since
//!    CF-33d, an unknown of a judged run, with its cause; [`crate::outcomes::cacheable`]) gets a
//!    tier-1 record, unless its call's plan carries a mutant-scope failure, and the mutation's
//!    outcome file keeps the call's compiled edit ([`EditWitness`]). The report is written after
//!    every mutation, corpus errors included; the lock is settled once, after the last
//!    ([`crate::lock::Lock::settle`]: rewritten after a run that judged every mutation of the
//!    list, compared under `--locked`). Each row carries `recorded_killer` and `killer_change`,
//!    why its killer is not the recorded one ([`Search::record_fields`]).
//!
//! The steps above are the first-kill search ([`ScheduleMode::FirstKill`], the default).
//! `run --full` ([`RunOptions::schedule`] [`ScheduleMode::Full`]) runs every comparable program on
//! every selected mutation, so that each row holds every cell of the kill matrix:
//!
//! - O is every comparable program in corpus order, and a live call keeps that order (step 2;
//!   `witnesses` still names the programs that witness the compiled edit, in that order).
//! - Tier 1 decides with no call only when every program of O has a valid record (step 3): a
//!   `killed` record does not decide a full row, which needs every cell. The valid records,
//!   killed, agreements and unknowns alike, are the cached cells C, and L = O minus C.
//! - No one-program call is made for k (step 4): under `Full` every program of L runs in one
//!   call anyway.
//! - The fold (step 5) is `derive_mutant_report` under `Full` over C's outcomes then the call's
//!   tests, with the same `outcome-conflict` and `Infrastructure` rules.
//! - Records follow step 7 unchanged. Each row carries `killed_by`, every killing program in
//!   corpus order (null under first-kill, which establishes one killer), its `killer` is k when k
//!   is among them, else the first of them in C (C from the call's compiled edit or the stored
//!   one, with the same no-witness fallback), so it is the first-kill row's killer, and its
//!   `executed` lists every program of O in corpus order, cached and live; the document carries
//!   the per-program `matrix` ([`crate::report::matrix`]).
//!
//! A tier-1 record is the outcome of one executed test, and the schedule decides only whether a
//! test is executed, never what an executed test's request, sides or slots are; wherever tier 1
//! is on, a program's outcome does not depend on which programs ran before it in the call
//! (step 2). So a record does not depend on the schedule, the tier-1 context does not name it,
//! and the records either schedule writes serve both. A full row's status is the first-kill
//! row's: both are kink-campaign's fold over the same per-program outcomes, in which a kill ranks
//! above every inconclusive outcome, and under `FirstKill` the fold only reads fewer outcomes
//! below a kill. And both choose k when k's cell is a kill, else the first kill in C, from the
//! same per-program outcomes, so both write the same lock: the killer is a function of the lock
//! and the inputs, never of the cache, the compile workers or the memos.
//!
//! Every campaign call goes through the command's one [`BaselineRunner`] and its in-memory
//! baseline session (flow F-12, README 6.3): each program's baseline runs live at most once per
//! command, in the result update or in the first call that needs it, and later calls of the
//! same command reuse that live run where the runner produces baseline evidence. The drift check
//! still compares every call's baseline rows with the cached records. The run document's
//! `baseline_runs` counts the live and reused baseline runs.
//!
//! Flow F-13: every executed entry names its oracle slots (and, for a distinguishing slot, the
//! two sides), carries the session's timings (`wall_ms`, `baseline_ms`, `baseline_reused`) and,
//! for a stopped run, the leaf census in its cause; every row carries `call_wall_ms`; the
//! document lists the rules no resolving mutation of the list targets. None of these enters an
//! evidence row, a digest, a key, an outcome record or a lock.
//!
//! CF-16: every live call computes the kill evidence of each distinguishing test from its own
//! evidence ([`crate::evidence`]: the first differing cell path of the two sides' ends and both
//! values as K text), which the test's executed entry shows and its `killed` tier-1 record keeps
//! (outside the key, inside the record digest), so a kill decided from tier 1 shows it too. It
//! enters no evidence row, run digest, key or lock, and nothing decides a status from it.
//!
//! Threads (re-pin L1-3, L1-3-fix-1): only relinking and compiling run on several threads
//! ([`RunOptions::compile_workers`]). The selected mutations are taken in chunks; each chunk's
//! mutants that would make a live call are compiled ahead (kink-native
//! `NativeValidator::compile_ahead`: each patch applied on the calling thread, then relinked and
//! compiled on a worker) and every worker is joined before the chunk's first mutation runs, so
//! every step above runs as with one worker: one mutation at a time, in list order, every
//! resolution, patch application, load, consistency check and execution on the calling thread
//! (the loads', checks' and executions' stack stops depend on the thread and on the other
//! threads' stack, k-rust `docs/compatibility.md`, "Execute"; applying types edited rules
//! through a recursion with no stack guard, review L1-3-1 D1; relinking and compiling depend on
//! neither, "Concurrency").
//!
//! `run --verify` ([`RunMode::Verify`]) decides nothing from tier 1: it runs step 4 with tier 1
//! off for every mutation (under first-kill k alone when k is in O, then the cold call over O
//! unless k killed), then one call per valid record whose program those calls did not execute,
//! and reports every record (and the cached path's status) that differs from the live runs as
//! `outcome-mismatch:<program id>`; a killer that differs implies such an outcome. A compiled
//! edit the outcome file keeps that differs from the cold call's is reported in `mismatches`
//! (`{cached: {witness}, live: {witness}}`) and leaves the row's status alone, since it decides
//! none. It writes no record and no lock.
//!
//! Memos (re-pin L1-4, [`crate::memo`]): the declaration census of the admission and the facts
//! of each mutation's resolution are memoised under keys that name every input they depend on,
//! `kink_build` and `kink`. A mutation whose facts the memo holds and that tier 1 decides with no
//! call is not resolved (step 1): [`Search::search_memo`] builds its row from the facts with the
//! code [`Search::search_one`] uses for a live resolution. Every mutation that compiles or runs
//! anything is resolved in this command. `run --verify` resolves every mutation and runs the
//! census live, and reports every stored record that differs (`resolution-mismatch`; in
//! `mismatches` also for a mutation `--only` does not select or a corpus error left unsearched,
//! and for a census also when the live census refuses the specification; re-pin L1-4 fix 1).
//!
//! A grammar mutation (PJ-34) parses every case again under the mutant's grammar before step 2
//! ([`crate::reparse`], `Search::search_grammar`): a kill or an undecided case its reparse gives
//! decides the row with no call, and otherwise steps 2 to 7 run as above on the baseline's test
//! cases, the mutant side of each program the mutant parses to another term started from that
//! term (kink-campaign `run_campaign_multi_started`; the baseline side, its record and the drift
//! check stay the baseline's). Where O kills nothing, each case whose statement says the
//! specification rejects it at parse and that the mutant parses runs on the mutant alone
//! (kink-campaign `run_mutant_alone`, `mutant-accepts`), with no baseline run. It is never
//! memoised (its generation is not [`ResolvedMutation::generation`]'s) and never compiled ahead.
//! The search judges it in search mode and under `--verify`, first-kill or `--full` (a full row
//! has the first-kill row's status and every case's cell), and in a flow that declares
//! `[[projection]]` each listed projection judges the cases its domain holds by the row's rule
//! (R3, `GrammarJudge`). A kill cell asked alone ([`KillCells::cell_row`], `admit --mutations`)
//! judges it on that one case: a program of O, or a stated program judged by its run alone
//! ([`Search::within_case`]).

use crate::evidence::EndReader;
use crate::{
    admit::{AdmittedSpec, InputSession, Reassembly, admit_spec_with, reassemble},
    cli::{CommandSpelling, FrontEnd, Verb},
    compare::{EndsJudged, EndsQuestion, Vocabulary},
    digest::ExecutionDigest,
    digest::{outcome_context, spec_digest},
    lock::{Lock, Settle},
    manifest::{Budget, FlowManifest},
    manifest::{Membership, ProjectionSection},
    manifest::{Program, RejectedStage},
    memo::{self, Facts, MemoUse},
    mutant_ends::{MutantEndStore, MutantEnds},
    mutation::InvalidReason,
    mutation::{
        EditedRule, Expected, InvalidMutation, Mutation, MutationList, ResolvedMutation, resolve,
        rule_texts,
    },
    outcomes::{
        CachedOutcome, OutcomeRecord, OutcomeStore, RunPolls, cacheable, key_program,
        record_extent, slot_name,
    },
    projected::{self, Judge, ProjectionStatus, Verdict},
    reparse,
    report::{
        MutantCensus, OPEN_APPLICATION_REASON, RUN_SCHEMA, RUN_VERSION, WORK_BUDGET_REASON, action,
        action_spelled, claims_value, executed_cause, horizon_reason, matrix, observation_slot,
        observation_verdict, open_application_cause, refused_action, rules_value, slots_value,
        specification_diagnostics_value, survivor_horizons, survivors, typing_diagnostics_value,
        untargeted_rules, unusable_programs, with_observation,
    },
    results::{
        BaselineRunner, ProgramRow, RESULT_SCHEMA_VERSION, ResultClass, cache_directory, kebab,
        millis, run_digest, runner_refusal, update_results,
    },
};
use k_rust::definition::AttributeKey;
use k_rust::kore::ast::Pattern;
use kink_campaign::{
    CallRecording, CampaignFailure, CampaignOptions, CampaignReport, CompiledEdit, ManifestTest,
    MutantId, MutantPlan, MutantReport, MutantRun, MutantScopeFailure, MutantStatus, OracleOutcome,
    ScheduleMode, TestCase, TestEvidence, TestPlan, TestRun, Witness, derive_mutant_report,
    selection::ground_reading_is_as_written,
};
use kink_corpus::{InputAssembler, Store, admission::AdmissionRecord};
use kink_native::{
    DeclarationCensus,
    coverage::{Authorship, RuleAuthors},
    data::{DataEnds, NamedFinding, data_ends},
    declaration_census,
    execution::SolverProfile,
};
use kink_patch::{
    CandidateGeneration, ClaimSupport, Patch, SentenceRef, Sha256Digest, Weakening, WeakeningKind,
    Withdrawal,
};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::OnceLock,
    time::Instant,
};

/// The run document's file in the cache directory, rewritten after every mutation.
pub const REPORT_FILE: &str = "report.json";

/// The status of a mutation that does not resolve to a patch (README 5.5).
pub const INVALID_MUTATION: &str = "invalid-mutation";

/// Why tier 1 is off for a build of `profile` whose backends are built with `solver`, or `None`
/// when it may be used (re-pin decision 5, finding B-09). An outcome is a function of its key
/// only if every solver answer it rests on is: the answers to a run's queries and to kink's own
/// queries outside a run (leaf feasibility, the observation decider), each of which kink counts
/// when undecided (k-rust's `smtUnknowns` and kink-native's `decider_smt_unknowns`, reported,
/// never an exclusion). Without Z3 no solver is asked. Under the Z3 profile with `solver` bounded
/// by Z3 resource units (`[budget] smt_resource_limit`, which every command's backends take) an
/// answer, decided or not, is a function of the query, the units and the Z3 build, whatever the
/// host's load and whatever the backend asked before (k-rust's Execute promise covers that
/// mode), and the context names the units and the build (`results::budget_value`): tier 1 reads
/// and writes, as do the result cache, the memos and the pattern cache, unless the build cannot
/// be named (kink-native `UNNAMED_Z3_BUILD`). Under a clock-bounded `solver` an answer depends on
/// the host's load, which no key names, and all of them are off. The profile is the build's
/// (`SolverProfile::BUILD`, kink-native's `z3` feature), so it follows workspace feature
/// unification.
pub fn tier1_refusal(
    profile: SolverProfile,
    solver: k_rust::backend::BackendOptions,
) -> Option<&'static str> {
    match profile {
        SolverProfile::NoZ3 => None,
        SolverProfile::Z3 if !solver.smt_budget.is_clock_free() => Some(TIER1_CLOCK),
        SolverProfile::Z3 => kink_native::solver_named().err(),
    }
}

/// Why tier 1 is off under the Z3 profile when its solver is bounded by the clock
/// ([`tier1_refusal`]).
pub const TIER1_CLOCK: &str = "tier 1 is disabled under the z3 profile when solver queries are \
     bounded by the clock: an answer then depends on the host's load, which no key can name, so \
     no outcome is cached or read; every mutation runs live";

/// The `killer_source` of a status decided by a valid tier-1 `killed` record.
pub const SOURCE_OUTCOME_CACHE: &str = "outcome-cache";
/// The `killer_source` of a kill found by the one-program call over the recorded killer (the
/// lock's, [`crate::lock`]).
pub const SOURCE_RECORD: &str = "record";
/// The `killer_source` of a kill found by the cold call.
pub const SOURCE_SEARCH: &str = "search";

/// The status of a mutation whose edit only weakens the specification (kink27 R5-WEAKENING):
/// kink-flow's own, decided at resolution with reason [`WEAKENING_REASON`]; kink-corpus and the
/// campaign runner keep their statuses for it.
pub const UNKILLABLE: &str = "unkillable";
/// The reason of an [`UNKILLABLE`] mutation.
pub const WEAKENING_REASON: &str = "weakening";
/// The reason of an `equivalent` mutation every edited sentence of which keeps its axiom
/// (kink-patch `WeakeningKind::ValidCondition`): its `requires` adds only conjuncts that hold
/// under every valuation of their variables, so the mutant has exactly the specification's
/// models. kink-flow decides it at resolution, as it decides [`UNKILLABLE`].
pub const VALID_CONDITION_REASON: &str = "valid-condition";

/// Every status a mutation can have, in the order the counts list them: the runner's
/// mutant statuses with kink-flow's `unkillable`, then the flow's own `invalid-mutation`.
/// `error` is also the status of a corpus error and of an `outcome-mismatch` (their reasons say
/// which).
pub const STATUSES: [&str; 9] = [
    "killed",
    "survived",
    "equivalent",
    UNKILLABLE,
    "not-admitted",
    "timeout",
    "unknown",
    "error",
    INVALID_MUTATION,
];

/// The runner's mutant status as the run document names it.
pub const fn status_name(status: MutantStatus) -> &'static str {
    match status {
        MutantStatus::Killed => "killed",
        MutantStatus::Survived => "survived",
        MutantStatus::Equivalent => "equivalent",
        MutantStatus::NotAdmitted => "not-admitted",
        MutantStatus::Timeout => "timeout",
        MutantStatus::Unknown => "unknown",
        MutantStatus::Error => "error",
    }
}

/// Options of the `run` command.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunOptions {
    /// Run only the mutations with these ids (all when empty).
    pub only: Vec<String>,
    /// The cache directory; default `<directory of FLOW.toml>/.kink-flow`.
    pub cache: Option<PathBuf>,
    /// How many threads compile mutants ahead of their turn (`--compile-workers`; `None`:
    /// [`DEFAULT_COMPILE_WORKERS`]). 1 compiles each mutant in its own campaign call, on the
    /// calling thread. Every run document, outcome record and lock is the same for every value
    /// (re-pin L1-3; [`run_with`]).
    pub compile_workers: Option<usize>,
    /// Whether the warm path's memos are used (`--no-memo`: [`MemoUse::Off`]; re-pin L1-4,
    /// [`crate::memo`]). Every run document, outcome record and lock is the same either way.
    pub memo: MemoUse,
    /// Which programs each mutation runs on: [`ScheduleMode::FirstKill`] (the default), the kill
    /// search, which stops at the first killing program; [`ScheduleMode::Full`] (`--full`), every
    /// comparable program in corpus order, so that each row holds every cell of the kill matrix
    /// (module documentation).
    pub schedule: ScheduleMode,
    /// The corpus record (`--lock FILE`, [`crate::lock`]): its `[run]` section read before
    /// admission, its killers tried first, and rewritten after a run that judged every mutation of
    /// the list. `None`: no record, and nothing is written outside the cache.
    pub lock: Option<PathBuf>,
    /// The old file a front end kept the run's killer record in before version 24 (krs's
    /// `<corpus>/verdicts.lock`), read while the record has no `[run]` section and refused under
    /// `--locked` while it is there ([`Lock::adopt_legacy`]); no command-line option sets it.
    pub legacy_lock: Option<PathBuf>,
    /// `--locked`: compare the lock the run would write with the file and leave the lock
    /// unwritten (the cache is written as in any run); a difference is a finding (exit 1).
    pub locked: bool,
}

// `ScheduleMode` has no default of its own: a campaign schedule is not something kink-campaign's
// other callers should get implicitly.
impl Default for RunOptions {
    fn default() -> Self {
        Self {
            only: Vec::new(),
            cache: None,
            compile_workers: None,
            memo: MemoUse::default(),
            schedule: ScheduleMode::FirstKill,
            lock: None,
            legacy_lock: None,
            locked: false,
        }
    }
}

/// The run document's name of a schedule (its `schedule`): `first-kill` or `full`, kink-corpus's
/// spelling of the same schedules.
pub const fn schedule_name(schedule: ScheduleMode) -> &'static str {
    match schedule {
        ScheduleMode::FirstKill => "first-kill",
        ScheduleMode::Full => "full",
    }
}

/// The compile workers of a `run` that names none ([`RunOptions::compile_workers`]). On
/// `examples/imp`'s 21 mutants (re-pin L1-3), 4 workers compile in 1.7 s what 1 compiles in
/// 4.2-4.9 s, and 6 or 8 gain little more while taking more of a shared host. At most the
/// validator's memory cap and the host's parallelism are used
/// ([`kink_native::NativeValidator::compile_workers`]).
pub const DEFAULT_COMPILE_WORKERS: usize = 4;

/// How `run` uses the outcome cache.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RunMode {
    /// The kill search with both tiers (`kink-flow run`).
    #[default]
    Search,
    /// Re-prove every valid tier-1 record and decide nothing from it (`kink-flow run
    /// --verify`, README 7.5.3): no tier-1 decision, no write but the report.
    Verify,
}

/// One comparable program: a possible killer.
struct Candidate<'r> {
    /// The manifest's program index.
    index: usize,
    id: &'r str,
    digest: Sha256Digest,
    /// The cached record's run digest (a comparable record always has one, unless edited).
    run_sha256: Option<&'r str>,
    /// The cached record's baseline polls `P` (FB45-KINK, `results::ProgramResult::polls`): the
    /// bound of every mutant's run of the program is `max(work_factor × P, P_max)`
    /// ([`Search::poll_bound`]).
    polls: Option<u64>,
    /// The cached coverage's `complete`: a run that is not complete covers only what it explored
    /// before it stopped, so it witnesses every edit (kink-campaign `coverage_selected`).
    complete: bool,
    /// The `(module, index)` of every baseline sentence its cached coverage matches (k-rust
    /// `matched`, the record's `coverage.sentences`).
    matches: BTreeSet<(String, u64)>,
    /// The `(module, index)` of every baseline sentence its cached coverage applies (k-rust
    /// `applied`, the record's `coverage.applied_sentences`; re-pin L2-1-tail): every candidate a
    /// step built of the sentence, defined or rolled back. Wider than `fired_by` (k-rust
    /// `committed`, KINK-R4) on purpose: an edit can make a rolled-back candidate defined, so a
    /// program holding one witnesses the edit.
    applies: BTreeSet<(String, u64)>,
}

fn candidate<'r>(index: usize, id: &'r str, row: &'r ProgramRow) -> Option<Candidate<'r>> {
    // A program whose class cannot kill, or whose run refutes its own expectation, kills nothing
    // (`ProgramRow::counts`).
    if !row.counts() {
        return None;
    }
    let record = row.record.as_ref()?;
    let sentences = |key: &str| {
        record["coverage"][key]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|sentence| {
                Some((
                    sentence["module"].as_str()?.to_owned(),
                    sentence["index"].as_u64()?,
                ))
            })
            .collect()
    };
    Some(Candidate {
        index,
        id,
        digest: row.digest?,
        run_sha256: record["run_sha256"].as_str(),
        polls: record["polls"].as_u64(),
        complete: record["coverage"]["complete"].as_bool().unwrap_or(false),
        matches: sentences("sentences"),
        applies: sentences("applied_sentences"),
    })
}

/// A corpus error: no verdict for the mutation, and the run stops.
struct CorpusError {
    reason: String,
    detail: String,
}

/// What the command counts about tier 1, for the run document's `outcome_cache`.
#[derive(Clone, Copy, Debug, Default)]
struct Stats {
    /// Mutations whose status came from tier 1 with no campaign call.
    mutations_from_cache: usize,
    /// (mutation, program) outcomes taken from valid records into a status.
    programs_from_cache: usize,
    /// Tier-1 records written.
    records_written: usize,
}

/// One live campaign call of the kill search: the mutant's run, the call's baseline evidence
/// (for the sides of a distinguishing slot), what the session recorded (wall times and leaf
/// censuses) and the call's wall time.
struct LiveCall {
    mutant: MutantRun,
    /// The candidates in the order the call ran them ([`Search::call_untimed`]): the programs
    /// whose coverage witnesses the mutant's compiled edit first, under the first-kill search.
    order: Vec<usize>,
    /// The mutant's compiled edit as a ground program witnesses it (kink-campaign
    /// [`CompiledEdit::for_ground_tests`]) read through the baseline's rule authors; `None` when
    /// the mutant was refused before the side its programs run on compiled.
    witness: Option<EditWitness>,
    baseline: Vec<TestEvidence>,
    recording: CallRecording,
    /// The functions some of whose equations the mutation edits (kink-patch
    /// `ClaimSupport::edited_equation_heads`): the open applications a cause may name.
    edited: BTreeSet<String>,
    /// The kill evidence of each distinguishing test, by test id (CF-16, [`kill_differences`]).
    differences: BTreeMap<String, Value>,
}

/// The campaign calls of one mutation row: the programs of each call (candidate indices), its
/// status and its wall time in milliseconds.
type Calls = Vec<(Vec<usize>, Value, u64)>;

/// A live program's outcome in `run --verify`.
enum Live {
    /// The test ran: its outcome as a record names it (the cacheable outcome, else the executed
    /// entry's label), the run digest of the mutant's evidence row, and the report a record of it
    /// holds ([`OutcomeRecord::report`]).
    Ran(String, Option<String>, Value),
    /// The one-program call ran no test (a mutant-scope failure): the call's status.
    NotRun(&'static str),
}

/// The command's state: the admitted specification, its one validator, the corpus, the
/// caches.
struct Search<'a, 's> {
    spec: &'a AdmittedSpec,
    manifest: &'a FlowManifest,
    inputs: &'a mut InputSession<'s>,
    /// The command's campaign calls, through its one baseline session.
    runner: &'a BaselineRunner<'a>,
    rows: &'a [ProgramRow],
    candidates: Vec<Candidate<'a>>,
    /// `P_max`, the largest baseline polls of the comparable programs ([`poll_floor`]): the floor
    /// of every mutant's bound of polls (FB45-KINK, [`Search::poll_bound`]).
    floor: u64,
    /// Each candidate's test case with the specification's oracles, assembled on first use.
    tests: Vec<Option<TestCase>>,
    mode: RunMode,
    /// The tier-1 store; `None` when kink's build identity cannot be computed.
    tier1: Option<OutcomeStore>,
    /// The mutant ends store ([`crate::mutant_ends`]), on exactly where tier 1 is; written beside
    /// the tier-1 records, read only by the judgement under projections ([`Search::project_row`])
    /// and re-derived by `--verify` ([`Search::ends_mismatch`]), both only in a flow that declares
    /// `[[projection]]`.
    ends: Option<MutantEndStore>,
    /// The lock's killer of each mutation, by mutation id (program ids).
    recorded: BTreeMap<String, String>,
    store: Store,
    stats: Stats,
    /// `run --verify`'s disagreements, for the run document's `mismatches`.
    mismatches: Vec<Value>,
    /// Which programs each mutation runs on ([`RunOptions::schedule`]).
    schedule: ScheduleMode,
    /// The one candidate O holds while a cell of the kill matrix is asked alone
    /// ([`KillCells::cell`]); `None` for the search, whose O is every candidate. It changes only
    /// which programs O holds, never the floor of the bound of polls, which is the corpus's.
    within: Option<usize>,
    /// The program a cell of the kill matrix is asked of ([`KillCells::cell_row`]): the
    /// candidate [`Search::within`] names, or a program whose met statement says the
    /// specification rejects it at parse (no candidate: O is then empty), which a grammar
    /// mutant's run alone judges. A grammar mutation's cases are then that program's alone
    /// ([`Search::grammar_cases`]); `None` for the search.
    within_case: Option<String>,
    /// The baseline's claim support, for each row's `removed_claims` (the runner builds every
    /// mutant with the same function, re-pin R0c-fix-2).
    support: ClaimSupport,
    /// How next steps spell the front end's commands.
    spelling: &'a dyn CommandSpelling,
    /// The judgement under each listed projection ([`crate::projected`]); `None` for a flow that
    /// declares no projection, under `--verify`, and in the searches of `coverage` and `prune`.
    projected: Option<Projected<'a>>,
    /// The start of each program's mutant side, by program id, while a grammar mutation's search
    /// runs ([`Search::search_grammar`]): the mutant's own term of each program its grammar
    /// parses to another configuration. Empty otherwise, so every rule mutant runs the
    /// baseline's test cases.
    starts: kink_campaign::MutantStarts,
    /// The programs of O left out of the campaign call while a grammar mutation's search runs
    /// ([`Search::search_grammar`]): each program both sides reject (the mutant at parse, the
    /// baseline's run at every end), which agrees with no run, since the mutant's pipeline never
    /// runs it. Empty otherwise, so every rule mutant's O is every candidate.
    excluded: BTreeSet<usize>,
    /// What the judgement under the listed projections of a grammar mutation reads besides its
    /// row's search, while that search runs in a flow that declares `[[projection]]`
    /// ([`Search::search_grammar`], [`GrammarJudge`]); `None` otherwise.
    grammar: Option<GrammarJudge>,
    /// Whether the definition declares a `finished` end, which every reading of acceptance takes
    /// (`crate::compare::ends_acceptance_of`): the accepts verdicts, a grammar mutant's reparse
    /// and its runs alone.
    finished: Finished<'a>,
    /// Each candidate's stop set ([`stop_sets`]), by candidate; a candidate it does not hold has
    /// every channel. Computed from the manifest's listed projections in `run` and `run
    /// --verify` alike, so `--verify` makes the requests `run` makes; empty in a search that
    /// judges under no projection (a derived search).
    stops: BTreeMap<usize, BTreeSet<String>>,
    /// `run --verify`'s stop sets for the programs of one row while it re-proves them
    /// ([`Search::verify_one`]): the empty set for each program whose valid record is
    /// `complete`, so that the cold request is the complete one the record holds; `None` (every
    /// channel) for one whose record is `cut`. Empty otherwise.
    stop_override: BTreeMap<usize, Option<BTreeSet<String>>>,
}

impl Search<'_, '_> {
    /// The run document's `outcome_cache`: the tier-1 store's context, whether it is used and
    /// why not (`reason`, the store's refusal where there is no store), and what it served and
    /// stored so far.
    fn outcome_cache(&self, reason: Option<&str>) -> Value {
        let verify = self.mode == RunMode::Verify;
        json!({
            "context_sha256": self.tier1.as_ref().map(OutcomeStore::context_sha256),
            "enabled": self.tier1.is_some() && !verify,
            "verify": verify,
            "reason": if verify {
                Some("run --verify decides nothing from the outcome cache: it re-proves every \
                      valid record and writes none")
            } else {
                reason
            },
            "mutations_from_cache": self.stats.mutations_from_cache,
            "programs_from_cache": self.stats.programs_from_cache,
            "records_written": self.stats.records_written,
        })
    }

    /// The bound of polls of every mutant's run of `candidate` (FB45-KINK, `[budget]
    /// work_factor`): `max(work_factor × P, P_max)`, `P` its baseline's polls, `P_max` the
    /// corpus's largest ([`Self::floor`]); the bound the campaign call computes from the live
    /// baseline run, whose polls the drift check holds equal to the record's.
    fn poll_bound(&self, candidate: &Candidate<'_>) -> u64 {
        self.manifest
            .budget
            .poll_bound(candidate.polls.unwrap_or(0), self.floor)
    }

    fn test(&mut self, candidate: usize) -> Result<TestCase, CorpusError> {
        if let Some(test) = &self.tests[candidate] {
            return Ok(test.clone());
        }
        let index = self.candidates[candidate].index;
        let program = &self.manifest.programs[index];
        let row = &self.rows[index];
        let mut test = match (&row.test, &row.inputs) {
            (Some(test), _) => test.clone(),
            (None, Some(case)) => {
                self.inputs
                    .test_case(program, case)
                    .map_err(|refusal| CorpusError {
                        reason: format!("program-refused:{}", program.id),
                        detail: format!("{}/{}: {}", refusal.stage, refusal.reason, refusal.detail),
                    })?
            }
            (None, None) => {
                return Err(CorpusError {
                    reason: format!("program-refused:{}", program.id),
                    detail: "the program has a comparable record but no inputs".into(),
                });
            }
        };
        test.oracles = self.spec.result.oracles();
        self.tests[candidate] = Some(test.clone());
        Ok(test)
    }

    /// The kill evidence of each test of a live call that only its observation slot decided
    /// (kink's observation evidence, [`crate::evidence`]), added to `differences`, the call's end
    /// evidence: each such difference re-derived from both sides' values by a capture run of the
    /// baseline (kink-campaign `observed_difference`). A test whose ends gave evidence keeps it;
    /// its observation slot still shows its position.
    ///
    /// # Errors
    ///
    /// A difference that is not re-derived (the capture run's element is not the recorded one, or
    /// the two elements do not differ in every model) is an error of the run that reported it, reason
    /// `observation-capture:<program id>`: the run stops, and nothing is written to tier 1 for
    /// the mutation.
    fn observation_differences(
        &self,
        mutant: &MutantRun,
        baseline: &[TestEvidence],
        tests: &[TestCase],
        differences: &mut BTreeMap<String, Value>,
    ) -> Result<(), CorpusError> {
        for evidence in &mutant.evidence {
            if differences.contains_key(&evidence.test_id) {
                continue;
            }
            let Some(verdict) = crate::report::observation_verdict(&evidence.notes)
                .filter(|verdict| verdict.outcome == OracleOutcome::Distinguish)
            else {
                continue;
            };
            // A difference of prefix sets has no one baseline element to re-derive: its evidence
            // names the prefix the other side lacks.
            if verdict
                .position
                .as_ref()
                .is_some_and(|position| position.outside.is_some())
            {
                differences.insert(
                    evidence.test_id.clone(),
                    self.runner
                        .end_reader()
                        .observation_set_difference(verdict, self.manifest.observe.as_ref()),
                );
                continue;
            }
            let record = baseline
                .iter()
                .find(|baseline| baseline.test_id == evidence.test_id)
                .and_then(|baseline| match &baseline.notes.observation {
                    Some(kink_campaign::Observation::Recorded(record)) => Some(record),
                    _ => None,
                });
            let test = tests.iter().find(|test| test.id == evidence.test_id);
            let derived = match (record, test) {
                (Some(record), Some(test)) => {
                    self.runner.observed_difference(test, record, verdict)
                }
                _ => Err("the call kept no baseline record or test for the program".to_owned()),
            };
            match derived {
                Ok(difference) => {
                    differences.insert(
                        evidence.test_id.clone(),
                        self.runner
                            .end_reader()
                            .observation_difference(&difference, self.manifest.observe.as_ref()),
                    );
                }
                Err(detail) => {
                    return Err(CorpusError {
                        reason: format!("observation-capture:{}", evidence.test_id),
                        detail: format!(
                            "the observation slot's difference on {} is not re-derived from both \
                             sides' values: {detail}",
                            evidence.test_id
                        ),
                    });
                }
            }
        }
        Ok(())
    }

    /// One campaign call over `order` (candidate indices), then the drift check: the call's
    /// wall time in milliseconds (outside every digest and key), and the live call or the
    /// corpus error.
    fn call(
        &mut self,
        generation: &CandidateGeneration<'_>,
        order: &[usize],
    ) -> (u64, Result<LiveCall, CorpusError>) {
        let started = Instant::now();
        let result = self.call_untimed(generation, order);
        (millis(started.elapsed()), result)
    }

    /// Candidate `c`'s stop set ([`stop_sets`], or `run --verify`'s for the row it re-proves,
    /// [`Search::stop_override`]); `None` for every channel.
    fn stops_of(&self, c: usize) -> Option<&BTreeSet<String>> {
        match self.stop_override.get(&c) {
            Some(set) => set.as_ref(),
            None => self.stops.get(&c),
        }
    }

    /// The options of every campaign call of the search, a run alone's included.
    fn call_options(&self) -> CampaignOptions {
        CampaignOptions {
            schedule: self.schedule,
            selection: kink_campaign::SelectionPolicy::None,
            share_evidence: false,
            run: kink_campaign::RunOptions {
                // FB45-KINK: every mutant's result run is bounded by `max(work_factor × P,
                // P_max)` polls, `P` the program's baseline polls and `P_max` the corpus's
                // largest, so the floor is a function of the corpus, never of the call.
                work: self.manifest.budget.work(self.floor),
                // Re-pin L1-2 (decision 6): a work-bound mutant run can kill one-sidedly. Every
                // campaign call of the flow classifies with `all_normal` (`results::classify`),
                // which never answers a semantic crash.
                one_sided: kink_campaign::OneSided::NoCrashClassifier,
                ..kink_campaign::RunOptions::default()
            },
            // The command compiles ahead across mutations ([`run_with`]); a call holds one.
            compile_workers: 1,
        }
    }

    fn call_untimed(
        &mut self,
        generation: &CandidateGeneration<'_>,
        order: &[usize],
    ) -> Result<LiveCall, CorpusError> {
        let mut tests = Vec::with_capacity(order.len());
        for &candidate in order {
            tests.push(self.test(candidate)?);
        }
        let options = self.call_options();
        // The witness order (README 5.6 step 2): once the mutant's claim-free side compiles, the
        // runner asks which programs come first, from that side's compiled edit. The full
        // schedule keeps corpus order and only records the edit, for the row's `witnesses`.
        let candidates = &self.candidates;
        let authors = self.runner.authors();
        let schedule = self.schedule;
        let mut witness = None;
        let mut first = |compiled: &CompiledEdit| {
            let read = EditWitness::of(compiled, authors);
            let first = match schedule {
                ScheduleMode::FirstKill => order
                    .iter()
                    .map(|&c| &candidates[c])
                    .filter(|candidate| witnesses(candidate, &read))
                    .map(|candidate| candidate.id.to_owned())
                    .collect(),
                ScheduleMode::Full => BTreeSet::new(),
            };
            witness = Some(read);
            first
        };
        // A grammar mutant's starts, of the programs this call runs.
        let starts = self
            .starts
            .iter()
            .filter(|(id, _)| tests.iter().any(|test| &test.id == *id))
            .map(|(id, start)| (id.clone(), start.clone()))
            .collect();
        let stops = order
            .iter()
            .filter_map(|&c| {
                self.stops_of(c)
                    .map(|set| (self.candidates[c].id.to_owned(), set.clone()))
            })
            .collect();
        let run = self.runner.call_ordered(
            &tests,
            std::slice::from_ref(generation),
            &options,
            &mut first,
            &starts,
            &stops,
        );
        let mut run = run.map_err(|failure| CorpusError {
            reason: "campaign-refused".into(),
            detail: format!(
                "the campaign runner refused the call over {:?}: {failure}; the cached \
                         results no longer describe the baseline runs: run `{} --verify`",
                self.ids(order),
                self.spelling.verb(Verb::Coverage)
            ),
        })?;
        // The drift check (README 5.4): every program's baseline row of this call must have
        // its cached record's run digest. The reason names the program from the candidate,
        // never from a message (F-05 review 1 minor 2).
        let mut mismatched = Vec::new();
        for &candidate in order {
            let candidate = &self.candidates[candidate];
            let now = run
                .baseline
                .iter()
                .find(|evidence| evidence.test_id == candidate.id)
                .map(crate::results::baseline_row)
                .as_ref()
                .and_then(run_digest)
                .map(|digest| digest.to_string());
            if now.is_none() || now.as_deref() != candidate.run_sha256 {
                mismatched.push((
                    candidate.id,
                    format!(
                        "{}: cached run_sha256 {}, now {}",
                        candidate.id,
                        candidate.run_sha256.unwrap_or("null"),
                        now.as_deref().unwrap_or("no baseline row"),
                    ),
                ));
                continue;
            }
            // FB45-KINK: the call bounds the mutant's run by the live baseline's polls, and tier
            // 1 keys a cut record by the bound the record's polls give: they must be one count.
            let polls = run
                .baseline
                .iter()
                .find(|evidence| evidence.test_id == candidate.id)
                .and_then(|evidence| evidence.notes.polls);
            if polls != candidate.polls {
                mismatched.push((
                    candidate.id,
                    format!(
                        "{}: cached polls {}, now {}",
                        candidate.id,
                        candidate.polls.map_or("null".to_owned(), |p| p.to_string()),
                        polls.map_or("null".to_owned(), |p| p.to_string()),
                    ),
                ));
            }
        }
        let count = (run.baseline.len() != order.len()).then(|| {
            format!(
                "the call ran {} baseline programs for {} tests",
                run.baseline.len(),
                order.len()
            )
        });
        if let Some(reason) = drift_reason(mismatched.first().map(|(id, _)| *id), count.is_some()) {
            let details = mismatched
                .into_iter()
                .map(|(_, detail)| detail)
                .chain(count)
                .collect::<Vec<_>>();
            return Err(CorpusError {
                reason,
                detail: format!(
                    "{}; run `{} --verify`",
                    details.join("; "),
                    self.spelling.verb(Verb::Coverage)
                ),
            });
        }
        if run.mutants.len() != 1 {
            return Err(CorpusError {
                reason: "campaign-refused".into(),
                detail: format!("the runner returned {} mutants for one", run.mutants.len()),
            });
        }
        let mutant = run.mutants.remove(0);
        // The plan lists every test in the order it ran (later ones skipped after a kill), or
        // none when the mutant was refused before running any.
        let ran = if mutant.plan.tests.is_empty() {
            order.to_vec()
        } else {
            mutant
                .plan
                .tests
                .iter()
                .filter_map(|test| self.position(&test.test_id))
                .collect()
        };
        let mut differences = kill_differences(&mutant, &run.baseline, self.runner.end_reader());
        self.observation_differences(&mutant, &run.baseline, &tests, &mut differences)?;
        Ok(LiveCall {
            differences,
            mutant,
            order: ran,
            witness,
            baseline: run.baseline,
            recording: self.runner.last_call(),
            edited: self.support.edited_equation_heads(
                self.spec.validator.baseline(),
                &generation.candidates()[0].patch,
            ),
        })
    }

    fn ids(&self, order: &[usize]) -> Vec<&str> {
        order.iter().map(|&c| self.candidates[c].id).collect()
    }

    /// Whether the manifest's program `id` is one whose met statement says the specification
    /// rejects it at parse (`expect = { rejected = "parse" }`, class `rejected`): a case of a
    /// grammar mutation judged by the mutant's run alone ([`Search::grammar_cases`]).
    fn stated_at_parse(&self, id: &str) -> bool {
        self.manifest
            .programs
            .iter()
            .zip(self.rows)
            .any(|(program, row)| {
                program.id == id
                    && program.rejected == Some(RejectedStage::Parse)
                    && row.row["class"] == ResultClass::Rejected.as_str()
            })
    }

    fn position(&self, id: &str) -> Option<usize> {
        self.candidates.iter().position(|c| c.id == id)
    }

    /// The `calls` of a mutation row (the programs each campaign call ran, and its status) and
    /// its `call_wall_ms` (each call's wall time, in the same order).
    fn calls(&self, calls: &Calls) -> (Vec<Value>, Vec<Value>) {
        calls
            .iter()
            .map(|(order, status, wall_ms)| {
                (
                    json!({"programs": self.ids(order), "status": status}),
                    json!(wall_ms),
                )
            })
            .unzip()
    }

    /// The executed entry of a valid tier-1 record (`cached: true`): no run in this command,
    /// so no timings; a kill's difference and sides are the record's (CF-16), and an unknown's
    /// cause and every record's undecided-answer counts are the record's (CF-33d), as the live
    /// entry that wrote it gave them.
    fn cached_entry(&self, candidate: usize, record: &OutcomeRecord) -> Value {
        let mut entry = json!({
            "program": self.candidates[candidate].id,
            "outcome": compared_outcome(&record.slots),
            "slots": slots_value(
                &self.spec.result.slots(),
                &record.slots,
                None,
                None,
                false,
                &record.difference,
            ),
            "difference": record.difference,
            "cause": record.cause,
            "cached": true,
            "wall_ms": null,
            "baseline_ms": null,
            "baseline_reused": null,
        });
        with_observation(&mut entry["slots"], &record.observation);
        // R3-2: what cut the recorded request past the run's first difference.
        if let Some(past) = record
            .request
            .as_ref()
            .and_then(|request| request.past.as_ref())
            .filter(|past| past.is_cut())
        {
            entry["cut_past"] = past.value();
        }
        if record.smt_unknowns > 0 {
            entry["smt_unknowns"] = json!(record.smt_unknowns);
        }
        if record.decider_smt_unknowns > 0 {
            entry["decider_smt_unknowns"] = json!(record.decider_smt_unknowns);
        }
        entry
    }

    /// The valid tier-1 records of the programs of `order`, in that order (README 7.5.3): the
    /// store's integrity checks, then the program is a current comparable candidate whose
    /// result record has the record's baseline run digest. A `killed` record of a program
    /// that is in the corpus but not comparable is reported as the row's `unusable_killer`.
    fn valid_records(
        &self,
        identity: Option<Sha256Digest>,
        order: &[usize],
        row: &mut Map<String, Value>,
    ) -> (Vec<(usize, OutcomeRecord)>, Option<EditWitness>) {
        let (Some(store), Some(identity)) = (&self.tier1, identity) else {
            return (Vec::new(), None);
        };
        let stored = store.stored(identity);
        // A row decided with no compile reads the compiled edit the file keeps; a live call
        // replaces it with its own ([`Search::set_witnesses`]).
        let removed_claims = row.get("removed_claims").unwrap_or(&Value::Null);
        let witness = EditWitness::from_value(&stored.witness, removed_claims);
        if let Some(witness) = &witness {
            self.insert_witnesses(row, order, witness);
        }
        for (key, record) in &stored.records {
            let program = key_program(key);
            if record.outcome == CachedOutcome::Killed
                && !self
                    .candidates
                    .iter()
                    .any(|c| c.digest.to_string() == program)
            {
                self.unusable(row, program, SOURCE_OUTCOME_CACHE);
            }
        }
        let records = order
            .iter()
            .filter_map(|&c| {
                let candidate = &self.candidates[c];
                let program = candidate.digest.to_string();
                // FB45-KINK: a record serves the program's bound of polls now: a cut run's at
                // exactly the bound it was cut at, a run that ended at every bound it ends under
                // (`outcomes::RunPolls::serves`).
                // R2-1: a `complete` record serves every request; a `cut` one exactly the stop
                // set it was made under (every channel where it names none), since a request
                // under another set stops elsewhere or goes on. The most complete one decides.
                // A complete request whose run past its first difference contradicts a claim is
                // excluded there, so it is never a record (R3-3: the claim is a warning in the
                // flow that went past the difference, never read by another flow).
                let serving = stored
                    .records
                    .iter()
                    .filter(|(key, record)| {
                        key_program(key) == program
                            && candidate.run_sha256 == Some(record.baseline_run_sha256.as_str())
                            && record.polls.serves(self.poll_bound(candidate))
                            && record.serves(self.stops.get(&c))
                    })
                    .map(|(_, record)| record)
                    .collect::<Vec<_>>();
                serving
                    .iter()
                    .find(|record| record.extent == kink_campaign::Extent::Complete)
                    .or_else(|| serving.first())
                    .map(|record| (c, (*record).clone()))
            })
            .collect();
        (records, witness)
    }

    /// Report, once per row, a killer that names a program of the corpus whose class is not
    /// comparable: `unusable_killer: {program, class, cause, source}` (README 7.5.7).
    fn unusable(&self, row: &mut Map<String, Value>, digest: &str, source: &str) {
        if row.contains_key("unusable_killer") {
            return;
        }
        let found = self
            .manifest
            .programs
            .iter()
            .zip(self.rows)
            .find(|(_, r)| r.digest.is_some_and(|d| d.to_string() == digest));
        if let Some((program, program_row)) = found {
            row.insert(
                "unusable_killer".into(),
                json!({
                    "program": program.id,
                    "class": program_row.row["class"],
                    "cause": program_row.row["cause"],
                    "source": source,
                }),
            );
        }
    }

    /// The assembled plan's report (README 7.5.3 step 5): the cached outcomes in the given
    /// order, then the live plan's tests (`live`: the call's order and plan), with the live
    /// plan's mutant-scope failure, mutant id and claims; the manifest lists the same ids in
    /// the same order. The fold is kink-campaign's own.
    ///
    /// A live mutant-scope `Infrastructure` failure (the equivalence check or the mutant's
    /// backend failing while the mutant is prepared, before any test runs) is not the
    /// determinism failure `outcome-conflict` stands for (F-14 review 1 m2, flow F-16): it
    /// dominates every test's evidence and does not depend on which programs the call has, so
    /// the status is the live plan's alone, which is the status a cold call gives (`error`,
    /// with the failure as its reason), and the cached agreements do not enter the plan.
    fn assemble(
        &self,
        cached: &[(usize, OutcomeRecord)],
        live: Option<(&[usize], &MutantPlan)>,
    ) -> Result<MutantReport, CampaignFailure> {
        let cached = match live {
            Some((_, plan)) if plan.mutant_failure == Some(MutantScopeFailure::Infrastructure) => {
                &[][..]
            }
            _ => cached,
        };
        let mut tests = cached
            .iter()
            .map(|(c, record)| TestPlan {
                test_id: self.candidates[*c].id.to_owned(),
                run: record.test_run(),
            })
            .collect::<Vec<_>>();
        let mut ids = cached
            .iter()
            .map(|(c, _)| self.candidates[*c].id.to_owned())
            .collect::<Vec<_>>();
        let (mutant_failure, mutant_id, claims, inconsistent_pairs) = match live {
            Some((order, plan)) => {
                tests.extend(plan.tests.iter().cloned());
                ids.extend(self.ids(order).into_iter().map(str::to_owned));
                (
                    plan.mutant_failure,
                    plan.mutant_id,
                    plan.claims.clone(),
                    plan.inconsistent_pairs.clone(),
                )
            }
            None => (None, MutantId(0), Withdrawal::default(), Vec::new()),
        };
        let plan = MutantPlan {
            selection: None,
            mutant_id,
            tests,
            mutant_failure,
            claims,
            inconsistent_pairs,
        };
        let manifest = ids
            .into_iter()
            .map(|test_id| ManifestTest {
                test_id,
                // Under `[observe]` the observation slot follows the end slots.
                slot_count: self.spec.result.slots().len()
                    + usize::from(self.manifest.observe_value().is_some()),
            })
            .collect::<Vec<_>>();
        derive_mutant_report(&plan, &manifest, self.schedule)
    }

    /// The programs O of a mutation (README 5.6 step 2), as candidate indices, before its mutant
    /// compiles: every candidate in corpus order (the candidates are built in manifest order), or
    /// the one candidate a cell is asked of ([`Search::within`], [`KillCells::cell`]), less the
    /// programs a grammar mutation's reparse leaves out ([`Search::excluded`], empty for a rule
    /// mutation). A
    /// first-kill call then runs first the programs whose coverage witnesses the mutant's
    /// compiled edit ([`Search::call_untimed`]); what is decided before any compile (tier 1, the
    /// compiles ahead) depends only on the set of programs, not on their order.
    fn program_order(&self) -> Vec<usize> {
        match (self.within, &self.within_case) {
            (Some(candidate), _) => vec![candidate],
            // A cell of a stated program: no candidate is in O.
            (None, Some(_)) => Vec::new(),
            (None, None) => (0..self.candidates.len())
                .filter(|c| !self.excluded.contains(c))
                .collect(),
        }
    }

    /// The search order C of `order` for a compiled edit: the programs whose coverage witnesses
    /// it ([`witnesses`]) first, then the rest, each group in `order`'s order, which is the order
    /// a first-kill call runs them in ([`Search::call_untimed`]).
    fn search_order(&self, order: &[usize], witness: &EditWitness) -> Vec<usize> {
        let mut search = order.to_vec();
        search.sort_by_key(|&c| !witnesses(&self.candidates[c], witness));
        search
    }

    /// The lock's killer of the mutation `id` as a candidate, when it names a comparable program.
    fn recorded_candidate(&self, id: &str) -> Option<usize> {
        self.recorded
            .get(id)
            .and_then(|program| self.position(program))
            .filter(|c| !self.excluded.contains(c))
    }

    /// What tier 1 decides for the mutation `id` from its valid `records` ([`tier1_decision`]),
    /// with C from the compiled edit the outcome file keeps (`stored`).
    fn tier1(
        &self,
        id: &str,
        order: &[usize],
        records: &[(usize, OutcomeRecord)],
        stored: Option<&EditWitness>,
    ) -> Tier1 {
        let search = stored.map(|witness| self.search_order(order, witness));
        tier1_decision(
            order,
            records,
            search.as_deref(),
            self.recorded_candidate(id),
            self.schedule,
        )
    }

    /// The first of `programs` in the search order `search` (in `order` when C is unknown, which
    /// only a row with at most one killing program meets).
    fn first_in(
        &self,
        search: Option<&[usize]>,
        order: &[usize],
        programs: impl IntoIterator<Item = usize>,
    ) -> Option<usize> {
        let programs = programs.into_iter().collect::<BTreeSet<_>>();
        search
            .unwrap_or(order)
            .iter()
            .copied()
            .find(|c| programs.contains(c))
    }

    /// The killer of a full row whose killing programs are `killed_by` (ids, corpus order): the
    /// recorded killer of the mutation `id` when it is one of them, else the first of them in C
    /// (`search`); `None` without a kill.
    fn full_killer(
        &self,
        killed_by: Option<&[String]>,
        id: &str,
        search: Option<&[usize]>,
        order: &[usize],
    ) -> Option<usize> {
        let killers = killed_by?
            .iter()
            .filter_map(|program| self.position(program))
            .collect::<Vec<_>>();
        if let Some(recorded) = self.recorded_candidate(id).filter(|k| killers.contains(k)) {
            return Some(recorded);
        }
        self.first_in(search, order, killers)
    }

    /// The row's `recorded_killer`, the lock's killer of the mutation or null, and its
    /// `killer_change`, why the row's killer is not the recorded one (README, "The corpus
    /// record"): null when they are equal, else `no-record`, `not-in-corpus`, `not-comparable`
    /// (with the row's `unusable_killer`, `source: "record"`, unless it reports a cached kill's),
    /// `clock-stopped` (the recorded killer's run was stopped by the clock, so whether it still
    /// kills is not decided on this host; the lock keeps it, `crate::clock`), `no-longer-kills`
    /// (the recorded killer ran, live or cached, and did not distinguish) or `not-run` (no program
    /// ran it: the status was decided before any run).
    fn record_fields(&self, row: &mut Value, mutation: &Mutation) {
        let recorded = self.recorded.get(&mutation.id).cloned();
        let killer = row["killer"].as_str().map(str::to_owned);
        let change = match &recorded {
            _ if killer == recorded => None,
            None => Some("no-record"),
            Some(id) => Some(
                match self.manifest.programs.iter().position(|p| &p.id == id) {
                    None => "not-in-corpus",
                    // A stated case of a grammar row is one of its cases ([`crate::reparse`]).
                    Some(index) if self.position(id).is_none() && !stated_case(row, id) => {
                        if row["unusable_killer"].is_null() {
                            row["unusable_killer"] = json!({
                                "program": id,
                                "class": self.rows[index].row["class"],
                                "cause": self.rows[index].row["cause"],
                                "source": SOURCE_RECORD,
                            });
                        }
                        "not-comparable"
                    }
                    Some(_)
                        if row["executed"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .any(|entry| {
                                entry["program"] == id.as_str() && entry["outcome"] == "timeout"
                            }) =>
                    {
                        "clock-stopped"
                    }
                    Some(_)
                        if row["executed"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .any(|entry| entry["program"] == id.as_str()) =>
                    {
                        "no-longer-kills"
                    }
                    Some(_) => "not-run",
                },
            ),
        };
        row["recorded_killer"] = json!(recorded);
        row["killer_change"] = json!(change);
    }

    /// The row's `witnesses` ([`Self::witness_programs`]) and `witnesses_global`: whether the
    /// compiled edit is not site-local, so that every program is a witness whatever its coverage
    /// reaches (an equation's left-hand side or attribute, a declaration, ...;
    /// [`EditWitness::global`]).
    fn insert_witnesses(
        &self,
        row: &mut Map<String, Value>,
        order: &[usize],
        witness: &EditWitness,
    ) {
        row.insert("witnesses".into(), self.witness_programs(order, witness));
        row.insert("witnesses_global".into(), json!(witness.global));
    }

    /// The row's `witnesses`: the programs of `order` (O) whose coverage witnesses the compiled
    /// edit ([`witnesses`]), in O's order, which is the order a live call tries them in.
    fn witness_programs(&self, order: &[usize], witness: &EditWitness) -> Value {
        json!(
            order
                .iter()
                .map(|&c| &self.candidates[c])
                .filter(|candidate| witnesses(candidate, witness))
                .map(|candidate| candidate.id)
                .collect::<Vec<_>>()
        )
    }

    /// Set the row's `witnesses` from a live call's compiled edit, and keep the edit for the
    /// outcome file (`kept`). Every call of one mutation compiles the same mutant, so a later
    /// call's edit is the earlier one's.
    fn set_witnesses(
        &self,
        row: &mut Map<String, Value>,
        order: &[usize],
        live: &LiveCall,
        kept: &mut Option<EditWitness>,
    ) {
        if let Some(witness) = &live.witness {
            self.insert_witnesses(row, order, witness);
            *kept = Some(witness.clone());
        }
    }

    /// The row's `killed_by` of a report a fold decided: null under [`ScheduleMode::FirstKill`]
    /// (its killer is the first the search reached, which depends on the order and on what the
    /// cache holds); under [`ScheduleMode::Full`] every killing program in corpus order, empty
    /// unless the status is `killed`.
    fn killed_by(&self, report: &MutantReport) -> Option<Vec<String>> {
        if self.schedule != ScheduleMode::Full {
            return None;
        }
        if report.status != MutantStatus::Killed {
            return Some(Vec::new());
        }
        let mut killers = report
            .killing_test_ids
            .iter()
            .filter_map(|id| self.position(id))
            .collect::<Vec<_>>();
        killers.sort_unstable();
        killers.dedup();
        Some(
            killers
                .into_iter()
                .map(|c| self.candidates[c].id.to_owned())
                .collect(),
        )
    }

    /// Write the tier-1 records of a mutation's live calls (README 7.5.3 step 7), and, once they
    /// are written, the mutant ends records `ends` ([`crate::mutant_ends`]) of the programs those
    /// records name, so every ends record has an outcome record beside it; a failed write is the
    /// row's `cache_error`.
    fn write_records(
        &mut self,
        identity: Option<Sha256Digest>,
        mutation: &Mutation,
        row: &mut Map<String, Value>,
        records: &[(String, OutcomeRecord)],
        ends: &[(String, MutantEnds)],
        witness: Option<&EditWitness>,
    ) {
        let (Some(store), Some(identity)) = (&self.tier1, identity) else {
            return;
        };
        if records.is_empty() {
            return;
        }
        let witness = witness.map_or(Value::Null, EditWitness::value);
        let stored = match store.write_with(
            &self.store,
            identity,
            &crate::outcomes::Written {
                mutation_id: &mutation.id,
                removed_claims: &row["removed_claims"],
                witness: &witness,
                records,
            },
        ) {
            Ok(written) => {
                self.stats.records_written += written.count;
                written.stored
            }
            Err(e) => {
                row.insert(
                    "cache_error".into(),
                    json!(format!("cannot write the outcome records: {e}")),
                );
                return;
            }
        };
        let Some(end_store) = &self.ends else {
            return;
        };
        // The ends of a record the file now holds and that serves regardless of a stop set: a
        // record made under a narrower set (step 4b) reached ends that depend on the set, which
        // the ends store's key does not name, and a program never reads them under that set.
        let ends = ends
            .iter()
            .filter(|(program, _)| {
                stored.contains(program)
                    && records
                        .iter()
                        .any(|(recorded, record)| recorded == program && record.stops.is_none())
            })
            .cloned()
            .collect::<Vec<_>>();
        if !ends.is_empty()
            && let Err(e) = end_store.write(&self.store, identity, &mutation.id, &ends)
        {
            row.insert(
                "cache_error".into(),
                json!(format!("cannot write the mutant ends records: {e}")),
            );
        }
    }

    /// The tier-1 records a live call gives (README 7.5.3 step 7): one per test whose outcome
    /// is cacheable ([`cacheable`]: `killed`, `agree`, or an `unknown` of a judged run), none when
    /// the call's plan carries a mutant-scope failure. A `killed` record carries the test's kill
    /// evidence from `differences` (CF-16), an `unknown` record its executed entry's cause from
    /// `causes` (CF-33d, [`entry_causes`]; none without one) and whether that cause is an open
    /// application of an edited function from `opens` ([`entry_opens`]), and every record the
    /// run's undecided-answer counts.
    fn live_records(
        &self,
        run: &MutantRun,
        differences: &BTreeMap<String, Value>,
        causes: &BTreeMap<String, String>,
        opens: &BTreeMap<String, Undecided>,
    ) -> Vec<(String, OutcomeRecord)> {
        if run.plan.mutant_failure.is_some() {
            return Vec::new();
        }
        run.plan
            .tests
            .iter()
            .filter_map(|test| {
                let notes = run
                    .evidence
                    .iter()
                    .find(|evidence| evidence.test_id == test.test_id)
                    .map(|evidence| &evidence.notes);
                let (outcome, slots) = cacheable(&test.run, notes)?;
                let polls = RunPolls::of(notes?)?;
                let c = self.position(&test.test_id)?;
                let candidate = &self.candidates[c];
                let extent = record_extent(notes?, self.stops_of(c))?;
                let cause = match outcome {
                    CachedOutcome::Unknown => Some(causes.get(&test.test_id)?.clone()),
                    CachedOutcome::Killed | CachedOutcome::Agree => None,
                };
                Some((
                    candidate.digest.to_string(),
                    OutcomeRecord {
                        program_id: candidate.id.to_owned(),
                        // Equal to the live baseline row's digest: the drift check passed.
                        baseline_run_sha256: candidate.run_sha256?.to_owned(),
                        outcome,
                        slots: slots.to_vec(),
                        mutant_run_sha256: mutant_run_sha256(run, &test.test_id)?,
                        difference: match outcome {
                            CachedOutcome::Killed => differences
                                .get(&test.test_id)
                                .cloned()
                                .unwrap_or(Value::Null),
                            CachedOutcome::Agree | CachedOutcome::Unknown => Value::Null,
                        },
                        open_application: outcome == CachedOutcome::Unknown
                            && opens.get(&test.test_id) == Some(&Undecided::Open),
                        cause,
                        smt_unknowns: notes.map_or(0, |notes| count(notes.smt_unknowns)),
                        decider_smt_unknowns: notes
                            .map_or(0, |notes| count(notes.decider_smt_unknowns)),
                        allowance_bytes: Some(
                            k_rust::k_rust_backend::allowance::Allowance::of_process().bytes(),
                        ),
                        observation: notes
                            .and_then(observation_verdict)
                            .map_or(Value::Null, observation_slot),
                        polls,
                        extent: extent.extent,
                        request: extent.request,
                        stops: extent.stops,
                    },
                ))
            })
            .collect()
    }

    /// The mutant ends records a live call gives ([`crate::mutant_ends`]): one per test whose run
    /// [`MutantEnds::of`] admits, by program digest, none when the call's plan carries a
    /// mutant-scope failure. [`Search::write_records`] writes those whose program also has a
    /// tier-1 record ([`Search::live_records`]).
    fn live_ends(&self, run: &MutantRun) -> Vec<(String, MutantEnds)> {
        if self.ends.is_none() || run.plan.mutant_failure.is_some() {
            return Vec::new();
        }
        run.plan
            .tests
            .iter()
            .filter_map(|test| {
                let evidence = run
                    .evidence
                    .iter()
                    .find(|evidence| evidence.test_id == test.test_id)?;
                let candidate = &self.candidates[self.position(&test.test_id)?];
                Some((
                    candidate.digest.to_string(),
                    MutantEnds::of_request(candidate.id, &test.run, evidence)?,
                ))
            })
            .collect()
    }

    /// The kill search for one mutation: its row of the run document, and whether it ended in
    /// a corpus error (the run then stops, and nothing is written to tier 1 for it).
    /// The mutants [`Search::search_one`] would compile for `resolution` given the stores now
    /// (re-pin L1-3, for compiling ahead): none when the mutation resolves to no generation, no
    /// program is in O, or tier 1 decides it with no call (a valid killed record, or a valid
    /// record for every program of O); otherwise each candidate's patch and its withdrawing
    /// patch ([`kink_campaign::mutant_compiles`]). Under [`ScheduleMode::Full`] a valid killed
    /// record does not decide ([`tier1_decides`]). A guess that differs from what the search then
    /// does costs a compile, never a row.
    fn live_compiles(
        &self,
        mutation: &Mutation,
        resolution: &Result<ResolvedMutation, InvalidMutation>,
    ) -> Vec<Patch> {
        let Ok(resolved) = resolution else {
            return Vec::new();
        };
        let baseline = self.spec.validator.baseline();
        // An unkillable mutation compiles nothing (kink27 R5-WEAKENING).
        if self.support.weakening(baseline, &resolved.patch).is_some() {
            return Vec::new();
        }
        let Ok(generation) = resolved.generation(baseline) else {
            return Vec::new();
        };
        let order = self.program_order();
        if order.is_empty() || self.gated() {
            return Vec::new();
        }
        if self.mode == RunMode::Search {
            let identity = crate::digest::resolved_identity(&self.spec.loaded.baseline, resolved);
            let (records, stored) = self.valid_records(identity, &order, &mut Map::new());
            if self
                .tier1(&mutation.id, &order, &records, stored.as_ref())
                .decides()
            {
                return Vec::new();
            }
        }
        generation
            .candidates()
            .iter()
            .flat_map(|candidate| {
                kink_campaign::mutant_compiles(baseline, &self.support, &candidate.patch)
            })
            .collect()
    }

    fn search_one(
        &mut self,
        mutation: &Mutation,
        resolution: &Result<ResolvedMutation, InvalidMutation>,
    ) -> (Value, bool) {
        let mut row = Map::new();
        row.insert("id".into(), json!(mutation.id));
        // The row's `note` is the mutation's misunderstanding (its key keeps the run schema).
        row.insert("note".into(), json!(mutation.misunderstanding));
        row.insert(
            "expect".into(),
            mutation
                .expect
                .as_ref()
                .map_or(Value::Null, Expected::value),
        );
        let resolved = match resolution {
            Ok(resolved) => resolved,
            Err(e) => return (invalid(row, e.clone(), Value::Null), false),
        };
        let digest = resolved.digest;
        row.insert("digest".into(), json!(digest.to_string()));
        // The survivor report's rule texts (README 5.7); a killed mutation drops them below.
        row.insert("rules".into(), rules_value(&resolved.rules));
        // The one judgement: a mutation whose mutant may parse a case otherwise (it edits the
        // grammar or a macro rule) has its cases parsed again; any other mutant's input pipeline
        // is the specification's, so every case parses alike and its reparse is skipped.
        if resolved.reparses() {
            return self.search_grammar(mutation, row, resolved);
        }
        // The generation must derive from the validator's own baseline (the runner refuses any
        // other); the patch is pinned, so it applies to it as to the loaded baseline.
        let generation = match resolved.generation(self.spec.validator.baseline()) {
            Ok(generation) => generation,
            Err(e) => return (invalid(row, e, json!(digest.to_string())), false),
        };
        let facts = self.facts(resolved, &generation);
        self.search_facts(mutation, row, &facts, Some(&generation))
            .expect("a live resolution's search always gives a row")
    }

    /// The search of a mutation that edits the grammar ([`crate::reparse`]), the one judgement of
    /// every mutant with its reparse made (a rule mutant's is skipped: every case of it parses
    /// alike, so its row is [`Search::search_facts`]'s, [`Search::search_one`]). Every case is
    /// assembled again under the mutant's grammar, built once for the mutation from the mutant's
    /// definition, and judged from both sides' outcomes before anything runs. A kill the cases
    /// decide, or a case they leave undecided, gives the row with no call, and so does a row
    /// every program of O of which both sides reject (`survived`). Otherwise every case agrees
    /// or is run: the mutant's runs of O are its runs of the baseline's test cases, each case
    /// parsed to another term run from that term on the mutant's side ([`Search::starts`]), each
    /// program both sides reject left out ([`Search::excluded`]), and the search of a rule
    /// mutant over them decides ([`Search::search_facts`] with the grammar generation,
    /// [`ResolvedMutation::grammar_generation`]), read for a grammar mutant
    /// ([`crate::reparse::read_call`]: a kill is `parses-differently` or `runs-differently`)
    /// whichever path, a call or tier 1, gave its status. The stated cases the mutant's grammar
    /// parses are run on the mutant alone where O kills nothing ([`Self::with_alone`]), and first
    /// where the lock records one of them as the killer.
    ///
    /// `run`'s search judges one in search mode and under `--verify` (whose calls take the same
    /// starts), under either schedule, in a flow with or without `[[projection]]` (R3), and so
    /// does a cell asked alone ([`Search::within_case`]: its cases are that one case's). Under
    /// `Full` the row's status, killer and reason are the first-kill row's, so both write one
    /// lock, and every case has its cell ([`Self::full_decided_grammar_row`],
    /// [`full_grammar_cells`]). In a flow that declares `[[projection]]`, nothing judged under a
    /// projection moves the row; each listed projection is judged over the cases its domain holds
    /// by the row's rule ([`GrammarJudge`], [`Self::judge_grammar_projections`]).
    fn search_grammar(
        &mut self,
        mutation: &Mutation,
        row: Map<String, Value>,
        resolved: &ResolvedMutation,
    ) -> (Value, bool) {
        let (mut value, error) = self.search_grammar_judged(mutation, row, resolved);
        self.grammar = None;
        self.starts.clear();
        self.excluded.clear();
        ensure_directions(&mut value);
        (value, error)
    }

    /// [`Self::search_grammar`] with [`Search::grammar`] set once the cases are parsed again.
    fn search_grammar_judged(
        &mut self,
        mutation: &Mutation,
        mut row: Map<String, Value>,
        resolved: &ResolvedMutation,
    ) -> (Value, bool) {
        let digest = json!(resolved.digest.to_string());
        let judged = matches!(self.mode, RunMode::Search | RunMode::Verify);
        if !judged && let Some(refusal) = resolved.run_refusal() {
            return (invalid(row, refusal, digest), false);
        }
        let baseline = self.spec.validator.baseline();
        let syntax_module = self.spec.loaded.syntax_module().to_string();
        let generation = match resolved.grammar_generation(baseline, &syntax_module) {
            Ok(generation) => generation,
            Err(e) => return (invalid(row, e, digest), false),
        };
        // The mutant's input grammar, built once for the mutation, apart from the specification's.
        let built = kink_patch::apply(baseline, &resolved.patch)
            .map_err(|e| (InvalidReason::PatchRejected, e.to_string()))
            .and_then(|mutant| {
                let grammar = self
                    .inputs
                    .mutant_grammar(mutant.definition())
                    .map_err(|refusal| (InvalidReason::NoProgramParser, refusal.detail))?;
                Ok((mutant, grammar))
            });
        let (mutant, grammar) = match built {
            Ok(built) => built,
            Err((reason, detail)) => {
                let refusal = InvalidMutation {
                    edit: None,
                    reason,
                    detail,
                };
                return (invalid(row, refusal, digest), false);
            }
        };
        let order = self.program_order();
        let cases = match self.grammar_cases(mutant.definition(), &grammar, &order) {
            Ok(cases) => cases,
            Err(error) => return self.corpus_error(row, error, &Calls::default(), Vec::new()),
        };
        row.insert(
            "grammar".into(),
            json!(cases.iter().map(reparse::Case::value).collect::<Vec<_>>()),
        );
        row.insert("direction".into(), Value::Null);
        let facts = self.facts(resolved, &generation);
        let identity = facts.identity;
        // An empty O, and a baseline whose findings leave no end data, are the search's to report
        // (`no-comparable-program`, `baseline-findings`), as for a rule mutation. A cell of a
        // stated program has an empty O and is judged by its run alone, under the corpus's floor
        // of polls ([`Search::floor`], which no cell changes). A cell names no recorded killer:
        // its one case is the only one it judges.
        let open = (order.is_empty() && self.within_case.is_none()) || self.gated();
        let recorded = if self.within_case.is_some() {
            None
        } else {
            self.recorded.get(&mutation.id).cloned()
        };
        // The stated cases' runs alone: made once per mutation, read after O is decided.
        let mut alone = Alone {
            cases: cases.clone(),
            ..Alone::default()
        };
        // Each listed projection's O part its cases decide (R3).
        if self.projected.is_some() {
            let pre = self.grammar_pre(&cases, &mutation.id);
            self.grammar = Some(GrammarJudge {
                pre,
                ..GrammarJudge::default()
            });
        }
        // An application of a production the mutant does not declare where it is applied (a
        // deleted production a rule still applies) is refused by compilation; it is refused here,
        // before anything compiles the mutant (the decided row's validation, the call over O, the
        // runs alone), with the applications named.
        let dangling = mutant.dangling_applications();
        if !dangling.is_empty() {
            let value = self.dangling_grammar_row(row, facts, &dangling, &order);
            self.set_mutation_level();
            return self.with_alone(value, &generation, &mut alone, open);
        }
        // A recorded killer that is a stated case the mutant parses is the killer while it
        // kills, whatever O gives: it runs first.
        if !open
            && cases
                .iter()
                .any(|case| reparse::pending(case) && Some(&case.program) == recorded.as_ref())
        {
            if let Err(error) = self.run_alone(&generation, &mut alone) {
                return self.corpus_error(row, error, &Calls::default(), Vec::new());
            }
            alone.for_row = true;
            if let Some(killer) = alone.cases.iter().find(|case| {
                Some(&case.program) == recorded.as_ref()
                    && matches!(case.verdict, reparse::Verdict::Killed(_))
            }) {
                let decision = reparse::Decision::Killed(killer);
                // Under `Full`, every program of O both grammars parse is a cell, run though the
                // recorded stated killer decides the status.
                if self.schedule == ScheduleMode::Full
                    && cases
                        .iter()
                        .any(|case| !case.stated && case.verdict == reparse::Verdict::Run)
                {
                    let mut stated = alone.clone();
                    return self.full_decided_grammar_row(
                        mutation,
                        row,
                        &decision,
                        facts,
                        resolved,
                        (&generation, &cases, &order),
                        &mut stated,
                    );
                }
                let mut value = self.decided_grammar_row(row, &decision, facts, resolved, &order);
                if self.project_decided(&mut value, mutation, &generation, &cases, &order, identity)
                {
                    return (value, true);
                }
                return self.with_alone(value, &generation, &mut alone, false);
            }
        }
        let decision = if open {
            reparse::Decision::Call
        } else {
            reparse::decide(&cases, recorded.as_deref())
        };
        if decision == reparse::Decision::Call {
            let rules = row["rules"].clone();
            // Each program of O parsed to another term runs its mutant side from that term; the
            // baseline side, its record and the drift check stay the baseline's test case's. Each
            // program of O both sides reject agrees with no run: the mutant's pipeline never runs
            // it, so the call's O leaves it out.
            self.set_grammar_inputs(&cases, &order);
            let searched = self.search_facts(mutation, row, &facts, Some(&generation));
            self.starts.clear();
            self.excluded.clear();
            let (mut value, error) =
                searched.expect("a live resolution's search always gives a row");
            if let Some(row) = value.as_object_mut() {
                reparse::read_call(row, &rules, &cases);
            }
            if error {
                return (value, error);
            }
            return self.with_alone(value, &generation, &mut alone, open);
        }
        // Under `Full`, every program of O both grammars parse is a cell, run though the cases
        // decide the status.
        if self.schedule == ScheduleMode::Full
            && cases
                .iter()
                .any(|case| !case.stated && case.verdict == reparse::Verdict::Run)
        {
            return self.full_decided_grammar_row(
                mutation,
                row,
                &decision,
                facts,
                resolved,
                (&generation, &cases, &order),
                &mut alone,
            );
        }
        let mut value = self.decided_grammar_row(row, &decision, facts, resolved, &order);
        if self.project_decided(&mut value, mutation, &generation, &cases, &order, identity) {
            return (value, true);
        }
        self.with_alone(value, &generation, &mut alone, open)
    }

    /// Sets the starts and the programs left out of a grammar mutation's calls from its `cases`
    /// (O's, in `order`, then the stated ones): each program of O parsed to another configuration
    /// runs its mutant side from it ([`Search::starts`]); each program of O not left to a run is
    /// left out ([`Search::excluded`]): one both sides reject agrees with no run, since the
    /// mutant's pipeline never runs it, and one the reparse decides otherwise (the mutant rejects
    /// it, or its parse is undecided) has no configuration of the mutant to run.
    fn set_grammar_inputs(&mut self, cases: &[reparse::Case], order: &[usize]) {
        self.starts = cases
            .iter()
            .filter(|case| !case.stated)
            .filter_map(|case| Some((case.program.clone(), case.start.clone()?)))
            .collect();
        self.excluded = order
            .iter()
            .zip(cases)
            .filter(|(_, case)| reparse::not_run(case))
            .map(|(c, _)| *c)
            .collect();
    }

    /// Whether `projection`'s domain holds the program `program` (an id of the manifest): a
    /// membership of a behavioral domain that is not decided is not held (`crate::domain`).
    fn holds(&self, projection: &ProjectionSection, program: &str) -> bool {
        self.manifest
            .programs
            .iter()
            .find(|entry| entry.id == program)
            .is_some_and(|entry| projection.holds(entry))
    }

    /// The met stated rejections an `accepts` projection judges beside O: each program whose
    /// entry states it is rejected before it runs (`expect = { rejected = "parse" | "input" }`)
    /// and whose baseline admission rejected it there (class `rejected`), in this search's cell
    /// ([`Search::within_case`]). Both sides reject such a program at the same stage, an
    /// agreement under `accepts`, with no run, wherever the mutant's edit reads nothing that
    /// stage reads: a rule mutant's grammar and inputs are the specification's, so neither stage
    /// reads its edit; the input stage decodes a program's inputs before any parse and reads no
    /// grammar, so a grammar mutant (`grammar`) rejects an `input` rejection as the
    /// specification does. A grammar mutant may parse a `parse` rejection, which its reparse and
    /// its run alone judge instead ([`Self::judge_grammar_projections`]), so it holds none of
    /// those. An end projection compares ends, which such a program does not have, so it judges
    /// none of them.
    fn stated_agreements(&self, projection: &ProjectionSection, grammar: bool) -> StatedAgreements {
        let mut stated = StatedAgreements::default();
        for (index, program) in self.manifest.programs.iter().enumerate() {
            if program.rejected.is_none()
                || (grammar && program.rejected != Some(RejectedStage::Input))
                || self.rows[index].row["class"] != ResultClass::Rejected.as_str()
                || self
                    .within_case
                    .as_ref()
                    .is_some_and(|within| *within != program.id)
            {
                continue;
            }
            match projection.membership(program) {
                membership if membership.is_undecided() => stated.undecided = true,
                _ if projection.holds(program) => stated.held = true,
                _ => {}
            }
        }
        stated
    }

    /// Whether `projection`'s behavioral domain leaves the membership of the program `program` (an
    /// id of the manifest) undecided (`crate::domain`): it is then not held ([`Self::holds`]).
    fn membership_undecided(&self, projection: &ProjectionSection, program: &str) -> bool {
        self.manifest
            .programs
            .iter()
            .find(|entry| entry.id == program)
            .is_some_and(|entry| projection.membership(entry).is_undecided())
    }

    /// Notes that the grammar row's status is one no program decides: every listed projection
    /// has the row's final status ([`Self::judge_grammar_projections`]).
    fn set_mutation_level(&mut self) {
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.mutation_level = true;
        }
    }

    /// Each listed projection's O part of the grammar mutation `id` where the reparse of the cases
    /// its domain holds (`cases`, the row's, before any run alone) decides it, by the row's rule
    /// ([`reparse::decide`] with the projection's recorded killer, decision U2): a reparse kill
    /// (`killed`, with its direction), an undecided case (`unknown`), every program of O of its
    /// domain rejected by both sides, or none in it (`survived`, its stated cases folded after: a
    /// verdict of acceptance holds under every projection whose domain holds the case), a domain
    /// holding no case (`error`, `no-comparable-program`, as a rule row has under it); `None`
    /// where the programs of its domain both grammars parse decide (the search under the
    /// projections) and for a projection not judged per program.
    fn grammar_pre(
        &self,
        cases: &[reparse::Case],
        id: &str,
    ) -> Vec<Option<(ProjectionStatus, Option<reparse::Direction>)>> {
        let Some(projected) = &self.projected else {
            return Vec::new();
        };
        projected
            .listed
            .iter()
            .map(|(projection, judge)| {
                if !per_program(projection, judge) {
                    return None;
                }
                let status =
                    |status: &str, killer: Option<&str>, reason: Option<&str>| ProjectionStatus {
                        name: projection.name.clone(),
                        status: status.to_owned(),
                        killer: killer.map(str::to_owned),
                        reason: reason.map(str::to_owned),
                    };
                let held = cases
                    .iter()
                    .filter(|case| self.holds(projection, &case.program))
                    .cloned()
                    .collect::<Vec<_>>();
                // A domain holding no case has nothing to judge, as a rule row's empty domain, but
                // for an `accepts` projection's met `input` rejections, agreements of the grammar
                // mutant (`Self::stated_agreements`); one holding stated cases alone is judged on
                // them (its O part kills nothing).
                if held.is_empty() {
                    let empty = status("error", None, Some("no-comparable-program"));
                    let stated = matches!(judge, Judge::Accepts)
                        .then(|| self.stated_agreements(projection, true))
                        .unwrap_or_default();
                    return Some((
                        undecided_domain(with_agreements(empty, stated.held), stated.undecided),
                        None,
                    ));
                }
                let recorded = projected
                    .recorded
                    .get(id)
                    .and_then(|killers| killers.get(&projection.name))
                    .map(String::as_str);
                match reparse::decide(&held, recorded) {
                    reparse::Decision::Killed(case) => match case.verdict {
                        reparse::Verdict::Killed(direction) => {
                            Some((status("killed", Some(&case.program), None), Some(direction)))
                        }
                        _ => unreachable!("a killing case has a killed verdict"),
                    },
                    reparse::Decision::Unknown(case) => match case.verdict {
                        reparse::Verdict::Unknown(reason) => Some((
                            status("unknown", None, Some(case_reason(judge, case, reason))),
                            None,
                        )),
                        _ => unreachable!("an undecided case has an unknown verdict"),
                    },
                    reparse::Decision::Agree => Some((status("survived", None, None), None)),
                    reparse::Decision::Call => None,
                }
            })
            .collect()
    }

    /// The judgement under the listed projections of a grammar row its cases decide with no
    /// program executed (`value`, R3): each projection whose O part its cases leave to runs is
    /// judged by the search under the projections over the programs of its domain both grammars
    /// parse, from the valid outcome records of the mutation's identity `identity` and calls of
    /// `generation` (each program parsed apart run from the mutant's configuration). A row whose
    /// status no program decides (`not-admitted`) has it under every projection. Returns whether a
    /// call of the projections' search met a corpus error, as [`Search::project_row`] does.
    fn project_decided(
        &mut self,
        value: &mut Value,
        mutation: &Mutation,
        generation: &CandidateGeneration<'_>,
        cases: &[reparse::Case],
        order: &[usize],
        identity: Option<Sha256Digest>,
    ) -> bool {
        if self.projected.is_none() {
            return false;
        }
        if !matches!(
            value["status"].as_str(),
            Some("killed" | "survived" | "unknown")
        ) {
            self.set_mutation_level();
            return false;
        }
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.cases_decided = true;
        }
        self.set_grammar_inputs(cases, order);
        let runs = self.program_order();
        let (records, stored) = self.valid_records(identity, &runs, &mut Map::new());
        let search = stored.map(|witness| self.search_order(&runs, &witness));
        let error = self.project_row(
            value,
            mutation,
            Some(generation),
            &ProjectionInput {
                order: &runs,
                search,
                identity,
                records: &records,
                executed: &[],
                scope_failure: None,
            },
        );
        self.starts.clear();
        self.excluded.clear();
        error
    }

    /// The full row (`run --full`) of a grammar mutation whose cases decide its status (R3): the
    /// status, killer and reason of the first-kill row ([`Self::decided_grammar_row`]), so both
    /// write one lock, with the cells of every program of O both grammars parse from the search
    /// under `Full` ([`Search::search_facts`], each program parsed apart run from the mutant's
    /// configuration): its `executed`, `calls`, witnesses and, in a flow that declares
    /// `[[projection]]`, the judgement under each listed projection. A mutant that does not
    /// compile has no cell. `inputs` is the grammar generation, the cases and O.
    #[allow(clippy::too_many_arguments)]
    fn full_decided_grammar_row(
        &mut self,
        mutation: &Mutation,
        row: Map<String, Value>,
        decision: &reparse::Decision<'_>,
        facts: Facts,
        resolved: &ResolvedMutation,
        (generation, cases, order): (&CandidateGeneration<'_>, &[reparse::Case], &[usize]),
        alone: &mut Alone,
    ) -> (Value, bool) {
        let mut value =
            self.decided_grammar_row(row.clone(), decision, facts.clone(), resolved, order);
        if !matches!(
            value["status"].as_str(),
            Some("killed" | "survived" | "unknown")
        ) {
            self.set_mutation_level();
            return self.with_alone(value, generation, alone, false);
        }
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.cases_decided = true;
        }
        self.set_grammar_inputs(cases, order);
        let searched = self.search_facts(mutation, row, &facts, Some(generation));
        self.starts.clear();
        self.excluded.clear();
        let (cells, error) = searched.expect("a live resolution's search always gives a row");
        if error {
            return (cells, true);
        }
        for key in [
            "executed",
            "calls",
            "call_wall_ms",
            "witnesses",
            "witnesses_global",
            "projections",
            "projection_search",
        ] {
            if let Some(member) = cells.get(key) {
                value[key] = member.clone();
            }
        }
        self.with_alone(value, generation, alone, false)
    }

    /// `value`, a grammar row whose O is decided, with its stated cases' runs alone
    /// ([`reparse::fold_alone`]): they are run here (once per mutation, [`Self::run_alone`]) where
    /// some stated case is left to them and O kills nothing (a `survived`, `unknown` or `timeout`
    /// row), under `Full` (each is a cell), or where a listed projection needs them
    /// ([`Self::projections_need_alone`]), unless `open` (an empty O, or a baseline with unassumed
    /// findings, whose rows are the search's). A run alone made only for the projections is the
    /// row's `projection_search`'s, never the row's. A corpus error of a run alone the row needs
    /// makes the row `error` and is the row's corpus error (the second member, as
    /// [`Self::corpus_error`] gives it: the run stops after it); of one only the projections need,
    /// it is the row's `projection_search.error`, the row keeping its status. Then each listed
    /// projection is judged ([`Self::judge_grammar_projections`]) and a full row gets its
    /// `killed_by` ([`full_grammar_cells`]).
    fn with_alone(
        &mut self,
        mut value: Value,
        generation: &CandidateGeneration<'_>,
        alone: &mut Alone,
        open: bool,
    ) -> (Value, bool) {
        self.grammar_failures(&mut value, &alone.cases);
        let undecided = matches!(
            value["status"].as_str(),
            Some("survived" | "unknown" | "timeout")
        );
        let full = self.schedule == ScheduleMode::Full;
        let for_row = undecided || full;
        if !open
            && !alone.ran
            && (for_row || self.projections_need_alone(&value, &alone.cases))
            && alone.cases.iter().any(reparse::pending)
        {
            alone.for_row = for_row;
            if let Err(error) = self.run_alone(generation, alone) {
                if !for_row {
                    let search = value
                        .as_object_mut()
                        .expect("a row is an object")
                        .entry("projection_search")
                        .or_insert_with(
                            || json!({"calls": [], "call_wall_ms": [], "executed": []}),
                        );
                    search["error"] = json!({"reason": error.reason, "detail": error.detail});
                    return (value, true);
                }
                value["status"] = json!("error");
                value["reason"] = json!(error.reason);
                value["detail"] = json!(error.detail);
                value["action"] = json!(action("error", Some(&error.reason)));
                // Its projections were judged with the row's search: an `error` has that status
                // under every projection.
                projected::restate(&mut value);
                return (value, true);
            }
        }
        let (executed, calls) = if alone.for_row {
            (alone.executed.clone(), alone.calls.clone())
        } else {
            (Vec::new(), Vec::new())
        };
        if let Some(row) = value.as_object_mut() {
            reparse::fold_alone(row, &alone.cases, &executed, &calls);
        }
        if !alone.for_row && !alone.executed.is_empty() {
            let search = value
                .as_object_mut()
                .expect("a row is an object")
                .entry("projection_search")
                .or_insert_with(|| json!({"calls": [], "call_wall_ms": [], "executed": []}));
            for (key, values) in [
                ("executed", alone.executed.clone()),
                (
                    "calls",
                    alone.calls.iter().map(|(call, _)| call.clone()).collect(),
                ),
                (
                    "call_wall_ms",
                    alone.calls.iter().map(|(_, wall)| wall.clone()).collect(),
                ),
            ] {
                if let Some(Value::Array(entries)) = search.get_mut(key) {
                    entries.extend(values);
                }
            }
        }
        self.judge_grammar_projections(&mut value, &alone.cases);
        if full {
            full_grammar_cells(&mut value, &alone.cases);
        }
        (value, false)
    }

    /// Whether some listed projection of the grammar row `value` needs the runs alone of its
    /// stated cases (R3): a projection judged per program whose O part kills nothing (`survived`,
    /// `unknown` or `timeout`) and whose domain holds a stated case left to its run alone, or whose
    /// recorded killer is such a case. A row whose status no program decides needs none.
    fn projections_need_alone(&self, value: &Value, cases: &[reparse::Case]) -> bool {
        let (Some(projected), Some(grammar)) = (&self.projected, &self.grammar) else {
            return false;
        };
        if grammar.mutation_level {
            return false;
        }
        let recorded = projected
            .recorded
            .get(value["id"].as_str().unwrap_or_default());
        projected
            .listed
            .iter()
            .enumerate()
            .any(|(index, (projection, judge))| {
                if !per_program(projection, judge) {
                    return false;
                }
                let killer = recorded.and_then(|killers| killers.get(&projection.name));
                let open = matches!(
                    value["projections"][index]["status"].as_str(),
                    Some("survived" | "unknown" | "timeout")
                );
                cases
                    .iter()
                    .filter(|case| reparse::pending(case) && self.holds(projection, &case.program))
                    .any(|case| open || Some(&case.program) == killer)
            })
    }

    /// The grammar row `value`'s projections whose search a mutant-scope failure stopped
    /// ([`GrammarJudge::failure`]; `undecided` and not decided by the reparse) with the status
    /// that failure gives the programs of its domain ([`Self::failure_status`]).
    fn grammar_failures(&self, value: &mut Value, cases: &[reparse::Case]) {
        let (Some(projected), Some(grammar)) = (&self.projected, &self.grammar) else {
            return;
        };
        let Some(failure) = grammar.failure else {
            return;
        };
        let Some(entries) = value.get_mut("projections").and_then(Value::as_array_mut) else {
            return;
        };
        for (index, (projection, judge)) in projected.listed.iter().enumerate() {
            if !per_program(projection, judge) || grammar.pre(index).is_some() {
                continue;
            }
            if let Some(entry) = entries
                .get_mut(index)
                .filter(|entry| entry["status"] == projected::UNDECIDED)
            {
                *entry = self.failure_status(projection, failure, cases).value();
            }
        }
    }

    /// The status of `projection` of a grammar mutant that a mutant-scope failure (`failure`)
    /// stops before any run: as a grammar row's call gives it ([`reparse::read_call`]), its
    /// compilation to the baseline's definition `survived` (`same-parse-equivalent-compilation`)
    /// where the programs of the projection's domain both grammars parse parse alike and `unknown`
    /// (`grammar-run-not-supported`) where one is parsed apart, any other failure the status the
    /// fold gives it, with its name as the reason.
    fn failure_status(
        &self,
        projection: &ProjectionSection,
        failure: MutantScopeFailure,
        cases: &[reparse::Case],
    ) -> ProjectionStatus {
        let status = |status: &str, reason: &str| ProjectionStatus {
            name: projection.name.clone(),
            status: status.to_owned(),
            killer: None,
            reason: Some(reason.to_owned()),
        };
        if failure == MutantScopeFailure::EquivalentCompilation {
            let apart = cases.iter().any(|case| {
                !case.stated
                    && case.start.is_some()
                    && (self.holds(projection, &case.program)
                        || self.membership_undecided(projection, &case.program))
            });
            return if apart {
                status("unknown", reparse::RUN_NOT_SUPPORTED)
            } else {
                status("survived", reparse::SAME_PARSE_EQUIVALENT)
            };
        }
        let plan = MutantPlan {
            selection: None,
            mutant_id: MutantId(0),
            tests: Vec::new(),
            mutant_failure: Some(failure),
            claims: Withdrawal::default(),
            inconsistent_pairs: Vec::new(),
        };
        let name = self
            .assemble(&[], Some((&[], &plan)))
            .map_or("error", |report| status_name(report.status));
        status(name, &kebab(&format!("{failure:?}")))
    }

    /// Each listed projection's entry of the grammar row `value` once its O part and its stated
    /// cases (`cases`, after their runs alone) are judged (R3; README, "Grammar edits"), each with
    /// its `direction`:
    ///
    /// - a row whose status no program decides, and a projection judged as the run's own with no
    ///   `domain`, have the row's final status, killer, reason and direction;
    /// - a projection `run` does not judge keeps its `unknown`;
    /// - a projection judged per program has its O part (decided by its cases, or by the search
    ///   under the projections, a kill's direction then `parses-differently` or
    ///   `runs-differently` by the killer's parse), then its stated cases as the row's
    ///   ([`reparse::fold_alone`]): its recorded killer that is a stated case of its domain the
    ///   mutant's run alone accepts kills, whatever O gives; where its O part kills nothing, the
    ///   first stated case of its domain that kills does (`mutant-accepts`), and a survivor some
    ///   stated case of its domain leaves undecided is `unknown`.
    fn judge_grammar_projections(&self, value: &mut Value, cases: &[reparse::Case]) {
        let (Some(projected), Some(grammar)) = (&self.projected, &self.grammar) else {
            return;
        };
        let mutation_level = grammar.mutation_level
            || !matches!(
                value["status"].as_str(),
                Some("killed" | "survived" | "unknown" | "timeout")
            );
        let recorded = projected
            .recorded
            .get(value["id"].as_str().unwrap_or_default());
        let own = |name: &str| {
            let mut entry = ProjectionStatus::of_row(name, value).value();
            entry["direction"] = value["direction"].clone();
            entry
        };
        let entries = projected
            .listed
            .iter()
            .enumerate()
            .map(|(index, (projection, judge))| {
                let mut entry = value["projections"][index].clone();
                if mutation_level
                    || (matches!(judge, Judge::Run) && projection.domain.is_none())
                    || !entry.is_object()
                {
                    return own(&projection.name);
                }
                if matches!(judge, Judge::Unobservable(_)) {
                    entry["direction"] = Value::Null;
                    return entry;
                }
                let direction = (entry["status"] == "killed")
                    .then(|| match grammar.pre(index) {
                        Some((_, direction)) => *direction,
                        None => killer_direction(cases, entry["killer"].as_str()),
                    })
                    .flatten();
                entry["direction"] = json!(direction.map(reparse::Direction::as_str));
                let stated = cases
                    .iter()
                    .filter(|case| case.stated && self.holds(projection, &case.program))
                    .collect::<Vec<_>>();
                let kills =
                    |case: &&&reparse::Case| matches!(case.verdict, reparse::Verdict::Killed(_));
                let killer = recorded.and_then(|killers| killers.get(&projection.name));
                let open = matches!(
                    entry["status"].as_str(),
                    Some("survived" | "unknown" | "timeout")
                );
                let first = stated
                    .iter()
                    .find(|case| Some(&case.program) == killer && kills(case))
                    .or_else(|| stated.iter().find(kills).filter(|_| open));
                if let Some(case) = first {
                    entry["status"] = json!("killed");
                    entry["killer"] = json!(case.program);
                    entry["reason"] = Value::Null;
                    entry["direction"] = json!(reparse::Direction::MutantAccepts.as_str());
                } else if entry["status"] == "survived"
                    && let Some(case) = stated.iter().find(|case| {
                        matches!(
                            case.verdict,
                            reparse::Verdict::Unknown(_) | reparse::Verdict::Run
                        )
                    })
                {
                    let reason = match case.verdict {
                        reparse::Verdict::Unknown(reason) => case_reason(judge, case, reason),
                        _ => reparse::MUTANT_ACCEPTANCE_NOT_DECIDED,
                    };
                    entry["status"] = json!("unknown");
                    entry["reason"] = json!(reason);
                }
                // A case the projection may hold, whose membership of its behavioral domain is
                // not decided, judges nothing under it, as for a rule row (`undecided_domain`).
                if cases
                    .iter()
                    .any(|case| self.membership_undecided(projection, &case.program))
                {
                    let status = undecided_domain(
                        ProjectionStatus {
                            name: projection.name.clone(),
                            status: entry["status"].as_str().unwrap_or_default().to_owned(),
                            killer: entry["killer"].as_str().map(str::to_owned),
                            reason: entry["reason"].as_str().map(str::to_owned),
                        },
                        true,
                    );
                    entry["status"] = json!(status.status);
                    entry["reason"] = json!(status.reason);
                }
                entry
            })
            .collect::<Vec<_>>();
        value["projections"] = Value::Array(entries);
    }

    /// The mutant of `generation` run alone on every stated case of `alone` its grammar parses
    /// (kink-campaign `run_mutant_alone`), each case judged by its run's acceptance
    /// ([`reparse::alone`], [`Self::alone_acceptance`]), with an executed entry per run and the
    /// call among `alone.calls`.
    ///
    /// # Errors
    ///
    /// The campaign's refusal of the call (`campaign-refused`).
    fn run_alone(
        &mut self,
        generation: &CandidateGeneration<'_>,
        alone: &mut Alone,
    ) -> Result<(), CorpusError> {
        alone.ran = true;
        let oracles = self.spec.result.oracles();
        let tests = alone
            .cases
            .iter()
            .filter(|case| reparse::pending(case))
            .filter_map(|case| {
                Some(TestCase {
                    id: case.program.clone(),
                    initial_state: case.start.clone()?,
                    oracles: oracles.clone(),
                })
            })
            .collect::<Vec<_>>();
        if tests.is_empty() {
            return Ok(());
        }
        let started = Instant::now();
        let run = self
            .runner
            .call_alone(
                &tests,
                std::slice::from_ref(generation),
                &self.call_options(),
            )
            .map_err(|failure| CorpusError {
                reason: "campaign-refused".into(),
                detail: format!(
                    "the campaign runner refused the mutant's run alone of {:?}: {failure}",
                    tests.iter().map(|test| &test.id).collect::<Vec<_>>()
                ),
            })?;
        let wall_ms = millis(started.elapsed());
        let mut killed = false;
        let mut undecided = false;
        for case in alone.cases.iter_mut().filter(|case| reparse::pending(case)) {
            if let Some(failure) = run.failure {
                reparse::not_alone(case, &kebab(&format!("{failure:?}")));
                undecided = true;
                continue;
            }
            let Some(evidence) = run
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == case.program)
            else {
                // Fail closed: a case the run alone gave no evidence of is not decided.
                reparse::no_evidence(case);
                undecided = true;
                continue;
            };
            let acceptance = self.alone_acceptance(&case.program, evidence);
            let label = match &acceptance {
                Ok(crate::compare::Acceptance::Accepted) => Some("accepted"),
                Ok(crate::compare::Acceptance::Rejected) => Some("rejected"),
                _ => None,
            };
            reparse::alone(case, acceptance);
            let entry = alone_entry(case, evidence, label);
            killed |= entry["outcome"] == "distinguish";
            undecided |= entry["outcome"] != "distinguish" && entry["outcome"] != "agree";
            alone.executed.push(entry);
        }
        let status = if killed {
            "killed"
        } else if undecided {
            "unknown"
        } else {
            "survived"
        };
        alone.calls.push((
            json!({
                "programs": tests.iter().map(|test| &test.id).collect::<Vec<_>>(),
                "status": status,
                "alone": true,
            }),
            json!(wall_ms),
        ));
        Ok(())
    }

    /// The mutant's acceptance of `program` from its run alone (`evidence`): by the rule of the
    /// baseline's side ([`projected::mutant_acceptance`], in the baseline definition's observer),
    /// or why the run gives no side (it failed, a side timed out, a judgement was refused, ...:
    /// [`MutantEnds::alone`]).
    fn alone_acceptance(
        &self,
        program: &str,
        evidence: &TestEvidence,
    ) -> Result<crate::compare::Acceptance, String> {
        if let kink_campaign::SideRun::Failed(kind) = &evidence.run {
            return Err(format!(
                "the mutant's run alone failed: {}",
                crate::report::failure_cause(*kind, self.manifest.budget)
            ));
        }
        let ends = MutantEnds::alone(program, evidence).ok_or_else(|| {
            "the mutant's run alone is no side: a side timed out or failed, a judgement kink \
             makes of it was refused, a claim was contradicted, a short-circuit reading counted, \
             or it counted no polls"
                .to_owned()
        })?;
        projected::mutant_acceptance(
            &ends,
            &self.spec.result,
            self.manifest.stop.is_some(),
            self.finished.get(),
            |ends| {
                self.spec.declared_ends(
                    &self.manifest.end_renderer,
                    ends,
                    &self.spec.result.not_compared,
                )
            },
        )
    }

    /// The row of a grammar mutation its reparse decides (`decision`, killed or unknown) with no
    /// call, with the members the search's rows carry (`facts`). It is the row of a mutant that
    /// compiles: one that does not is `not-admitted` (`rejected`), as the call reports it,
    /// whatever its cases parse to.
    fn decided_grammar_row(
        &self,
        mut row: Map<String, Value>,
        decision: &reparse::Decision<'_>,
        facts: Facts,
        resolved: &ResolvedMutation,
        order: &[usize],
    ) -> Value {
        with_grammar_facts(&mut row, facts);
        if let Err(rejection) = self.spec.validator.validate(&resolved.patch) {
            return self.not_admitted_grammar_row(row, MutantScopeFailure::from(&rejection), order);
        }
        let (status, killer, reason, case) = match decision {
            reparse::Decision::Killed(case) => {
                let reparse::Verdict::Killed(direction) = case.verdict else {
                    unreachable!("a killing case has a killed verdict");
                };
                row.insert("direction".into(), json!(direction.as_str()));
                row.insert("rules".into(), Value::Null);
                ("killed", Some(case.program.clone()), None, case)
            }
            reparse::Decision::Unknown(case) => {
                let reparse::Verdict::Unknown(reason) = case.verdict else {
                    unreachable!("an undecided case has an unknown verdict");
                };
                ("unknown", None, Some(reason), case)
            }
            reparse::Decision::Agree => {
                // Every program of O agrees with no run: a survivor of O (its stated cases are
                // read after, [`Self::with_alone`]).
                row.insert("status".into(), json!("survived"));
                row.insert("reason".into(), Value::Null);
                row.insert(
                    "detail".into(),
                    json!(
                        "both the baseline and the mutant reject every program of O, the mutant \
                         at parse: each agrees, with no run"
                    ),
                );
                return finish(row, None, None, RowCalls::default(), Vec::new());
            }
            reparse::Decision::Call => unreachable!("a call's row is the search's"),
        };
        row.insert("status".into(), json!(status));
        row.insert("reason".into(), json!(reason));
        row.insert("detail".into(), json!(case.detail));
        let source = match &case.verdict {
            reparse::Verdict::Killed(reparse::Direction::MutantAccepts) => {
                Some(reparse::SOURCE_ALONE)
            }
            _ => killer.as_ref().map(|_| reparse::SOURCE_REPARSE),
        };
        finish(row, killer, source, RowCalls::default(), Vec::new())
    }

    /// The row of a grammar mutation whose mutant applies a production it does not declare where
    /// it is applied (`dangling`, kink-patch `Mutant::dangling_applications`): `not-admitted`,
    /// reason `rejected` (compilation's refusal of such a mutant), the detail naming them.
    fn dangling_grammar_row(
        &self,
        mut row: Map<String, Value>,
        facts: Facts,
        dangling: &[String],
        order: &[usize],
    ) -> Value {
        with_grammar_facts(&mut row, facts);
        row.insert(
            "detail".into(),
            json!(format!(
                "the mutant applies a production it does not declare where it is applied ({}): its \
                 compilation refuses it",
                dangling.join(", ")
            )),
        );
        self.not_admitted_grammar_row(row, MutantScopeFailure::Rejected, order)
    }

    /// The row of a grammar mutation whose mutant is refused before it runs (`failure`, a
    /// mutant-scope failure): `not-admitted`, as the call reports such a mutant, with no call.
    fn not_admitted_grammar_row(
        &self,
        row: Map<String, Value>,
        failure: MutantScopeFailure,
        order: &[usize],
    ) -> Value {
        let plan = MutantPlan {
            selection: None,
            mutant_id: MutantId(0),
            tests: Vec::new(),
            mutant_failure: Some(failure),
            claims: Withdrawal::default(),
            inconsistent_pairs: Vec::new(),
        };
        let report = self
            .assemble(&[], Some((order, &plan)))
            .expect("a mutant-scope failure with no test is a valid plan");
        let reason = Some(kebab(&format!("{failure:?}")));
        verdict_row(
            row,
            &report,
            None,
            None,
            reason,
            None,
            RowCalls::default(),
            Vec::new(),
        )
    }

    /// Every case of a grammar mutation parsed again under the mutant's grammar `grammar` (of
    /// `definition`), one assembler serving every case ([`crate::reparse`]): the programs of
    /// `order` with their baseline test cases, then every program whose met statement says it is
    /// rejected at parse, its inputs read again as admission read them.
    ///
    /// # Errors
    ///
    /// The corpus error of a program of `order` whose test case cannot be assembled.
    fn grammar_cases(
        &mut self,
        definition: &k_rust::definition::Definition,
        grammar: &kink_corpus::InputGrammar,
        order: &[usize],
    ) -> Result<Vec<reparse::Case>, CorpusError> {
        let (manifest, rows) = (self.manifest, self.rows);
        let mut assembler = InputAssembler::new(grammar);
        let mut parse_again = |session: &mut InputSession<'_>, program: &Program, read| {
            let read = match read {
                Some(read) => Ok(read),
                None => session.admitted_inputs(program),
            };
            match read {
                Ok(read) => reassemble(&mut assembler, definition, program, &read),
                Err(refusal) => Reassembly::Refused(format!(
                    "{}/{}: {}",
                    refusal.stage, refusal.reason, refusal.detail
                )),
            }
        };
        let mut cases = Vec::new();
        for &candidate in order {
            let test = self.test(candidate)?;
            let index = self.candidates[candidate].index;
            let program = &manifest.programs[index];
            let outcome = parse_again(self.inputs, program, rows[index].inputs.clone());
            cases.push(reparse::listed(
                &program.id,
                &test.initial_state,
                &rows[index].row,
                self.finished.get(),
                outcome,
            ));
        }
        for (index, program) in manifest.programs.iter().enumerate() {
            if program.rejected == Some(RejectedStage::Parse)
                && rows[index].row["class"] == ResultClass::Rejected.as_str()
                && self
                    .within_case
                    .as_ref()
                    .is_none_or(|within| *within == program.id)
            {
                let outcome = parse_again(self.inputs, program, None);
                cases.push(reparse::stated(&program.id, outcome));
            }
        }
        Ok(cases)
    }

    /// Whether the baseline has a finding no `[spec] assume_joined` name assumes, so that no end
    /// of it is data (kink-native `data::data_ends`) and no mutation can be killed (fz26
    /// KINK-BASELINE-FINDINGS).
    fn gated(&self) -> bool {
        data_ends(&self.spec.data) == DataEnds::None
    }

    /// The row of a mutation of a baseline with findings left ([`Search::gated`]): `unknown`
    /// with reason `baseline-findings` (kink-campaign's fold of a mutant-scope failure that
    /// precedes execution, over the programs of O), the findings named with their verdicts, and
    /// no call.
    fn baseline_findings_row(&self, mut row: Map<String, Value>, order: &[usize]) -> Value {
        let report = self
            .assemble(
                &[],
                Some((
                    order,
                    &MutantPlan {
                        selection: None,
                        mutant_id: MutantId(0),
                        tests: Vec::new(),
                        mutant_failure: Some(MutantScopeFailure::BaselineFindings),
                        claims: Withdrawal::default(),
                        inconsistent_pairs: Vec::new(),
                    },
                )),
            )
            .expect("a mutant-scope failure with no test is a valid plan");
        row.insert(
            "findings".into(),
            json!(
                self.spec
                    .data
                    .unnamed()
                    .iter()
                    .map(NamedFinding::value)
                    .collect::<Vec<_>>()
            ),
        );
        let killed_by = self.killed_by(&report);
        verdict_row(
            row,
            &report,
            killed_by,
            None,
            Some(kebab(&format!(
                "{:?}",
                MutantScopeFailure::BaselineFindings
            ))),
            None,
            RowCalls::default(),
            Vec::new(),
        )
    }

    /// The facts of `resolved` that a row reads before any call ([`Facts`]; re-pin L1-4): what
    /// the resolution memo stores.
    fn facts(&self, resolved: &ResolvedMutation, generation: &CandidateGeneration<'_>) -> Facts {
        let baseline = self.spec.validator.baseline();
        Facts {
            digest: resolved.digest,
            rules: resolved.rules.clone(),
            identity: crate::digest::resolved_identity(&self.spec.loaded.baseline, resolved),
            // Re-pin L2-2-fix-1: the edited rules' typing errors in compilation's view,
            // diagnostics only (compilation decides whether the mutant is valid).
            typing_diagnostics: typing_diagnostics_value(
                baseline,
                &generation.candidates()[0].typing_diagnostics,
            ),
            removed_claims: self
                .support
                .withdraw(baseline, &resolved.patch)
                .map_or(Value::Null, |withdrawal| {
                    claims_value(baseline, &withdrawal)
                }),
            weakening: weakening_value(
                baseline,
                self.support.weakening(baseline, &resolved.patch).as_ref(),
            ),
        }
    }

    /// Whether tier 1 decides the mutation of `facts` with no call given the stores and the lock
    /// now ([`tier1_decision`], [`Search::search_facts`] step 3). Only in search mode. The
    /// resolution memo is used only then (re-pin L1-4).
    fn decided(&self, mutation: &Mutation, facts: &Facts) -> bool {
        if self.mode != RunMode::Search {
            return false;
        }
        // An unkillable mutation is decided by its edit alone (kink27 R5-WEAKENING).
        if !facts.weakening.is_null() {
            return true;
        }
        let order = self.program_order();
        if !order.is_empty() && self.gated() {
            return true;
        }
        let (records, stored) = self.valid_records(facts.identity, &order, &mut Map::new());
        self.tier1(&mutation.id, &order, &records, stored.as_ref())
            .decides()
    }

    /// The row of a mutation whose facts the resolution memo holds, when tier 1 decides it with
    /// no call ([`Search::decided`]): the row [`Search::search_one`] gives the live resolution
    /// of the same inputs, built from the same facts by the same code. `None` when tier 1 does
    /// not decide it; the caller then resolves the mutation live.
    fn search_memo(&mut self, mutation: &Mutation, facts: &Facts) -> Option<(Value, bool)> {
        if !self.decided(mutation, facts) {
            return None;
        }
        let mut row = Map::new();
        row.insert("id".into(), json!(mutation.id));
        // The row's `note` is the mutation's misunderstanding (its key keeps the run schema).
        row.insert("note".into(), json!(mutation.misunderstanding));
        row.insert(
            "expect".into(),
            mutation
                .expect
                .as_ref()
                .map_or(Value::Null, Expected::value),
        );
        row.insert("digest".into(), json!(facts.digest.to_string()));
        row.insert("rules".into(), rules_value(&facts.rules));
        self.search_facts(mutation, row, facts, None)
    }

    /// The kill search for one mutation from the facts of its resolution: steps 2 to 7 of the
    /// module docs. `generation` is the live resolution's, or `None` for the facts of the
    /// resolution memo; then the search stops with `None`, before it counts or writes anything,
    /// if tier 1 does not decide after all (another command wrote the tier-1 store since
    /// [`Search::decided`] read it), and the caller resolves the mutation live.
    fn search_facts(
        &mut self,
        mutation: &Mutation,
        mut row: Map<String, Value>,
        facts: &Facts,
        generation: Option<&CandidateGeneration<'_>>,
    ) -> Option<(Value, bool)> {
        row.insert(
            "typing_diagnostics".into(),
            facts.typing_diagnostics.clone(),
        );
        let order = self.program_order();
        // Null until the outcome file's compiled edit ([`Search::valid_records`]) or a live call's
        // ([`Search::set_witnesses`]) gives it, or an empty O makes it empty.
        row.insert("witnesses".into(), Value::Null);
        row.insert("witnesses_global".into(), Value::Null);
        let identity = facts.identity;
        row.insert(
            "identity".into(),
            json!(identity.map(|identity| identity.to_string())),
        );
        row.insert("removed_claims".into(), facts.removed_claims.clone());
        // Filled from the verdict's plan (re-pin R0c-fix-3): the pairs of equations that refuse
        // an inconsistent mutant; empty otherwise.
        row.insert("inconsistent_pairs".into(), json!([]));
        row.insert("weakening".into(), facts.weakening.clone());
        // fz26 KINK-BASELINE-FINDINGS: on a baseline with a finding no `[spec] assume_joined`
        // name assumes, no end is data, so no program can kill: the mutation is unknown before
        // any store is read or any call made (no cached outcome decides it, whatever it says).
        if !order.is_empty() && self.gated() {
            return Some((self.baseline_findings_row(row, &order), false));
        }
        // kink27 R5-WEAKENING: a mutation whose edit only weakens the specification has every
        // model of the specification among its models, so no program can kill it. The verdict
        // depends on the mutation alone: no store is read, no call made, nothing re-run. It is
        // decided after the baseline-findings check (fix round 1): the argument reads the
        // baseline's normal forms as a model, which an unassumed finding puts in doubt, and the
        // specification's own findings are what the author has to fix first.
        if !facts.weakening.is_null() {
            let (status, reason) = weakening_status(&facts.weakening);
            row.insert("status".into(), json!(status));
            row.insert("reason".into(), json!(reason));
            return Some((
                finish(row, None, None, RowCalls::default(), Vec::new()),
                false,
            ));
        }
        let (records, stored) = self.valid_records(identity, &order, &mut row);
        let decision = self.tier1(&mutation.id, &order, &records, stored.as_ref());
        // A memo's facts carry no generation (re-pin L1-4): they are used only when tier 1
        // decides with no call. Otherwise the search stops here, on the records it decides from,
        // before anything is counted or written (re-pin L1-4 fix 1, review D6), and the caller
        // resolves the mutation live.
        if generation.is_none() && !decision.decides() {
            return None;
        }
        if order.is_empty() {
            row.insert("status".into(), json!("error"));
            row.insert("reason".into(), json!("no-comparable-program"));
            // No program of an empty O witnesses any edit, so `witnesses` is exactly empty,
            // whatever the edit, with no compile.
            row.insert("witnesses".into(), json!([]));
            row.insert(
                "detail".into(),
                json!("no program of the corpus has a comparable result, so nothing can kill"),
            );
            return Some((
                finish(row, None, None, RowCalls::default(), Vec::new()),
                false,
            ));
        }
        if self.mode == RunMode::Verify {
            let generation = generation.expect("run --verify resolves every mutation live");
            return Some(self.verify_one(
                row,
                mutation,
                generation,
                &order,
                &records,
                stored.as_ref(),
                identity,
            ));
        }
        // A memo's facts carry no generation: where tier 1 decides the row but the search under
        // the listed projections still needs a call, the caller resolves the mutation live
        // ([`Search::project_row`]), before anything is counted or written.
        if generation.is_none()
            && self.projected.is_some()
            && self.projections_need_a_call(
                mutation,
                &order,
                stored
                    .as_ref()
                    .map(|w| self.search_order(&order, w))
                    .as_deref(),
                identity,
                &records,
            )
        {
            return None;
        }
        if self.schedule == ScheduleMode::Full {
            let cached = match decision {
                Tier1::Call { records: false } => Vec::new(),
                _ => records,
            };
            return Some(self.search_full(
                mutation,
                row,
                facts,
                generation,
                &order,
                cached,
                stored.as_ref(),
            ));
        }

        // The search order C from the outcome file's compiled edit, until a live call gives its
        // own; every call of one mutation compiles the same mutant. The cached entries are listed
        // in it, the order a live call would run them in.
        let mut search_order = stored.as_ref().map(|w| self.search_order(&order, w));
        let in_search_order = |records: &mut Vec<(usize, OutcomeRecord)>| {
            if let Some(search) = &search_order {
                records.sort_by_key(|(c, _)| search.iter().position(|p| p == c));
            }
        };
        let keep = match decision {
            // Tier 1, step 3: the recorded killer's cached kill, or the first cached kill in C
            // with every program before it in C cached, or every program of O cached.
            Tier1::Decided { killer, read } => {
                let mut read = read
                    .iter()
                    .filter_map(|c| records.iter().find(|(r, _)| r == c).cloned())
                    .collect::<Vec<_>>();
                in_search_order(&mut read);
                let report = self
                    .assemble(&read, None)
                    .expect("cached outcomes of executed tests form a valid plan");
                debug_assert_eq!(report.status == MutantStatus::Killed, killer.is_some());
                self.stats.mutations_from_cache += 1;
                self.stats.programs_from_cache += read.len();
                let executed = read
                    .iter()
                    .map(|(c, record)| self.cached_entry(*c, record))
                    .collect::<Vec<_>>();
                let reason = open_reason(&report, &cached_opens(&read, |c| self.candidates[c].id));
                let killer = killer.map(|c| self.candidates[c].id.to_owned());
                let source = killer.as_ref().map(|_| SOURCE_OUTCOME_CACHE);
                let mut value = verdict_row(
                    row,
                    &report,
                    None,
                    killer,
                    reason,
                    source,
                    RowCalls::default(),
                    executed,
                );
                let judged = read
                    .iter()
                    .map(|(c, record)| (*c, Executed::Cached(record)))
                    .collect::<Vec<_>>();
                let error = self.project_row(
                    &mut value,
                    mutation,
                    generation,
                    &ProjectionInput {
                        order: &order,
                        search: search_order.clone(),
                        identity,
                        records: &records,
                        executed: &judged,
                        scope_failure: None,
                    },
                );
                return Some((value, error));
            }
            Tier1::Empty => unreachable!("an empty O returned above"),
            Tier1::Call { records } => records,
        };
        // Step 4: the valid records the plan reads (none when the no-witness fallback ignores
        // them) and the live calls.
        let mut agree = if keep { records } else { Vec::new() };
        in_search_order(&mut agree);
        let known = |c: usize| agree.iter().any(|(a, _)| *a == c);
        let mut executed = agree
            .iter()
            .map(|(c, record)| self.cached_entry(*c, record))
            .collect::<Vec<_>>();
        self.stats.programs_from_cache += agree.len();
        // Each undecided program's [`report::open_application_cause`], by program: a cached
        // unknown's from its record, a live one's from its call's census, a later call's
        // replacing an earlier's, as its record does (step 7).
        let mut opens = cached_opens(&agree, |c| self.candidates[c].id);
        let generation =
            generation.expect("a memo's facts are searched only when tier 1 decides, in step 3");
        let cached_kills = agree
            .iter()
            .filter(|(_, record)| record.outcome == CachedOutcome::Killed)
            .map(|(c, _)| *c)
            .collect::<Vec<_>>();
        let mut calls = Calls::new();
        // Each live call's order, run, and its entries' causes and open applications (CF-33d): a
        // record keeps those of its own call's run.
        let mut runs = Vec::<(
            Vec<usize>,
            MutantRun,
            BTreeMap<String, String>,
            BTreeMap<String, Undecided>,
        )>::new();
        // The kill evidence of the live calls, by program; a later call's replaces an earlier's,
        // as its record does (step 7).
        let mut differences = BTreeMap::<String, Value>::new();
        let mut witness = None;
        let mut source = SOURCE_SEARCH;
        // The killer the row names, once a call or the records give it (its status decides
        // whether it is one).
        let mut killer = None;
        // Tier 2: the recorded killer, when it is a program of O with no valid record, alone.
        if let Some(k) = self.recorded_candidate(&mutation.id).filter(|k| !known(*k)) {
            match self.call(generation, &[k]) {
                (wall_ms, Err(error)) => {
                    calls.push((vec![k], json!("error"), wall_ms));
                    return Some(self.corpus_error(row, error, &calls, executed));
                }
                (wall_ms, Ok(live)) => {
                    let status = live.mutant.report.status;
                    calls.push((vec![k], json!(status_name(status)), wall_ms));
                    self.set_witnesses(&mut row, &order, &live, &mut witness);
                    if search_order.is_none() {
                        search_order = live.witness.as_ref().map(|w| self.search_order(&order, w));
                    }
                    executed.extend(executed_entries(
                        &live,
                        self.runner.end_reader(),
                        self.spec.result.slots(),
                        self.manifest.budget,
                        first_killer(&live),
                    ));
                    if status == MutantStatus::Killed {
                        source = SOURCE_RECORD;
                        killer = Some(k);
                    }
                    let causes = entry_causes(
                        &live,
                        self.runner.end_reader(),
                        self.spec.result.slots(),
                        self.manifest.budget,
                    );
                    let open = entry_opens(&live);
                    opens.extend(open.clone());
                    differences.extend(live.differences);
                    runs.push((vec![k], live.mutant, causes, open));
                }
            }
        }
        if source != SOURCE_RECORD {
            // The canonical call: every program of O with no valid record (the recorded killer
            // included), cut before the first cached kill in C when C is known (a saving only:
            // the killer is the earlier in C of the call's first kill and that cached kill).
            let first_cached = search_order
                .as_ref()
                .and_then(|c| c.iter().position(|p| cached_kills.contains(p)));
            let live_order = order
                .iter()
                .copied()
                .filter(|c| !known(*c))
                .filter(|c| match (&search_order, first_cached) {
                    (Some(search), Some(cut)) => search[..cut].contains(c),
                    _ => true,
                })
                .collect::<Vec<_>>();
            if live_order.is_empty() {
                // Every program before the first cached kill in C is cached: it is the killer.
                killer = search_order
                    .as_ref()
                    .zip(first_cached)
                    .map(|(search, cut)| search[cut]);
            } else {
                match self.call(generation, &live_order) {
                    (wall_ms, Err(error)) => {
                        calls.push((live_order.clone(), json!("error"), wall_ms));
                        return Some(self.corpus_error(row, error, &calls, executed));
                    }
                    (wall_ms, Ok(live)) => {
                        calls.push((
                            live.order.clone(),
                            json!(status_name(live.mutant.report.status)),
                            wall_ms,
                        ));
                        self.set_witnesses(&mut row, &order, &live, &mut witness);
                        if search_order.is_none() {
                            search_order =
                                live.witness.as_ref().map(|w| self.search_order(&order, w));
                        }
                        let call_kill = first_killer(&live).and_then(|id| self.position(id));
                        killer = self.first_in(
                            search_order.as_deref(),
                            &order,
                            cached_kills.iter().copied().chain(call_kill),
                        );
                        let live_killer = killer
                            .filter(|k| Some(*k) == call_kill)
                            .map(|k| self.candidates[k].id);
                        // Each program is listed once (F-14 review 1 m3, flow F-16): a recorded
                        // killer this call ran again is listed with this call's run, the one
                        // the status is folded from.
                        let entries = executed_entries(
                            &live,
                            self.runner.end_reader(),
                            self.spec.result.slots(),
                            self.manifest.budget,
                            live_killer,
                        );
                        executed.retain(|entry| {
                            entry["cached"] == true
                                || !entries
                                    .iter()
                                    .any(|again| again["program"] == entry["program"])
                        });
                        executed.extend(entries);
                        let causes = entry_causes(
                            &live,
                            self.runner.end_reader(),
                            self.spec.result.slots(),
                            self.manifest.budget,
                        );
                        let open = entry_opens(&live);
                        opens.extend(open.clone());
                        differences.extend(live.differences);
                        runs.push((live.order, live.mutant, causes, open));
                    }
                }
            }
        }
        // Step 5: the status of the assembled plan.
        let (last_order, last, ..) = runs.last().expect("a live call");
        let report = match self.assemble(&agree, Some((last_order, &last.plan))) {
            Ok(report) => report,
            Err(failure) => {
                let error = CorpusError {
                    reason: "outcome-conflict".into(),
                    detail: format!(
                        "the cached outcomes of {:?} and the live call over {:?} do not form \
                         one plan ({failure}): a cached outcome says the mutant ran, the live \
                         call says it did not; run `{} --verify`",
                        agree
                            .iter()
                            .map(|(c, _)| self.candidates[*c].id)
                            .collect::<Vec<_>>(),
                        self.ids(last_order),
                        self.spelling.command(Verb::Run)
                    ),
                };
                return Some(self.corpus_error(row, error, &calls, executed));
            }
        };
        if last.plan.mutant_failure == Some(MutantScopeFailure::Infrastructure) && !agree.is_empty()
        {
            // `assemble` left the cached records out of the plan (flow F-16): they leave the
            // row and the counts too, so the row is the cold call's.
            self.stats.programs_from_cache -= agree.len();
            executed.retain(|entry| entry["cached"] != true);
        }
        let reason = last
            .plan
            .mutant_failure
            .map(|failure| kebab(&format!("{failure:?}")))
            .or_else(|| exclusion_reason(&report, runs.iter().map(|(_, run, ..)| run)))
            .or_else(|| open_reason(&report, &opens));
        verdict_claims(&mut row, &last.plan.claims, |claims| {
            claims_value(self.spec.validator.baseline(), claims)
        });
        // Step 7: the records of the live calls. A program both calls ran has one record, the
        // second call's (the store keeps the last of equal program digests and counts each
        // program once).
        let records = runs
            .iter()
            .flat_map(|(_, run, causes, opens)| self.live_records(run, &differences, causes, opens))
            .collect::<Vec<_>>();
        // A program both calls ran has one ends record, the second call's.
        let ends = runs
            .iter()
            .flat_map(|(_, run, ..)| self.live_ends(run))
            .collect::<BTreeMap<_, _>>()
            .into_iter()
            .collect::<Vec<_>>();
        self.write_records(
            identity,
            mutation,
            &mut row,
            &records,
            &ends,
            witness.as_ref(),
        );
        let killer = killer.filter(|_| report.status == MutantStatus::Killed);
        let source = killer.map(|k| {
            if cached_kills.contains(&k) {
                SOURCE_OUTCOME_CACHE
            } else {
                source
            }
        });
        let killer = killer.map(|k| self.candidates[k].id.to_owned());
        let calls = self.calls(&calls);
        let mut value = verdict_row(row, &report, None, killer, reason, source, calls, executed);
        // The programs the status read: the valid records (unless the live call's
        // infrastructure failure left them out of the plan), then each call's tests, a later
        // call's replacing an earlier's.
        let last_failure = runs.last().and_then(|(_, run, ..)| run.plan.mutant_failure);
        let mut judged = if last_failure == Some(MutantScopeFailure::Infrastructure) {
            Vec::new()
        } else {
            agree
                .iter()
                .map(|(c, record)| (*c, Executed::Cached(record)))
                .collect::<Vec<_>>()
        };
        for (_, run, ..) in &runs {
            judged.extend(self.live_executed(run));
        }
        let error = self.project_row(
            &mut value,
            mutation,
            Some(generation),
            &ProjectionInput {
                order: &order,
                search: search_order,
                identity,
                records: &[],
                executed: &judged,
                scope_failure: last_failure,
            },
        );
        Some((value, error))
    }

    /// A full row (`run --full`, module documentation): every program of O, in corpus order, is a
    /// cell, cached (every valid record, killed, agreement or unknown) or live (the rest, one
    /// call under [`ScheduleMode::Full`]). Tier 1 decides with no call only when every cell is
    /// cached; no one-program call is made for the recorded killer. The status is the fold over
    /// the cached cells then the call's tests, under `Full`; `killed_by` lists every killing
    /// program in corpus order, `killer` is the recorded killer when it is among them, else the
    /// first of them in the search order C ([`Search::full_killer`]), from the outcome cache when
    /// its cell is cached; `executed` lists every cell in corpus order. Records follow the
    /// first-kill rules (step 7).
    #[allow(clippy::too_many_arguments)]
    fn search_full(
        &mut self,
        mutation: &Mutation,
        mut row: Map<String, Value>,
        facts: &Facts,
        generation: Option<&CandidateGeneration<'_>>,
        order: &[usize],
        cached: Vec<(usize, OutcomeRecord)>,
        stored: Option<&EditWitness>,
    ) -> (Value, bool) {
        let live_order = order
            .iter()
            .copied()
            .filter(|c| !cached.iter().any(|(a, _)| a == c))
            .collect::<Vec<_>>();
        // Each cell's entry with its candidate index, so that the row lists them in corpus order.
        let mut executed = cached
            .iter()
            .map(|(c, record)| (*c, self.cached_entry(*c, record)))
            .collect::<Vec<_>>();
        let entries = |mut executed: Vec<(usize, Value)>| {
            executed.sort_by_key(|(c, _)| *c);
            executed
                .into_iter()
                .map(|(_, entry)| entry)
                .collect::<Vec<_>>()
        };
        self.stats.programs_from_cache += cached.len();
        let mut calls = Calls::new();
        let mut witness = None;
        let live = if live_order.is_empty() {
            self.stats.mutations_from_cache += 1;
            None
        } else {
            // A memo's facts never reach here: tier 1 decides them ([`Search::search_facts`]).
            let generation = generation
                .expect("a memo's facts are searched only when tier 1 decides, with L empty");
            match self.call(generation, &live_order) {
                (wall_ms, Err(error)) => {
                    calls.push((live_order.clone(), json!("error"), wall_ms));
                    return self.corpus_error(row, error, &calls, entries(executed));
                }
                (wall_ms, Ok(live)) => {
                    calls.push((
                        live.order.clone(),
                        json!(status_name(live.mutant.report.status)),
                        wall_ms,
                    ));
                    self.set_witnesses(&mut row, order, &live, &mut witness);
                    Some(live)
                }
            }
        };
        let report = match &live {
            None => self
                .assemble(&cached, None)
                .expect("cached outcomes of executed tests form a valid plan"),
            Some(live) => match self.assemble(&cached, Some((&live.order, &live.mutant.plan))) {
                Ok(report) => report,
                Err(failure) => {
                    let error = CorpusError {
                        reason: "outcome-conflict".into(),
                        detail: format!(
                            "the cached outcomes of {:?} and the live call over {:?} do not form \
                             one plan ({failure}): a cached outcome says the mutant ran, the live \
                             call says it did not; run `{} --full --verify`",
                            cached
                                .iter()
                                .map(|(c, _)| self.candidates[*c].id)
                                .collect::<Vec<_>>(),
                            self.ids(&live_order),
                            self.spelling.command(Verb::Run)
                        ),
                    };
                    executed.extend(self.indexed(executed_entries(
                        live,
                        self.runner.end_reader(),
                        self.spec.result.slots(),
                        self.manifest.budget,
                        None,
                    )));
                    return self.corpus_error(row, error, &calls, entries(executed));
                }
            },
        };
        let mut opens = cached_opens(&cached, |c| self.candidates[c].id);
        let mut reason = open_reason(&report, &opens);
        if let Some(live) = &live {
            let open = entry_opens(live);
            opens.extend(open.clone());
            if live.mutant.plan.mutant_failure == Some(MutantScopeFailure::Infrastructure) {
                // `assemble` left the cached cells out of the plan (flow F-16): they leave the
                // row and the counts too, so the row is the cold call's.
                self.stats.programs_from_cache -= cached.len();
                executed.clear();
            }
            reason = live
                .mutant
                .plan
                .mutant_failure
                .map(|failure| kebab(&format!("{failure:?}")))
                .or_else(|| exclusion_reason(&report, std::iter::once(&live.mutant)))
                .or_else(|| open_reason(&report, &opens));
            verdict_claims(&mut row, &live.mutant.plan.claims, |claims| {
                claims_value(self.spec.validator.baseline(), claims)
            });
            let causes = entry_causes(
                live,
                self.runner.end_reader(),
                self.spec.result.slots(),
                self.manifest.budget,
            );
            let records = self.live_records(&live.mutant, &live.differences, &causes, &open);
            let ends = self.live_ends(&live.mutant);
            self.write_records(
                facts.identity,
                mutation,
                &mut row,
                &records,
                &ends,
                witness.as_ref(),
            );
        }
        let killed_by = self.killed_by(&report);
        let witness = live
            .as_ref()
            .and_then(|live| live.witness.as_ref())
            .or(stored);
        let killer = self.full_killer(
            killed_by.as_deref(),
            &mutation.id,
            witness.map(|w| self.search_order(order, w)).as_deref(),
            order,
        );
        let source = killer.map(|killer| {
            if cached.iter().any(|(c, _)| *c == killer) {
                SOURCE_OUTCOME_CACHE
            } else {
                SOURCE_SEARCH
            }
        });
        if let Some(live) = &live {
            // The row's killer shows the mutant's KORE when its cell is live.
            let live_killer = killer
                .filter(|killer| live_order.contains(killer))
                .map(|killer| self.candidates[killer].id);
            executed.extend(self.indexed(executed_entries(
                live,
                self.runner.end_reader(),
                self.spec.result.slots(),
                self.manifest.budget,
                live_killer,
            )));
        }
        let calls = self.calls(&calls);
        let killer = killer.map(|killer| self.candidates[killer].id.to_owned());
        let mut value = verdict_row(
            row,
            &report,
            killed_by,
            killer,
            reason,
            source,
            calls,
            entries(executed),
        );
        // The cells the status read: the cached ones (unless the live call's infrastructure
        // failure left them out of the plan), then the call's.
        let mut judged = match &live {
            Some(live)
                if live.mutant.plan.mutant_failure == Some(MutantScopeFailure::Infrastructure) =>
            {
                Vec::new()
            }
            _ => cached
                .iter()
                .map(|(c, record)| (*c, Executed::Cached(record)))
                .collect::<Vec<_>>(),
        };
        if let Some(live) = &live {
            judged.extend(self.live_executed(&live.mutant));
        }
        let search = witness.map(|w| self.search_order(order, w));
        let error = self.project_row(
            &mut value,
            mutation,
            generation,
            &ProjectionInput {
                order,
                search,
                identity: facts.identity,
                records: &[],
                executed: &judged,
                scope_failure: live
                    .as_ref()
                    .and_then(|live| live.mutant.plan.mutant_failure),
            },
        );
        (value, error)
    }

    /// Live executed entries with the candidate index of their program.
    fn indexed(&self, entries: Vec<Value>) -> Vec<(usize, Value)> {
        entries
            .into_iter()
            .map(|entry| {
                let c = entry["program"]
                    .as_str()
                    .and_then(|id| self.position(id))
                    .unwrap_or(usize::MAX);
                (c, entry)
            })
            .collect()
    }

    /// `run --verify` for one resolved mutation (README 7.5.3): the search of step 4 with tier 1
    /// off (under first-kill the recorded killer alone, when it is a program of O, then, unless it
    /// killed, the cold call over O), a one-program call per valid record those calls did not
    /// execute, and the comparison of every valid record and of the cached path's status with the
    /// live ones. In a flow that declares `[[projection]]`, whose run reads the mutant ends store
    /// (`identity` is the mutation's directory in it), each valid record's ends record is
    /// re-derived too ([`Search::ends_mismatch`]).
    ///
    /// Each valid `complete` record is re-proved by a request with the empty stop set, which goes
    /// on past every difference as the request the record holds did (R2-1: a complete request is
    /// the same whatever set it ran under), and each `cut` one by a request with every channel,
    /// whatever the program's stop set is ([`Search::stop_override`]).
    #[allow(clippy::too_many_arguments)]
    fn verify_one(
        &mut self,
        row: Map<String, Value>,
        mutation: &Mutation,
        generation: &CandidateGeneration<'_>,
        order: &[usize],
        records: &[(usize, OutcomeRecord)],
        stored: Option<&EditWitness>,
        identity: Option<Sha256Digest>,
    ) -> (Value, bool) {
        self.stop_override = records
            .iter()
            .map(|(c, record)| {
                (
                    *c,
                    if record.extent == kink_campaign::Extent::Complete {
                        Some(BTreeSet::new())
                    } else {
                        record.stops.clone()
                    },
                )
            })
            .collect();
        let verified =
            self.verify_records(row, mutation, generation, order, records, stored, identity);
        self.stop_override.clear();
        verified
    }

    /// [`Search::verify_one`] under its stop sets.
    #[allow(clippy::too_many_arguments)]
    fn verify_records(
        &mut self,
        mut row: Map<String, Value>,
        mutation: &Mutation,
        generation: &CandidateGeneration<'_>,
        order: &[usize],
        records: &[(usize, OutcomeRecord)],
        stored: Option<&EditWitness>,
        identity: Option<Sha256Digest>,
    ) -> (Value, bool) {
        let mut calls = Calls::new();
        let mut executed = Vec::<Value>::new();
        let mut witness = None;
        let mut live = BTreeMap::new();
        // Each live test's mutant ends record, by candidate, a later call's replacing an
        // earlier's, as `live` does.
        let mut live_ends = BTreeMap::new();
        let mut source = SOURCE_SEARCH;
        let mut cold = None;
        // Under first-kill the recorded killer runs alone first, as the search runs it; under
        // `Full` every program runs in the one call anyway.
        let recorded = self
            .recorded_candidate(&mutation.id)
            .filter(|_| self.schedule == ScheduleMode::FirstKill);
        let mut steps = recorded.map(|k| vec![k]).into_iter().collect::<Vec<_>>();
        steps.push(order.to_vec());
        for (step, programs) in steps.into_iter().enumerate() {
            let alone = recorded.is_some() && step == 0;
            let one = match self.call(generation, &programs) {
                (wall_ms, Err(error)) => {
                    calls.push((programs, json!("error"), wall_ms));
                    return self.corpus_error(row, error, &calls, executed);
                }
                (wall_ms, Ok(one)) => {
                    calls.push((
                        one.order.clone(),
                        json!(status_name(one.mutant.report.status)),
                        wall_ms,
                    ));
                    one
                }
            };
            self.set_witnesses(&mut row, order, &one, &mut witness);
            let entries = executed_entries(
                &one,
                self.runner.end_reader(),
                self.spec.result.slots(),
                self.manifest.budget,
                first_killer(&one),
            );
            // Each program is listed once, with its last live run.
            executed.retain(|entry| {
                !entries
                    .iter()
                    .any(|again| again["program"] == entry["program"])
            });
            executed.extend(entries);
            let causes = entry_causes(
                &one,
                self.runner.end_reader(),
                self.spec.result.slots(),
                self.manifest.budget,
            );
            let opens = entry_opens(&one);
            self.collect_live(&one.mutant, &causes, &opens, &mut live);
            self.collect_ends(&one.mutant, &mut live_ends);
            let killed = one.mutant.report.status == MutantStatus::Killed;
            cold = Some((one.mutant, opens));
            if alone && killed {
                source = SOURCE_RECORD;
                break;
            }
        }
        let (cold, cold_opens) = cold.expect("the cold call ran");
        for (c, _) in records {
            if live.contains_key(c) {
                continue;
            }
            match self.call(generation, &[*c]) {
                (wall_ms, Err(error)) => {
                    calls.push((vec![*c], json!("error"), wall_ms));
                    return self.corpus_error(row, error, &calls, executed);
                }
                (wall_ms, Ok(one)) => {
                    let status = status_name(one.mutant.report.status);
                    calls.push((vec![*c], json!(status), wall_ms));
                    // An audit call: its kill is not the row's killer, so it shows no KORE.
                    executed.extend(executed_entries(
                        &one,
                        self.runner.end_reader(),
                        self.spec.result.slots(),
                        self.manifest.budget,
                        None,
                    ));
                    let causes = entry_causes(
                        &one,
                        self.runner.end_reader(),
                        self.spec.result.slots(),
                        self.manifest.budget,
                    );
                    let opens = entry_opens(&one);
                    self.collect_live(&one.mutant, &causes, &opens, &mut live);
                    self.collect_ends(&one.mutant, &mut live_ends);
                    live.entry(*c).or_insert(Live::NotRun(status));
                }
            }
        }
        // Every valid record against its program's live outcome.
        let mut mismatches = Vec::new();
        // The record's report (an unknown's cause, the undecided-answer counts) is compared too:
        // it is a function of the key, as the outcome is (CF-33d).
        for (c, record) in records {
            let (outcome, mutant, report) = match &live[c] {
                Live::Ran(outcome, mutant, report) => {
                    (outcome.clone(), mutant.clone(), report.clone())
                }
                Live::NotRun(status) => ((*status).to_owned(), None, OutcomeRecord::no_report()),
            };
            let cached = record.report();
            if outcome != record.outcome.as_str()
                || mutant.as_deref() != Some(record.mutant_run_sha256.as_str())
                || report != cached
            {
                let side = |outcome: &str, mutant: Value, report: Value| {
                    let mut side = json!({"outcome": outcome, "mutant_run_sha256": mutant});
                    for field in [
                        "cause",
                        "open_application",
                        "smt_unknowns",
                        "decider_smt_unknowns",
                    ] {
                        side[field] = report[field].clone();
                    }
                    if let Some(observation) = report.get("observation") {
                        side["observation"] = observation.clone();
                    }
                    side
                };
                mismatches.push(json!({
                    "mutation": mutation.id,
                    "program": self.candidates[*c].id,
                    "cached": side(
                        record.outcome.as_str(),
                        json!(record.mutant_run_sha256),
                        cached,
                    ),
                    "live": side(&outcome, json!(mutant), report),
                }));
            }
            if let Some(mismatch) = self.ends_mismatch(
                mutation,
                identity,
                *c,
                live_ends.get(c).and_then(Option::as_ref),
            ) {
                mismatches.push(mismatch);
            }
        }
        // The compiled edit the outcome file keeps, against the cold call's. It decides no status
        // (it gives a row decided with no compile only its `witnesses` and which cached killer it
        // names), so the row keeps its status; the difference is reported and the run exits 1.
        if let Some(stored) = stored
            && Some(stored) != witness.as_ref()
        {
            self.mismatches.push(json!({
                "mutation": mutation.id,
                "program": null,
                "cached": {"witness": stored.value()},
                "live": {"witness": witness.as_ref().map(EditWitness::value)},
            }));
        }
        // The status the cached path would have given, against the cold call's.
        let cached_status = self.cached_path_status(order, records, &cold);
        if cached_status != Some(cold.report.status) {
            mismatches.push(json!({
                "mutation": mutation.id,
                "program": null,
                "cached": {"status": cached_status.map(status_name)},
                "live": {"status": status_name(cold.report.status)},
            }));
        }
        let calls = self.calls(&calls);
        if let Some(first) = mismatches.first() {
            let program = first["program"]
                .as_str()
                .map(str::to_owned)
                .or_else(|| {
                    records
                        .first()
                        .map(|(c, _)| self.candidates[*c].id.to_owned())
                })
                .unwrap_or_else(|| "status".to_owned());
            row.insert("status".into(), json!("error"));
            row.insert(
                "reason".into(),
                json!(format!("outcome-mismatch:{program}")),
            );
            row.insert(
                "detail".into(),
                json!(format!(
                    "{} cached outcome(s) differ from the live runs (top-level mismatches); \
                     delete the cache's outcomes/ directory and report it",
                    mismatches.len()
                )),
            );
            self.mismatches.extend(mismatches);
            return (finish(row, None, None, calls, executed), false);
        }
        // The cold call's reason, as `run` gives it for the same call.
        let reason = cold
            .plan
            .mutant_failure
            .map(|failure| kebab(&format!("{failure:?}")))
            .or_else(|| exclusion_reason(&cold.report, std::iter::once(&cold)))
            .or_else(|| open_reason(&cold.report, &cold_opens));
        verdict_claims(&mut row, &cold.plan.claims, |claims| {
            claims_value(self.spec.validator.baseline(), claims)
        });
        // Under `Full` the cold call ran every program of O in corpus order, so its killers are
        // the row's `killed_by`; under first-kill the call ran in C, so its first killer is the
        // first in C, unless the recorded killer killed alone.
        let killed_by = self.killed_by(&cold.report);
        let killer = match &killed_by {
            Some(killers) => self.full_killer(
                Some(killers),
                &mutation.id,
                witness
                    .as_ref()
                    .map(|w| self.search_order(order, w))
                    .as_deref(),
                order,
            ),
            None => cold
                .report
                .killing_test_ids
                .first()
                .and_then(|id| self.position(id)),
        };
        let killer = killer
            .filter(|_| cold.report.status == MutantStatus::Killed)
            .map(|k| self.candidates[k].id.to_owned());
        let source = killer.as_ref().map(|_| source);
        (
            verdict_row(
                row,
                &cold.report,
                killed_by,
                killer,
                reason,
                source,
                calls,
                executed,
            ),
            false,
        )
    }

    /// Each executed test of a live run, by candidate, with the outcome and report a record of it
    /// holds ([`Search::live_records`]; the label of an outcome that is not cacheable, with no
    /// cause).
    fn collect_live(
        &self,
        run: &MutantRun,
        causes: &BTreeMap<String, String>,
        opens: &BTreeMap<String, Undecided>,
        live: &mut BTreeMap<usize, Live>,
    ) {
        for test in &run.plan.tests {
            if test.run == TestRun::SkippedAfterKill {
                continue;
            }
            let Some(c) = self.position(&test.test_id) else {
                continue;
            };
            let notes = run
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == test.test_id)
                .map(|evidence| &evidence.notes);
            let outcome = cacheable(&test.run, notes);
            let unknown = outcome.is_some_and(|(outcome, _)| outcome == CachedOutcome::Unknown);
            let mut report = OutcomeRecord::report_of(
                causes.get(&test.test_id).filter(|_| unknown),
                unknown && opens.get(&test.test_id) == Some(&Undecided::Open),
                notes.map_or(0, |notes| count(notes.smt_unknowns)),
                notes.map_or(0, |notes| count(notes.decider_smt_unknowns)),
            );
            // Under `[observe]`, what the observation slot reported, as a record keeps it
            // ([`OutcomeRecord::report`]), so `--verify` re-derives it too.
            if let Some(verdict) = notes.and_then(observation_verdict) {
                let observation = observation_slot(verdict);
                if !observation.is_null() {
                    report["observation"] = observation;
                }
            }
            // The extent and the request a record of it keeps (R2-1), so `--verify` re-derives
            // them too.
            if let Some(extent) = notes.and_then(|notes| record_extent(notes, self.stops_of(c))) {
                crate::outcomes::with_extent(&mut report, &extent);
            }
            live.insert(
                c,
                Live::Ran(
                    outcome.map_or_else(
                        || run_label(&test.run).to_owned(),
                        |(outcome, _)| outcome.as_str().to_owned(),
                    ),
                    mutant_run_sha256(run, &test.test_id),
                    report,
                ),
            );
        }
    }

    /// Each executed test of a live run's mutant ends record ([`MutantEnds::of`], `None` where
    /// the run gives none), by candidate, in a flow that declares `[[projection]]`
    /// ([`Search::ends_mismatch`]).
    fn collect_ends(&self, run: &MutantRun, ends: &mut BTreeMap<usize, Option<MutantEnds>>) {
        if self.manifest.projections.is_empty() {
            return;
        }
        for test in &run.plan.tests {
            if test.run == TestRun::SkippedAfterKill {
                continue;
            }
            let Some(c) = self.position(&test.test_id) else {
                continue;
            };
            let record = run
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == test.test_id)
                .and_then(|evidence| MutantEnds::of_request(&test.test_id, &test.run, evidence));
            ends.insert(c, record);
        }
    }

    /// `run --verify`'s re-derivation of candidate `c`'s mutant ends record, in a flow that
    /// declares `[[projection]]` (the only run that reads the store): the record a run would read
    /// (the store's checks and `polls.serves`, as [`Search::judge`] reads it) against the live
    /// run's (`live`, `None` where it gives none); a mismatch `{mutation, program, cached:
    /// {ends_sha256}, live: {ends_sha256}}` where they do not record the same run
    /// ([`MutantEnds::same_run`]). Nothing where no record would be read.
    fn ends_mismatch(
        &self,
        mutation: &Mutation,
        identity: Option<Sha256Digest>,
        c: usize,
        live: Option<&MutantEnds>,
    ) -> Option<Value> {
        if self.manifest.projections.is_empty() {
            return None;
        }
        let (store, identity) = self.ends.as_ref().zip(identity)?;
        let candidate = &self.candidates[c];
        let program = candidate.digest.to_string();
        let stored = store
            .read(identity, &program)
            .filter(|ends| ends.polls.serves(self.poll_bound(candidate)))?;
        if live.is_some_and(|live| live.same_run(&stored)) {
            return None;
        }
        let digest = |ends: &MutantEnds| {
            ends.digest(store.context_sha256(), &identity.to_string(), &program)
                .to_string()
        };
        Some(json!({
            "mutation": mutation.id,
            "program": candidate.id,
            "cached": {"ends_sha256": digest(&stored)},
            "live": {"ends_sha256": live.map(digest)},
        }))
    }

    /// The status the cached path gives for the records (README 7.5.3 steps 2-5), with the
    /// cold call's tests of L standing in for the live call over L; `None` when that plan is
    /// refused (the cached path's `outcome-conflict`). Under [`ScheduleMode::Full`] a killed
    /// record does not decide alone: the cached path folds every record with L's live tests.
    fn cached_path_status(
        &self,
        order: &[usize],
        records: &[(usize, OutcomeRecord)],
        cold: &MutantRun,
    ) -> Option<MutantStatus> {
        if self.schedule == ScheduleMode::FirstKill
            && records
                .iter()
                .any(|(_, record)| record.outcome == CachedOutcome::Killed)
        {
            return Some(MutantStatus::Killed);
        }
        let live_order = order
            .iter()
            .copied()
            .filter(|c| !records.iter().any(|(a, _)| a == c))
            .collect::<Vec<_>>();
        if live_order.is_empty() {
            return self.assemble(records, None).ok().map(|r| r.status);
        }
        let ids = self.ids(&live_order);
        let mut plan = cold.plan.clone();
        plan.tests
            .retain(|test| ids.contains(&test.test_id.as_str()));
        // The cold call ran L in its own order (the witnessing programs first): the plan's.
        let live_order = if plan.tests.is_empty() {
            live_order
        } else {
            plan.tests
                .iter()
                .filter_map(|test| self.position(&test.test_id))
                .collect()
        };
        self.assemble(records, Some((&live_order, &plan)))
            .ok()
            .map(|r| r.status)
    }

    fn corpus_error(
        &self,
        mut row: Map<String, Value>,
        error: CorpusError,
        calls: &Calls,
        executed: Vec<Value>,
    ) -> (Value, bool) {
        row.insert("status".into(), json!("error"));
        row.insert("reason".into(), json!(error.reason));
        row.insert("detail".into(), json!(error.detail));
        (finish(row, None, None, self.calls(calls), executed), true)
    }
}

/// `run`'s judgement under each projection it lists ([`crate::projected`]), for a flow that
/// declares `[[projection]]`: the listed projections with how each is judged, and what judging a
/// program reads besides the row (the front end's comparison, the baselines' ends).
struct Projected<'a> {
    listed: Vec<(ProjectionSection, Judge)>,
    /// The front end's comparison of ends under a projection (`None` for kink-flow's own, which
    /// compares a K flow's cells natively).
    vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
    /// The execution digest and the cache directory a stored baseline record is read from.
    execution: ExecutionDigest,
    cache: PathBuf,
    /// Each candidate's baseline ends as its record keeps them, read on first use.
    baselines: BTreeMap<usize, Result<BTreeSet<Pattern>, String>>,
    /// The recorded killer of each (mutation, projection), by mutation id then projection name
    /// (program ids): tried first while it kills under that projection (decision U2, per
    /// projection), from the lock's rows ([`Lock::projection_killers`]); never read from the
    /// cache, whose hints U2 rejects.
    recorded: BTreeMap<String, BTreeMap<String, String>>,
}

impl<'a> Projected<'a> {
    /// The judgement of `manifest`'s listed projections (`[run] projections`), or `None` when the
    /// flow declares no projection: its one projection, `default`, is the run's own.
    fn of(
        manifest: &FlowManifest,
        vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
        execution: ExecutionDigest,
        cache: &Path,
        recorded: BTreeMap<String, BTreeMap<String, String>>,
    ) -> Option<Self> {
        if manifest.projections.is_empty() {
            return None;
        }
        Some(Self {
            listed: listed_judges(manifest),
            vocabulary,
            execution,
            cache: cache.to_path_buf(),
            baselines: BTreeMap::new(),
            recorded,
        })
    }
}

/// The projections `run` lists (`[run] projections`), each with how it is judged
/// ([`Judge::of`]). An `accepts` projection is judged per program whatever the definition
/// declares: where it declares no `finished` end, a program whose ends are off the stop and of
/// no declared `refused` class is `unknown` under it (`no-finished-end`), and every other
/// program is decided ([`crate::projected`]). Empty for a flow that declares no projection.
fn listed_judges(manifest: &FlowManifest) -> Vec<(ProjectionSection, Judge)> {
    if manifest.projections.is_empty() {
        return Vec::new();
    }
    manifest
        .run_projections()
        .into_iter()
        .map(|projection| {
            let judge = Judge::of(&projection, manifest);
            (projection, judge)
        })
        .collect()
}

/// Whether the definition declares a `finished` end: a K flow's own `[[end]]` says so
/// (`declared`, `FlowManifest::declares_finished_end`), else the front end is asked (`vocabulary`,
/// `compare`'s, which reads the definition's declared ends) once, where a reading of acceptance
/// first needs it; `false` where neither says so.
struct Finished<'a> {
    vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
    declared: bool,
    known: OnceLock<bool>,
}

impl<'a> Finished<'a> {
    fn new(vocabulary: Option<&'a (dyn Vocabulary + Sync)>, manifest: &FlowManifest) -> Self {
        Self {
            vocabulary,
            declared: manifest.declares_finished_end(),
            known: OnceLock::new(),
        }
    }

    fn get(&self) -> bool {
        *self.known.get_or_init(|| {
            self.declared
                || self
                    .vocabulary
                    .is_some_and(Vocabulary::declares_finished_end)
        })
    }
}

/// Each candidate's stop set (Foldiboy round 2, R2-1): the channels of `[observe]` a decided
/// difference on which decides every projection judged on its program, so that the mutant's
/// request of it may end there ([`crate::results::BaselineRunner::call_ordered`]); a candidate
/// absent from the map has every channel, and its request ends at its first decided difference,
/// as before stop sets existed.
///
/// The projections judged on a program are the row's own search, which reads every channel, and
/// each listed projection whose domain holds the program and that observes something (`listed`,
/// [`listed_judges`]; a program of undecided membership is judged as one outside the domain, so
/// no projection judged there reads it). A decided difference on a channel `c` kills under the
/// run's own judgement and under every `end` or `trace` projection reading `c`, whatever the
/// mutant does next: a kill rests on facts of a prefix of the mutant's path. It decides nothing
/// under a projection that does not read `c`: an `end` projection reads the mutant's ends, which
/// only the run past the difference reaches, and another channel may still differ; an `accepts`
/// projection reads the ends alone; a definition metric reads its channel's count, which only
/// the channel's closure fixes. So the stop set is the channels read by every projection judged
/// on the program, and it is empty where one of them is an `accepts` projection, a definition
/// metric, or an `end` projection reading no channel. A `trace` projection reading no channel
/// reads nothing a run decides, and constrains nothing. A set naming every channel is no set:
/// such a program's requests are the ones a flow without projections makes.
///
/// An `accepts` projection reads a program's run to its end only where the baseline's acceptance
/// of it is decided (`rows`, `finished`): where it is not, no mutant run decides the verdict
/// ([`Search::prejudge`]), so the projection asks nothing of that program's request.
fn stop_sets(
    manifest: &FlowManifest,
    listed: &[(ProjectionSection, Judge)],
    candidates: &[Candidate<'_>],
    rows: &[ProgramRow],
    finished: &Finished<'_>,
) -> BTreeMap<usize, BTreeSet<String>> {
    let every = manifest
        .observe
        .as_ref()
        .map(|observe| {
            observe
                .channel_names()
                .map(str::to_owned)
                .collect::<BTreeSet<_>>()
        })
        .unwrap_or_default();
    if every.is_empty() {
        return BTreeMap::new();
    }
    candidates
        .iter()
        .enumerate()
        .filter_map(|(c, candidate)| {
            let decided = || {
                !matches!(
                    projected::baseline_acceptance(&rows[candidate.index].row, finished.get()),
                    crate::compare::Acceptance::NotCompared(_)
                )
            };
            program_stops(&every, listed, &manifest.programs[candidate.index], decided)
                .map(|set| (c, set))
        })
        .collect()
}

/// [`stop_sets`] of one program, whose `[observe]` has the channels `every`: `None` where the set
/// is every channel. `decided`: whether the baseline's acceptance of the program is decided,
/// asked only where an `accepts` projection holds it; one that is not constrains nothing.
fn program_stops(
    every: &BTreeSet<String>,
    listed: &[(ProjectionSection, Judge)],
    program: &Program,
    decided: impl Fn() -> bool,
) -> Option<BTreeSet<String>> {
    let mut set = every.clone();
    for (projection, judge) in listed {
        if !projection.holds(program) {
            continue;
        }
        match judge {
            Judge::Run | Judge::Unobservable(_) => {}
            Judge::Accepts if !decided() => {}
            Judge::Accepts | Judge::Count(_) => set.clear(),
            Judge::Flow(flow) => match &flow.channels {
                projected::Channels::Some(names) => {
                    set.retain(|channel| names.contains(channel));
                }
                projected::Channels::None if flow.stop => set.clear(),
                projected::Channels::All | projected::Channels::None => {}
            },
        }
    }
    (set != *every).then_some(set)
}

/// What the mutant's request of a live test tells past the run's own slots (R2-1,
/// [`projected::Request`]), where its run compared channels (kink-campaign `RunNotes::outcome`),
/// for a program whose stop set is `stops` (`None`: every channel): a request with every channel
/// that found a difference stopped reading its channels there, and its own slots are what it
/// tells, as an outcome record of it reads them (`OutcomeRecord::request_for`, step 4c).
fn request_of(
    evidence: Option<&TestEvidence>,
    stops: Option<&BTreeSet<String>>,
) -> Option<projected::Request> {
    evidence
        .and_then(|evidence| {
            let outcome = evidence.notes.outcome.as_deref()?;
            Some(projected::Request::of(outcome, &evidence.notes))
        })
        .filter(|request| stops.is_some() || !request.differs())
}

/// The mutant's observation verdict in `evidence`, where its run compared channels.
fn observation_verdict_of(
    evidence: Option<&TestEvidence>,
) -> Option<&kink_campaign::ObservationVerdict> {
    evidence.and_then(|evidence| observation_verdict(&evidence.notes))
}

/// One program a row's status reads, for the judgement under projections: a valid outcome record
/// (its mutant's ends in the ends store, if anywhere), or a live test with the mutant's evidence.
enum Executed<'r> {
    Cached(&'r OutcomeRecord),
    Live(&'r TestRun, Option<&'r TestEvidence>),
}

/// What [`Search::project_row`] judges a row's projections from: O (`order`, corpus order),
/// the search order C when it is known (`search`), the mutation's identity (the ends store's
/// directory), valid tier-1 records of O that the projections may read besides the row's
/// (`records`; one the row read is judged through `executed`), the programs the row's status
/// read (`executed`) and whether a mutant-scope failure of the row's call decided its status
/// (`scope_failure`, that failure: it dominates every test, so no program decides the row).
struct ProjectionInput<'r, 'e> {
    order: &'r [usize],
    search: Option<Vec<usize>>,
    identity: Option<Sha256Digest>,
    records: &'r [(usize, OutcomeRecord)],
    executed: &'r [(usize, Executed<'e>)],
    scope_failure: Option<MutantScopeFailure>,
}

/// What the judgement under each listed projection of a grammar row reads besides the row's own
/// search (R3; README, "Grammar edits"). A projection judged per program judges the cases its
/// domain holds by the row's rule: the reparse decides its O part first where its cases decide it
/// (`pre`, by listed index: its status before its stated cases, with the direction of a kill), and
/// otherwise the search under the projections judges the programs of its domain both grammars
/// parse, each run from the configuration the mutant's grammar gives it.
#[derive(Default)]
struct GrammarJudge {
    pre: Vec<Option<(ProjectionStatus, Option<reparse::Direction>)>>,
    /// The row's own status is decided by its cases with no program executed (a reparse kill or
    /// undecided case, every program of O rejected by both sides), or the row's call ran only to
    /// give a full row its cells: no executed program makes the row's status one no program
    /// decides, and a mutant-scope failure of a call is no conflict with the row's search, which
    /// did not run the mutant ([`Self::failure`]).
    cases_decided: bool,
    /// The row's status is one no program decides: every projection has the row's final status
    /// (set by [`Search::project_listed`]).
    mutation_level: bool,
    /// The mutant-scope failure of a call of a row whose cases decided it (`cases_decided`): the
    /// projections that needed the call have the status that failure gives their programs
    /// ([`Search::failure_status`]).
    failure: Option<MutantScopeFailure>,
}

impl GrammarJudge {
    fn pre(&self, index: usize) -> Option<&(ProjectionStatus, Option<reparse::Direction>)> {
        self.pre.get(index).and_then(Option::as_ref)
    }
}

/// What one projection judged per program needs before [`kill_decision`] decides it.
#[derive(Clone, Debug, Eq, PartialEq)]
enum ProjectionNeed {
    /// It is decided.
    Nothing,
    /// Its recorded killer, not judged yet, runs alone first (decision U2).
    Alone(usize),
    /// These programs of its domain, not judged under it (empty: none can be judged).
    Run(Vec<usize>),
    /// The search order C, which no record gives (the outcome file keeps no compiled edit) and
    /// the decision needs (several judged kills): a call of this program of its domain, judged
    /// already, gives it, as tier 1's no-witness fallback runs the mutant live.
    Order(usize),
}

/// What [`kill_decision`] decides for one projection judged per program, over its domain `order`
/// (corpus order) from its judged programs (`judged`: a verdict for each program judged under it),
/// in the search order C restricted to the domain (`search`, when C is known), with its recorded
/// killer `recorded` (decision U2), and what it needs judged while it does not decide: under
/// first-kill its recorded killer alone while that is not judged (tried first while it kills),
/// else the programs not judged, in C, before its first judged kill in C (a saving only, as the
/// canonical call is cut before the first cached kill); under `Full` every program not judged.
/// Where the decision needs C and no record gives it (`Call { records: false }`: several judged
/// kills, C unknown), a call of the domain's first judged kill in corpus order gives it (`Order`):
/// "C unknown" is a fact of the cache, which no verdict may rest on.
fn projection_need(
    order: &[usize],
    judged: &BTreeMap<usize, Verdict>,
    search: Option<&[usize]>,
    recorded: Option<usize>,
    schedule: ScheduleMode,
) -> (Tier1, ProjectionNeed) {
    let killed = |c: &usize| judged.get(c) == Some(&Verdict::Killed);
    let decision = kill_decision(
        order,
        |c| judged.contains_key(&c),
        |c| killed(&c),
        search,
        recorded,
        schedule,
    );
    if decision.decides() {
        return (decision, ProjectionNeed::Nothing);
    }
    if decision == (Tier1::Call { records: false }) {
        let first = order.iter().copied().find(killed).unwrap_or(order[0]);
        return (decision, ProjectionNeed::Order(first));
    }
    let open = |c: &usize| order.contains(c) && !judged.contains_key(c);
    let need = match (schedule, recorded.filter(open), search) {
        (ScheduleMode::FirstKill, Some(recorded), _) => ProjectionNeed::Alone(recorded),
        (ScheduleMode::FirstKill, None, Some(search)) => {
            let cut = search.iter().position(killed).unwrap_or(search.len());
            ProjectionNeed::Run(search[..cut].iter().copied().filter(open).collect())
        }
        _ => ProjectionNeed::Run(order.iter().copied().filter(open).collect()),
    };
    (decision, need)
}

/// The status of a projection judged per program from what [`kill_decision`] decides over its
/// domain: killed by the decided killer; with no killer, `timeout` where some program of its
/// domain judged under it ran on the mutant with the clock stopping it (`stopped`, why, for the
/// first in C), as the row's own status is `timeout` where no program kills and the clock
/// stopped one, else `unknown` with the reason of the first unknown program in the search order
/// (`in_order`: the domain's verdicts in C), else `survived`; `error` (`no-comparable-program`)
/// for an empty domain; [`projected::UNDECIDED`] (`projection-search`) while it needs a program
/// no call judged.
fn decision_status<'v>(
    name: &str,
    decision: &Tier1,
    mut in_order: impl Iterator<Item = &'v Verdict>,
    stopped: Option<&str>,
    id: impl Fn(usize) -> &'v str,
) -> ProjectionStatus {
    let status = |status: &str, killer: Option<&str>, reason: Option<&str>| ProjectionStatus {
        name: name.to_owned(),
        status: status.to_owned(),
        killer: killer.map(str::to_owned),
        reason: reason.map(str::to_owned),
    };
    match decision {
        Tier1::Empty => status("error", None, Some("no-comparable-program")),
        Tier1::Decided {
            killer: Some(killer),
            ..
        } => status("killed", Some(id(*killer)), None),
        Tier1::Decided { killer: None, .. } if stopped.is_some() => {
            status("timeout", None, stopped)
        }
        Tier1::Decided { killer: None, .. } => match in_order.find_map(|verdict| match verdict {
            Verdict::Unknown(reason) => Some(reason),
            _ => None,
        }) {
            Some(reason) => status("unknown", None, Some(reason)),
            None => status("survived", None, None),
        },
        Tier1::Call { .. } => status(
            projected::UNDECIDED,
            None,
            Some(projected::PROJECTION_SEARCH),
        ),
    }
}

/// The reason a grammar row's projection (`judge`) gives for its case `case` left `unknown`
/// with the case's own reason `reason`: under an `accepts` projection, `no-finished-end` where
/// that is why the case is undecided ([`reparse::Case::no_finished_end`]), the code every
/// `accepts` status undecided for that reason carries; the case's reason otherwise.
fn case_reason(judge: &Judge, case: &reparse::Case, reason: &'static str) -> &'static str {
    if matches!(judge, Judge::Accepts) && case.no_finished_end {
        projected::NO_FINISHED_END
    } else {
        reason
    }
}

/// What a rule row's `accepts` projection holds of the corpus's met stated rejections
/// ([`Search::stated_agreements`]).
#[derive(Clone, Copy, Debug, Default)]
struct StatedAgreements {
    /// Its domain holds one: an agreement.
    held: bool,
    /// Its behavioral domain leaves the membership of one undecided.
    undecided: bool,
}

/// `status` with agreements beside the programs its decision read (`held`): an agreement adds
/// no kill and no undecided program, so it moves only a domain that held no program of O
/// (`error`, `no-comparable-program`), which is then `survived`: every program of the domain
/// agrees.
fn with_agreements(mut status: ProjectionStatus, held: bool) -> ProjectionStatus {
    if held && status.status == "error" && status.reason.as_deref() == Some("no-comparable-program")
    {
        status.status = "survived".to_owned();
        status.reason = None;
    }
    status
}

/// `status` under a projection some program of O of which has a membership of its behavioral
/// domain that is not decided (`undecided`, `crate::domain`): such a program is judged as one
/// outside the domain, but it may be held, so a status that rests on every program of the domain
/// (`survived`, or `error` `no-comparable-program` for a domain that holds none of O) is
/// `unknown`, reason [`projected::DOMAIN_UNDECIDED_VERDICT`]. A kill by a held program, a
/// `timeout` and an `unknown` stand.
fn undecided_domain(mut status: ProjectionStatus, undecided: bool) -> ProjectionStatus {
    let empty =
        status.status == "error" && status.reason.as_deref() == Some("no-comparable-program");
    if undecided && (status.status == "survived" || empty) {
        status.status = "unknown".to_owned();
        status.reason = Some(projected::DOMAIN_UNDECIDED_VERDICT.to_owned());
    }
    status
}

/// The run document's `projection_domains`: for each listed projection with a `domain`, the ids
/// of the programs of the corpus its domain holds, in the manifest's order, by projection name;
/// `None` where no listed projection has a `domain` (a projection without one holds every
/// program). The lock's clock rule reads it: a baseline the clock stopped matters to an entry
/// under a projection only where its domain holds the program (`crate::clock`).
fn projection_domains(manifest: &FlowManifest) -> Option<Value> {
    let domains = manifest
        .run_projections()
        .into_iter()
        .filter(|projection| projection.domain.is_some())
        .map(|projection| {
            let held = manifest
                .programs
                .iter()
                .filter(|program| projection.holds(program))
                .map(|program| json!(program.id))
                .collect::<Vec<_>>();
            (projection.name, Value::Array(held))
        })
        .collect::<Map<_, _>>();
    (!manifest.projections.is_empty() && !domains.is_empty()).then_some(Value::Object(domains))
}

/// The run document's `projection_domains_undecided`: for each listed projection with a
/// behavioral domain (`hits`, `excludes_hit`) that leaves some program's membership undecided,
/// the programs in the manifest's order, `{program, detail, clock_stopped}` (`clock_stopped`
/// `baseline` or `search` where the answer membership rests on is of a run the clock stopped,
/// else null), by projection name; `None` where there is none. Such a program is judged under
/// the projection as one outside its domain is, and is not in `projection_domains`; the lock's
/// clock rule reads one whose membership the clock left undecided as a stopped baseline the
/// projection may hold (`crate::clock`).
fn projection_domains_undecided(manifest: &FlowManifest) -> Option<Value> {
    let undecided = manifest
        .run_projections()
        .into_iter()
        .filter(ProjectionSection::is_behavioral)
        .filter_map(|projection| {
            let programs = manifest
                .programs
                .iter()
                .filter_map(|program| match projection.membership(program) {
                    Membership::Undecided {
                        detail,
                        clock_stopped,
                    } => Some(json!({"program": program.id, "detail": detail,
                                     "clock_stopped": clock_stopped})),
                    _ => None,
                })
                .collect::<Vec<_>>();
            (!programs.is_empty()).then_some((projection.name, Value::Array(programs)))
        })
        .collect::<Map<_, _>>();
    (!undecided.is_empty()).then_some(Value::Object(undecided))
}

/// Notes in `stopped` each of `sources` whose run on the mutant the clock stopped (a failed test
/// of kind `time-limit`, or a compared one with a `timeout` slot: what `crate::clock` reads as a
/// stopped run from its executed entry), a later run of a program replacing an earlier; a test
/// skipped after a kill is no run. A cached record never holds a timeout.
fn note_stopped(stopped: &mut BTreeSet<usize>, sources: &[&(usize, Executed<'_>)]) {
    for (c, source) in sources.iter().copied() {
        let clock = match source {
            Executed::Live(TestRun::SkippedAfterKill, _) => continue,
            Executed::Live(TestRun::Failed(kind), _) => kind.status() == MutantStatus::Timeout,
            Executed::Live(TestRun::Compared(outcomes), _) => {
                outcomes.contains(&OracleOutcome::Timeout)
            }
            Executed::Cached(_) => false,
        };
        if clock {
            stopped.insert(*c);
        } else {
            stopped.remove(c);
        }
    }
}

/// Notes in `stopped` each of `sources` whose mutant request the clock stopped past the run's
/// first difference (R2-1: a request a narrower projection needed past it, whose end slots are
/// `timeout` or whose part past it failed by the clock), a later run of a program replacing an
/// earlier. Such a run is not stopped for the run's own slots, which its first difference
/// decided, but it is for a projection that reads past it.
fn note_stopped_past(stopped: &mut BTreeSet<usize>, sources: &[&(usize, Executed<'_>)]) {
    for (c, source) in sources.iter().copied() {
        let clock = match source {
            Executed::Live(TestRun::SkippedAfterKill, _) => continue,
            Executed::Live(_, Some(evidence)) => {
                evidence.notes.outcome.as_deref().is_some_and(|outcome| {
                    outcome.outcomes.contains(&OracleOutcome::Timeout)
                        || outcome.evidence.as_ref().is_some_and(|request| {
                            matches!(
                                &request.run,
                                kink_campaign::SideRun::Failed(kind)
                                    if kind.status() == MutantStatus::Timeout
                            )
                        })
                })
            }
            Executed::Live(_, None) | Executed::Cached(_) => false,
        };
        if clock {
            stopped.insert(*c);
        } else {
            stopped.remove(c);
        }
    }
}

/// An entry's `projections` from its verdict names, in listed order.
fn names_value(names: &[(String, &'static str)]) -> Value {
    projected::entry_value(
        &names
            .iter()
            .map(|(name, verdict)| (name.as_str(), *verdict))
            .collect::<Vec<_>>(),
    )
}

/// The mutant's ends of one executed program, for a cells re-judgement.
enum EndsAt {
    /// A complete-or-not record of them.
    Record(MutantEnds),
    /// A live run that gave none to compare: why (a judged program, `unknown`).
    Unusable(String),
    /// A cached program with no ends record: not judged.
    Missing,
}

impl Search<'_, '_> {
    /// Each listed projection's status in `row` (`projections`), and each executed entry's
    /// verdict under each (`projections`); nothing when the flow declares no projection or this
    /// search judges none.
    ///
    /// The programs judged first are those the row's status read (`input.executed`, by candidate;
    /// a later entry for a program replaces an earlier, as its executed entry does) and the valid
    /// tier-1 records the row did not read (`input.records`). Then, while some projection needs a
    /// program of its domain that is not judged under it ([`projection_need`]: the
    /// row's search stopped at its first kill, or a record has no mutant ends record), one
    /// campaign call runs those programs, its records are written as the row's are, and its
    /// tests are judged under every projection; the programs judged only for the projections
    /// are the row's `projection_search` ([`Search::projection_search_value`]). Each projection
    /// judged per program then has the status [`kill_decision`] gives over its domain, with its
    /// recorded killer ([`Projected::recorded`], decision U2). Returns whether a call of the
    /// projections' search met a corpus error: the run then stops after this row, whose own
    /// status, killer and reason stay.
    fn project_row(
        &mut self,
        row: &mut Value,
        mutation: &Mutation,
        generation: Option<&CandidateGeneration<'_>>,
        input: &ProjectionInput<'_, '_>,
    ) -> bool {
        let Some(mut projected) = self.projected.take() else {
            return false;
        };
        let listed = std::mem::take(&mut projected.listed);
        let error = self.project_listed(&mut projected, &listed, row, mutation, generation, input);
        projected.listed = listed;
        self.projected = Some(projected);
        error
    }

    /// [`Search::project_row`] with the listed projections taken out of `projected`.
    fn project_listed(
        &mut self,
        projected: &mut Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        row: &mut Value,
        mutation: &Mutation,
        generation: Option<&CandidateGeneration<'_>>,
        input: &ProjectionInput<'_, '_>,
    ) -> bool {
        // A row whose status no program decides has it under every projection: no program ran,
        // a status no run gives (invalid, unkillable, equivalent, not-admitted), or a
        // mutant-scope failure, which dominates every test. A `timeout` or an `error` its
        // programs decide is judged per projection, on the projection's domain, as any other.
        // A grammar row its cases decide (R3) is decided by its cases, not by a program: its
        // projections are judged per program whatever ran, and a mutant-scope failure is the
        // failure of the runs its projections need ([`GrammarJudge::failure`]).
        let cases_decided = self
            .grammar
            .as_ref()
            .is_some_and(|grammar| grammar.cases_decided);
        let decisive = |failure: &MutantScopeFailure| {
            !matches!(
                failure,
                MutantScopeFailure::Infrastructure | MutantScopeFailure::LoweringTimeLimit
            )
        };
        let mutation_level = !cases_decided
            && (!matches!(
                row["status"].as_str(),
                Some("killed" | "survived" | "unknown" | "timeout" | "error")
            ) || input.executed.is_empty()
                || input.scope_failure.is_some());
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.mutation_level = mutation_level;
            if cases_decided {
                grammar.failure = input.scope_failure.filter(decisive);
            }
        }
        let read = input
            .executed
            .iter()
            .map(|(c, _)| *c)
            .collect::<BTreeSet<_>>();
        // The records the row did not read, then the row's programs.
        let extra = input
            .records
            .iter()
            .filter(|(c, _)| !read.contains(c))
            .map(|(c, record)| (*c, Executed::Cached(record)))
            .collect::<Vec<_>>();
        let sources = if mutation_level {
            input.executed.iter().collect::<Vec<_>>()
        } else {
            extra.iter().chain(input.executed).collect::<Vec<_>>()
        };
        let domains = self.domains(listed, input.order);
        let mut judged = vec![BTreeMap::<usize, Verdict>::new(); listed.len()];
        let named = self.judge_all(
            projected,
            listed,
            &domains,
            &sources,
            input.identity,
            &mut judged,
        );
        self.prejudge(listed, &domains, &mut judged);
        // The programs whose run on the mutant the clock stopped, among those judged.
        let mut stopped = BTreeSet::new();
        note_stopped(&mut stopped, &sources);
        let mut stopped_past = BTreeSet::new();
        note_stopped_past(&mut stopped_past, &sources);
        let mut search = input.search.clone();
        let mut calls = Calls::new();
        let mut live = Vec::<(usize, Value)>::new();
        let mut error = None;
        loop {
            if mutation_level {
                break;
            }
            let programs = self.projection_round(
                projected,
                listed,
                &domains,
                &judged,
                search.as_deref(),
                mutation,
            );
            if programs.is_empty() {
                break;
            }
            // A memo's row reaches here only when no projection needs a call
            // ([`Search::projections_need_a_call`]).
            let Some(generation) = generation else {
                break;
            };
            let ordered = search.is_some();
            let call = match self.call(generation, &programs) {
                (wall_ms, Err(failure)) => {
                    calls.push((programs, json!("error"), wall_ms));
                    error = Some(failure);
                    break;
                }
                (wall_ms, Ok(call)) => {
                    calls.push((
                        call.order.clone(),
                        json!(status_name(call.mutant.report.status)),
                        wall_ms,
                    ));
                    // The row's search ran this mutant (its own call, or valid outcome records
                    // under the same key), so a failure that stops it before any test, a fact of
                    // the mutant, contradicts it, as `assemble` finds for the row's own calls;
                    // the host's `infrastructure` failure and a lowering time limit (a clock) do
                    // not, and leave the projections that needed the call `undecided`. A grammar
                    // row its cases decided ran no mutant: the failure is that of the runs its
                    // projections need.
                    if let Some(failure) = call.mutant.plan.mutant_failure.filter(decisive) {
                        if cases_decided {
                            if let Some(grammar) = self.grammar.as_mut() {
                                grammar.failure = Some(failure);
                            }
                            break;
                        }
                        error = Some(CorpusError {
                            reason: "outcome-conflict".into(),
                            detail: format!(
                                "a call of the search under the projections over {:?} did not \
                                 run the mutant ({}), which the row's own search ran (its call or \
                                 its cached outcomes): run `{} --verify`",
                                self.ids(&programs),
                                kebab(&format!("{failure:?}")),
                                self.spelling.command(Verb::Run)
                            ),
                        });
                        break;
                    }
                    call
                }
            };
            if search.is_none() {
                search = call
                    .witness
                    .as_ref()
                    .map(|w| self.search_order(input.order, w));
            }
            let causes = entry_causes(
                &call,
                self.runner.end_reader(),
                self.spec.result.slots(),
                self.manifest.budget,
            );
            let opens = entry_opens(&call);
            let records = self.live_records(&call.mutant, &call.differences, &causes, &opens);
            let ends = self.live_ends(&call.mutant);
            self.write_records(
                input.identity,
                mutation,
                row.as_object_mut().expect("a row is an object"),
                &records,
                &ends,
                call.witness.as_ref(),
            );
            let before = judged.iter().map(BTreeMap::len).sum::<usize>();
            let tests = self.live_executed(&call.mutant);
            let tests = tests.iter().collect::<Vec<_>>();
            let verdicts = self.judge_all(
                projected,
                listed,
                &domains,
                &tests,
                input.identity,
                &mut judged,
            );
            note_stopped(&mut stopped, &tests);
            note_stopped_past(&mut stopped_past, &tests);
            // A projection's search entry: no KORE, its kill is not the row's. A test the call
            // skipped after its kill is judged under no projection and listed nowhere.
            for mut entry in executed_entries(
                &call,
                self.runner.end_reader(),
                self.spec.result.slots(),
                self.manifest.budget,
                None,
            ) {
                let Some(c) = entry["program"].as_str().and_then(|id| self.position(id)) else {
                    continue;
                };
                let Some(names) = verdicts.get(&c).filter(|names| {
                    names
                        .iter()
                        .any(|(_, verdict)| !projected::unjudged_verdict(verdict))
                }) else {
                    continue;
                };
                entry["projections"] = names_value(names);
                live.retain(|(again, _)| *again != c);
                live.push((c, entry));
            }
            if judged.iter().map(BTreeMap::len).sum::<usize>() == before
                && (ordered || search.is_none())
            {
                // Nothing new is judged and no search order learnt (a mutant-scope failure ran
                // no test).
                break;
            }
        }
        let ids = search.as_deref().unwrap_or(input.order);
        let statuses = listed
            .iter()
            .enumerate()
            .map(|(index, (projection, judge))| match judge {
                _ if mutation_level => ProjectionStatus::of_row(&projection.name, row),
                Judge::Run if projection.domain.is_none() => {
                    ProjectionStatus::of_row(&projection.name, row)
                }
                Judge::Unobservable(reason) => ProjectionStatus {
                    name: projection.name.clone(),
                    status: "unknown".to_owned(),
                    killer: None,
                    reason: Some((*reason).to_owned()),
                },
                // A grammar row's projection whose O part its cases decide (R3).
                _ if self
                    .grammar
                    .as_ref()
                    .and_then(|grammar| grammar.pre(index))
                    .is_some() =>
                {
                    self.grammar
                        .as_ref()
                        .and_then(|grammar| grammar.pre(index))
                        .map(|(status, _)| status.clone())
                        .expect("a decided O part")
                }
                Judge::Run | Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => {
                    let (decision, _) = self.projection_decision(
                        projected,
                        projection,
                        &domains[index],
                        &judged[index],
                        search.as_deref(),
                        mutation,
                    );
                    // The clock's rule over the programs judged under it (`crate::clock`); a
                    // projection judged flow-side reads the request past the first difference
                    // too.
                    let past = !matches!(judge, Judge::Run);
                    let clock = ids
                        .iter()
                        .find(|c| {
                            domains[index].contains(c)
                                && judged[index].contains_key(c)
                                && (stopped.contains(c) || (past && stopped_past.contains(c)))
                        })
                        .map(|c| {
                            // R3-2: a request the clock stopped past its first difference says so.
                            let past = if stopped.contains(c) {
                                ""
                            } else {
                                " past its first difference"
                            };
                            format!(
                                "the clock (budget.time_ms) stopped the mutant's run of {}{past}",
                                self.candidates[*c].id
                            )
                        });
                    // Under an `accepts` projection a row's met stated rejections it reads nothing
                    // of are agreements of the domain beside O (`Self::stated_agreements`).
                    let stated = matches!(judge, Judge::Accepts)
                        .then(|| self.stated_agreements(projection, self.grammar.is_some()))
                        .unwrap_or_default();
                    let undecided = input.order.iter().any(|c| {
                        projection
                            .membership(&self.manifest.programs[self.candidates[*c].index])
                            .is_undecided()
                    }) || stated.undecided;
                    let status = decision_status(
                        &projection.name,
                        &decision,
                        ids.iter()
                            .filter(|c| domains[index].contains(c))
                            .filter_map(|c| judged[index].get(c)),
                        clock.as_deref(),
                        |c| self.candidates[c].id,
                    );
                    undecided_domain(with_agreements(status, stated.held), undecided)
                }
            })
            .collect::<Vec<_>>();
        row["projections"] = json!(
            statuses
                .iter()
                .map(ProjectionStatus::value)
                .collect::<Vec<_>>()
        );
        if let Some(entries) = row["executed"].as_array_mut() {
            for entry in entries {
                if let Some(names) = entry["program"]
                    .as_str()
                    .and_then(|id| self.position(id))
                    .filter(|c| read.contains(c))
                    .and_then(|c| named.get(&c))
                {
                    entry["projections"] = names_value(names);
                }
            }
        }
        // The records judged only for the projections, in the search order, then the calls'
        // tests.
        let mut entries = ids
            .iter()
            .filter(|c| !mutation_level && !read.contains(c))
            .filter(|c| !live.iter().any(|(again, _)| again == *c))
            .filter(|c| judged.iter().any(|verdicts| verdicts.contains_key(c)))
            .filter_map(|c| {
                let (_, record) = input.records.iter().find(|(r, _)| r == c)?;
                let mut entry = self.cached_entry(*c, record);
                if let Some(names) = named.get(c) {
                    entry["projections"] = names_value(names);
                }
                Some(entry)
            })
            .collect::<Vec<_>>();
        entries.extend(live.into_iter().map(|(_, entry)| entry));
        if !entries.is_empty() || !calls.is_empty() || error.is_some() {
            row["projection_search"] =
                self.projection_search_value(&calls, entries, error.as_ref());
        }
        error.is_some()
    }

    /// The row's `projection_search`: the calls of the projections' search (`calls`,
    /// `call_wall_ms`, as the row's own), the programs judged only for the projections
    /// (`executed`) and, when a call met one, the corpus error (`error`, `{reason, detail}`).
    fn projection_search_value(
        &self,
        calls: &Calls,
        executed: Vec<Value>,
        error: Option<&CorpusError>,
    ) -> Value {
        let (calls, wall_ms) = self.calls(calls);
        let mut value = json!({
            "calls": calls,
            "call_wall_ms": wall_ms,
            "executed": executed,
        });
        if let Some(error) = error {
            value["error"] = json!({"reason": error.reason, "detail": error.detail});
        }
        value
    }

    /// The programs of `order` (O, corpus order) each listed projection's `domain` holds.
    fn domains(
        &self,
        listed: &[(ProjectionSection, Judge)],
        order: &[usize],
    ) -> Vec<BTreeSet<usize>> {
        listed
            .iter()
            .map(|(projection, _)| {
                order
                    .iter()
                    .copied()
                    .filter(|c| {
                        projection.holds(&self.manifest.programs[self.candidates[*c].index])
                    })
                    .collect()
            })
            .collect()
    }

    /// Judges each of `sources` (a later one for a program replaces an earlier) under every
    /// listed projection whose domain holds its program, into `judged` (one map per projection);
    /// returns, by program, each projection's verdict name ([`Verdict::name`], or
    /// [`projected::OUTSIDE_DOMAIN_VERDICT`] outside its domain) in listed order, for the entries.
    fn judge_all(
        &self,
        projected: &mut Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        sources: &[&(usize, Executed<'_>)],
        identity: Option<Sha256Digest>,
        judged: &mut [BTreeMap<usize, Verdict>],
    ) -> BTreeMap<usize, Vec<(String, &'static str)>> {
        let mut last = BTreeMap::<usize, &Executed<'_>>::new();
        for (c, source) in sources.iter().copied() {
            last.insert(*c, source);
        }
        let mut named = BTreeMap::<usize, Vec<(String, &'static str)>>::new();
        for (index, (projection, judge)) in listed.iter().enumerate() {
            for (&c, source) in &last {
                if !domains[index].contains(&c) {
                    // As `compare` names a view outside its domain (`outside-domain`): neither
                    // judged nor counted. A program whose membership of a behavioral domain is
                    // not decided is judged so too, and named apart (`domain-undecided`).
                    if !matches!(judge, Judge::Unobservable(_)) {
                        let program = &self.manifest.programs[self.candidates[c].index];
                        let verdict = if projection.membership(program).is_undecided() {
                            projected::DOMAIN_UNDECIDED_VERDICT
                        } else {
                            projected::OUTSIDE_DOMAIN_VERDICT
                        };
                        named
                            .entry(c)
                            .or_default()
                            .push((projection.name.clone(), verdict));
                    }
                    continue;
                }
                if let Some(verdict) = self.judge(projected, projection, judge, c, source, identity)
                {
                    named
                        .entry(c)
                        .or_default()
                        .push((projection.name.clone(), verdict.name()));
                    judged[index].insert(c, verdict);
                }
            }
        }
        named
    }

    /// The verdict of candidate `c` under `projection` from `source`; `None` where it is not
    /// judged (a projection that observes nothing, a test skipped after the run's kill, a cells
    /// difference or an acceptance whose mutant ends no store holds).
    ///
    /// An `unknown` verdict judged from a request that something ended past the run's first
    /// difference (the work bound, the clock, a failure, or an exclusion of its run past that
    /// point) gives that as its reason, with, under a metric, the count the request reached and
    /// the baseline's (Foldiboy round 3, R3-2, [`projected::Request::past_reason`]): live and
    /// cached alike, since both read the request's members. Where that is not why the verdict is
    /// undecided (a metric whose baseline has no count, a point the request reached that is not
    /// decided, [`projected::Request::past_explains`]) the verdict keeps its own reason.
    fn judge(
        &self,
        projected: &mut Projected<'_>,
        projection: &ProjectionSection,
        judge: &Judge,
        c: usize,
        source: &Executed<'_>,
        identity: Option<Sha256Digest>,
    ) -> Option<Verdict> {
        let verdict = self.judge_source(projected, projection, judge, c, source, identity)?;
        // An acceptance the definition's missing `finished` end leaves undecided is undecided
        // however far the request went.
        if !matches!(verdict, Verdict::Unknown(_))
            || matches!(judge, Judge::Run | Judge::Unobservable(_))
            || verdict == Verdict::Unknown(projected::NO_FINISHED_END.to_owned())
        {
            return Some(verdict);
        }
        let request = match source {
            Executed::Live(TestRun::Compared(_), evidence) => {
                request_of(*evidence, self.stops_of(c))
            }
            Executed::Cached(record) => record.request_for(self.stops_of(c)).cloned(),
            Executed::Live(..) => None,
        };
        let Some(request) = request else {
            return Some(verdict);
        };
        let baseline = match judge {
            Judge::Count(count) => self.rows[self.candidates[c].index]
                .record
                .as_ref()
                .and_then(|record| crate::metric::definition_value(count, record).ok()),
            _ => None,
        };
        if !request.past_explains(judge, baseline.is_some()) {
            return Some(verdict);
        }
        let then = match judge {
            Judge::Count(count) => {
                let reached = request
                    .channel(count.channel())
                    .and_then(|channel| channel.count)
                    .map(|(reached, _)| format!("count {reached}"));
                let baseline = baseline.map(|baseline| format!("baseline {baseline}"));
                let parts = reached.into_iter().chain(baseline).collect::<Vec<_>>();
                (!parts.is_empty()).then(|| parts.join(", "))
            }
            _ => None,
        };
        Some(
            request
                .past_reason(self.candidates[c].id, then.as_deref())
                .map_or(verdict, Verdict::Unknown),
        )
    }

    /// [`Self::judge`] before an `unknown` reason names what ended the request past its first
    /// difference.
    fn judge_source(
        &self,
        projected: &mut Projected<'_>,
        projection: &ProjectionSection,
        judge: &Judge,
        c: usize,
        source: &Executed<'_>,
        identity: Option<Sha256Digest>,
    ) -> Option<Verdict> {
        let id = self.candidates[c].id;
        match (judge, source) {
            (Judge::Unobservable(_), _) | (_, Executed::Live(TestRun::SkippedAfterKill, _)) => None,
            (_, Executed::Live(TestRun::Failed(kind), _)) => Some(Verdict::Unknown(format!(
                "the mutant's run failed (`{}`)",
                kebab(&format!("{kind:?}"))
            ))),
            (Judge::Run, Executed::Live(TestRun::Compared(outcomes), _)) => {
                Some(Verdict::of_run(outcomes))
            }
            (Judge::Run, Executed::Cached(record)) => Some(Verdict::of_run(&record.slots)),
            (Judge::Accepts, Executed::Live(run @ TestRun::Compared(_), evidence)) => self
                .accepts_verdict(c, || {
                    evidence
                        .and_then(|evidence| MutantEnds::of_request(id, run, evidence))
                        .map_or_else(
                            || {
                                EndsAt::Unusable(
                                    "the mutant's run gave no ends to read (a slot or side timed \
                                     out or failed, or its judgement was refused)"
                                        .to_owned(),
                                )
                            },
                            EndsAt::Record,
                        )
                }),
            (Judge::Accepts, Executed::Cached(record)) => self.accepts_verdict(c, || {
                if record.slots.is_empty()
                    || record.slots.iter().any(|slot| {
                        matches!(
                            slot,
                            OracleOutcome::Timeout
                                | OracleOutcome::Error
                                | OracleOutcome::Incomparable
                        )
                    })
                {
                    // No run with such a slot has an ends record (`MutantEnds::of`).
                    return EndsAt::Unusable(
                        "the mutant's run gave no ends to read (a slot timed out, failed or \
                             was incomparable)"
                            .to_owned(),
                    );
                }
                self.stored_ends(identity, c)
            }),
            (Judge::Count(count), Executed::Live(run @ TestRun::Compared(outcomes), evidence)) => {
                let position =
                    observation_verdict_of(*evidence).and_then(|verdict| verdict.position.as_ref());
                let request = request_of(*evidence, self.stops_of(c));
                let read = request
                    .as_ref()
                    .and_then(|request| request.channel(count.channel()));
                let slot = read.map_or_else(
                    || projected::ObservationSlot {
                        outcome: outcomes.get(2).copied(),
                        channel: position.map(|position| position.channel.clone()),
                        index: position.map(|position| position.index),
                        at_end: position.is_some_and(|position| position.at_end),
                        of_sets: position.is_some_and(|position| position.outside.is_some()),
                        horizon: observation_verdict_of(*evidence)
                            .is_some_and(|verdict| verdict.horizon.contains_key(count.channel())),
                        log: self.counts_a_log(count),
                        undefined: None,
                        count: None,
                        passed: None,
                        reached: None,
                    },
                    |read| projected::ObservationSlot::of_channel(read, self.counts_a_log(count)),
                );
                self.count_verdict(c, count, slot, || {
                    evidence
                        .and_then(|evidence| MutantEnds::of_request(id, run, evidence))
                        .map_or_else(
                            || {
                                EndsAt::Unusable(
                                    "the mutant's run gave no record of its ends (a slot or side \
                                     timed out or failed, or its judgement was refused)"
                                        .to_owned(),
                                )
                            },
                            EndsAt::Record,
                        )
                })
            }
            (Judge::Count(count), Executed::Cached(record)) => {
                let position = &record.observation["position"];
                let read = record
                    .request_for(self.stops_of(c))
                    .and_then(|request| request.channel(count.channel()));
                let slot = read.map_or_else(
                    || projected::ObservationSlot {
                        outcome: record.slots.get(2).copied(),
                        channel: position["channel"].as_str().map(str::to_owned),
                        index: position["index"]
                            .as_u64()
                            .and_then(|index| usize::try_from(index).ok()),
                        at_end: position["at_end"] == true,
                        of_sets: position
                            .get("outside")
                            .is_some_and(|outside| !outside.is_null()),
                        horizon: record.observation["horizon"].get(count.channel()).is_some(),
                        log: self.counts_a_log(count),
                        undefined: None,
                        count: None,
                        passed: None,
                        reached: None,
                    },
                    |read| projected::ObservationSlot::of_channel(read, self.counts_a_log(count)),
                );
                self.count_verdict(c, count, slot, || self.stored_ends(identity, c))
            }
            (Judge::Flow(flow), Executed::Live(run @ TestRun::Compared(outcomes), evidence)) => {
                let channel = evidence
                    .and_then(|evidence| observation_verdict(&evidence.notes))
                    .and_then(|verdict| verdict.position.as_ref())
                    .map(|position| position.channel.clone());
                let request = request_of(*evidence, self.stops_of(c));
                projected::verdict_of(flow, outcomes, channel.as_deref(), request.as_ref(), || {
                    let ends = evidence
                        .and_then(|evidence| MutantEnds::of_request(id, run, evidence))
                        .map_or_else(
                            || {
                                EndsAt::Unusable(
                                    "the mutant's run gave no ends to compare (a slot or side \
                                     timed out or failed, or its judgement was refused)"
                                        .to_owned(),
                                )
                            },
                            EndsAt::Record,
                        );
                    self.cells_verdict(projected, projection, c, ends)
                })
            }
            (Judge::Flow(flow), Executed::Cached(record)) => {
                let channel = record.observation["position"]["channel"].as_str();
                let request = record.request_for(self.stops_of(c));
                // A record whose request this program's own (cut) request does not reach holds
                // ends that request does not reach either: the program is then judged live where
                // a cells difference needs its ends (step 4c).
                let reached = request.is_some() || record.request.is_none();
                projected::verdict_of(flow, &record.slots, channel, request, || {
                    let ends = if reached {
                        self.stored_ends(identity, c)
                    } else {
                        EndsAt::Missing
                    };
                    self.cells_verdict(projected, projection, c, ends)
                })
            }
        }
    }

    /// What [`kill_decision`] decides for `projection` over its domain (`domain`, candidates)
    /// from its judged programs (`judged`), in the search order `search` restricted to the
    /// domain, with the projection's recorded killer for `mutation` (decision U2), and what it
    /// needs judged while it does not decide ([`projection_need`]).
    fn projection_decision(
        &self,
        projected: &Projected<'_>,
        projection: &ProjectionSection,
        domain: &BTreeSet<usize>,
        judged: &BTreeMap<usize, Verdict>,
        search: Option<&[usize]>,
        mutation: &Mutation,
    ) -> (Tier1, ProjectionNeed) {
        let order = domain.iter().copied().collect::<Vec<_>>();
        let search = search.map(|search| {
            search
                .iter()
                .copied()
                .filter(|c| domain.contains(c))
                .collect::<Vec<_>>()
        });
        let recorded = projected
            .recorded
            .get(&mutation.id)
            .and_then(|killers| killers.get(&projection.name))
            .and_then(|program| self.position(program));
        projection_need(&order, judged, search.as_deref(), recorded, self.schedule)
    }

    /// The programs the next call of the projections' search runs, in the search order `search`
    /// (corpus order while C is unknown): the recorded killers some projection needs alone, else
    /// every program some projection needs; empty when no projection needs one.
    fn projection_round(
        &self,
        projected: &Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        judged: &[BTreeMap<usize, Verdict>],
        search: Option<&[usize]>,
        mutation: &Mutation,
    ) -> Vec<usize> {
        let mut alone = BTreeSet::new();
        let mut run = BTreeSet::new();
        for (index, (projection, judge)) in listed.iter().enumerate() {
            let searched = match judge {
                Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => true,
                Judge::Run => projection.domain.is_some(),
                Judge::Unobservable(_) => false,
            };
            // A grammar row's projection whose O part its cases decide needs no run, but under
            // `Full`, where each run of its domain is a cell (R3).
            let decided = self
                .grammar
                .as_ref()
                .is_some_and(|grammar| grammar.pre(index).is_some());
            if !searched || (decided && self.schedule != ScheduleMode::Full) {
                continue;
            }
            match self
                .projection_decision(
                    projected,
                    projection,
                    &domains[index],
                    &judged[index],
                    search,
                    mutation,
                )
                .1
            {
                ProjectionNeed::Nothing => {}
                ProjectionNeed::Alone(c) => {
                    alone.insert(c);
                }
                ProjectionNeed::Run(programs) => run.extend(programs),
                ProjectionNeed::Order(c) => {
                    run.insert(c);
                }
            }
        }
        let programs = if alone.is_empty() { run } else { alone };
        let mut programs = programs.into_iter().collect::<Vec<_>>();
        if let Some(search) = search {
            programs.sort_by_key(|c| search.iter().position(|s| s == c));
        }
        programs
    }

    /// Whether the projections' search of a row tier 1 decides from `records` (every valid record
    /// of O) needs a campaign call: a memo's facts carry no generation, so such a row is resolved
    /// live ([`Search::search_facts`]). The same judgement [`Search::project_row`] makes.
    fn projections_need_a_call(
        &mut self,
        mutation: &Mutation,
        order: &[usize],
        search: Option<&[usize]>,
        identity: Option<Sha256Digest>,
        records: &[(usize, OutcomeRecord)],
    ) -> bool {
        let Some(mut projected) = self.projected.take() else {
            return false;
        };
        let listed = std::mem::take(&mut projected.listed);
        let sources = records
            .iter()
            .map(|(c, record)| (*c, Executed::Cached(record)))
            .collect::<Vec<_>>();
        let domains = self.domains(&listed, order);
        let mut judged = vec![BTreeMap::<usize, Verdict>::new(); listed.len()];
        self.judge_all(
            &mut projected,
            &listed,
            &domains,
            &sources.iter().collect::<Vec<_>>(),
            identity,
            &mut judged,
        );
        self.prejudge(&listed, &domains, &mut judged);
        let need = !self
            .projection_round(&projected, &listed, &domains, &judged, search, mutation)
            .is_empty();
        projected.listed = listed;
        self.projected = Some(projected);
        need
    }

    /// Each program of an `accepts` projection's domain (`domains`) whose baseline acceptance is
    /// not decided, judged with no run into `judged` where nothing judged it: an `accepts`
    /// verdict needs both sides decided, so no mutant run decides it, and it is `unknown` with
    /// the baseline's reason ([`Self::accepts_verdict`], [`projected::unknown_reason`]:
    /// `no-finished-end` where the definition's missing `finished` end is why). So the search
    /// under the projections runs no such program for it, and its stop set does not wait on it
    /// ([`stop_sets`]).
    fn prejudge(
        &self,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        judged: &mut [BTreeMap<usize, Verdict>],
    ) {
        for (index, (_, judge)) in listed.iter().enumerate() {
            if !matches!(judge, Judge::Accepts) {
                continue;
            }
            for &c in &domains[index] {
                if judged[index].contains_key(&c) {
                    continue;
                }
                let row = &self.rows[self.candidates[c].index].row;
                if let crate::compare::Acceptance::NotCompared(reason) =
                    projected::baseline_acceptance(row, self.finished.get())
                {
                    judged[index].insert(c, Verdict::Unknown(projected::unknown_reason(&reason)));
                }
            }
        }
    }

    /// The tests of a live call's run, each with the mutant's evidence of its pair, by candidate.
    fn live_executed<'r>(&self, run: &'r MutantRun) -> Vec<(usize, Executed<'r>)> {
        run.plan
            .tests
            .iter()
            .filter_map(|test| {
                let evidence = run
                    .evidence
                    .iter()
                    .find(|evidence| evidence.test_id == test.test_id);
                Some((
                    self.position(&test.test_id)?,
                    Executed::Live(&test.run, evidence),
                ))
            })
            .collect()
    }

    /// A row with no `projections` yet (a row no program decides: invalid, unkillable,
    /// equivalent, a corpus error, ...) gets the row's own status under every listed projection,
    /// when this search judges under projections.
    fn fill_projections(&self, row: &mut Value) {
        let Some(projected) = &self.projected else {
            return;
        };
        if row.get("projections").is_none() {
            row["projections"] = json!(
                projected
                    .listed
                    .iter()
                    .map(|(projection, _)| ProjectionStatus::of_row(&projection.name, row).value())
                    .collect::<Vec<_>>()
            );
        }
        ensure_directions(row);
    }

    /// The mutant's ends record of candidate `c` in the ends store, where it serves the program's
    /// bound of polls; [`EndsAt::Missing`] otherwise.
    fn stored_ends(&self, identity: Option<Sha256Digest>, c: usize) -> EndsAt {
        self.ends
            .as_ref()
            .zip(identity)
            .and_then(|(store, identity)| {
                store.read(identity, &self.candidates[c].digest.to_string())
            })
            .filter(|ends| ends.polls.serves(self.poll_bound(&self.candidates[c])))
            .map_or(EndsAt::Missing, EndsAt::Record)
    }

    /// The verdict of candidate `c` under an `accepts` projection ([`projected::accepts_verdict`]):
    /// the baseline's acceptance from its program row first, so that a program whose baseline
    /// accepts nothing knowable reads no mutant end; then the mutant's from its ends (`ends`),
    /// classed by the front end's renderer, the baseline definition's functions of its ends.
    /// `None` where the mutant's ends are not at hand (a cached program with no ends record).
    fn accepts_verdict(&self, c: usize, ends: impl FnOnce() -> EndsAt) -> Option<Verdict> {
        let finished = self.finished.get();
        let baseline =
            projected::baseline_acceptance(&self.rows[self.candidates[c].index].row, finished);
        if let crate::compare::Acceptance::NotCompared(reason) = &baseline {
            return Some(Verdict::Unknown(projected::unknown_reason(reason)));
        }
        let mutant = match ends() {
            EndsAt::Record(ends) => projected::mutant_acceptance(
                &ends,
                &self.spec.result,
                self.manifest.stop.is_some(),
                finished,
                |ends| {
                    self.spec.declared_ends(
                        &self.manifest.end_renderer,
                        ends,
                        &self.spec.result.not_compared,
                    )
                },
            ),
            EndsAt::Unusable(reason) => Err(reason),
            EndsAt::Missing => return None,
        };
        Some(projected::accepts_verdict(&baseline, mutant))
    }

    /// Whether the channel `count` counts is a log of `[observe]` (read again where a path
    /// ends, `projected::ObservationSlot::log`).
    fn counts_a_log(&self, count: &crate::manifest::Count) -> bool {
        self.manifest
            .observe
            .as_ref()
            .is_some_and(|observe| observe.logs.iter().any(|log| log.name == count.channel()))
    }

    /// The verdict of candidate `c` under a definition-sourced metric counting `count`
    /// ([`projected::count_verdict`]): the baseline's count from the program's current result
    /// record, and the mutant's observation slot (`slot`), which a live run and an outcome record
    /// state alike; where the slot reads a closure below the baseline's count
    /// ([`projected::ObservationSlot::reads_closure`]), whether the mutant's every path takes an
    /// undefined step, from its ends record (`ends`; the runner closes the channel by UNDEF
    /// exactly where the run's ends are empty and a path takes one). `None` where that record is
    /// not at hand (a cached program with no ends record), so the program runs again where the
    /// projection needs it.
    fn count_verdict(
        &self,
        c: usize,
        count: &crate::manifest::Count,
        mut slot: projected::ObservationSlot,
        ends: impl FnOnce() -> EndsAt,
    ) -> Option<Verdict> {
        let baseline = self.rows[self.candidates[c].index]
            .record
            .as_ref()
            .ok_or_else(|| "the baseline's run of the program has no result record".to_owned())
            .and_then(|record| crate::metric::definition_value(count, record));
        if let Ok(value) = &baseline
            && slot.reads_closure(count.channel(), *value)
        {
            match ends() {
                EndsAt::Record(ends) => {
                    slot.undefined = Some(ends.undefined_steps && ends.ends.is_empty());
                }
                EndsAt::Unusable(reason) => return Some(Verdict::Unknown(reason)),
                EndsAt::Missing => return None,
            }
        }
        Some(projected::count_verdict(count, baseline, &slot))
    }

    /// The verdict under `projection` of candidate `c`'s cells slot, which distinguished the
    /// mutant: the baseline's ends and the mutant's (`ends`) compared under the projection's
    /// cells and views; `None` when the mutant's ends are not at hand.
    fn cells_verdict(
        &self,
        projected: &mut Projected<'_>,
        projection: &ProjectionSection,
        c: usize,
        ends: EndsAt,
    ) -> Option<Verdict> {
        let ends = match ends {
            EndsAt::Record(ends) => ends,
            EndsAt::Unusable(reason) => return Some(Verdict::Unknown(reason)),
            EndsAt::Missing => return None,
        };
        let mutant = match projected::mutant_side(&ends, &self.spec.result) {
            Ok(mutant) => mutant,
            Err(reason) => return Some(Verdict::Unknown(reason)),
        };
        let baseline = match projected
            .baselines
            .entry(c)
            .or_insert_with(|| self.baseline_ends(c, projected.execution, &projected.cache))
        {
            Ok(baseline) => &*baseline,
            Err(reason) => return Some(Verdict::Unknown(reason.clone())),
        };
        if self.manifest.definition.is_none() {
            return Some(match self.spec.projections.get(&projection.name) {
                Some(Ok(cells)) => projected::native_cells(cells, baseline, &mutant),
                Some(Err(reason)) => Verdict::Unknown(format!(
                    "the projection's cells name no comparison: {reason}"
                )),
                None => Verdict::Unknown("the projection compares no cells of the end".to_owned()),
            });
        }
        let Some(vocabulary) = projected.vocabulary else {
            return Some(Verdict::Unknown(
                "the front end compares no ends under a projection".to_owned(),
            ));
        };
        Some(
            match vocabulary.compare_ends(&EndsQuestion {
                projection,
                baseline,
                mutant: &mutant,
                not_compared: &self.spec.result.not_compared,
            }) {
                Ok(EndsJudged::Equal) => Verdict::Agree,
                Ok(EndsJudged::Different(_)) => Verdict::Killed,
                Ok(EndsJudged::Inconclusive(reason)) | Err(reason) => Verdict::Unknown(reason),
            },
        )
    }

    /// Candidate `c`'s baseline ends as its record keeps them (each left-out cell `\top`, the
    /// counter erased): this command's live run of it when it made one, else its stored record,
    /// as `compare` reads the definition's side.
    fn baseline_ends(
        &self,
        c: usize,
        execution: ExecutionDigest,
        cache: &Path,
    ) -> Result<BTreeSet<Pattern>, String> {
        let candidate = &self.candidates[c];
        let row = &self.rows[candidate.index];
        // The stored record first, so that a baseline is never run again only for its ends.
        let stored = row.inputs.as_ref().and_then(|inputs| {
            crate::results::current_record(
                self.manifest,
                execution,
                &self.manifest.programs[candidate.index],
                inputs,
                cache,
            )
            .and_then(|record| {
                crate::results::record_final_configuration(&record)
                    .map(|terms| terms.into_iter().map(str::to_owned).collect::<Vec<_>>())
            })
        });
        let texts = stored.or_else(|| {
            row.test.as_ref().and_then(|test| {
                self.runner
                    .run(test.clone())
                    .final_terms()
                    .map(|terms| terms.into_iter().map(str::to_owned).collect())
            })
        });
        let texts = texts.ok_or_else(|| {
            "the baseline's record holds no ends this command can read".to_owned()
        })?;
        texts
            .iter()
            .map(|text| {
                k_rust::kore::parser::parse_pattern(text)
                    .map_err(|error| format!("a baseline end does not parse: {error}"))
            })
            .collect()
    }
}

/// The reason of a failed drift check (README 5.4): `baseline-mismatch:<program id>` for the
/// first program whose baseline row does not have its cached run digest (the id is the
/// candidate's, so an id containing ':' stays whole), else `baseline-count-mismatch` when the
/// call ran another number of baseline programs than it had tests; `None` when the check
/// passed. The runner returns one baseline row per test, so the count mismatch is defensive.
pub fn drift_reason(first_mismatch: Option<&str>, count_mismatch: bool) -> Option<String> {
    match (first_mismatch, count_mismatch) {
        (Some(program), _) => Some(format!("baseline-mismatch:{program}")),
        (None, true) => Some("baseline-count-mismatch".to_owned()),
        (None, false) => None,
    }
}

/// The run digest of the mutant's evidence row for `test_id`: the mutant's `TestEvidence`
/// encoded by `CampaignReport::baseline_row`, which is the `side_run` encoding the campaign
/// report uses for mutant evidence too (kink-campaign report.rs, `baseline_row` and the
/// mutants' `tests[].mutant`).
fn mutant_run_sha256(run: &MutantRun, test_id: &str) -> Option<String> {
    let evidence = run.evidence.iter().find(|e| e.test_id == test_id)?;
    run_digest(&CampaignReport::baseline_row(evidence)).map(|digest| digest.to_string())
}

/// The kill evidence of each test of a live call some slot of which distinguished (CF-16,
/// [`crate::evidence`]): the first differing cell path of its two sides' ends and both values,
/// computed from the call's own evidence, by test id. A test whose sides hold no whole-term value
/// to compare has none.
fn kill_differences<'a>(
    mutant: &'a MutantRun,
    baseline: &'a [TestEvidence],
    reader: &EndReader,
) -> BTreeMap<String, Value> {
    mutant
        .plan
        .tests
        .iter()
        .filter(|test| {
            matches!(&test.run, TestRun::Compared(outcomes) if outcomes.contains(&OracleOutcome::Distinguish))
        })
        .filter_map(|test| {
            let of = |evidence: &'a [TestEvidence]| {
                evidence
                    .iter()
                    .find(|evidence| evidence.test_id == test.test_id)
            };
            let difference = reader.test_difference(of(baseline)?, of(&mutant.evidence)?)?;
            Some((test.test_id.clone(), difference))
        })
        .collect()
}

/// The programs a live mutant run ran on, in the runner's order (`cached: false`), each with
/// its outcome, its named slots (README 6.4: for a distinguishing slot the sides; on the row's
/// killer `killer`, when the call ran it, the mutant's final configurations as KORE text),
/// unless it agreed or distinguished the cause the runner's evidence and the session's leaf
/// census give, and the session's timings: `wall_ms` (the mutant's run), `baseline_ms` (the
/// program's live baseline run in this command) and `baseline_reused`.
fn executed_entries(
    live: &LiveCall,
    reader: &EndReader,
    slots: [&str; 2],
    budget: Budget,
    killer: Option<&str>,
) -> Vec<Value> {
    let mutant = &live.mutant;
    mutant
        .plan
        .tests
        .iter()
        .filter_map(|test| {
            let found = mutant
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == test.test_id);
            let evidence = found.map(|evidence| &evidence.run);
            let notes = found.map(|evidence| &evidence.notes);
            let baseline = live
                .baseline
                .iter()
                .find(|evidence| evidence.test_id == test.test_id)
                .map(|evidence| &evidence.run);
            let run = live
                .recording
                .mutant_run(mutant.plan.mutant_id, &test.test_id);
            let baseline_run = live.recording.baseline_of(&test.test_id);
            let cause = entry_cause(live, reader, slots, budget, test);
            let difference = live
                .differences
                .get(&test.test_id)
                .cloned()
                .unwrap_or(Value::Null);
            let mut entry = match &test.run {
                TestRun::SkippedAfterKill => return None,
                TestRun::Compared(outcomes) => json!({
                    "program": test.test_id,
                    "outcome": compared_outcome(outcomes),
                    "slots": slots_value(
                        &slots,
                        outcomes,
                        baseline,
                        evidence,
                        killer == Some(test.test_id.as_str()),
                        &difference,
                    ),
                    "difference": difference,
                    "cause": cause,
                    "cached": false,
                }),
                TestRun::Failed(kind) => json!({
                    "program": test.test_id,
                    "outcome": status_name(kind.status()),
                    "failure": kebab(&format!("{kind:?}")),
                    "cause": cause,
                    "cached": false,
                }),
            };
            if let Some(verdict) = notes.and_then(observation_verdict) {
                with_observation(&mut entry["slots"], &observation_slot(verdict));
            }
            entry["wall_ms"] = json!(run.map(|run| millis(run.wall)));
            entry["baseline_ms"] = json!(baseline_run.map(|b| millis(b.run.wall)));
            entry["baseline_reused"] = json!(baseline_run.map(|b| b.reused));
            // Re-pin adoption A-1: what the mutant's run says about the specification, and its
            // undecided solver answers (D-7 (a1)), k-rust's and kink's, when there are any.
            if let Some(notes) = notes {
                if !notes.contradicted_claims.is_empty() {
                    entry["specification_diagnostics"] =
                        specification_diagnostics_value(&notes.contradicted_claims);
                }
                undecided_answers(&mut entry, notes);
                // CF-03: the readings that count against the mutant's run, the step that
                // excluded it (which the cause names, [`entry_cause`]).
                if !notes.short_circuit_readings.is_empty() {
                    entry["short_circuit_readings"] =
                        crate::exclusion::readings_value(&notes.short_circuit_readings);
                }
                // R3-3: a kill at a mark whose premise a claim the completed request found
                // contradicted after the point denies (kink-campaign `Outcome::contradicted_later`):
                // a warning beside the verdict, with the claims the request found.
                if let Some(outcome) = notes
                    .outcome
                    .as_deref()
                    .filter(|outcome| outcome.contradicted_later)
                {
                    entry["contradicted_later"] = specification_diagnostics_value(
                        outcome
                            .evidence
                            .as_ref()
                            .map_or(&[][..], |request| &request.notes.contradicted_claims),
                    );
                }
                // R3-2: what cut the request past the run's first difference.
                if let Some(past) = notes
                    .outcome
                    .as_deref()
                    .and_then(|outcome| projected::PastEnd::of(outcome, notes))
                    .filter(projected::PastEnd::is_cut)
                {
                    entry["cut_past"] = past.value();
                }
                // R2-1: the clock stopped the request past the run's first difference, which a
                // projection reading past it depends on (`crate::clock`).
                if let Some(found) = found {
                    let source = (0, Executed::Live(&test.run, Some(found)));
                    let mut stopped = BTreeSet::new();
                    note_stopped_past(&mut stopped, &[&source]);
                    if !stopped.is_empty() {
                        entry["stopped_past"] = json!(true);
                    }
                }
            }
            Some(entry)
        })
        .collect()
}

/// The `cause` of a live call's executed entry for `test` ([`executed_cause`]): from the runner's
/// evidence for the mutant's run and, when this call recorded the run, its leaf census; for a run
/// excluded by a short-circuit reading, followed by the readings (CF-03).
fn entry_cause(
    live: &LiveCall,
    reader: &EndReader,
    slots: [&str; 2],
    budget: Budget,
    test: &kink_campaign::TestPlan,
) -> Option<String> {
    let mutant = &live.mutant;
    let found = mutant
        .evidence
        .iter()
        .find(|evidence| evidence.test_id == test.test_id);
    let run = live
        .recording
        .mutant_run(mutant.plan.mutant_id, &test.test_id);
    let cause = executed_cause(
        &slots,
        &test.run,
        found.map(|evidence| &evidence.run),
        found.map_or(&[][..], |evidence| evidence.notes.across.as_slice()),
        budget,
        run.map(|run| MutantCensus {
            census: &run.census,
            edited: &live.edited,
            reader,
        }),
        found.and_then(|evidence| crate::report::observation_verdict(&evidence.notes)),
        found.and_then(|evidence| poll_cut(live, budget, &test.test_id, &evidence.notes)),
    )?;
    Some(match (found, &test.run) {
        (
            Some(evidence),
            TestRun::Failed(kink_campaign::ExecutionFailureKind::ShortCircuitReading),
        ) if !evidence.notes.short_circuit_readings.is_empty() => format!(
            "{cause}; the mutant's run: {}",
            crate::exclusion::readings_text(&evidence.notes.short_circuit_readings)
        ),
        _ => cause,
    })
}

/// The cut of the mutant's run of `test_id` by its work budget (FB45-KINK), when the run ended at
/// its bound of polls: the bound it ran under and the polls of the call's baseline run of the
/// program (which the drift check holds equal to the record's).
fn poll_cut(
    live: &LiveCall,
    budget: Budget,
    test_id: &str,
    notes: &kink_campaign::RunNotes,
) -> Option<crate::report::PollCut> {
    if !notes.poll_bound {
        return None;
    }
    let baseline = live
        .baseline
        .iter()
        .find(|evidence| evidence.test_id == test_id)?
        .notes
        .polls?;
    Some(crate::report::PollCut {
        bound: notes.max_polls?,
        baseline,
        factor: budget.work_factor,
    })
}

/// The cause of every executed entry of a live call that has one ([`entry_cause`]), by program:
/// what an `unknown` outcome record of the call keeps (CF-33d).
fn entry_causes(
    live: &LiveCall,
    reader: &EndReader,
    slots: [&str; 2],
    budget: Budget,
) -> BTreeMap<String, String> {
    live.mutant
        .plan
        .tests
        .iter()
        .filter_map(|test| {
            Some((
                test.test_id.clone(),
                entry_cause(live, reader, slots, budget, test)?,
            ))
        })
        .collect()
}

/// A count of undecided answers as a record holds it.
fn count(answers: usize) -> u64 {
    u64::try_from(answers).unwrap_or(u64::MAX)
}

/// Writes on an executed entry of a live mutant run the undecided solver answers of the run that
/// `notes` describes, each count when it is not zero: k-rust's in the run (`smt_unknowns`) and
/// kink's own about the run (`decider_smt_unknowns`, its leaf feasibility and observation
/// decider). Reported, never an exclusion (decision D-7 (a1)).
fn undecided_answers(entry: &mut Value, notes: &kink_campaign::RunNotes) {
    if notes.smt_unknowns > 0 {
        entry["smt_unknowns"] = json!(notes.smt_unknowns);
    }
    if notes.decider_smt_unknowns > 0 {
        entry["decider_smt_unknowns"] = json!(notes.decider_smt_unknowns);
    }
}

/// The first killing program of a live call, the one whose executed entry shows the mutant's
/// KORE under first-kill (and in `run --verify`'s cold call, where under `Full` it is also the
/// row's first killer in corpus order).
fn first_killer(live: &LiveCall) -> Option<&str> {
    live.mutant
        .report
        .killing_test_ids
        .first()
        .map(String::as_str)
}

/// The executed entry's `outcome` label of a test run.
fn run_label(run: &TestRun) -> &'static str {
    match run {
        TestRun::Compared(outcomes) => compared_outcome(outcomes),
        TestRun::Failed(kind) => status_name(kind.status()),
        TestRun::SkippedAfterKill => "skipped",
    }
}

/// A label for a compared program's slot outcomes (for the reader; the status is the
/// runner's): `distinguish` if a slot distinguished, `agree` if every slot agreed, else the
/// first inconclusive slot's outcome.
fn compared_outcome(outcomes: &[OracleOutcome]) -> &'static str {
    if outcomes.contains(&OracleOutcome::Distinguish) {
        "distinguish"
    } else {
        outcomes
            .iter()
            .find(|outcome| **outcome != OracleOutcome::Agree)
            .map_or("agree", |outcome| slot_name(*outcome))
    }
}

/// `kink-flow run`: the run document and whether the command found no corpus or
/// infrastructure error and no `--verify` mismatch; the exit status joins it with the status the
/// document gives (`crate::cli::run_status`). Survivors, timeouts and invalid mutations are
/// results, not errors.
pub fn run(manifest: &FlowManifest, list: &MutationList, options: &RunOptions) -> (Value, bool) {
    run_with(manifest, list, options, RunMode::Search)
}

/// `kink-flow run` (mode [`RunMode::Search`]) or `kink-flow run --verify` (mode
/// [`RunMode::Verify`]).
pub fn run_with(
    manifest: &FlowManifest,
    list: &MutationList,
    options: &RunOptions,
    mode: RunMode,
) -> (Value, bool) {
    run_front(manifest, list, options, mode, &FrontEnd::default())
}

/// [`run_with`] for a front end ([`FrontEnd`]): next steps take its spelling; a mutation it
/// refused ([`FrontEnd::refused`]) gets the row of a mutation that does not resolve, with the
/// front end's reason, and is not resolved, looked up in a memo, compiled or run, so no outcome
/// record or memo record is written for it; and the document is annotated
/// ([`FrontEnd::annotate`]) before every write of the report and before it is returned, so that
/// `report` prints what `run` printed.
pub fn run_front(
    manifest: &FlowManifest,
    list: &MutationList,
    options: &RunOptions,
    mode: RunMode,
    front: &FrontEnd<'_>,
) -> (Value, bool) {
    // A behavioral domain the command line's dispatch did not resolve (a caller of this
    // function) is resolved here, with the front end's pattern list (`crate::domain`).
    let resolved =
        match crate::domain::resolve(manifest, front.pattern_sources(), options.cache.as_deref()) {
            Ok(resolved) => resolved,
            Err(error) => {
                let mut document = crate::cli::Verb::Run.manifest_refused(&error);
                document["schedule"] = json!(schedule_name(options.schedule));
                document["matrix"] = Value::Null;
                return (front.annotated(document), false);
            }
        };
    let manifest = resolved.as_ref().unwrap_or(manifest);
    run_stored(manifest, list, options, mode, front, true)
}

/// [`run_front`], storing the document as the cache's last run report ([`REPORT_FILE`]), which
/// `report` prints and `fuzz --kill` reads, only where `store_report`: a command that runs the
/// search for facts of its own (`prune`, [`crate::prune`]) stores none, so that the last run's
/// report stays that run's. The outcome records and the memos are written either way.
pub(crate) fn run_stored(
    manifest: &FlowManifest,
    list: &MutationList,
    options: &RunOptions,
    mode: RunMode,
    front: &FrontEnd<'_>,
    store_report: bool,
) -> (Value, bool) {
    run_session(
        manifest,
        list,
        options,
        mode,
        front,
        store_report,
        None,
        None,
    )
}

/// The recorded killers a caller passes [`run_session`] in place of the lock's: each mutation's
/// (by mutation id) and each (mutation, projection)'s (by mutation id, then projection name), as
/// [`Lock::killers`] and [`Lock::projection_killers`] give them.
#[derive(Clone, Debug, Default)]
pub(crate) struct Recorded {
    pub killers: BTreeMap<String, String>,
    pub projections: BTreeMap<String, BTreeMap<String, String>>,
}

/// [`run_stored`], with `recorded`, when given, as the recorded killers in place of the lock's
/// (`options.lock` is then still the one settled, if any), and with `then`, when
/// given, called once the document is final, before it is returned, with the document, whether
/// the run found no corpus or infrastructure error, and the command's search, still open, to ask
/// further cells of its kill matrix through ([`KillCells`]). `then` is not called when the
/// specification is refused (no search was made).
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_session(
    manifest: &FlowManifest,
    list: &MutationList,
    options: &RunOptions,
    mode: RunMode,
    front: &FrontEnd<'_>,
    store_report: bool,
    recorded: Option<Recorded>,
    then: Option<&mut RunThen<'_>>,
) -> (Value, bool) {
    let annotated = |mut document: Value| {
        if let Some(annotate) = front.annotate {
            annotate(&mut document);
        }
        document
    };
    // The killer record is an input: read after the manifest and the list decode, before
    // admission; one that does not decode refuses the run, as a list that does not decode does,
    // and so, under `--locked`, does one of another version of the rendering, or an old file the
    // front end kept the record in.
    let read = |path: &Path| {
        Lock::read_for(
            path,
            crate::lock::LockKind::Run,
            options.legacy_lock.as_deref(),
            options.locked,
            &front.spelling.verb(Verb::Run),
            manifest.definition.as_deref(),
        )
        .map(|lock| {
            lock.with_assumed_totals(&manifest.assumed_totals)
                .with_hook_modules(&manifest.hook_modules)
        })
    };
    let lock = match options.lock.as_deref().map(read).transpose() {
        Ok(lock) => lock,
        Err(detail) => {
            let path = options.lock.as_deref().unwrap_or_else(|| Path::new(""));
            return (
                annotated(lock_refused(path, &detail, options.schedule)),
                false,
            );
        }
    };
    let selected_count = list
        .mutations
        .iter()
        .filter(|mutation| options.only.is_empty() || options.only.contains(&mutation.id))
        .count();
    if let Some(progress) = front.progress {
        progress(&format!(
            "run: {} on {}, after the baseline results",
            plural(selected_count, "mutation"),
            plural(manifest.programs.len(), "program"),
        ));
    }
    let cache = cache_directory(manifest, options.cache.as_deref());
    let store = Store::new(&cache);
    let report_path = cache.join(REPORT_FILE);
    // A run that admits no specification still replaces the report, so `report` always prints
    // the last run's document. Its `mismatches` are the census memo's (re-pin L1-4 fix 1, review
    // D1): under `--verify`, a stored census that differs from the live one, above all a stored
    // census that admits what the live one refuses, is reported whether or not the live census
    // admits the specification; otherwise there is none.
    let refused = |record: &AdmissionRecord, mismatches: &[Value]| {
        let document = annotated(document(
            record,
            None,
            &[],
            Vec::new(),
            None,
            Accounting {
                mismatches,
                schedule: json!(schedule_name(options.schedule)),
                stop: manifest.stop.as_ref().map(|_| manifest),
                observe: manifest.observe_value(),
                projections: manifest.projections_value(),
                lock: lock
                    .as_ref()
                    .map_or(Value::Null, |lock| lock.not_written("refused")),
                list: &list.mutations,
                ..Accounting::NONE
            },
        ));
        if store_report {
            let _ = store.write_json(&report_path, &document);
        }
        (document, false)
    };
    let verify = mode == RunMode::Verify;
    // Re-pin L1-4: the memos of the warm path (`memo`), under the conditions tier 1 has
    // (answers that are functions of the key, a known build) and unless `--no-memo`. `--verify`
    // reads none of them for a decision and writes none: it compares each stored record with the
    // live value.
    let memo_build = match (
        options.memo,
        tier1_refusal(SolverProfile::BUILD, manifest.budget.backend_options()),
        kink_campaign::kink_build(),
    ) {
        (MemoUse::On, None, Ok(build)) => Some(build),
        _ => None,
    };
    let mut census_mismatch = None;
    let announce = |line: &str| {
        if let Some(progress) = front.progress {
            progress(line);
        }
    };
    announce("run: admitting the specification (its load, compile and checks)");
    let (mut record, admitted) = admit_spec_with(manifest, &mut |loaded, side| {
        let Some(build) = memo_build else {
            return declaration_census(side);
        };
        let spec = spec_digest(manifest, &loaded.files);
        let (key, path) = (
            memo::census_key(spec, build, manifest.budget),
            memo::census_path(&cache, spec),
        );
        let stored = memo::read_census(&path, &key);
        if !verify && let Some(census) = stored {
            return Ok(census);
        }
        let live = declaration_census(side);
        match (&live, stored) {
            (Ok(census), None) if !verify => memo::write_census(&store, &path, &key, census),
            (live, Some(stored)) if live.as_ref().ok() != Some(&stored) => {
                census_mismatch = Some(json!({
                    "mutation": null,
                    "program": null,
                    "cached": {"census": stored.value()},
                    "live": {"census": live.as_ref().map_or_else(
                        |e| json!({"error": e.to_string()}),
                        DeclarationCensus::value,
                    )},
                }));
            }
            _ => {}
        }
        live
    });
    let census_mismatch = census_mismatch.into_iter().collect::<Vec<_>>();
    let Some((spec, mut inputs)) = admitted else {
        return refused(&record, &census_mismatch);
    };
    let mut inputs = inputs.session(&spec);
    announce("run: preparing the baseline runner");
    let runner = match BaselineRunner::new(&spec, manifest) {
        Ok(runner) => runner,
        Err(e) => {
            record.refusal = Some(runner_refusal(e));
            return refused(&record, &census_mismatch);
        }
    };
    // A stored result is never a timeout, so no cached row needs a re-run here: a
    // program whose baseline timed out was run live by this command's results update.
    let update = update_results(
        &spec,
        manifest,
        &mut inputs,
        &runner,
        &cache,
        verify,
        front.progress,
    );
    // Once per command: the definition exclusion every document this run writes names.
    let exclusion = runner.definition_exclusion();
    let mut ok = update.ok();
    // The front end's evidence identity is asked for only where tier 1 could be on: it may cost
    // a pass over the front end's definition.
    let tier1 = tier1_store(manifest, &spec, &cache, update.execution);
    let (tier1, tier1_reason) = match tier1 {
        Ok(store) => (Some(store), None),
        Err(reason) => (None, Some(reason)),
    };
    let ends = ends_store(manifest, &spec, &cache, tier1.as_ref());
    let candidates = candidates(manifest, &update.rows);
    let program_rows = crate::results::data_marked(
        update.rows.iter().map(|row| row.row.clone()).collect(),
        &spec.data,
    );
    // The stop sets come from the listed projections in `run` and `run --verify` alike, so that
    // `--verify` re-proves the requests `run` makes (R2-1).
    let finished = Finished::new(front.implementations, manifest);
    let stops = stop_sets(
        manifest,
        &listed_judges(manifest),
        &candidates,
        &update.rows,
        &finished,
    );
    let mut search = Search {
        spec: &spec,
        manifest,
        inputs: &mut inputs,
        runner: &runner,
        rows: &update.rows,
        tests: vec![None; candidates.len()],
        starts: kink_campaign::MutantStarts::new(),
        excluded: BTreeSet::new(),
        grammar: None,
        floor: poll_floor(&candidates),
        candidates,
        mode,
        tier1,
        ends,
        recorded: recorded.as_ref().map_or_else(
            || lock.as_ref().map(Lock::killers).unwrap_or_default(),
            |recorded| recorded.killers.clone(),
        ),
        store: Store::new(&cache),
        stats: Stats::default(),
        mismatches: Vec::new(),
        schedule: options.schedule,
        within: None,
        within_case: None,
        support: ClaimSupport::new(spec.validator.baseline()),
        spelling: front.spelling,
        finished,
        stops,
        stop_override: BTreeMap::new(),
        projected: (mode == RunMode::Search)
            .then(|| {
                // Each (mutation, projection)'s recorded killer (decision U2, per projection):
                // the caller's where it gives them, else the lock's.
                Projected::of(
                    manifest,
                    front.implementations,
                    update.execution,
                    &cache,
                    recorded.map_or_else(
                        || {
                            lock.as_ref()
                                .map(Lock::projection_killers)
                                .unwrap_or_default()
                        },
                        |recorded| recorded.projections,
                    ),
                )
            })
            .flatten(),
    };
    let outcome_cache = |search: &Search<'_, '_>| search.outcome_cache(tier1_reason.as_deref());
    search.mismatches.extend(census_mismatch);
    // Every mutation of the list is resolved first (resolution only loads), so that the report
    // lists, from its first write on, the rules no resolving mutation of the list targets
    // (flow F-13, informational only); `--only` limits the search, not this list. What a mutation
    // targets is kink-flow's resolution alone: a mutation a front end refused gets the row of its
    // refusal and is neither memoised nor run, but it still targets the rules its edits resolve
    // to, since a rule with a refused mutation has one aimed at it, which the refusal row asks
    // the user to repair. So the list is the same for a full run and under `--only`, whichever
    // mutations a front end judged.
    //
    // Re-pin L1-4: a mutation whose resolution memo record holds its facts under exactly the
    // current key, and that tier 1 decides with no call, is not resolved: its row is built from
    // the facts (`Search::search_memo`). Every other mutation is resolved live, as before, and
    // its facts are written. The memo is read only while every source file still has the
    // SHA-256 the admission recorded (`memo::sources_unchanged`).
    let consult = memo_build.filter(|_| memo::sources_unchanged(&manifest.directory, &spec.loaded));
    if let Some(progress) = front.progress {
        progress(&format!(
            "run: resolving the list's {}",
            plural(list.mutations.len(), "mutation")
        ));
    }
    // U34h: each generated grammar set of the list expands, over the admitted specification, into
    // one mutation per generated grammar patch, after the written mutations (so that a written
    // mutation's index is the same in the list a caller holds); its rows are resolved by the
    // expansion and never memoised, as no grammar mutation is (its `generation` refuses).
    let expansions = crate::grammar_set::expand_all(manifest, &spec.loaded, list);
    let generated = expansions
        .iter()
        .flat_map(|expansion| &expansion.rows)
        .map(|row| (row.mutation.id.clone(), row.generated.clone()))
        .collect::<BTreeMap<_, _>>();
    let only = crate::grammar_set::selected_ids(&options.only, &expansions);
    let expanded = crate::grammar_set::expanded_list(list, &expansions);
    let mut resolution_mismatches = BTreeMap::new();
    let mut resolutions = list
        .mutations
        .iter()
        .enumerate()
        .map(|(index, mutation)| {
            if let Some(refusal) = front.refused.get(&mutation.id) {
                return Resolution::Live(Err(refusal.clone()));
            }
            let memo = consult.map(|build| {
                (
                    memo::resolution_key(update.spec_digest, build, manifest.budget, mutation),
                    memo::resolution_path(&cache, update.spec_digest, mutation),
                )
            });
            let stored = memo
                .as_ref()
                .and_then(|(key, path)| memo::read_facts(path, key));
            if !verify
                && let Some(facts) = stored
                    .as_ref()
                    .filter(|facts| search.decided(mutation, facts))
            {
                return Resolution::Memo(facts.clone());
            }
            let live = resolve(manifest, &spec.loaded, mutation);
            if let Some((key, path)) = &memo {
                let facts = live.as_ref().ok().and_then(|resolved| {
                    let generation = resolved.generation(spec.validator.baseline()).ok()?;
                    Some(search.facts(resolved, &generation))
                });
                match (&facts, &stored) {
                    (Some(facts), stored) if !verify && stored.as_ref() != Some(facts) => {
                        memo::write_facts(&store, path, key, facts);
                    }
                    (live_facts, Some(stored)) if verify && live_facts.as_ref() != Some(stored) => {
                        let live_value = match (live_facts, &live) {
                            (Some(facts), _) => facts.value(),
                            (None, Err(invalid)) => json!({
                                "status": invalid.reason.status(),
                                "reason": invalid.reason.as_str(),
                                "detail": invalid.detail,
                            }),
                            (None, Ok(_)) => json!({"generation": "refused"}),
                        };
                        resolution_mismatches.insert(
                            index,
                            json!({
                                "mutation": mutation.id,
                                "program": null,
                                "cached": {"resolution": stored.value()},
                                "live": {"resolution": live_value},
                            }),
                        );
                    }
                    _ => {}
                }
            }
            Resolution::Live(live)
        })
        .collect::<Vec<_>>();
    resolutions.extend(
        expansions
            .into_iter()
            .flat_map(|expansion| expansion.rows)
            .map(|row| Resolution::Live(row.resolution)),
    );
    let list = &expanded;
    let selected_count = list
        .mutations
        .iter()
        .filter(|mutation| only.is_empty() || only.contains(&mutation.id))
        .count();
    let refused_targets = list
        .mutations
        .iter()
        .filter(|mutation| front.refused.contains_key(&mutation.id))
        .filter_map(|mutation| resolve(manifest, &spec.loaded, mutation).ok())
        .flat_map(|resolved| resolved.rules.into_iter().map(|rule| rule.at))
        .collect::<Vec<_>>();
    let untargeted = Value::Array(untargeted_rules(
        &rule_texts(manifest, &spec.loaded),
        &resolutions
            .iter()
            .flat_map(|resolution| resolution.rules().iter().map(|rule| rule.at.clone()))
            .chain(refused_targets)
            .collect(),
    ));
    let mut rows = Vec::new();
    let mut stopped = None;
    let stop_coverage = crate::check::rows_coverage(&manifest.programs, &update.rows);
    let selected = list
        .mutations
        .iter()
        .zip(&resolutions)
        .enumerate()
        .filter(|(_, (mutation, _))| only.is_empty() || only.contains(&mutation.id))
        .map(|(index, (mutation, resolution))| (index, mutation, resolution))
        .collect::<Vec<_>>();
    // Re-pin L1-3: compile ahead, a chunk at a time, the mutants of the chunk's mutations that
    // would make a live call given the stores at the chunk's start; every worker is joined
    // before the chunk's first mutation runs, and each mutation then runs as with one worker,
    // in list order, one campaign call at a time. A mutant compiled ahead is the one its call
    // would compile (kink-native `NativeValidator::compile_ahead`), and a mutation that turns
    // out not to call (or one that calls after all) costs only a compile, so no row depends on
    // the worker count.
    let workers = spec
        .validator
        .compile_workers(options.compile_workers.unwrap_or(DEFAULT_COMPILE_WORKERS));
    let chunk = workers * kink_native::AHEAD_PER_WORKER;
    // The document as last written to the report file, if it was.
    let mut written = None;
    // The chunk compiled ahead; dropping it drops what its mutations did not take.
    let mut ahead = None;
    for (position, &(index, mutation, resolution)) in selected.iter().enumerate() {
        if workers > 1 && position % chunk == 0 {
            drop(ahead.take());
            let patches = selected[position..selected.len().min(position + chunk)]
                .iter()
                .flat_map(|(_, mutation, resolution)| match resolution {
                    Resolution::Live(resolution) => search.live_compiles(mutation, resolution),
                    // Tier 1 decides it with no call (or it is resolved live at its turn).
                    Resolution::Memo(_) => Vec::new(),
                })
                .collect::<Vec<_>>();
            ahead = Some(spec.validator.compile_ahead(&patches, workers));
        }
        let (mut row, corpus_error) = match resolution {
            Resolution::Live(resolution) => search.search_one(mutation, resolution),
            Resolution::Memo(facts) => search.search_memo(mutation, facts).unwrap_or_else(|| {
                search.search_one(mutation, &resolve(manifest, &spec.loaded, mutation))
            }),
        };
        if let Some(mismatch) = resolution_mismatches.remove(&index) {
            search.mismatches.push(mismatch);
            row = resolution_mismatch(row);
        }
        search.record_fields(&mut row, mutation);
        if let Some(value) = generated.get(&mutation.id) {
            row["generated"] = value.clone();
        }
        search.fill_projections(&mut row);
        row["action"] = json!(
            front
                .refused
                .get(&mutation.id)
                .and_then(|refusal| refused_action(refusal.reason))
                .or_else(|| action_spelled(
                    row["status"].as_str().unwrap_or_default(),
                    // A survivor that rests on a horizon (`horizon`) is told so, and what would
                    // observe past it.
                    // A grammar survivor with no reason of its own is told to write a case whose
                    // parse differs, not one that matches an edited rule.
                    if let Some(horizons) = row.get("horizon").and_then(Value::as_array) {
                        Some(horizon_reason(horizons))
                    } else if crate::report::edits_grammar(&row)
                        && row["status"] == "survived"
                        && row["reason"].is_null()
                    {
                        Some(crate::report::GRAMMAR_SURVIVOR_REASON)
                    } else {
                        row["reason"].as_str()
                    },
                    front.spelling,
                ))
        );
        if let Some(progress) = front.progress {
            progress(&format!(
                "run: mutation {} of {selected_count}, `{}`: {}",
                position + 1,
                mutation.id,
                row["status"].as_str().unwrap_or("no status"),
            ));
        }
        if corpus_error {
            // The corpus error of a call the projections' search made leaves the row its own
            // reason ([`Search::project_row`]).
            let reason = match &row["projection_search"]["error"]["reason"] {
                Value::Null => row["reason"].clone(),
                reason => reason.clone(),
            };
            stopped = Some(json!({"mutation": mutation.id, "reason": reason}));
            ok = false;
        }
        if row.get("cache_error").is_some()
            || (row["status"] == "error" && row["reason"] == "no-comparable-program")
        {
            ok = false;
        }
        rows.push(row);
        // Each write of the report is the document as far as the run has come, so that a run
        // that stops still leaves its rows; a run that stores no report builds none.
        if store_report {
            let document = annotated(document(
                &record,
                Some(update.spec_digest),
                &program_rows,
                rows.clone(),
                stopped.clone(),
                Accounting {
                    outcome_cache: outcome_cache(&search),
                    mismatches: &search.mismatches,
                    baseline_runs: runner.baseline_runs(),
                    schedule: json!(schedule_name(options.schedule)),
                    untargeted_rules: untargeted.clone(),
                    data: spec.data.value(),
                    exclusion: exclusion.clone(),
                    result: spec.result.value(),
                    cycle_cells: spec
                        .cycle_cells
                        .as_ref()
                        .map(crate::report::cycle_cells_value),
                    execution: update.execution.value(),
                    stop: manifest.stop.as_ref().map(|_| manifest),
                    observe: manifest.observe_value(),
                    projections: manifest.projections_value(),
                    // Nothing is written to the lock before the run ends.
                    lock: lock.as_ref().map_or(Value::Null, Lock::pending),
                    coverage: Some(&stop_coverage),
                    list: &list.mutations,
                },
            ));
            match store.write_json(&report_path, &document) {
                Ok(()) => written = Some(document),
                Err(e) => {
                    if let Some(last) = rows.last_mut() {
                        last["cache_error"] = json!(format!("cannot write the report: {e}"));
                    }
                    ok = false;
                }
            }
        }
        if stopped.is_some() {
            break;
        }
    }
    drop(ahead);
    // Re-pin L1-4 fix 1 (review D5): `--verify` resolved every mutation of the list, so a memo
    // record that differs from the live resolution of a mutation it did not search (not selected
    // by `--only`, or after the corpus error that stopped the run) is reported too; it has no row.
    search
        .mismatches
        .extend(resolution_mismatches.into_values());
    if !search.mismatches.is_empty() {
        ok = false;
    }
    let was_stopped = stopped.is_some();
    let mut document = document(
        &record,
        Some(update.spec_digest),
        &program_rows,
        rows,
        stopped,
        Accounting {
            outcome_cache: outcome_cache(&search),
            mismatches: &search.mismatches,
            baseline_runs: runner.baseline_runs(),
            schedule: json!(schedule_name(options.schedule)),
            untargeted_rules: untargeted,
            data: spec.data.value(),
            exclusion,
            result: spec.result.value(),
            cycle_cells: spec
                .cycle_cells
                .as_ref()
                .map(crate::report::cycle_cells_value),
            execution: update.execution.value(),
            stop: manifest.stop.as_ref().map(|_| manifest),
            observe: manifest.observe_value(),
            projections: manifest.projections_value(),
            lock: Value::Null,
            coverage: Some(&stop_coverage),
            list: &list.mutations,
        },
    );
    // FB45-KINK: the work budget the verdicts were decided under (`[budget] work_factor`), which
    // the verdicts rendering and so the lock name, and the floor of its bound of polls, the
    // corpus's largest baseline polls.
    document["work_factor"] = json!(manifest.budget.work_factor);
    document["poll_floor"] = json!(search.floor);
    // The programs each listed projection with a `domain` holds, which the lock's clock rule
    // reads (absent where none has one, and in a flow that declares no projection).
    if let Some(domains) = projection_domains(manifest) {
        document["projection_domains"] = domains;
    }
    // The programs whose membership of a listed projection's behavioral domain is not decided,
    // counted apart (absent where there is none).
    if let Some(undecided) = projection_domains_undecided(manifest) {
        document["projection_domains_undecided"] = undecided;
    }
    // The lock, compared and written once the run's rows are final (README, "The killer
    // record"): its text is the rendering of this document, which neither the `lock` member nor
    // a front end's annotation is part of.
    if let Some(lock) = &lock {
        let (value, written) = lock.settle(
            &store,
            &document,
            Settle {
                locked: options.locked,
                verify,
                only: &only,
                stopped: was_stopped,
            },
        );
        document["lock"] = value;
        ok &= written;
    }
    let document = annotated(document);
    // The stored report is the document the command prints: write it unless the last write
    // already stored exactly this document (no mutation was selected, or a write failed).
    if store_report
        && written.as_ref() != Some(&document)
        && store.write_json(&report_path, &document).is_err()
    {
        ok = false;
    }
    if let Some(then) = then {
        // The cells `prune` asks are judged under every listed projection too (its obligations
        // are (mutation, projection) pairs, [`KillCells::cell`]).
        let mut session = Session {
            search: &mut search,
            list,
            resolutions: &resolutions,
            live: BTreeMap::new(),
            workers,
            ahead: None,
            tier1_reason: tier1_reason.as_deref(),
        };
        then(&document, ok, &mut session);
    }
    (document, ok)
}

/// One cell of the kill matrix (`run --full`'s, [`crate::report::kill_cells`]): a mutation on
/// one comparable program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum KillCell {
    /// A proved difference: the program is a killing program of the full row.
    Kill,
    /// A decided non-discharge: the executed entry agrees or names a difference the fold does
    /// not count as a kill.
    Agree,
    /// Neither: the executed entry is neither `agree` nor `distinguish`, or the call executed no
    /// test of the program.
    Unknown,
}

/// One cell of the kill matrix under each listed projection, by projection name in listed order
/// ([`KillCells::cell`]); empty in a flow that declares no projection.
pub(crate) type ProjectedCells = Vec<(String, KillCell)>;

/// What [`run_session`] calls once the run's document is final: the document, whether the run
/// found no corpus or infrastructure error, and the open search.
pub(crate) type RunThen<'f> = dyn FnMut(&Value, bool, &mut dyn KillCells) + 'f;

/// The cells of a run's kill matrix asked one at a time, after its search, through the
/// command's own search ([`run_session`]).
pub(crate) trait KillCells {
    /// The cell of the list's mutation at `mutation` on the program `program`, and whether a
    /// valid tier-1 record served it (`true`) or a live call ran it. The cell is the full row
    /// of the mutation over an O that holds `program` alone ([`Search::within`]): the code
    /// `run --full` asks each of its cells with (module docs), the same tier-1 store, outcome
    /// context, floor of polls, records and memos, so it is the cell `run --full` gives, the
    /// record of a live one is written as `run --full` writes it, and a later ask is served
    /// from it. A program that is no candidate (not comparable) has no cell of the matrix and
    /// is read as [`KillCell::Agree`], as the full matrix reads it, with no call.
    ///
    /// In a flow that declares `[[projection]]` the row is also judged under each listed
    /// projection ([`Search::project_row`]), and the cell under each is that projection's status
    /// in the row: `killed` a kill, `survived` an agreement, any other status unknown. For a
    /// projection whose `domain` does not hold `program` that status is `error`
    /// (`no-comparable-program`), which is no cell of the program: a caller reads a projection's
    /// cell only for a program of its domain.
    ///
    /// # Errors
    ///
    /// The row of the corpus error the ask met (a baseline that drifted, an outcome that
    /// conflicts, a record that could not be written), which would stop a run.
    fn cell(
        &mut self,
        mutation: usize,
        program: &str,
    ) -> Result<(KillCell, ProjectedCells, bool), Value> {
        let Some(row) = self.cell_row(mutation, program)? else {
            return Ok((KillCell::Agree, Vec::new(), false));
        };
        let entry = row["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|entry| entry["program"] == program);
        let cached = entry.is_some_and(|entry| entry["cached"] == true);
        let killed = row["status"] == "killed"
            && row["killed_by"]
                .as_array()
                .is_some_and(|killers| killers.iter().any(|killer| killer == program));
        let cell = match entry.map(|entry| &entry["outcome"]) {
            _ if killed => KillCell::Kill,
            Some(outcome) if outcome == "agree" || outcome == "distinguish" => KillCell::Agree,
            _ => KillCell::Unknown,
        };
        let projections = row["projections"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|entry| {
                let cell = match entry["status"].as_str() {
                    Some("killed") => KillCell::Kill,
                    Some("survived") => KillCell::Agree,
                    _ => KillCell::Unknown,
                };
                (entry["name"].as_str().unwrap_or_default().to_owned(), cell)
            })
            .collect();
        Ok((cell, projections, cached))
    }

    /// The row [`Self::cell`] reads: the full row of the list's mutation at `mutation` over an O
    /// that holds `program` alone, judged under each listed projection (its `projections`), as
    /// `run --full` gives it; `None` for a program that is no candidate, which has no cell and
    /// is asked nothing.
    ///
    /// # Errors
    ///
    /// As [`Self::cell`].
    fn cell_row(&mut self, mutation: usize, program: &str) -> Result<Option<Value>, Value>;

    /// The place in the list the cells are asked of (the written mutations, then each generated
    /// grammar set's rows) of the mutation whose id is `id`, which [`Self::cell_row`] takes: a
    /// row of the run document is at that place only where every mutation is selected, since
    /// `--only` leaves the others out of the document.
    fn list_index(&self, id: &str) -> Option<usize>;

    /// The run document's `outcome_cache` as it stands, every cell asked so far counted.
    fn outcome_cache(&self) -> Value;

    /// The run document's `baseline_runs` as they stand, every cell asked so far counted.
    fn baseline_runs(&self) -> Value;
}

/// The open search of a command [`run_session`] hands its continuation.
struct Session<'x, 'a, 's> {
    search: &'x mut Search<'a, 's>,
    list: &'x MutationList,
    resolutions: &'x [Resolution],
    /// The live resolution of each mutation whose row the search built from the memo's facts,
    /// resolved when one of its cells is first asked.
    live: BTreeMap<usize, Result<ResolvedMutation, InvalidMutation>>,
    /// The command's compile workers.
    workers: usize,
    /// The mutant of the mutation whose cells are being asked, compiled ahead where the command
    /// has more than one worker, so that its one-program calls compile it once: it only saves
    /// time ([`RunOptions::compile_workers`]).
    ahead: Option<(usize, kink_native::AheadChunk<'a>)>,
    tier1_reason: Option<&'x str>,
}

impl KillCells for Session<'_, '_, '_> {
    fn list_index(&self, id: &str) -> Option<usize> {
        self.list
            .mutations
            .iter()
            .position(|mutation| mutation.id == id)
    }

    fn cell_row(&mut self, mutation: usize, program: &str) -> Result<Option<Value>, Value> {
        let candidate = self.search.position(program);
        let stated = candidate.is_none() && self.search.stated_at_parse(program);
        if candidate.is_none() && !stated {
            return Ok(None);
        }
        let entry = &self.list.mutations[mutation];
        let (manifest, spec) = (self.search.manifest, self.search.spec);
        let resolution = match &self.resolutions[mutation] {
            Resolution::Live(resolution) => resolution,
            Resolution::Memo(_) => self
                .live
                .entry(mutation)
                .or_insert_with(|| resolve(manifest, &spec.loaded, entry)),
        };
        // A stated program is judged only by a mutant whose cases are parsed again (a grammar
        // mutant): every other mutant has the specification's input pipeline, rejects it alike
        // and never runs it, so it has no cell of it.
        if stated && !resolution.as_ref().is_ok_and(ResolvedMutation::reparses) {
            return Ok(None);
        }
        if let Some(candidate) = candidate
            && self.workers > 1
            && self.ahead.as_ref().map(|(at, _)| *at) != Some(mutation)
            && let Ok(resolved) = resolution
            && !resolved.reparses()
        {
            let identity = crate::digest::resolved_identity(&spec.loaded.baseline, resolved);
            let (records, _) = self
                .search
                .valid_records(identity, &[candidate], &mut Map::new());
            if records.is_empty() {
                // Dropping the last mutation's mutant first.
                self.ahead = None;
                let baseline = spec.validator.baseline();
                let patches =
                    kink_campaign::mutant_compiles(baseline, &self.search.support, &resolved.patch);
                let uses = self.search.candidates.len();
                let patches = patches
                    .iter()
                    .flat_map(|patch| std::iter::repeat_n(patch.clone(), uses))
                    .collect::<Vec<_>>();
                self.ahead = Some((
                    mutation,
                    spec.validator.compile_ahead(&patches, self.workers),
                ));
            }
        }
        let (schedule, within) = (self.search.schedule, self.search.within);
        self.search.schedule = ScheduleMode::Full;
        self.search.within = candidate;
        self.search.within_case = Some(program.to_owned());
        let (row, corpus_error) = self.search.search_one(entry, resolution);
        self.search.schedule = schedule;
        self.search.within = within;
        self.search.within_case = None;
        if corpus_error || row.get("cache_error").is_some() {
            return Err(row);
        }
        Ok(Some(row))
    }

    fn outcome_cache(&self) -> Value {
        self.search.outcome_cache(self.tier1_reason)
    }

    fn baseline_runs(&self) -> Value {
        self.search.runner.baseline_runs()
    }
}

/// What [`search_derived`] decided: one row per mutation it searched, in the order given, each
/// the row `run` gives the mutation (without the killer record's fields, which a caller with a
/// record adds); the `outcome_cache` object of a run document; `--verify`'s mismatches; the id
/// of the mutation a corpus error stopped the search at (the mutations after it have no row);
/// and whether the search found no corpus error and no failure.
#[derive(Debug)]
pub(crate) struct DerivedSearch {
    pub rows: Vec<Value>,
    pub outcome_cache: Value,
    pub mismatches: Vec<Value>,
    pub stopped: Option<String>,
    pub ok: bool,
}

/// What a derived list's search runs on: the admitted specification, the command's input
/// session, baseline runner and results update, the cache directory, the mode, the killer
/// record (each mutation's recorded killer by mutation id, tried first while it kills; empty
/// when there is none) and the front end's spelling.
pub(crate) struct DerivedContext<'a, 's> {
    pub spec: &'a AdmittedSpec,
    pub manifest: &'a FlowManifest,
    pub inputs: &'a mut InputSession<'s>,
    pub runner: &'a BaselineRunner<'a>,
    pub update: &'a crate::results::ResultsUpdate,
    pub cache: &'a Path,
    pub mode: RunMode,
    pub recorded: BTreeMap<String, String>,
    pub spelling: &'a dyn CommandSpelling,
    /// The front end's vocabulary, which says whether the definition declares a `finished` end
    /// (`crate::cli::FrontEnd::implementations`).
    pub vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
}

/// The kill search of a list a front end derived ([`crate::cli::FrontEnd::derived`]), each
/// mutation with its resolution, by the search `run` makes of an authored list (module
/// documentation, steps 1-7, first-kill schedule): the same programs O, the same tier-1 store
/// under the same outcome context, the same order C, the same fold and the same records. An
/// outcome record is keyed by the mutation's identity, its patch digest, and never by its id or
/// by which list holds it, so a derived mutation equal to an authored one reads and writes the
/// authored one's records: what either learns of a program, the other decides from the cache.
///
/// No memo is consulted and no mutant is compiled ahead: both only save time, and neither moves
/// a row ([`RunOptions::memo`], [`RunOptions::compile_workers`]). Each row carries
/// `recorded_killer` and `killer_change` against `recorded`, as a run's row does
/// ([`Search::record_fields`]). Nothing is written but the outcome records: no run report, and
/// no lock, which the caller settles ([`crate::lock::Lock::settle`]).
pub(crate) fn search_derived(
    context: DerivedContext<'_, '_>,
    mutations: &[(&Mutation, &Result<ResolvedMutation, InvalidMutation>)],
) -> DerivedSearch {
    let DerivedContext {
        spec,
        manifest,
        inputs,
        runner,
        update,
        cache,
        mode,
        recorded,
        spelling,
        vocabulary,
    } = context;
    let verify = mode == RunMode::Verify;
    let (tier1, tier1_reason) = match tier1_store(manifest, spec, cache, update.execution) {
        Ok(store) => (Some(store), None),
        Err(reason) => (None, Some(reason)),
    };
    let ends = ends_store(manifest, spec, cache, tier1.as_ref());
    let candidates = candidates(manifest, &update.rows);
    let mut search = Search {
        spec,
        manifest,
        inputs,
        runner,
        rows: &update.rows,
        tests: vec![None; candidates.len()],
        starts: kink_campaign::MutantStarts::new(),
        excluded: BTreeSet::new(),
        grammar: None,
        floor: poll_floor(&candidates),
        candidates,
        mode,
        tier1,
        ends,
        recorded,
        store: Store::new(cache),
        stats: Stats::default(),
        mismatches: Vec::new(),
        schedule: ScheduleMode::FirstKill,
        within: None,
        within_case: None,
        support: ClaimSupport::new(spec.validator.baseline()),
        spelling,
        projected: None,
        finished: Finished::new(vocabulary, manifest),
        // A derived search judges under no projection, so every request is cut at its first
        // decided difference, as without projections.
        stops: BTreeMap::new(),
        stop_override: BTreeMap::new(),
    };
    let mut rows = Vec::new();
    let mut stopped = None;
    let mut ok = true;
    for (mutation, resolution) in mutations {
        let (mut row, corpus_error) = search.search_one(mutation, resolution);
        search.record_fields(&mut row, mutation);
        if row.get("cache_error").is_some()
            || (row["status"] == "error" && row["reason"] == "no-comparable-program")
        {
            ok = false;
        }
        rows.push(row);
        if corpus_error {
            stopped = Some(mutation.id.clone());
            ok = false;
            break;
        }
    }
    if !search.mismatches.is_empty() {
        ok = false;
    }
    let outcome_cache = json!({
        "context_sha256": search.tier1.as_ref().map(OutcomeStore::context_sha256),
        "enabled": search.tier1.is_some() && !verify,
        "verify": verify,
        "reason": if verify {
            Some("--verify decides nothing from the outcome cache: it re-proves every valid \
                  record and writes none".to_owned())
        } else {
            tier1_reason
        },
        "mutations_from_cache": search.stats.mutations_from_cache,
        "programs_from_cache": search.stats.programs_from_cache,
        "records_written": search.stats.records_written,
    });
    DerivedSearch {
        rows,
        outcome_cache,
        mismatches: search.mismatches,
        stopped,
        ok,
    }
}

/// The tier-1 store of a command on `spec`, whose results update gave the execution digest
/// `execution`, under the cache directory `cache`: the outcome context names every input of an
/// outcome ([`crate::outcomes`]). The error is why tier 1 is off: a solver the clock bounds
/// ([`tier1_refusal`]), kink's unknown build, or a front end that cannot name what its kill
/// evidence depends on; every mutation then runs live.
fn tier1_store(
    manifest: &FlowManifest,
    spec: &AdmittedSpec,
    cache: &Path,
    execution: crate::digest::ExecutionDigest,
) -> Result<OutcomeStore, String> {
    if let Some(reason) = tier1_refusal(SolverProfile::BUILD, manifest.budget.backend_options()) {
        return Err(reason.to_owned());
    }
    let build = kink_campaign::kink_build().map_err(|e| {
        format!(
            "tier 1 is disabled: kink's build identity is unknown ({e}); every mutation runs live"
        )
    })?;
    let evidence = manifest.end_renderer.evidence().map_err(|e| {
        format!(
            "tier 1 is disabled: the front end cannot name what its kill evidence depends on \
             ({e}); every mutation runs live"
        )
    })?;
    Ok(OutcomeStore::new(
        cache,
        outcome_context(
            build,
            execution,
            manifest.budget,
            &spec.result,
            manifest.stop_value().as_ref(),
            evidence.as_ref(),
            manifest.observe_value().as_ref(),
        ),
    ))
}

/// The mutant ends store of a command on `spec` ([`crate::mutant_ends`]), under the cache
/// directory `cache`: on exactly where tier 1 is (`tier1`, [`tier1_store`]), its context the
/// tier-1 context with no projection in it ([`crate::digest::mutant_ends_context`]).
fn ends_store(
    manifest: &FlowManifest,
    spec: &AdmittedSpec,
    cache: &Path,
    tier1: Option<&OutcomeStore>,
) -> Option<MutantEndStore> {
    tier1.map(|tier1| {
        MutantEndStore::new(
            cache,
            crate::digest::mutant_ends_context(
                tier1.context(),
                crate::digest::ends_execution_digest(manifest, spec),
            ),
        )
    })
}

/// The comparable programs of `rows` (the results update's rows, in `FLOW.toml`'s order), the
/// possible killers O.
/// `P_max` (FB45-KINK): the largest baseline polls of the comparable programs, 0 without one. The
/// floor of every mutant's bound of polls, so a program whose baseline is cheap is not cut before
/// it has done the work of the corpus's most expensive baseline; a function of the corpus's
/// result records, never of the programs one call runs.
fn poll_floor(candidates: &[Candidate<'_>]) -> u64 {
    candidates
        .iter()
        .filter_map(|candidate| candidate.polls)
        .max()
        .unwrap_or(0)
}

fn candidates<'r>(manifest: &'r FlowManifest, rows: &'r [ProgramRow]) -> Vec<Candidate<'r>> {
    manifest
        .programs
        .iter()
        .zip(rows)
        .enumerate()
        .filter_map(|(index, (program, row))| candidate(index, &program.id, row))
        .collect()
}

/// `count` and `noun`, plural when `count` is not 1 (`1 mutation`, `3 programs`).
pub(crate) fn plural(count: usize, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

/// What tier 1 decides for a mutation with no call ([`tier1_decision`]).
#[derive(Clone, Debug, Eq, PartialEq)]
enum Tier1 {
    /// No program is in O: the row is the corpus error `no-comparable-program`.
    Empty,
    /// The records decide: the killer (a candidate) when the status is killed, and the records
    /// the row reads (candidates, in the order the row lists them).
    Decided {
        killer: Option<usize>,
        read: Vec<usize>,
    },
    /// The mutant runs live. `records` is false for the no-witness fallback: the canonical killer
    /// needs C and no compiled edit is stored, so the row runs as if no record were valid.
    Call { records: bool },
}

impl Tier1 {
    const fn decides(&self) -> bool {
        !matches!(self, Self::Call { .. })
    }
}

/// What tier 1 decides, with no call, for a mutation whose comparable programs are `order` (O, in
/// corpus order), whose valid tier-1 records are `records` (of programs of O), whose search order
/// C is `search` when the outcome file keeps the compiled edit, and whose lock names the program
/// `recorded` of O (README, "The corpus record").
///
/// Under [`ScheduleMode::FirstKill`]: an empty O decides; a recorded killer with a valid `killed`
/// record decides, as the killer; a recorded killer with no valid record does not (it must run);
/// otherwise (no recorded killer in O, or one whose record is not a kill) the canonical killer,
/// the first killing program in C, must be decided by the records alone: with no cached kill when
/// every program of O has a record (the fold), and with cached kills when C is known and every
/// program before the first cached kill in C has a record (that kill is the killer; the row reads
/// that prefix and the kill), or when every program has a record and exactly one is a kill (C
/// does not matter). Every program cached with several kills and no stored C is the no-witness
/// fallback.
///
/// Under [`ScheduleMode::Full`] the records decide only when every program of O has one: a
/// `killed` record does not decide a full row, which needs every cell. Its killer is the recorded
/// one when it is among the kills, else the only kill, else the first kill in C; several kills
/// with no stored C and no recorded killer among them is the no-witness fallback.
fn tier1_decision(
    order: &[usize],
    records: &[(usize, OutcomeRecord)],
    search: Option<&[usize]>,
    recorded: Option<usize>,
    schedule: ScheduleMode,
) -> Tier1 {
    kill_decision(
        order,
        |program| records.iter().any(|(c, _)| *c == program),
        |program| {
            records
                .iter()
                .any(|(c, record)| *c == program && record.outcome == CachedOutcome::Killed)
        },
        search,
        recorded,
        schedule,
    )
}

/// [`tier1_decision`] over any judged facts: `has(c)` says whether program `c` of `order` has a
/// verdict, `killed(c)` whether that verdict is a kill. Tier 1 asks it of the valid records; the
/// search under a projection ([`Search::project_row`]) of the programs judged under it.
fn kill_decision(
    order: &[usize],
    has: impl Fn(usize) -> bool,
    killed: impl Fn(usize) -> bool,
    search: Option<&[usize]>,
    recorded: Option<usize>,
    schedule: ScheduleMode,
) -> Tier1 {
    if order.is_empty() {
        return Tier1::Empty;
    }
    let every = order.iter().all(|&program| has(program));
    let kills = order
        .iter()
        .copied()
        .filter(|&program| killed(program))
        .collect::<Vec<_>>();
    let cached = || {
        order
            .iter()
            .copied()
            .filter(|&program| has(program))
            .collect::<Vec<_>>()
    };
    let recorded = recorded.filter(|k| order.contains(k));
    if schedule == ScheduleMode::Full {
        if !every {
            return Tier1::Call { records: true };
        }
        let killer = if kills.is_empty() {
            None
        } else if let Some(k) = recorded.filter(|k| kills.contains(k)) {
            Some(k)
        } else if let [only] = kills[..] {
            Some(only)
        } else if let Some(search) = search {
            search.iter().copied().find(|c| kills.contains(c))
        } else {
            return Tier1::Call { records: false };
        };
        return Tier1::Decided {
            killer,
            read: cached(),
        };
    }
    if let Some(k) = recorded {
        if killed(k) {
            return Tier1::Decided {
                killer: Some(k),
                read: vec![k],
            };
        }
        if !has(k) {
            return Tier1::Call { records: true };
        }
    }
    if kills.is_empty() {
        return if every {
            Tier1::Decided {
                killer: None,
                read: cached(),
            }
        } else {
            Tier1::Call { records: true }
        };
    }
    // The recorded killer's record, not a kill, is part of what decides: the row reads it too.
    let with_recorded = |mut read: Vec<usize>| {
        if let Some(k) = recorded.filter(|k| !read.contains(k)) {
            read.push(k);
        }
        read
    };
    match search {
        Some(search) => {
            let first = search
                .iter()
                .position(|c| kills.contains(c))
                .expect("C orders every program of O");
            if search[..first].iter().all(|&program| has(program)) {
                Tier1::Decided {
                    killer: Some(search[first]),
                    read: with_recorded(search[..=first].to_vec()),
                }
            } else {
                Tier1::Call { records: true }
            }
        }
        None if every && kills.len() == 1 => Tier1::Decided {
            killer: Some(kills[0]),
            read: cached(),
        },
        None if every => Tier1::Call { records: false },
        None => Tier1::Call { records: true },
    }
}

/// What `run` knows of a mutation's resolution (re-pin L1-4).
enum Resolution {
    /// Resolved in this command.
    Live(Result<ResolvedMutation, InvalidMutation>),
    /// Not resolved: the resolution memo's facts of a mutation tier 1 decides with no call.
    Memo(Facts),
}

impl Resolution {
    /// The rules the mutation edits; none when it does not resolve, or when a front end refused it
    /// (whose targets the run's `untargeted_rules` takes from a resolution of its own).
    fn rules(&self) -> &[EditedRule] {
        match self {
            Self::Live(Ok(resolved)) => &resolved.rules,
            Self::Live(Err(_)) => &[],
            Self::Memo(facts) => &facts.rules,
        }
    }
}

/// The row of a mutation whose resolution memo record differs from its live resolution in `run
/// --verify` (re-pin L1-4): status `error`, reason `resolution-mismatch`, whatever the live row
/// said; the record and the live facts are in the top-level `mismatches`.
fn resolution_mismatch(mut row: Value) -> Value {
    row["status"] = json!("error");
    row["reason"] = json!("resolution-mismatch");
    row["detail"] = json!(
        "the resolution memo's record of this mutation differs from its live resolution \
         (top-level mismatches); delete the cache's memo/ directory and report it"
    );
    row["action"] = json!(action("error", Some("resolution-mismatch")));
    row
}

/// The status and reason of a mutation whose row's `weakening` ([`weakening_value`]) is not null:
/// `equivalent` with [`VALID_CONDITION_REASON`] when every edited sentence keeps its axiom (kind
/// `valid-condition`), since the mutant then has exactly the specification's models;
/// [`UNKILLABLE`] with [`WEAKENING_REASON`] otherwise.
pub(crate) fn weakening_status(weakening: &Value) -> (&'static str, &'static str) {
    let kept = weakening.as_array().is_some_and(|sentences| {
        !sentences.is_empty()
            && sentences
                .iter()
                .all(|sentence| sentence["kind"] == WEAKENING_VALID_CONDITION)
    });
    if kept {
        ("equivalent", VALID_CONDITION_REASON)
    } else {
        (UNKILLABLE, WEAKENING_REASON)
    }
}

/// The `kind` of a sentence a weakening patch replaces by itself with conditions that hold
/// everywhere (kink-patch `WeakeningKind::ValidCondition`).
const WEAKENING_VALID_CONDITION: &str = "valid-condition";

/// The row's `weakening`: null, or for each sentence a weakening patch edits `{module, index,
/// label, head, kind}`, `label` the baseline sentence's (null without one), `head` the K label of
/// the function (null for a lemma), `kind` `deleted`, `narrowed` or `valid-condition` (the same
/// axiom: its `requires` adds only conjuncts that hold under every valuation of their variables;
/// kink27 R5-WEAKENING).
pub(crate) fn weakening_value(
    baseline: &kink_patch::Baseline,
    weakening: Option<&Weakening>,
) -> Value {
    weakening.map_or(Value::Null, |weakening| {
        Value::Array(
            weakening
                .equations
                .iter()
                .map(|weakened| {
                    json!({
                        "module": weakened.at.module,
                        "index": weakened.at.index,
                        "label": baseline
                            .sentence(&weakened.at)
                            .and_then(|sentence| sentence.attributes().string(AttributeKey::Label)),
                        "head": weakened.head,
                        "kind": match weakened.kind {
                            WeakeningKind::Deleted => "deleted",
                            WeakeningKind::Narrowed => "narrowed",
                            WeakeningKind::ValidCondition => WEAKENING_VALID_CONDITION,
                        },
                    })
                })
                .collect(),
        )
    })
}

/// The row of a mutation that does not resolve (or whose patch kink-patch refuses), or whose
/// patch the host refused the stack to encode (status `error`;
/// [`crate::mutation::InvalidReason::status`]).
fn invalid(mut row: Map<String, Value>, invalid: InvalidMutation, digest: Value) -> Value {
    row.insert("digest".into(), digest);
    row.insert("status".into(), json!(invalid.reason.status()));
    row.insert("reason".into(), json!(invalid.reason.as_str()));
    row.insert("edit".into(), json!(invalid.edit));
    row.insert("detail".into(), json!(invalid.detail));
    row.insert("rules".into(), Value::Null);
    finish(row, None, None, RowCalls::default(), Vec::new())
}

/// Fills the row's `removed_claims` from the deciding call's plan (re-pin R0-tail, R0c-fix-4
/// review minor 2), as `inconsistent_pairs` is filled from its report. The runner records there
/// the claims the mutant ran without and those that refuse it, among them each compiled equation
/// the source reading does not explain (`unsupported`, key `unread-equation`), which the row's own
/// reading before the call (`ClaimSupport::withdraw`) cannot know. Otherwise both readings come
/// from the same withdrawal of the same patch. A plan that records no claim (a refusal before
/// claim removal, such as `equivalent-compilation`) leaves the row's own reading.
fn verdict_claims(
    row: &mut Map<String, Value>,
    claims: &Withdrawal,
    value: impl FnOnce(&Withdrawal) -> Value,
) {
    if *claims != Withdrawal::default() {
        row.insert("removed_claims".into(), value(claims));
    }
}

/// `row` with the members a search's rows carry (`facts`), for a grammar row decided with no
/// call ([`Search::decided_grammar_row`]).
fn with_grammar_facts(row: &mut Map<String, Value>, facts: Facts) {
    row.insert("typing_diagnostics".into(), facts.typing_diagnostics);
    row.insert(
        "identity".into(),
        json!(facts.identity.map(|identity| identity.to_string())),
    );
    row.insert("removed_claims".into(), facts.removed_claims);
    row.insert("inconsistent_pairs".into(), json!([]));
    row.insert("weakening".into(), facts.weakening);
}

/// The row of a verdict: the report's status, the killer (the search's choice: the recorded
/// killer while it kills, else the first killing program in C), the killer's source, the deciding
/// call's mutant-scope failure as the reason, and under `Full` `killed_by`
/// ([`Search::killed_by`]).
#[allow(clippy::too_many_arguments)]
fn verdict_row(
    mut row: Map<String, Value>,
    report: &MutantReport,
    killed_by: Option<Vec<String>>,
    killer: Option<String>,
    reason: Option<String>,
    source: Option<&str>,
    calls: RowCalls,
    executed: Vec<Value>,
) -> Value {
    row.insert("status".into(), json!(status_name(report.status)));
    row.insert("reason".into(), json!(reason));
    row.insert(
        "inconsistent_pairs".into(),
        json!(
            report
                .inconsistent_pairs
                .iter()
                .map(kink_native::consistency::UnjoinedEquations::value)
                .collect::<Vec<_>>()
        ),
    );
    let killer = killer.filter(|_| report.status == MutantStatus::Killed);
    if let Some(killers) = killed_by {
        row.insert("killed_by".into(), json!(killers));
    }
    if killer.is_some() {
        row.insert("rules".into(), Value::Null);
    }
    let source = killer.as_ref().and(source);
    finish(row, killer, source, calls, executed)
}

/// The reason of an `unknown` status when a live test of the mutation was excluded
/// (kink-native `exclusion`: the run is no evidence, for example `implementation-chosen-hook`):
/// the first such exclusion in run order.
fn exclusion_reason<'r>(
    report: &MutantReport,
    runs: impl IntoIterator<Item = &'r MutantRun>,
) -> Option<String> {
    if report.status != MutantStatus::Unknown {
        return None;
    }
    runs.into_iter()
        .flat_map(|run| &run.plan.tests)
        .find_map(|test| match test.run {
            TestRun::Failed(kind) => kind
                .exclusion()
                .map(|exclusion| exclusion.name().to_owned()),
            TestRun::Compared(_) | TestRun::SkippedAfterKill => None,
        })
}

/// Why a program left a mutant undecided, as a row's reason is folded from it ([`open_reason`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Undecided {
    /// The ends of the mutant's run hold open applications of edited functions
    /// (`report::open_application_cause`; `OutcomeRecord::open_application`).
    Open,
    /// The work budget cut the mutant's run (FB45-KINK: its last leaf is `poll-bound`;
    /// `RunNotes::poll_bound`, `OutcomeRecord::polls.cut`).
    Cut,
    /// Any other reason (a failed run among them).
    Other,
}

/// Each program a live call left undecided (some slot neither `agree` nor `distinguish`, or a
/// failed run), by id, with why ([`Undecided`]): open applications of edited functions at the
/// ends of the mutant's run (`report::open_application_cause`), the work budget's cut, or another
/// reason, a failed run's among them. What an `unknown` record of the call keeps
/// (`OutcomeRecord::open_application`; the cut is the record's `polls`), and what the row's
/// reason is folded from ([`open_reason`]).
fn entry_opens(live: &LiveCall) -> BTreeMap<String, Undecided> {
    let mutant = &live.mutant;
    mutant
        .plan
        .tests
        .iter()
        .filter_map(|test| {
            let evidence = mutant
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == test.test_id);
            let open = match &test.run {
                TestRun::SkippedAfterKill => return None,
                TestRun::Failed(_) => Undecided::Other,
                TestRun::Compared(outcomes) => {
                    if outcomes.contains(&OracleOutcome::Distinguish)
                        || outcomes
                            .iter()
                            .all(|outcome| *outcome == OracleOutcome::Agree)
                    {
                        return None;
                    }
                    if open_application_cause(
                        &test.run,
                        evidence,
                        live.recording
                            .mutant_run(mutant.plan.mutant_id, &test.test_id)
                            .map(|run| &run.census),
                        &live.edited,
                    ) {
                        Undecided::Open
                    } else if evidence.is_some_and(|evidence| evidence.notes.poll_bound) {
                        Undecided::Cut
                    } else {
                        Undecided::Other
                    }
                }
            };
            Some((test.test_id.clone(), open))
        })
        .collect()
}

/// The undecided programs of cached records, by id, as [`entry_opens`] gives them for a live
/// call: each `unknown` record's `open_application`, else its run's cut by the work budget.
fn cached_opens<'c>(
    records: &[(usize, OutcomeRecord)],
    id: impl Fn(usize) -> &'c str,
) -> BTreeMap<String, Undecided> {
    records
        .iter()
        .filter(|(_, record)| record.outcome == CachedOutcome::Unknown)
        .map(|(c, record)| {
            let undecided = if record.open_application {
                Undecided::Open
            } else if record.polls.cut {
                Undecided::Cut
            } else {
                Undecided::Other
            };
            (id(*c).to_owned(), undecided)
        })
        .collect()
}

/// The reason of an `unknown` row every undecided program of which, live or cached, is undecided
/// for one reason (`opens`, from [`entry_opens`] and [`cached_opens`]): [`OPEN_APPLICATION_REASON`]
/// when the ends of the mutant's run hold open applications of edited functions,
/// [`WORK_BUDGET_REASON`] when the work budget cut the mutant's run (FB45-KINK); none when no
/// program is undecided or they are undecided for different reasons or another.
fn open_reason(report: &MutantReport, opens: &BTreeMap<String, Undecided>) -> Option<String> {
    if report.status != MutantStatus::Unknown || opens.is_empty() {
        return None;
    }
    let all = |reason| opens.values().all(|undecided| *undecided == reason);
    if all(Undecided::Open) {
        Some(OPEN_APPLICATION_REASON.to_owned())
    } else if all(Undecided::Cut) {
        Some(WORK_BUDGET_REASON.to_owned())
    } else {
        None
    }
}

/// Whether `program` is a stated case of the grammar row `row` (a program whose met statement
/// says the specification rejects it at parse, which the row's grammar mutant may run alone).
fn stated_case(row: &Value, program: &str) -> bool {
    row["grammar"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|case| case["program"] == program && !case["stated"].is_null())
}

/// The executed entry of the mutant's run alone (`evidence`) of the stated case `case`, judged
/// ([`reparse::alone`]) with the acceptance `label` (`accepted`, `rejected` or none): its outcome
/// `distinguish` for a kill, `agree` for a rejection, the failed run's status, `timeout` where a
/// side timed out (so `crate::clock` reads a run the clock stopped), else `unknown`, with its
/// cause where it decides nothing.
fn alone_entry(case: &reparse::Case, evidence: &TestEvidence, label: Option<&str>) -> Value {
    let outcome = match (&case.verdict, &evidence.run) {
        (reparse::Verdict::Killed(_), _) => "distinguish",
        (reparse::Verdict::Agree, _) => "agree",
        (_, kink_campaign::SideRun::Failed(kind)) => status_name(kind.status()),
        (_, kink_campaign::SideRun::Sides { sides })
            if sides
                .iter()
                .any(|side| matches!(side, kink_campaign::OracleSide::Timeout)) =>
        {
            "timeout"
        }
        _ => "unknown",
    };
    let failure = match &evidence.run {
        kink_campaign::SideRun::Failed(kind) => Some(kebab(&format!("{kind:?}"))),
        kink_campaign::SideRun::Sides { .. } => None,
    };
    json!({
        "program": case.program,
        "alone": true,
        "outcome": outcome,
        "acceptance": label,
        "failure": failure,
        "cause": (outcome != "distinguish" && outcome != "agree").then(|| case.detail.clone()),
        "cached": false,
    })
}

/// Whether `run` judges `projection` per program (`judge`): an `end` or `trace` projection judged
/// flow-side, an `accepts` projection, a definition-sourced metric (`Judge::Count`), or one judged
/// as the run's own that has a `domain`.
fn per_program(projection: &ProjectionSection, judge: &Judge) -> bool {
    match judge {
        Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => true,
        Judge::Run => projection.domain.is_some(),
        Judge::Unobservable(_) => false,
    }
}

/// The direction of a grammar kill by the program of O `killer` (R3, as [`reparse::read_call`]
/// reads a call's killer): its reparse's kill, `parses-differently` where the mutant ran it from
/// another configuration, `runs-differently` where both grammars parse it alike.
fn killer_direction(cases: &[reparse::Case], killer: Option<&str>) -> Option<reparse::Direction> {
    cases
        .iter()
        .filter(|case| !case.stated && Some(case.program.as_str()) == killer)
        .find_map(|case| match (case.reparse, &case.start, &case.verdict) {
            (_, _, reparse::Verdict::Killed(direction)) => Some(*direction),
            (_, Some(_), reparse::Verdict::Run) => Some(reparse::Direction::ParsesDifferently),
            ("same", None, reparse::Verdict::Run) => Some(reparse::Direction::RunsDifferently),
            _ => None,
        })
}

/// Each `projections` entry of a grammar row with its `direction` (R3): an entry that has none
/// (the row's own status restated, or given to a row no program decides) takes the row's
/// direction where it names the row's status and killer, else null. A rule row is unchanged.
fn ensure_directions(row: &mut Value) {
    if !row["grammar"].is_array() {
        return;
    }
    let (status, killer, direction) = (
        row["status"].clone(),
        row["killer"].clone(),
        row["direction"].clone(),
    );
    if let Some(entries) = row.get_mut("projections").and_then(Value::as_array_mut) {
        for entry in entries {
            if entry.get("direction").is_none() {
                entry["direction"] = if entry["status"] == status && entry["killer"] == killer {
                    direction.clone()
                } else {
                    Value::Null
                };
            }
        }
    }
}

/// A full grammar row's `killed_by` (`run --full`, R3): every case whose cell kills, in the row's
/// grammar order (O's order, then the stated cases): a reparse kill, a program of O whose run (its
/// executed entry, not a run alone) distinguishes, and a stated case its run alone kills. A row
/// whose status no case decides keeps the one it has.
fn full_grammar_cells(row: &mut Value, cases: &[reparse::Case]) {
    if !matches!(
        row["status"].as_str(),
        Some("killed" | "survived" | "unknown" | "timeout")
    ) {
        return;
    }
    let distinguished = |program: &str| {
        row["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|entry| {
                entry["program"] == program
                    && entry["alone"] != true
                    && entry["outcome"] == "distinguish"
            })
    };
    let killed_by = cases
        .iter()
        .filter(|case| {
            matches!(case.verdict, reparse::Verdict::Killed(_))
                || (!case.stated
                    && case.verdict == reparse::Verdict::Run
                    && distinguished(&case.program))
        })
        .map(|case| case.program.clone())
        .collect::<Vec<_>>();
    row["killed_by"] = json!(killed_by);
}

/// The stated cases of a grammar mutation and their runs alone ([`Search::run_alone`]): the
/// row's cases, each stated one judged once it ran; the runs' executed entries; the call with
/// its wall time; whether the call was made.
#[derive(Clone, Default)]
struct Alone {
    cases: Vec<reparse::Case>,
    executed: Vec<Value>,
    calls: Vec<(Value, Value)>,
    ran: bool,
    /// The runs were made for the row's own status (O kills nothing, its recorded killer is a
    /// stated case, or a full row's cells), so they are the row's `executed` and `calls`; else
    /// only for its projections, whose `projection_search` lists them (R3).
    for_row: bool,
}

/// A row's `calls` and `call_wall_ms` (the same order).
type RowCalls = (Vec<Value>, Vec<Value>);

/// Complete a mutation row: killer, killer_source, killer_from_cache, executed, calls, their
/// wall times and the survivor report's action (`rules` is null unless the mutation resolved
/// and was not killed; `killed_by` is null unless a full row's fold decided it).
fn finish(
    mut row: Map<String, Value>,
    killer: Option<String>,
    source: Option<&str>,
    (calls, call_wall_ms): RowCalls,
    executed: Vec<Value>,
) -> Value {
    row.entry("reason").or_insert(Value::Null);
    row.entry("witnesses").or_insert(Value::Null);
    row.entry("witnesses_global").or_insert(Value::Null);
    row.entry("rules").or_insert(Value::Null);
    row.entry("identity").or_insert(Value::Null);
    row.entry("unusable_killer").or_insert(Value::Null);
    row.entry("weakening").or_insert(Value::Null);
    row.entry("killed_by").or_insert(Value::Null);
    // An `equivalent` mutant denotes the specification's theory (every edited equation keeps its
    // axiom, `valid-condition`, or it compiles to the baseline's definition,
    // `equivalent-compilation`), so every claim of the specification holds of it: it withdraws
    // none, whatever the edit's scope would withdraw from another edit.
    if row.get("status").and_then(Value::as_str) == Some("equivalent")
        && row.contains_key("removed_claims")
    {
        row.insert(
            "removed_claims".into(),
            json!({"removed": [], "unsupported": []}),
        );
    }
    // A survivor some program of which agreed only up to its baseline's horizon says so
    // (`horizon`, absent otherwise), and so does its action.
    let horizons = if row.get("status").and_then(Value::as_str) == Some("survived") {
        survivor_horizons(&executed)
    } else {
        Vec::new()
    };
    let action = action(
        row["status"].as_str().unwrap_or_default(),
        if horizons.is_empty() {
            row["reason"].as_str()
        } else {
            Some(horizon_reason(&horizons))
        },
    );
    if !horizons.is_empty() {
        row.insert("horizon".into(), json!(horizons));
    }
    row.insert("action".into(), json!(action));
    row.insert("killer".into(), json!(killer));
    row.insert("killer_source".into(), json!(source));
    row.insert(
        "killer_from_cache".into(),
        json!(source == Some(SOURCE_OUTCOME_CACHE)),
    );
    row.insert("executed".into(), json!(executed));
    row.insert("calls".into(), json!(calls));
    row.insert("call_wall_ms".into(), json!(call_wall_ms));
    Value::Object(row)
}

/// The `reading` of a stored [`EditWitness`]: the edit as a ground program witnesses it.
const GROUND_READING: &str = "ground-programs";

/// A mutant's compiled edit as a ground program witnesses it (kink-campaign
/// [`CompiledEdit::for_ground_tests`]: [`CompiledEdit::between`] on the side the programs run
/// on, the rule kink-campaign's coverage selection reads, or on the mutant as written when kink
/// withdrew only definedness claims from it, whose withdrawal adds no witness through a ground
/// program's coverage) read through the baseline's
/// [`RuleAuthors`], since kink-flow's result records keep coverage by baseline sentence: the
/// baseline sentences behind the removed compiled ids that a run witnesses by k-rust `matched`
/// (a rewrite rule id whose edit is not confined to its right-hand side or `ensures`, an equation
/// id whose edit changed its condition; [`Witness::Matched`]) and those it witnesses by `applied`
/// (an id whose edit is confined to its right-hand side or `ensures`). The outcome file keeps it
/// (`witness`, [`crate::outcomes`]), so that a row
/// tier 1 decides with no compile still has its `witnesses`.
///
/// Reading by baseline sentence differs from kink-campaign's reading by compiled id in two ways,
/// both in which programs come first only, never in a status: a removed id with no baseline
/// sentence (a generated axiom, [`Authorship::Unmapped`]) is witnessed by no program, and a
/// sentence behind several compiled ids is witnessed by a program that matched or applied any of
/// them, not only the removed one.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct EditWitness {
    /// The edit is not site-local: every program witnesses it.
    global: bool,
    matched: BTreeSet<(String, u64)>,
    applied: BTreeSet<(String, u64)>,
}

impl EditWitness {
    fn of(edit: &CompiledEdit, authors: &RuleAuthors) -> Self {
        let mut witness = Self {
            global: edit.global,
            ..Self::default()
        };
        if edit.global {
            return witness;
        }
        for id in &edit.removed_rule_ids {
            let Some(Authorship::Sentences(sentences)) = authors.get(id) else {
                continue;
            };
            let into = match edit.witness(id) {
                Witness::Matched => &mut witness.matched,
                Witness::Applied => &mut witness.applied,
            };
            into.extend(
                sentences
                    .iter()
                    .map(|at| (at.module.clone(), u64::from(at.index))),
            );
        }
        witness
    }

    /// `{reading, global, matched: [{module, index}], applied: [{module, index}]}`, each list
    /// sorted; `reading` is [`GROUND_READING`].
    fn value(&self) -> Value {
        let sentences = |set: &BTreeSet<(String, u64)>| {
            set.iter()
                .map(|(module, index)| json!({"module": module, "index": index}))
                .collect::<Vec<_>>()
        };
        json!({
            "reading": GROUND_READING,
            "global": self.global,
            "matched": sentences(&self.matched),
            "applied": sentences(&self.applied),
        })
    }

    /// The inverse of [`Self::value`]; `None` for null or a value of another shape.
    ///
    /// A value without `reading` was written before the edit was read as a ground program
    /// witnesses it (kink-campaign [`CompiledEdit::for_ground_tests`]), from the claim-free side
    /// alone. That is the ground reading exactly when the mutant as written is not read instead:
    /// when kink withdrew no claim from the mutant (the two sides are one definition) or a claim
    /// other than a definedness claim (kink-campaign [`ground_reading_is_as_written`]). It is
    /// read only then, which `removed_claims`, the row's (`report::claims_value`, a function of
    /// the specification and the mutation, as the stored edit is), tells. Otherwise the
    /// claim-free side's edit can be wider than the author's: a withdrawn `total` or
    /// `functional` changes a declaration, which makes it `global`, and a withdrawn
    /// `preserves-definedness`, a rule attribute, makes a rule the author did not edit, or one
    /// whose right-hand side alone the author edited, witnessed by `matched`. A row whose
    /// `removed_claims` does not decode reads no value without `reading`.
    fn from_value(value: &Value, removed_claims: &Value) -> Option<Self> {
        match value.get("reading") {
            None => {
                let keys = removed_claims["removed"]
                    .as_array()?
                    .iter()
                    .map(|claim| claim["key"].as_str())
                    .collect::<Option<Vec<_>>>()?;
                if !keys.is_empty() && ground_reading_is_as_written(keys) {
                    return None;
                }
            }
            Some(reading) if reading == GROUND_READING => {}
            Some(_) => return None,
        }
        let sentences = |key: &str| {
            value[key]
                .as_array()?
                .iter()
                .map(|at| Some((at["module"].as_str()?.to_owned(), at["index"].as_u64()?)))
                .collect::<Option<BTreeSet<_>>>()
        };
        Some(Self {
            global: value["global"].as_bool()?,
            matched: sentences("matched")?,
            applied: sentences("applied")?,
        })
    }
}

/// Whether the candidate's cached coverage witnesses the mutant's compiled edit
/// ([`EditWitness`]): every program witnesses an edit that is `global`, and a program whose
/// coverage is not complete witnesses every edit; otherwise a program witnesses the edit when it
/// matched (k-rust `matched`: began to decide the condition) a sentence of `matched`, or applied
/// (`applied`: built a candidate, defined or rolled back) one of `applied`
/// ([`CompiledEdit::witness`]). A program that only matched a rule whose guard it refuted cannot
/// witness a change of what the rule does once it applies, but can witness a change of its
/// `requires` or left-hand side, under which that guard can hold; an attribute edit or a deletion
/// it witnesses only where it left the guard undecided, which `matched` does not tell from a
/// refuted guard (kink-campaign `selection`, module doc). One whose candidate was rolled back
/// can witness any of these, since an edit can make that candidate defined.
fn witnesses(candidate: &Candidate<'_>, witness: &EditWitness) -> bool {
    witness.global
        || !candidate.complete
        || !witness.matched.is_disjoint(&candidate.matches)
        || !witness.applied.is_disjoint(&candidate.applies)
}

/// The run document's accounting of the command: `outcome_cache`, `mismatches`,
/// `baseline_runs`, the `schedule` and `untargeted_rules` (outside every digest and key).
struct Accounting<'m> {
    outcome_cache: Value,
    mismatches: &'m [Value],
    baseline_runs: Value,
    /// [`schedule_name`] of the run's schedule; under `full` the document carries the `matrix`.
    schedule: Value,
    untargeted_rules: Value,
    /// The baseline's data facts (kink-native `DataFacts::value`): the premises and findings.
    data: Value,
    /// The specification's definition exclusion, as `spec.exclusion` prints it
    /// (`crate::exclusion::definition_exclusion`).
    exclusion: Value,
    /// The slots and the cells the programs' second slot compares
    /// (`crate::observed::ResultProjection::value`), so that every survivor is reported with the
    /// cells it was compared on.
    result: Value,
    /// The execution digest `{kind, digest}` that keyed the result cache and tier 1
    /// (`digest::execution_digest`), so a reader can see why a store hit or missed.
    execution: Value,
    /// The manifest, when it declares `[stop]`: the document names the stop (`stop`), and each
    /// survivor that edits a rule the stop stops before says so (`stop_hides_edit`).
    stop: Option<&'m FlowManifest>,
    /// The manifest's observation declaration (`FlowManifest::observe_value`), which the document
    /// names (`observe`); `None` without `[observe]`.
    observe: Option<Value>,
    /// The manifest's projections (`FlowManifest::projections_value`), which the document names
    /// (`projections`); `None` when it declares none.
    projections: Option<Value>,
    /// What the runs compare their states up to where they look for a return
    /// (`crate::report::cycle_cells_value` of `AdmittedSpec::cycle_cells`), which the document
    /// names (`cycle_cells`); `None` without `[observe]` or an admitted specification.
    cycle_cells: Option<Value>,
    /// The document's `lock`: null without a lock ([`crate::lock`]).
    lock: Value,
    /// The coverage of the programs' current records (`crate::check::rows_coverage`), from which a
    /// survivor's `stop_hides_edit` is read under a stop condition; `None` where no run judged
    /// the programs.
    coverage: Option<&'m crate::check::CorpusCoverage>,
    /// The mutations of the run's list, whose expectations without a row the document lists as
    /// unchecked (`crate::report::check_expectations`); empty where no list decoded.
    list: &'m [Mutation],
}

impl Accounting<'_> {
    const NONE: Accounting<'static> = Accounting {
        outcome_cache: Value::Null,
        mismatches: &[],
        baseline_runs: Value::Null,
        schedule: Value::Null,
        untargeted_rules: Value::Null,
        data: Value::Null,
        exclusion: Value::Null,
        result: Value::Null,
        execution: Value::Null,
        stop: None,
        observe: None,
        projections: None,
        cycle_cells: None,
        lock: Value::Null,
        coverage: None,
        list: &[],
    };
}

/// The rules the resolving mutations address.
pub fn targeted(
    resolutions: &[Result<ResolvedMutation, InvalidMutation>],
) -> BTreeSet<SentenceRef> {
    resolutions
        .iter()
        .flatten()
        .flat_map(|resolved| resolved.rules.iter().map(|rule| rule.at.clone()))
        .collect()
}

fn document(
    record: &AdmissionRecord,
    digest: Option<Sha256Digest>,
    programs: &[Value],
    mutations: Vec<Value>,
    stopped: Option<Value>,
    accounting: Accounting<'_>,
) -> Value {
    let refusal = record.refusal.as_ref();
    let mut mutations = mutations;
    if let Some(hides) = accounting
        .stop
        .and_then(|manifest| crate::check::StopHides::of(manifest, accounting.coverage))
    {
        for row in &mut mutations {
            hides.annotate_survivor(row);
        }
    }
    // Each row's expectation, from its status: the same on every run of the same verdicts; and
    // each one the run did not check.
    let expectations = crate::report::check_expectations(&mut mutations, accounting.list);
    let survivors = survivors(&mutations);
    // The kill matrix of a full run, from its rows (`report::matrix`); null under first-kill, whose
    // rows hold only the cells up to the first kill, and when the specification is refused.
    let matrix = if refusal.is_none() && accounting.schedule == schedule_name(ScheduleMode::Full) {
        matrix(programs, &mutations)
    } else {
        Value::Null
    };
    let counts = STATUSES
        .iter()
        .map(|status| {
            (
                (*status).to_owned(),
                json!(mutations.iter().filter(|m| m["status"] == *status).count()),
            )
        })
        .collect::<Map<_, _>>();
    let mut document = crate::with_z3_build(json!({
        "schema": RUN_SCHEMA,
        "version": RUN_VERSION,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "result_schema_version": RESULT_SCHEMA_VERSION,
        "kink_build": run_document_build(),
        "kink": kink_campaign::kink_identity(),
        "spec": {
            "outcome": if refusal.is_some() { "refused" } else { "admitted" },
            "stage": refusal.map(|r| &r.stage),
            "reason": refusal.map(|r| &r.reason),
            "detail": refusal.map(|r| &r.detail),
            "digest": digest.map(|d| d.to_string()),
            "execution_digest": accounting.execution,
            "files": record
                .files
                .iter()
                .map(|f| json!({"name": f.name, "sha256": f.sha256.to_string()}))
                .collect::<Vec<_>>(),
            "exclusion": accounting.exclusion,
        },
        "programs": programs,
        "unusable_programs": unusable_programs(programs),
        "mutations": mutations,
        "counts": counts,
        "survivors": survivors,
        "expectations": expectations,
        "result": accounting.result,
        "stopped": stopped,
        "outcome_cache": accounting.outcome_cache,
        "mismatches": accounting.mismatches,
        "baseline_runs": accounting.baseline_runs,
        "schedule": accounting.schedule,
        "matrix": matrix,
        "untargeted_rules": accounting.untargeted_rules,
        "data": accounting.data,
        "lock": accounting.lock,
    }));
    // Absent without a stop, so a document without one is the document it was before stops.
    if let Some(stop) = accounting.stop.and_then(FlowManifest::stop_value) {
        document["stop"] = stop;
    }
    if let Some(observe) = accounting.observe {
        document["observe"] = observe;
    }
    // Absent without `[observe]` (Foldiboy round 4, R4-2).
    if let Some(cycle_cells) = accounting.cycle_cells {
        document["cycle_cells"] = cycle_cells;
    }
    if let Some(projections) = accounting.projections {
        document["projections"] = projections;
    }
    if let Some(counts) = crate::report::projection_counts(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["projection_counts"] = counts;
    }
    // Absent where no row is a grammar mutation the search judged, so such a document is the one
    // it was before grammar mutations were judged.
    if let Some(targets) = crate::report::grammar_targets(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["grammar_targets"] = targets;
    }
    // Absent where no kill's premise is contradicted later, so such a document is the one it
    // was before (R3-3).
    if let Some(contradicted) = crate::report::kills_contradicted_later(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["kills_contradicted_later"] = contradicted;
    }
    document
}

/// The run document's `kink_build`: the build that wrote it (kink-campaign `identity::kink_build`,
/// packet CACHE-ID-fix-1), or null when the executable cannot be read, which `kink-flow report`
/// never accepts.
fn run_document_build() -> Value {
    kink_campaign::kink_build().map_or(Value::Null, |build| json!(build.to_string()))
}

/// The run document of a mutation list that does not decode, for a run under `schedule`: it names
/// the schedule, and its `matrix` is null, since no specification was admitted for it.
pub fn mutation_list_refused(detail: &str, schedule: ScheduleMode) -> Value {
    crate::with_z3_build(json!({
        "schema": RUN_SCHEMA,
        "version": RUN_VERSION,
        "schedule": schedule_name(schedule),
        "matrix": null,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "kink_build": run_document_build(),
        "kink": kink_campaign::kink_identity(),
        "mutation_list": {"outcome": "refused", "detail": detail},
    }))
}

/// The run document of a run whose lock at `path` does not decode (README, "The corpus record"):
/// it names the schedule and the refused lock (`lock: {path, outcome: "refused", detail}`), and has
/// no specification and no mutation row, since the lock is read before admission.
pub fn lock_refused(path: &Path, detail: &str, schedule: ScheduleMode) -> Value {
    crate::with_z3_build(json!({
        "schema": RUN_SCHEMA,
        "version": RUN_VERSION,
        "schedule": schedule_name(schedule),
        "matrix": null,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "kink_build": run_document_build(),
        "kink": kink_campaign::kink_identity(),
        "lock": crate::lock::refused_value(path, detail),
    }))
}

/// The path of the run document of the cache `cache` (or the manifest's default cache).
pub fn report_path(manifest: &FlowManifest, cache: Option<&Path>) -> PathBuf {
    cache_directory(manifest, cache).join(REPORT_FILE)
}

#[cfg(test)]
mod tests {
    use super::*;
    use kink_patch::{Claim, SentenceOrigin, UNREAD_EQUATION_CLAIM};

    /// Foldiboy round 2, R2-1: a program's stop set is the channels every projection judged on it
    /// reads; an `accepts` projection, a definition metric or an `end` projection reading no
    /// channel empties it; a `trace` projection reading none and a projection with the search's
    /// own observation constrain nothing; a projection whose domain does not hold the program is
    /// not judged there; a set of every channel is no set. An `accepts` projection empties it
    /// whatever the definition declares (RTB-1): a definition with no `finished` end still
    /// decides the acceptance of ends at the stop and of declared refusals, which needs the
    /// mutant's run to its end; but over a program whose baseline acceptance is undecided it
    /// constrains nothing, since no mutant run decides it there.
    #[test]
    fn a_programs_stop_set_is_what_every_projection_judged_on_it_reads() {
        let stops_of = |projections: &str, decided: bool| {
            let manifest = FlowManifest::decode(
                &format!(
                    "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n\
                     [[observe.point]]\nname = \"a\"\nafter = [\"CALC.a\"]\nstutter = \"count\"\n\n\
                     [[observe.point]]\nname = \"b\"\nafter = [\"CALC.b\"]\nstutter = \"count\"\n\n\
                     [[observe.point]]\nname = \"c\"\nafter = [\"CALC.c\"]\nstutter = \"count\"\n\n\
                     {projections}\
                     [[program]]\nid = \"p\"\ntext = \"1\"\n\n[[program]]\nid = \"q\"\ntext = \"2\"\n"
                ),
                Path::new("corpus"),
            )
            .unwrap();
            let listed = listed_judges(&manifest);
            let every = ["a", "b", "c"].map(str::to_owned).into_iter().collect();
            manifest
                .programs
                .iter()
                .map(|program| {
                    program_stops(&every, &listed, program, || decided)
                        .map(|set| set.into_iter().collect::<Vec<_>>())
                })
                .collect::<Vec<_>>()
        };
        let stops = |projections: &str| stops_of(projections, true);
        let set = |channels: &[&str]| Some(channels.iter().map(|c| (*c).to_owned()).collect());
        // The search's own observation alone: every channel, no set.
        assert_eq!(
            stops("[[projection]]\nname = \"d\"\nchannels = [\"a\", \"b\", \"c\"]\n\n"),
            [None, None]
        );
        // Channel subsets meet; a trace reading none constrains nothing.
        assert_eq!(
            stops(
                "[[projection]]\nname = \"d\"\nchannels = [\"a\", \"b\", \"c\"]\n\n\
                 [[projection]]\nname = \"x\"\nchannels = [\"a\", \"b\"]\n\n\
                 [[projection]]\nname = \"t\"\nkind = \"trace\"\nchannels = [\"b\", \"c\"]\n\n"
            ),
            [set(&["b"]), set(&["b"])]
        );
        // An `end` projection reading no channel, a metric, an `accepts`: the empty set.
        for projection in [
            "[[projection]]\nname = \"o\"\ncompare = [\"k\"]\n\n",
            "[[projection]]\nname = \"m\"\nkind = \"metric\"\nsource = \"definition\"\n\
             count = { channel = \"a\" }\ndirection = \"lower\"\n\n",
            "[[projection]]\nname = \"y\"\nkind = \"accepts\"\n\n",
        ] {
            assert_eq!(stops(projection), [set(&[]), set(&[])], "{projection}");
        }
        // An `accepts` projection over a program whose baseline acceptance is undecided reads
        // nothing of its request (no mutant run decides it); the other projections still do.
        assert_eq!(
            stops_of(
                "[[projection]]\nname = \"y\"\nkind = \"accepts\"\n\n",
                false
            ),
            [None, None]
        );
        assert_eq!(
            stops_of(
                "[[projection]]\nname = \"y\"\nkind = \"accepts\"\n\n\
                 [[projection]]\nname = \"x\"\nchannels = [\"a\"]\n\n",
                false
            ),
            [set(&["a"]), set(&["a"])]
        );
        // A domain: the projection is judged only on the programs it holds.
        assert_eq!(
            stops("[[projection]]\nname = \"o\"\ncompare = [\"k\"]\ndomain = [\"p\"]\n\n"),
            [set(&[]), None]
        );
    }

    /// An executed entry carries each count of undecided solver answers, k-rust's and kink's,
    /// exactly when it is not zero, whatever the other count is.
    #[test]
    fn an_entry_carries_each_nonzero_count_of_undecided_answers() {
        for (smt, decider) in [(0, 0), (2, 0), (0, 3), (2, 3)] {
            let notes = kink_campaign::RunNotes {
                smt_unknowns: smt,
                decider_smt_unknowns: decider,
                ..kink_campaign::RunNotes::default()
            };
            let mut entry = json!({"program": "p"});
            undecided_answers(&mut entry, &notes);
            for (count, value) in [("smt_unknowns", smt), ("decider_smt_unknowns", decider)] {
                assert_eq!(
                    entry.get(count),
                    (value > 0).then(|| json!(value)).as_ref(),
                    "{count} of ({smt}, {decider})"
                );
            }
        }
    }

    /// A stored witness is read back when it has the ground reading, whatever claims were
    /// withdrawn. One without `reading`, written from the claim-free side alone, is read only
    /// where that side's edit is the ground reading: no claim withdrawn, or one that is not a
    /// definedness claim, `global` or not. Where only definedness claims were withdrawn it is
    /// not read, `global` (a withdrawn `total`) or not (a withdrawn `preserves-definedness`,
    /// whose rule attribute the claim-free side reads as a site-local edit), nor where the row's
    /// `removed_claims` does not decode.
    #[test]
    fn a_stored_witness_without_reading_is_read_only_where_it_is_the_ground_reading() {
        let witness = EditWitness {
            global: false,
            matched: BTreeSet::from([("M".to_owned(), 3)]),
            applied: BTreeSet::from([("M".to_owned(), 4)]),
        };
        let global = EditWitness {
            global: true,
            ..EditWitness::default()
        };
        let claims = |keys: &[&str]| {
            json!({
                "removed": keys.iter().map(|key| json!({"module": "M", "index": 1, "label": null, "key": key, "value": ""})).collect::<Vec<_>>(),
                "unsupported": [],
            })
        };
        let legacy = |witness: &EditWitness| {
            let mut value = witness.value();
            value.as_object_mut().unwrap().remove("reading");
            value
        };
        for removed in [
            claims(&[]),
            claims(&["total"]),
            claims(&["preserves-definedness"]),
            claims(&["simplification"]),
            Value::Null,
        ] {
            for stored in [&witness, &global] {
                assert_eq!(
                    EditWitness::from_value(&stored.value(), &removed).as_ref(),
                    Some(stored),
                    "current reading, removed {removed}"
                );
                let mut other = stored.value();
                other["reading"] = json!("claim-free");
                assert_eq!(EditWitness::from_value(&other, &removed), None, "{removed}");
            }
        }
        for keys in [
            &[][..],
            &["injective"],
            &["simplification"],
            &["total", "smt-lemma"],
        ] {
            for stored in [&witness, &global] {
                assert_eq!(
                    EditWitness::from_value(&legacy(stored), &claims(keys)).as_ref(),
                    Some(stored),
                    "legacy, removed {keys:?}"
                );
            }
        }
        for keys in [
            &["total"][..],
            &["functional"],
            &["preserves-definedness"],
            &["total", "preserves-definedness"],
        ] {
            for stored in [&witness, &global] {
                assert_eq!(
                    EditWitness::from_value(&legacy(stored), &claims(keys)),
                    None,
                    "legacy, removed {keys:?}"
                );
            }
        }
        assert_eq!(
            EditWitness::from_value(&legacy(&witness), &Value::Null),
            None
        );
        assert_eq!(EditWitness::from_value(&Value::Null, &claims(&[])), None);
    }

    /// Re-pin R0-tail (R0c-fix-4 review minor 2): a refusal the compiled reading's cross-check
    /// gives is named in the row's `removed_claims`, from the plan's claims. No input is known to
    /// reach that refusal through the binary (R0c-fix-4 and its review), so this pins the fill
    /// rule itself: a plan with claims replaces the row's reading, and a plan without leaves it.
    #[test]
    fn the_deciding_plans_claims_fill_the_row() {
        let reading = json!({"removed": [], "unsupported": []});
        let mut row = Map::new();
        row.insert("removed_claims".into(), reading.clone());
        verdict_claims(&mut row, &Withdrawal::default(), |_| {
            panic!("a plan without claims is not read")
        });
        assert_eq!(row["removed_claims"], reading);
        let mut claims = Withdrawal::default();
        claims.unsupported.push(Claim {
            origin: SentenceOrigin::Inserted { edit: 0 },
            key: UNREAD_EQUATION_CLAIM.to_owned(),
            value: json!({"head": "Lblf", "equation": "f"}),
        });
        verdict_claims(&mut row, &claims, |claims| {
            json!(
                claims
                    .unsupported
                    .iter()
                    .map(|claim| claim.key.clone())
                    .collect::<Vec<_>>()
            )
        });
        assert_eq!(row["removed_claims"], json!(["unread-equation"]));
    }

    /// The tier-1 rule that the search ([`Search::search_facts`]), the memo stop and the
    /// compile-ahead guess ([`Search::live_compiles`]) decide by, under each schedule, with and
    /// without a recorded killer and a stored C. No run document can show the guess: a wrong one
    /// costs a compile, never a row, a record or a lock, so the rule they share is pinned here.
    /// Under a projection the decision is tier 1's over the programs judged under it: the first
    /// kill in C once every program of its domain before it in C is judged, else the programs
    /// it needs; its recorded killer (decision U2) is kept while it kills, and runs alone while
    /// it is not judged.
    #[test]
    fn a_projection_is_decided_as_tier_one_decides_over_its_judged_programs() {
        let judged = |pairs: &[(usize, Verdict)]| pairs.iter().cloned().collect::<BTreeMap<_, _>>();
        let unknown = || Verdict::Unknown("u".to_owned());
        // Its domain: 0, 1, 2; C with 2 first.
        let o = [0, 1, 2];
        let c = [2, 0, 1];
        let first = |verdicts: &BTreeMap<usize, Verdict>, search, recorded| {
            projection_need(&o, verdicts, search, recorded, ScheduleMode::FirstKill)
        };
        let killer = |(decision, need): (Tier1, ProjectionNeed)| match decision {
            Tier1::Decided { killer, .. } => (Some(killer), need),
            _ => (None, need),
        };
        // The run's kill at 2 agrees under the projection: the rest of its domain is needed, in
        // C.
        assert_eq!(
            killer(first(&judged(&[(2, Verdict::Agree)]), Some(&c), None)),
            (None, ProjectionNeed::Run(vec![0, 1]))
        );
        // A later kill in C, with every program before it judged, decides; one with an unjudged
        // program before it in C does not, and the programs before it are needed.
        assert_eq!(
            killer(first(
                &judged(&[(2, Verdict::Agree), (0, unknown()), (1, Verdict::Killed)]),
                Some(&c),
                None
            )),
            (Some(Some(1)), ProjectionNeed::Nothing)
        );
        assert_eq!(
            killer(first(
                &judged(&[(2, Verdict::Agree), (1, Verdict::Killed)]),
                Some(&c),
                None
            )),
            (None, ProjectionNeed::Run(vec![0]))
        );
        // Every program judged with no kill: the fold.
        let none = judged(&[(2, Verdict::Agree), (0, unknown()), (1, Verdict::Agree)]);
        assert_eq!(
            first(&none, Some(&c), None).0,
            Tier1::Decided {
                killer: None,
                read: vec![0, 1, 2]
            }
        );
        assert_eq!(
            decision_status(
                "p",
                &first(&none, Some(&c), None).0,
                [Verdict::Agree, unknown()].iter(),
                None,
                |_| "x"
            ),
            ProjectionStatus {
                name: "p".to_owned(),
                status: "unknown".to_owned(),
                killer: None,
                reason: Some("u".to_owned()),
            }
        );
        // FX1: a program of the domain judged under it whose run the clock stopped makes it
        // `timeout` where nothing kills (the row's own rule), whatever else is unknown; a kill
        // under it is a kill whatever the clock stopped.
        assert_eq!(
            decision_status(
                "p",
                &first(&none, Some(&c), None).0,
                [Verdict::Agree, unknown()].iter(),
                Some("stopped"),
                |_| "x"
            ),
            ProjectionStatus {
                name: "p".to_owned(),
                status: "timeout".to_owned(),
                killer: None,
                reason: Some("stopped".to_owned()),
            }
        );
        let killed = judged(&[(2, Verdict::Killed)]);
        assert_eq!(
            decision_status(
                "p",
                &first(&killed, Some(&c), None).0,
                std::iter::empty(),
                Some("stopped"),
                |_| "x"
            )
            .status,
            "killed"
        );
        // U2: the recorded killer is kept while it kills under the projection, wherever it is
        // in C; while it is not judged it runs alone; once it agrees the first kill in C is the
        // killer.
        let kills = judged(&[
            (2, Verdict::Killed),
            (0, Verdict::Agree),
            (1, Verdict::Killed),
        ]);
        assert_eq!(killer(first(&kills, Some(&c), Some(1))).0, Some(Some(1)));
        assert_eq!(killer(first(&kills, Some(&c), None)).0, Some(Some(2)));
        assert_eq!(
            killer(first(&judged(&[(2, Verdict::Killed)]), Some(&c), Some(1))),
            (None, ProjectionNeed::Alone(1))
        );
        assert_eq!(
            killer(first(
                &judged(&[
                    (2, Verdict::Agree),
                    (1, Verdict::Agree),
                    (0, Verdict::Killed)
                ]),
                Some(&c),
                Some(1)
            )),
            (Some(Some(0)), ProjectionNeed::Nothing)
        );
        // Full: every program of the domain is needed until each is judged.
        assert_eq!(
            projection_need(
                &o,
                &judged(&[(0, Verdict::Killed)]),
                Some(&c),
                None,
                ScheduleMode::Full
            )
            .1,
            ProjectionNeed::Run(vec![1, 2])
        );
        // An empty domain decides `error`; a projection with programs it cannot get stays
        // undecided.
        let (empty, need) = projection_need(&[], &judged(&[]), None, None, ScheduleMode::FirstKill);
        assert_eq!(need, ProjectionNeed::Nothing);
        assert_eq!(
            decision_status("p", &empty, std::iter::empty(), None, |_| "x").status,
            "error"
        );
        assert_eq!(
            decision_status(
                "p",
                &Tier1::Call { records: true },
                std::iter::empty(),
                Some("stopped"),
                |_| "x"
            )
            .reason
            .as_deref(),
            Some(crate::projected::PROJECTION_SEARCH)
        );
        // C unknown with several judged kills (no record keeps the compiled edit): under either
        // schedule a call of the first judged kill in corpus order gives C, rather than an
        // `undecided` resting on what the cache holds; once C is known it decides.
        let several = judged(&[
            (0, Verdict::Agree),
            (1, Verdict::Killed),
            (2, Verdict::Killed),
        ]);
        for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
            assert_eq!(
                projection_need(&o, &several, None, None, schedule),
                (Tier1::Call { records: false }, ProjectionNeed::Order(1))
            );
            assert_eq!(
                killer(projection_need(&o, &several, Some(&c), None, schedule)),
                (Some(Some(2)), ProjectionNeed::Nothing)
            );
        }
    }

    #[test]
    fn tier_one_follows_the_record() {
        let record = |outcome| OutcomeRecord {
            program_id: String::new(),
            baseline_run_sha256: String::new(),
            outcome,
            slots: Vec::new(),
            mutant_run_sha256: String::new(),
            difference: Value::Null,
            cause: None,
            open_application: false,
            smt_unknowns: 0,
            decider_smt_unknowns: 0,
            allowance_bytes: None,
            observation: serde_json::Value::Null,
            polls: crate::outcomes::RunPolls {
                count: 0,
                bound: 0,
                cut: false,
            },
            extent: kink_campaign::Extent::Complete,
            request: None,
            stops: None,
        };
        let killed = |c| (c, record(CachedOutcome::Killed));
        let agree = |c| (c, record(CachedOutcome::Agree));
        let unknown = |c| (c, record(CachedOutcome::Unknown));
        let o = [0, 1, 2];
        // C with the witness 2 first.
        let c = [2, 0, 1];
        let first = |records: &[(usize, OutcomeRecord)], search, recorded| {
            tier1_decision(&o, records, search, recorded, ScheduleMode::FirstKill)
        };
        let full = |records: &[(usize, OutcomeRecord)], search, recorded| {
            tier1_decision(&o, records, search, recorded, ScheduleMode::Full)
        };
        let decided = |killer, read: &[usize]| Tier1::Decided {
            killer,
            read: read.to_vec(),
        };
        let call = Tier1::Call { records: true };
        let fallback = Tier1::Call { records: false };
        // No program in O: nothing can run, under either schedule.
        for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
            assert_eq!(tier1_decision(&[], &[], None, None, schedule), Tier1::Empty);
        }
        // No record, or records for part of O with no kill: the rest of O runs.
        assert_eq!(first(&[], Some(&c), None), call);
        assert_eq!(first(&[agree(0), unknown(2)], Some(&c), None), call);
        assert_eq!(full(&[agree(0), killed(2)], Some(&c), None), call);
        // Every program cached with no kill: the fold, under both schedules.
        let all = [agree(0), unknown(1), agree(2)];
        assert_eq!(first(&all, None, None), decided(None, &[0, 1, 2]));
        assert_eq!(full(&all, None, Some(1)), decided(None, &[0, 1, 2]));
        // The recorded killer's cached kill decides a first-kill row, alone, wherever it is in C.
        assert_eq!(
            first(&[killed(1)], Some(&c), Some(1)),
            decided(Some(1), &[1])
        );
        assert_eq!(first(&[killed(1)], None, Some(1)), decided(Some(1), &[1]));
        // A recorded killer with no valid record runs, whatever else is cached.
        assert_eq!(first(&[killed(2), agree(0)], Some(&c), Some(1)), call);
        // A recorded killer that agreed: the canonical killer, the first cached kill in C once
        // every program before it in C is cached.
        assert_eq!(
            first(&[killed(0), agree(1)], Some(&c), Some(1)),
            call,
            "2 comes before 0 in C and has no record"
        );
        // The recorded killer's agreement is read beside the prefix: it decides that the
        // killer is not the recorded one.
        assert_eq!(
            first(&[agree(2), killed(0), agree(1)], Some(&c), Some(1)),
            decided(Some(0), &[2, 0, 1])
        );
        assert_eq!(first(&[killed(2)], Some(&c), None), decided(Some(2), &[2]));
        // A recorded killer outside O reads as none.
        assert_eq!(
            first(&[killed(2)], Some(&c), Some(7)),
            decided(Some(2), &[2])
        );
        // Kills cached and no stored C: the prefix is unknown, so the row runs; with every
        // program cached, one kill decides (C does not matter), several are the fallback.
        assert_eq!(first(&[killed(2), agree(0)], None, None), call);
        assert_eq!(
            first(&[agree(0), agree(1), killed(2)], None, None),
            decided(Some(2), &[0, 1, 2])
        );
        assert_eq!(
            first(&[killed(0), agree(1), killed(2)], None, None),
            fallback
        );
        assert_eq!(
            first(&[killed(0), agree(1), killed(2)], Some(&c), None),
            decided(Some(2), &[2])
        );
        // Full: a cached kill never decides alone; with every cell cached the killer is the
        // recorded one among the kills, else the only one, else the first in C.
        let kills = [killed(0), agree(1), killed(2)];
        assert_eq!(full(&kills, None, Some(0)), decided(Some(0), &[0, 1, 2]));
        assert_eq!(
            full(&kills, Some(&c), Some(1)),
            decided(Some(2), &[0, 1, 2])
        );
        assert_eq!(full(&kills, None, Some(1)), fallback);
        assert_eq!(
            full(&[killed(0), agree(1), agree(2)], None, None),
            decided(Some(0), &[0, 1, 2])
        );
    }
}
