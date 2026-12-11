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
//!    `FLOW.toml`'s order, but a program whose run refutes its own expectation. A program whose
//!    baseline ends in a ticket, an end the flow declares incomplete, stays in O: kink-campaign's
//!    ticket rule (`TicketJudge`, `crate::results::BaselineRunner`) makes every pair with a side
//!    at a ticket unknown (a ticket answer is never a kill, a8's ruling, 2026-12-01), but a pair
//!    whose mutant ends at a ticket on a program that owes a value, where the baseline gives it
//!    (`[owed]`, `crate::results::owed_programs`; a8's ruling Q30, 2026-12-09): that pair is
//!    compared as any pair, and a kill there is reported apart (`owed`). Every live call runs first the programs of the call whose cached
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
//!    `baseline-count-mismatch`), nothing of that call is written to tier 1, and the run stops
//!    (under `--full` the records of the row's earlier slices stay, below).
//! 7. After each slice of the canonical call (first-kill: [`Search::kill_slices`]; `--full`:
//!    below), and after the verdict for the recorded killer's call alone, every live test whose
//!    outcome is cacheable (killed, agree, or, since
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
//! - The call over L runs in consecutive slices of L ([`Search::full_slices`]), each a campaign
//!   call with its own drift check, and each slice's records (step 7) are written once its call
//!   is done, so a stopped run loses at most one slice and the workers' mutant runs a row holds
//!   at once are one slice's (the row still keeps each live cell's evidence until its verdict,
//!   which its executed entries and projections read). A record is a function of its key and, with tier 1 on, a program's
//!   outcome does not depend on the programs before it in the call (step 2), so each slice
//!   writes the record the whole call writes; the slices fold into the row's one call, so the
//!   row, the document and the lock do not depend on the cut.
//! - Each row carries `killed_by`, every killing program in
//!   corpus order (null under first-kill, which establishes one killer), its `killer` is k when k
//!   is among them, else the first of them in C (C from the call's compiled edit or the stored
//!   one, with the same no-witness fallback), so it is the first-kill row's killer, and its
//!   `executed` lists every program of O in corpus order, cached and live; the document carries
//!   the per-program `matrix` ([`crate::report::matrix`]).
//!
//! A selection of programs (`run --full --program ID`, `--programs-from SUMMARY`;
//! [`RunOptions::programs`]) asks some cells of the kill matrix, such as those `compare --explain`
//! lacks, or the one cell that confirms a mutant's kill, without the rest:
//!
//! - The run is the run of a corpus holding the selected programs alone (a8, 2026-12-02): only
//!   their baselines run, or are read from the result cache, under the keys any run gives them
//!   (no key names the corpus's other programs), so a one-program confirmation is one program's
//!   work. O holds the selected candidates, in corpus order; a grammar mutation's stated cases
//!   are the selected ones. The stop sets and the tests are each program's own, as in a full run.
//!   The one corpus fact a cell rests on beyond its program, the floor `P_max` of the bound of
//!   polls, is the selection's largest baseline polls (`poll_floor`, with `poll_floor_over`
//!   `selection`), at most the corpus's: each mutant's bound `max(work_factor × P, P_max)` is at
//!   most a full run's. A cut is never a kill and polls are deterministic, so a kill on the
//!   selection is the full run's kill and a decided not-killed the full run's; only a run the
//!   smaller bound cuts may be [`UNDECIDED_ON_SELECTION`] where the full run decides. Where the
//!   selection holds the corpus's largest `P`, the floor and so every cell is the full run's.
//!   [`RunOptions::poll_floor`] (`--poll-floor`) states it instead: [`PollFloor::Corpus`], the
//!   corpus's, the left-out programs' polls read from their stored result records alone (the run
//!   refuses, naming them, where one is absent, and runs no baseline for the floor), or
//!   [`PollFloor::Given`]; an undecided row names the floor it is undecided at (`undecided_at`). A
//!   record names the bound its run was made under and serves only the requests that make that
//!   run (`outcomes::RunPolls::serves`), so no record of a selection serves a request it does not
//!   answer. A live call is the full call restricted to the selection, through the same `--jobs`
//!   pools, so each test it executes has the request, the sides and the slots a full call gives
//!   it (a program's outcome does not depend on which programs ran before it wherever tier 1 is
//!   on, step 2). `run --baselines-only` takes a selection too: the selected programs'
//!   baselines alone.
//! - A mutation some selected program kills is `killed`, its `killed_by` the selected killers. One
//!   none of them kills is [`NOT_KILLED_ON_SELECTION`], never `survived` (a program left out may
//!   kill it), in its own status and under each listed projection; its kill check is not run and
//!   its expectation not checked. An O with no program runs the waived phase over the selected
//!   waived programs (`search::waived`) as an O that kills nothing does: the row is `killed` by
//!   the first that kills, else such a row with reason [`NO_SELECTED_COUNTING_PROGRAM`]
//!   (`waiver_fixes` and `waiver_undecided` as on any row). Where the selection holds no waived
//!   program the phase judges either, it is such a row with reason [`NO_SELECTED_PROGRAM`]; the
//!   run, which made no baseline of a program left out, does not ask whether the corpus has one.
//!   A `timeout` or `unknown` that rests on the mutant's runs of the selected programs (its
//!   `executed` lists some) is [`UNDECIDED_ON_SELECTION`],
//!   with the status those runs give as `selected_status`, in its own status and under each
//!   listed projection: no selected program kills it, a program left out may, so it says
//!   nothing of the corpus either, and its kill check and expectation are no more run. A
//!   `timeout` or `unknown` decided before any program runs (the mutant's scope: baseline
//!   findings, a lowering limit, ...) is of the mutation, not of the selection, and keeps its
//!   status.
//! - The lock's killers are read (a row's `recorded_killer`, and its killer where that program
//!   is selected and kills), but the lock's verdicts are of the whole corpus: it is neither
//!   compared nor written (`lock.reason` `programs`), and `--locked` and `--verify` are refused
//!   with a selection. krs adds `--lock` to a run of the corpus's own list, so `--lock` itself is
//!   accepted.
//! - The document names the selection ([`PROGRAMS_SELECTED`]), counts its
//!   [`NOT_KILLED_ON_SELECTION`] and [`UNDECIDED_ON_SELECTION`] rows, and its `matrix` holds the selected programs alone.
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
//! `run --jobs N` ([`RunOptions::jobs`], [`crate::jobs`]) runs the baseline result runs on up to
//! N worker threads, as the host's memory admits them (`[budget] memory_mb`, the reserve), before
//! any row of the result update is judged (`results::update_results_with`). It may, because
//! k-rust promises that an execute result is the same on any thread and on a fresh or a used
//! backend except for a run that reports stack stops, a request refused for a stack segment and a
//! definition whose load met stack stops ("Determinism and concurrency"): each worker runs its
//! program on a runner and a backend of its own, every answer is read on the calling thread in
//! corpus order, and an answer outside that promise (read as kink reads it: a result that is not
//! a function of its key for a reason other than the clock, `results::HostDependence`, or a run
//! a judgement of which was left unjudged) is discarded, and its program runs again on the
//! calling thread once the pool has drained, alone, as the serial run makes it. Every answer used
//! is adopted, in corpus order, into the command's baseline session, so the kill search reuses
//! it as it reuses the serial run's. Every record is written and every row judged on the calling
//! thread, so the document (but its wall-clock members and `admitted_on_reserve`), the records
//! and the lock are the serial run's.
//!
//! The mutants' runs are jobs too (`Search::run_ahead`). The mutations still run one at a time,
//! in list order, and every campaign call is still made on the calling thread, resolution, patch
//! application, load, consistency check (but a lead's, below), judgement, drift check and every
//! write included; but
//! before a call over more than one program of a rule mutant, with tier 1 on (where a program's
//! outcome does not depend on the programs before it in the call, step 2), the mutant's run of
//! each program is made on a worker thread, on a runner whose session is a fork of the
//! command's (its stored baseline runs of the job's programs, so no baseline runs again), and
//! the call takes the worker's run in place of making it (kink-campaign `MutantRuns`). A run is
//! a function of its key there by the same promise, so it is taken only where the worker's
//! load and check and the calling thread's met no stack stop and no definition-level exclusion,
//! and where the run itself is inside the promise (no stack stop, refused segment, allowance
//! refusal, failure or undecided stop condition, nothing unjudged); otherwise the call makes
//! that run itself, alone, at its turn, as the serial call does. The jobs are queued as a lead
//! and the rest: the lead runs the first program of the call's own order alone (the witness
//! order under first-kill, so the recorded killer of a call over k alone is the call itself;
//! corpus order under `--full`), and only once it did not kill (under `--full`: once the mutant
//! was not refused) is each other program of the call queued, one job each. Under first-kill a
//! queued job whose program comes after one a worker found killing, in the call's order, is not
//! started, so the runs made past the call's first kill are at most those in flight when it was
//! found; the call stops at its first kill as the serial call does and never takes them. What
//! the workers made serves only the call it was made for. No worker writes a record, a memo, an
//! end, a row, a statistic or a progress line, and the command's session gains only the mutant
//! runs, never a baseline run or a count, so each call, and so the document (but its wall-clock
//! members and `admitted_on_reserve`), every record and the lock, is the serial run's; a
//! mismatch or a corpus error is the serial call's, found at the same call. `--jobs 1` and no
//! `--jobs` are the serial run exactly. The compile workers compose with it: they compile ahead
//! within the kill search, after the baseline pool has drained.
//!
//! Leads are made across mutations too ([`ahead::Leads`]). While the calling thread runs one
//! mutation, the first programs of the first call of each of the next N mutations (N the
//! ceiling; at most `Search::lead_runs`'s cap each, and every lead's runs held within its
//! budget) are run on a worker, on a fork of the command's session, for each that would make a
//! live call given the stores then (`Search::lead_job`: a rule mutation, tier 1 on and not
//! deciding it, every program of the call with its test already built, since building a test is
//! the call's own step and its refusal the call's corpus error): the recorded killer alone where
//! the lock names one with no valid record (first-kill, tier 2), else the first of the call's own
//! order over every program of O with no valid record. At the mutation's turn its lead is taken
//! (one still waiting is dropped, one in flight waited for), and only the call over exactly the
//! lead's programs takes it, as its own lead: its runs under the rule above, its reading of the
//! call (refused, killed, how many tests it ran) for queueing the rest. A guess the search then does not follow, and a
//! lead of a mutation the run never reaches, are dropped unread, so they change no output. The
//! leads and the calls' own jobs share one admission ([`crate::jobs::Admission`]).
//!
//! A lead (made ahead, or a call's own) keeps the mutant's load and check too (kink-campaign
//! `BaselineSession::with_mutant_load_kept`): the claim-free mutant, its backend, data facts and
//! consistency verdict, a function of the patch, the baseline and the admission wherever the
//! load ran when it met no stop for lack of stack (no definition-level exclusion: its value
//! claims' and its discharge's stack stops, and a full critical-pair check with none). The call
//! takes it in place of loading and checking again where every run kept from it is inside the
//! promise as well; otherwise the call loads and checks at its turn, as the serial call does. A
//! lead's load held before its turn is counted held until it is taken or dropped
//! ([`crate::jobs::Admission::hold`]): at most one per lead, and a lead is made only for a turn
//! in the window, so at most the window's loads are held at once. A held load is made, so its
//! memory is in the `MemAvailable` every admission reads, and it is not counted again at a
//! declared peak; nor is it counted against the ceiling, which bounds the jobs running. Work
//! ahead with a load held and nothing running still reads the memory
//! ([`crate::jobs::Admission::enter_ahead`]). Under `--progress` each turn's line is followed by
//! what work ahead was admitted, adopted and refused so far ([`crate::jobs::AheadStats`]), which
//! no output reads.
//!
//! `run --verify` ([`RunMode::Verify`]) decides nothing from tier 1: it runs step 4 with tier 1
//! off for every mutation (under first-kill k alone when k is in O, then the cold call over O
//! unless k killed), then one call per valid record whose program those calls did not execute,
//! and reports every record (and the cached path's status) that differs from the live runs as
//! `outcome-mismatch:<program id>`; a killer that differs implies such an outcome. A compiled
//! edit the outcome file keeps that differs from the cold call's is reported in `mismatches`
//! (`{cached: {witness}, live: {witness}}`) and leaves the row's status alone, since it decides
//! none. Where the flow has a waived program at its waiver's `reaches`, it runs the waived phase
//! where `run` does, every waived program live (`search::waived`), folds its kills into the
//! status, and re-proves the waived programs' outcome and mutant ends records too. It writes no
//! record and no lock.
//!
//! Memos (re-pin L1-4, [`crate::memo`]): the declaration census of the admission and the facts
//! of each mutation's resolution are memoised under keys that name every input they depend on,
//! `evaluation` and `kink`. A mutation whose facts the memo holds and that tier 1 decides with no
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

mod ahead;
mod calls;
mod decisions;
mod document;
mod entries;
mod grammar;
mod kill;
pub(crate) mod progress;
mod projections;
mod session;
mod waived;

pub(crate) use decisions::*;
pub use document::*;
pub use entries::*;
use projections::*;
pub use session::*;

use crate::evidence::EndReader;
use crate::{
    admit::{AdmittedSpec, InputSession, Reassembly, reassemble},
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
        EditedKind, EditedRule, Expected, InvalidMutation, Mutation, MutationList,
        ResolvedMutation, resolve, rule_texts,
    },
    outcomes::{
        CachedOutcome, OutcomeRecord, OutcomeStore, RunPolls, cacheable, key_program,
        record_extent, slot_name,
    },
    projected::{self, Judge, ProjectionStatus, Verdict},
    reparse,
    report::{
        MutantCensus, OPEN_APPLICATION_REASON, RUN_SCHEMA, TICKET_REASON, WORK_BUDGET_REASON, action,
        action_spelled, claims_value, executed_cause, horizon_reason, matrix, observation_slot,
        observation_verdict, open_application_cause, refused_action, rules_value, slots_value,
        specification_diagnostics_value, survivor_horizons, survivors, typing_diagnostics_value,
        untargeted_rules, unusable_programs, with_observation,
    },
    results::{
        BaselineRunner, ProgramRow, RESULT_SCHEMA_VERSION, ResultClass, cache_directory, kebab,
        millis, run_digest, runner_refusal,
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
    coverage::{Authorship, RuleAuthors},
    data::{DataEnds, NamedFinding, data_ends},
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

/// The fewest programs of one slice of a full row ([`Search::full_slices`]).
pub const FULL_SLICE_MIN: usize = 32;

/// The programs of one slice of a full row per job the command may run at once
/// ([`Search::full_slices`]).
pub const FULL_SLICE_PER_JOB: usize = 4;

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
/// The `killer_source` of a kill found by the one-program call over a `--try` killer hint
/// ([`RunOptions::try_killers`]).
pub const SOURCE_TRY: &str = "try";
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

/// The status of a mutation that no selected program kills, where `run --full` runs its mutants
/// on a selection of programs ([`RunOptions::programs`]): a program left out might kill it, so it
/// is no survivor of the corpus (`survived` is never given under a selection), and nothing was
/// asked of the corpus, so its kill check is not run (exit 0, `reference/checks.toml`) and its
/// expectation is not checked. Not in [`STATUSES`]: a document without a selection counts no
/// such row, and its `counts` stay as they are; a document with one counts it too.
pub const NOT_KILLED_ON_SELECTION: &str = "not-killed-on-selection";

/// The status of a mutation that no selected program kills where some selected program's run of
/// the mutant does not decide (a `timeout` or an `unknown` of the selected cells, which the row
/// names as `selected_status`), under a selection of programs ([`RunOptions::programs`]): a
/// program left out might kill it, so, as of a [`NOT_KILLED_ON_SELECTION`] row, nothing was asked
/// of the corpus, its kill check is not run (exit 0, `reference/checks.toml`) and its expectation
/// is not checked; it is told apart from that row because a cell the selection asked is not
/// decided. Not in [`STATUSES`], and counted only in a document with a selection.
pub const UNDECIDED_ON_SELECTION: &str = "undecided-on-selection";

/// The status of a mutation that no program of its candidate list kills, where `run --full
/// --candidates FILE --no-sweep` runs each mutation on its own candidates ([`Candidates`]): as a
/// [`NOT_KILLED_ON_SELECTION`] row, a program left out might kill it, so it is no survivor, its
/// kill check is not run and its expectation is not checked. The row names its `candidates`. Not
/// in [`STATUSES`], and counted only in a document of such a run.
pub const NOT_KILLED_BY_CANDIDATES: &str = "not-killed-by-candidates";

/// The reason of a [`NOT_KILLED_ON_SELECTION`] row whose O holds no program and whose selection
/// holds no waived program the waived phase judges (`search::waived`): no selected program has a
/// result that can kill, so the mutant ran on none.
pub const NO_SELECTED_PROGRAM: &str = "no-selected-comparable-program";

/// The reason of a listed projection left `unknown` by a program judged by its ruling (`[ruled]`)
/// whose cell under it is undecided while nothing kills under it: the document judges only a
/// decided answer (`search::waived`, "Programs judged by their ruling").
pub const RULED_UNDECIDED: &str = "ruled-undecided";

/// The reason of a [`NOT_KILLED_ON_SELECTION`] row whose O holds no program but whose selection
/// holds waived programs the waived phase judges (`search::waived`, `Search::waived_alone`), none
/// of which kills: the mutant ran on those, judged by the one decision (its candidate fixes and
/// undecided cells are the row's `waiver_fixes` and `waiver_undecided`), and no selected program
/// counts towards a kill.
pub const NO_SELECTED_COUNTING_PROGRAM: &str = "no-selected-counting-program";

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

/// One `--try` killer hint: try `program` first on `mutation` (or on the single `--only`
/// mutation when `mutation` is `None`), without editing `kink.lock`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TryKiller {
    /// Mutation id, or `None` for bare `--try PROG` (resolved against a single `--only ID`).
    pub mutation: Option<String>,
    /// Program id to try first.
    pub program: String,
}

/// `run --candidates FILE --no-sweep`'s list: for each mutation id, the programs its mutant runs
/// on, and no other ([`RunOptions::candidates`]). The run is the run of a selection of programs
/// (`--program`), the union of every list, each mutation's O and waived phase narrowed to its own
/// list ([`Selection`]); so it makes one admission, and the baselines of the union alone.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Candidates {
    /// The file the list was read from, which the document's head names.
    pub path: PathBuf,
    /// Each mutation's candidate programs, in the file's order, by mutation id (a written
    /// mutation's, a generated grammar set's, or a row of one).
    pub rows: BTreeMap<String, Vec<String>>,
}

impl Candidates {
    /// The list at `path`, a TOML file of `[[mutation]]` tables, each with `id` (a mutation's id)
    /// and `candidates` (program ids, possibly none), and optionally the reasoning that chose
    /// them, which the run does not read: `why` and `equivalent` (strings) and `missing` (a table
    /// of `start`, `rule` and `end` strings: a killer not yet written). Any other key, a repeated
    /// id or a repeated program of one list refuses it.
    pub fn read(path: &Path) -> Result<Self, String> {
        let at = |detail: String| format!("--candidates {}: {detail}", path.display());
        let text = std::fs::read_to_string(path).map_err(|error| at(error.to_string()))?;
        let table: toml::Table = toml::from_str(&text).map_err(|error| at(error.to_string()))?;
        if let Some(key) = table.keys().find(|key| *key != "mutation") {
            return Err(at(format!(
                "unexpected key `{key}` (only [[mutation]] tables)"
            )));
        }
        let entries = match table.get("mutation") {
            None => return Err(at("it lists no mutation".to_owned())),
            Some(toml::Value::Array(entries)) => entries,
            Some(_) => return Err(at("`mutation` is not an array of tables".to_owned())),
        };
        let string = |entry: &toml::Table, key: &str, n: usize| match entry.get(key) {
            Some(toml::Value::String(value)) => Ok(Some(value.clone())),
            None => Ok(None),
            Some(_) => Err(at(format!("mutation {n}: `{key}` is not a string"))),
        };
        let mut rows = BTreeMap::new();
        for (n, entry) in entries.iter().enumerate() {
            let n = n + 1;
            let toml::Value::Table(entry) = entry else {
                return Err(at(format!("mutation {n} is not a table")));
            };
            if let Some(key) = entry.keys().find(|key| {
                !matches!(
                    key.as_str(),
                    "id" | "candidates" | "why" | "equivalent" | "missing"
                )
            }) {
                return Err(at(format!("mutation {n}: unexpected key `{key}`")));
            }
            let id = string(entry, "id", n)?
                .filter(|id| !id.is_empty())
                .ok_or_else(|| at(format!("mutation {n} has no id")))?;
            string(entry, "why", n)?;
            string(entry, "equivalent", n)?;
            match entry.get("missing") {
                None => {}
                Some(toml::Value::Table(missing)) => {
                    for (key, value) in missing {
                        if !matches!(key.as_str(), "start" | "rule" | "end") || !value.is_str() {
                            return Err(at(format!(
                                "mutation {id}: `missing` holds start, rule and end strings only, \
                                 not `{key}`"
                            )));
                        }
                    }
                }
                Some(_) => return Err(at(format!("mutation {id}: `missing` is not a table"))),
            }
            let Some(toml::Value::Array(listed)) = entry.get("candidates") else {
                return Err(at(format!(
                    "mutation {id}: `candidates` is not an array of program ids"
                )));
            };
            let mut programs: Vec<String> = Vec::with_capacity(listed.len());
            for program in listed {
                let Some(program) = program.as_str() else {
                    return Err(at(format!(
                        "mutation {id}: `candidates` is not an array of program ids"
                    )));
                };
                if programs.iter().any(|seen| seen == program) {
                    return Err(at(format!(
                        "mutation {id} lists the program {program} twice"
                    )));
                }
                programs.push(program.to_owned());
            }
            if rows.insert(id.clone(), programs).is_some() {
                return Err(at(format!("the mutation {id} is listed twice")));
            }
        }
        if rows.is_empty() {
            return Err(at("it lists no mutation".to_owned()));
        }
        Ok(Self {
            path: path.to_path_buf(),
            rows,
        })
    }

    /// Every program some mutation's list names, each once (by mutation id, then list order).
    #[must_use]
    pub fn programs(&self) -> Vec<String> {
        let mut seen = BTreeSet::new();
        self.rows
            .values()
            .flatten()
            .filter(|program| seen.insert(program.as_str()))
            .cloned()
            .collect()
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
    /// `--prune on|off`: whether agreement pruning proves programs agree without running them
    /// and reads the pruned records ([`crate::outcomes::OutcomeRecord::pruned`]); `None`: the
    /// manifest's `[run] prune` ([`crate::FlowManifest::run_prune`]). Every verdict is the same
    /// either way; `off` runs and records every program a mutation is asked on.
    pub prune: Option<bool>,
    /// Which programs each mutation runs on: [`ScheduleMode::FirstKill`] (the default), the kill
    /// search, which stops at the first killing program; [`ScheduleMode::Full`] (`--full`), every
    /// comparable program in corpus order, so that each row holds every cell of the kill matrix
    /// (module documentation).
    pub schedule: ScheduleMode,
    /// The corpus record (`--lock FILE`, [`crate::lock`]): its `[run]` section read before
    /// admission, its killers tried first, and rewritten after a run that judged every mutation of
    /// the list. `None`: no record, and nothing is written outside the cache.
    pub lock: Option<PathBuf>,
    /// `--locked`: compare the lock the run would write with the file and leave the lock
    /// unwritten (the cache is written as in any run); a difference is a finding (exit 1).
    pub locked: bool,
    /// `--from DOCUMENT` (repeatable): run nothing, and settle `--lock` with the run of the whole
    /// list these run documents of `--only` decide together ([`crate::compose`]).
    pub from: Vec<PathBuf>,
    /// `--jobs N`: up to N jobs at once, each on a worker thread, as the host's memory admits
    /// them ([`crate::jobs`]; `None` or 1: the serial run, exactly). Every live baseline result
    /// run is such a job (module documentation, "Threads"). Every run document (but its
    /// wall-clock members and `admitted_on_reserve`), outcome record, result record and lock is
    /// the same for every N.
    pub jobs: Option<std::num::NonZeroUsize>,
    /// `--memory-reserve GIB`, in KiB: the memory `--jobs` keeps free when admitting a job
    /// (`None`: a tenth of the host's total).
    pub memory_reserve_kib: Option<u64>,
    /// `--program ID` (repeatable), with [`ScheduleMode::Full`] only: the mutants run on these
    /// programs alone, joined with those of [`RunOptions::programs_from`] (module documentation,
    /// "A selection of programs"). Empty with no `programs_from`: every comparable program.
    pub programs: Vec<String>,
    /// `--programs-from SUMMARY`, with [`ScheduleMode::Full`] only: a saved `compare --summary`
    /// document whose unexplained and open differences name the programs selected
    /// ([`crate::compare::summary::selected_programs`]).
    pub programs_from: Option<PathBuf>,
    /// `--try SPEC` (repeatable): try a program first on a mutation (`PROG` with a single
    /// `--only ID`, or `MUT=PROG`) without editing `kink.lock`.
    pub try_killers: Vec<TryKiller>,
    /// `--poll-floor corpus|N`, with a selection only: the floor `P_max` of each mutant's bound of
    /// polls (module documentation, "A selection of programs"). `None`: the selection's own.
    pub poll_floor: Option<PollFloor>,
    /// `--candidates FILE --no-sweep`, with [`ScheduleMode::Full`] only: each listed mutation runs
    /// on its own candidate programs alone ([`Candidates`]). The union of the lists is the run's
    /// selection of programs ([`RunOptions::selects_programs`]), and the listed ids are its `only`
    /// (the command line fills it, and [`run_front`] where it is empty).
    pub candidates: Option<Candidates>,
}

/// `run --poll-floor`: over what a selection's floor of polls `P_max` is taken, in place of the
/// selection's largest baseline polls.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PollFloor {
    /// `corpus`: the largest baseline polls of the corpus's counting programs, every one read from
    /// its stored result record; the run refuses, naming them, where a record is absent, and runs
    /// no baseline of a program left out.
    Corpus,
    /// `N`: the floor stated.
    Given(u64),
}

impl PollFloor {
    /// The run document's `poll_floor_over` of a run with this option.
    #[must_use]
    pub const fn over(this: Option<Self>, selected: bool) -> &'static str {
        match this {
            Some(Self::Given(_)) => "given",
            Some(Self::Corpus) => "corpus",
            None if selected => "selection",
            None => "corpus",
        }
    }
}

impl RunOptions {
    /// Whether the run selects programs ([`RunOptions::programs`], [`RunOptions::programs_from`],
    /// [`RunOptions::candidates`]).
    #[must_use]
    pub fn selects_programs(&self) -> bool {
        !self.programs.is_empty() || self.programs_from.is_some() || self.candidates.is_some()
    }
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
            prune: None,
            schedule: ScheduleMode::FirstKill,
            lock: None,
            locked: false,
            from: Vec::new(),
            jobs: None,
            memory_reserve_kib: None,
            programs: Vec::new(),
            programs_from: None,
            try_killers: Vec::new(),
            poll_floor: None,
            candidates: None,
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

/// What `run` judges, and how it uses the outcome cache.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RunMode {
    /// The kill search with both tiers (`kink-flow run`).
    #[default]
    Search,
    /// Re-prove every valid tier-1 record and decide nothing from it (`kink-flow run
    /// --verify`, README 7.5.3): no tier-1 decision, no write but the report.
    Verify,
    /// The baseline phase alone (`kink-flow run --baselines-only`, [`BASELINES_ONLY`]): the
    /// specification is admitted and every program's baseline is run or read from the result
    /// cache and judged against its stated expectation, exactly as in [`RunMode::Search`], under
    /// the same keys, so a later run of a list reuses those baselines. No mutation list is read,
    /// so no mutation is resolved, compiled, run or judged, and nothing a mutation list decides
    /// is checked: the document names what it did not check ([`baselines_only_document`]).
    BaselinesOnly,
}

/// The run document's `scope` under [`RunMode::BaselinesOnly`]: it holds the baselines'
/// expectation verdicts and judges no mutation list. A document of any other run has no `scope`,
/// so it is the document it was before the mode existed.
pub const BASELINES_ONLY: &str = "baselines-only";

/// One comparable program: a possible killer.
#[derive(Clone)]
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
    /// Whether `coverage.sentences` decoded without malformed or missing entries and the
    /// coverage's `prune_seal` is the seal of the members pruning reads (fail-closed guard for
    /// agreement pruning, C6: `results::prune_seal`).
    matches_valid: bool,
    /// The `(module, index)` of every baseline sentence its cached coverage applies (k-rust
    /// `applied`, the record's `coverage.applied_sentences`; re-pin L2-1-tail): every candidate a
    /// step built of the sentence, defined or rolled back. Wider than `fired_by` (k-rust
    /// `committed`, KINK-R4) on purpose: an edit can make a rolled-back candidate defined, so a
    /// program holding one witnesses the edit.
    applies: BTreeSet<(String, u64)>,
    /// Hex `production_identity` of every baseline grammar production used when parsing this
    /// program (`record["parsed_productions"]`), for universal grammar-mutation ranking.
    parsed_productions: BTreeSet<String>,
    /// Whether this program's baseline run ended at a declared incomplete end (a ticket).
    has_ticket: bool,
    /// Whether this program's baseline run is `comparable-prefix` or has an open observation
    /// horizon (`observations.horizon` non-empty): must not be pruned because `survivor_horizons`
    /// and `kink.lock` depend on the horizon payload.
    open_horizon: bool,
    /// The `(module, index)` of every baseline sentence speculatively matched in `note_tie` or
    /// SMT summaries (`record["coverage"]["tie_matched"]`); `None` if absent (fail-closed).
    tie_matched: Option<BTreeSet<(String, u64)>>,
    /// Whether any `tie_matched` id had no baseline sentence (`true` if absent — fail-closed).
    tie_matched_unmapped: bool,
    /// Non-constructor symbols whose `total`/`functional` definedness/one-value claim the
    /// baseline run relied on (`record["coverage"]["definedness_trusted"]`); `None` if absent.
    definedness_trusted: Option<BTreeSet<String>>,
    /// Whether baseline recorded any `short_circuit_readings` (or capability was off / field
    /// absent — fail-closed `true`).
    has_short_circuit_readings: bool,
}

impl Candidate<'_> {
    /// Whether this candidate is provably unaffected by `plan` and may be pruned as `Agree`
    /// without executing the mutant.
    pub(super) fn pruned_by(&self, plan: &kink_campaign::PrunePlan) -> bool {
        self.complete
            && self.matches_valid
            && !self.has_ticket
            && !self.open_horizon
            && plan.prunes(
                &self.matches,
                self.tie_matched.as_ref(),
                self.tie_matched_unmapped,
                self.definedness_trusted.as_ref(),
                self.has_short_circuit_readings,
            )
    }
}

/// Baseline sentence-to-function-head and production-identity lookup tables used to rank
/// search candidates universally, including when a compiled edit is `global`.
#[derive(Clone, Debug, Default)]
pub(super) struct BaselineTargets {
    /// `(module, index)` of each baseline function equation -> function head symbol name.
    sentence_head: BTreeMap<(String, u64), String>,
    /// Function head symbol name -> all baseline equation `(module, index)` of that head.
    head_sentences: BTreeMap<String, BTreeSet<(String, u64)>>,
    /// `(module, index)` of each baseline syntax production -> hex `production_identity`.
    production_identity: BTreeMap<(String, u64), String>,
}

impl BaselineTargets {
    pub(super) fn new(baseline: &kink_patch::Baseline, support: &ClaimSupport) -> Self {
        let sentence_head = support.sentence_equation_heads(baseline);
        let mut head_sentences: BTreeMap<String, BTreeSet<(String, u64)>> = BTreeMap::new();
        for (at, head) in &sentence_head {
            head_sentences
                .entry(head.clone())
                .or_default()
                .insert(at.clone());
        }
        let mut production_identity = BTreeMap::new();
        for module in &baseline.definition().modules {
            for (index, sentence) in module.local_sentences.iter().enumerate() {
                if let Some(identity) = k_rust::definition::production_identity(sentence) {
                    production_identity
                        .insert((module.name.clone(), index as u64), identity.to_hex());
                }
            }
        }
        Self {
            sentence_head,
            head_sentences,
            production_identity,
        }
    }
}

/// Resolved edit targets of one mutation for universal candidate ranking.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct EditTarget {
    /// Baseline `(module, index)` of edited/deleted rule sentences (`EditedKind::Rule`).
    pub(super) edited_sentences: BTreeSet<(String, u64)>,
    /// Baseline `(module, index)` of sibling equations sharing a function head with an
    /// edited/deleted equation (excluding `edited_sentences`).
    pub(super) sibling_sentences: BTreeSet<(String, u64)>,
    /// Hex `production_identity` of edited grammar productions (`EditedKind::Grammar`).
    pub(super) edited_productions: BTreeSet<String>,
}

impl EditTarget {
    pub(super) fn of(targets: &BaselineTargets, rules: &[EditedRule]) -> Self {
        let mut edited_sentences = BTreeSet::new();
        let mut sibling_sentences = BTreeSet::new();
        let mut edited_productions = BTreeSet::new();
        for rule in rules {
            let at = (rule.at.module.clone(), u64::from(rule.at.index));
            match rule.kind {
                EditedKind::Rule => {
                    if let Some(head) = targets.sentence_head.get(&at)
                        && let Some(siblings) = targets.head_sentences.get(head)
                    {
                        sibling_sentences.extend(siblings.iter().cloned());
                    }
                    edited_sentences.insert(at);
                }
                EditedKind::Grammar => {
                    if let Some(identity) = targets.production_identity.get(&at) {
                        edited_productions.insert(identity.clone());
                    }
                }
            }
        }
        for at in &edited_sentences {
            sibling_sentences.remove(at);
        }
        Self {
            edited_sentences,
            sibling_sentences,
            edited_productions,
        }
    }
}

fn candidate<'r>(index: usize, id: &'r str, row: &'r ProgramRow) -> Option<Candidate<'r>> {
    // A program whose class cannot kill, or whose run refutes its own expectation, kills nothing
    // (`ProgramRow::counts`). One whose baseline ends in a ticket stays in O: kink-campaign's
    // ticket rule makes its every difference unknown (a8's ruling: a ticket answer is never a
    // kill), so a mutant whose only differences are there is `unknown`, not `survived`.
    if !row.counts() {
        return None;
    }
    comparable(index, id, row)
}

/// The candidate of a program whose record's class can kill, whatever its expectation says: a
/// counting program's ([`candidate`]), or a waived one's whose waiver's deviation holds
/// (`session::waived_candidates`).
fn comparable<'r>(index: usize, id: &'r str, row: &'r ProgramRow) -> Option<Candidate<'r>> {
    let record = row.record.as_ref()?;
    if !ResultClass::can_kill(&record["class"]) {
        return None;
    }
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
    let opt_sentences = |key: &str| -> Option<BTreeSet<(String, u64)>> {
        let arr = record["coverage"].get(key)?.as_array()?;
        let mut set = BTreeSet::new();
        for sentence in arr {
            set.insert((
                sentence["module"].as_str()?.to_owned(),
                sentence["index"].as_u64()?,
            ));
        }
        Some(set)
    };
    let definedness_trusted = record["coverage"]
        .get("definedness_trusted")
        .and_then(Value::as_array)
        .and_then(|arr| {
            arr.iter()
                .map(|v| v.as_str().map(str::to_owned))
                .collect::<Option<BTreeSet<_>>>()
        });
    let strict_matches = opt_sentences("sentences");
    // C6: what pruning reads is what the live run recorded, empty sets included, only where the
    // coverage's seal is the seal of what it holds (`results::prune_seal`).
    let sealed = crate::results::prune_seal(&record["coverage"])
        .is_some_and(|seal| record["coverage"]["prune_seal"].as_str() == Some(seal.as_str()));
    let matches_valid = strict_matches.is_some() && sealed;
    let matches = strict_matches.unwrap_or_else(|| sentences("sentences"));
    let open_horizon = record["class"] == "comparable-prefix"
        || record.get("observations").is_some_and(|o| {
            !o.is_null()
                && o.get("horizon")
                    .and_then(Value::as_object)
                    .is_none_or(|h| !h.is_empty())
        });
    Some(Candidate {
        index,
        id,
        digest: row.digest?,
        run_sha256: record["run_sha256"].as_str(),
        polls: record["polls"].as_u64(),
        complete: record["coverage"]["complete"].as_bool().unwrap_or(false),
        matches,
        matches_valid,
        applies: sentences("applied_sentences"),
        parsed_productions: record["parsed_productions"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect(),
        has_ticket: crate::results::ends_incomplete(&row.row),
        open_horizon,
        tie_matched: opt_sentences("tie_matched"),
        tie_matched_unmapped: record["coverage"]
            .get("tie_matched_unmapped")
            .and_then(Value::as_bool)
            .unwrap_or(true),
        definedness_trusted,
        has_short_circuit_readings: record["coverage"]
            .get("has_short_circuit_readings")
            .and_then(Value::as_bool)
            .unwrap_or(true),
    })
}

/// `run --full`'s selection of programs ([`RunOptions::programs`], [`Search::selection`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Selection {
    /// The selected programs that are candidates, by candidate index.
    candidates: BTreeSet<usize>,
    /// Under `--candidates`, each mutation's own candidates, by mutation id, as candidate indices
    /// ([`Candidates`]): the mutation being searched ([`Search::row`]) runs on these alone.
    /// `None` for `--program` and `--programs-from`, whose selection is every mutation's.
    per_row: Option<BTreeMap<String, BTreeSet<usize>>>,
    /// Every selected program's id, in corpus order.
    ids: Vec<String>,
    /// Every program of the corpus left out of the selection, by id: the run is that of a corpus
    /// holding the selection alone, so these are no program of its manifest, yet of the corpus.
    outside: BTreeSet<String>,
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
    /// `run --verify`: the valid records re-proved against a live run of their program.
    verified_records: usize,
    /// `run --verify`: the (mutation, program) pairs agreement pruning would prune that a live
    /// run compared, each checked to agree.
    verified_pruned: usize,
    /// `run --verify`: the records and pruned pairs no live run compared (the program's call
    /// ended at a mutant-scope failure first): neither checked nor a mismatch.
    unverified: usize,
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
    /// The invariance pairs' baseline verdicts ([`crate::invariance`]), which judge each mutant
    /// row after its projections ([`Search::project_row`]).
    same_theory: Vec<crate::invariance::BaselinePair>,
    candidates: Vec<Candidate<'a>>,
    /// The first candidate that is a waived program ([`Search::waived_kill`]): the candidates
    /// before it are the counting programs, the possible killers O; those from it on are
    /// outside O, which tier 1's decision, the recorded killer and the canonical call leave out;
    /// the waived phase of `run`, `run --full` and their `--verify` judges them
    /// (`search::waived`), as do the listed projections (`Search::waived_under`); selections,
    /// cells and grammar mutations do not yet.
    /// Equal to the number of
    /// candidates where there is none.
    waived_from: usize,
    /// `P_max`, the largest baseline polls of the comparable programs ([`poll_floor`]): the floor
    /// of every mutant's bound of polls (FB45-KINK, [`Search::poll_bound`]).
    floor: u64,
    /// Whether `--poll-floor N` explicitly supplied [`Self::floor`].
    floor_given: bool,
    /// Whether any `run_alone` call in this session ran with [`kink_campaign::WorkBudget::Unbounded`]
    /// because the selection had no comparable baseline to calibrate a poll floor.
    alone_unbounded: bool,
    /// Whether the row currently being searched ran `run_alone` with no calibrated poll floor.
    row_alone_unbounded: bool,
    /// The mutation whose programs O and the waived phase hold now, under `--candidates`
    /// ([`Selection::per_row`]): the row being searched, or, while a call is guessed for a later
    /// row ([`Search::lead_job`], [`Search::live_compiles`]), that row ([`Search::at_row`]).
    /// `None` outside a row: the selection's union.
    row: std::cell::RefCell<Option<String>>,
    /// Each candidate's test case with the specification's oracles, assembled on first use.
    tests: Vec<Option<TestCase>>,
    mode: RunMode,
    /// The tier-1 store; `None` when kink's build identity cannot be computed.
    tier1: Option<OutcomeStore>,
    /// The mutant ends store ([`crate::mutant_ends`]), on exactly where tier 1 is; written beside
    /// the tier-1 records, read by the judgement under projections ([`Search::project_row`]) and
    /// re-derived by `--verify` ([`Search::ends_mismatch`]), both only in a flow that declares
    /// `[[projection]]`, and read by the waived phase for the ruling on a waived program's cached
    /// difference ([`Search::waived_cells`]), which `--verify` re-derives in any flow.
    ends: Option<MutantEndStore>,
    /// Canonical per-program ends stores for `scope = "compare"` programs opted in via
    /// `--program` / `--programs-from`, keyed by program id, whenever their canonical per-program
    /// context differs from [`Self::ends`]. Mirrors each compare-only program's ends record so
    /// `compare --explain` always finds it regardless of multi-program selection
    /// `[stop]`/`[owed]`/`[ruled]` context differences or shared `program_digest`s.
    compare_ends: BTreeMap<String, MutantEndStore>,
    /// The lock's killer of each mutation, by mutation id (program ids).
    recorded: BTreeMap<String, String>,
    /// Ad-hoc `--try` killer hints, by mutation id (program ids), kept separate from `recorded`
    /// so `recorded_killer` and `killer_change` stay faithful to `kink.lock`.
    try_killers: BTreeMap<String, String>,
    store: Store,
    stats: Stats,
    /// The pruned records of the row being searched ([`Search::write_pruned`]), by the identity
    /// they are written under: written when the row ends in no `error`, dropped where it does.
    pending_pruned: Vec<(Sha256Digest, Vec<usize>, Option<EditWitness>)>,
    /// `run --verify`'s disagreements, for the run document's `mismatches`.
    mismatches: Vec<Value>,
    /// Which programs each mutation runs on ([`RunOptions::schedule`]).
    schedule: ScheduleMode,
    /// Whether agreement pruning is on ([`RunOptions::prune`], else `[run] prune`).
    prune: bool,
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
    /// `run --full --program`'s selection ([`RunOptions::programs`]): the candidates O may hold,
    /// and the ids of every selected program, a stated case's included; `None` for every other
    /// search. Like [`Search::within`], it changes only which programs O holds, never the floor
    /// of the bound of polls, the baselines, the stop sets or any key.
    selection: Option<Selection>,
    /// The baseline's claim support, for each row's `removed_claims` (the runner builds every
    /// mutant with the same function, re-pin R0c-fix-2).
    support: ClaimSupport,
    /// Precomputed baseline sentence-head and production-identity tables for universal search
    /// ranking ([`BaselineTargets`]).
    targets: BaselineTargets,
    /// How next steps spell the front end's commands.
    spelling: &'a dyn CommandSpelling,
    /// The judgement under each listed projection ([`crate::projected`]); `None` for a flow that
    /// declares no projection, under `--verify`, and in the searches of `coverage` and `prune`.
    projected: Option<Projected<'a>>,
    /// `run --jobs` above one ([`crate::jobs`]): the mutant runs of a call over several programs
    /// are made ahead on worker threads ([`Search::run_ahead`]); `None`: every run is made by the
    /// call itself, on the calling thread.
    jobs: Option<std::sync::Arc<crate::jobs::Admission>>,
    /// The lead made ahead for the mutation now searched (`run --jobs`, [`ahead::Leads`]), until
    /// the call it was made for takes it; `None` otherwise.
    lead: Option<ahead::Lead<'a>>,
    /// Whether the call now made is a later slice of a row whose mutant already ran unrefused
    /// in an earlier slice ([`Search::full_slices`], [`Search::kill_slices`]), so its pool needs
    /// no lead: the call's order is the order it is given.
    mutant_ran: bool,
    /// The most tests of the mutant the call now made runs ([`Search::kill_slices`]: the first
    /// slice of a first-kill call), its pool queueing no program past them; `None`: every test.
    call_limit: Option<usize>,
    /// `run --progress` ([`crate::cli::FrontEnd::progress`]) and the mutation now searched, for
    /// the lines of its slices and its rate ([`progress::Progress`]).
    progress: progress::Progress<'a>,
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
    /// Whether the search judges a grammar mutation ([`Search::search_grammar`]): its waived
    /// programs' cases are not parsed again under the mutant's grammar, so no waived phase runs
    /// ([`Search::waived_phase`]).
    in_grammar: bool,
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

#[cfg(test)]
mod tests;
