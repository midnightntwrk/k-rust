//! The outcome cache, tier 1 (flow README 7.5.3): the proved outcome of one mutation on one
//! program, kept across commands under a key that names every input it depends on.
//!
//! The trust premise (README 7.5.1, approved by Sebastien on 2026-10-15): with identical
//! inputs, a cached proved Distinguish stands without being re-run in this command. It rests on
//! k-rust's compile and execution determinism (KINK-06), on the key naming every input of the
//! outcome, and on the integrity of the cache directory. Identical inputs are an identical loaded
//! definition up to positions (the context's execution digest, `digest::execution_digest`, whose
//! doc states the premises that reading rests on), not identical bytes. `kink-flow run --verify`
//! re-proves every cached outcome and reports a disagreement as an error.
//!
//! An outcome is cached exactly when it is a function of what its key names. A compared test
//! with some `distinguish` slot (outcome `killed`) or with every slot `agree` (outcome `agree`)
//! is, by the Execute promise below. So, since CF-33d, is a compared test whose slots are
//! `agree` or `unknown`, some `unknown` (outcome `unknown`), when the mutant's run was judged.
//!
//! **Unknown outcomes.** An `unknown` slot of a compared test is a mutant side that is no
//! comparable value although the run returned (the watchdog stopped no part of it: a run it
//! stopped is `Failed(TimeLimit)`, and a path it stopped makes its side `timeout`, not
//! `unknown`). Its causes, each read from the run's leaves and from kink's judgement of them:
//! - a path stopped by a bound of the request: the work budget (`[budget] work_factor`, FB45-KINK:
//!   at most `max(factor × P, P_max)` polls, inside steps included, `P` the polls of the
//!   program's baseline run and `P_max` the corpus's largest `P`, each a function of its
//!   baseline's request), `max_depth`, `max_simplification_iterations` or `max_breadth`. Each
//!   counts work, not time, so it stops the same request at the same place on every host; each
//!   but the work budget is in the context's `budget`, and the work budget is in the record
//!   (`polls: {count, bound, cut}`): a record serves exactly the bounds under which a request
//!   makes its run ([`RunPolls::serves`]), so a record of a cut run serves the bound it was cut
//!   at, and one of a run that ended serves every bound it ends under, whatever `work_factor` is;
//! - a leaf k-rust left indeterminate or vacuous, or a state kink's feasibility check did not
//!   decide: without Z3 no solver is asked; under the Z3 profile every query, k-rust's and
//!   kink's own (leaf feasibility, the observation decider, the pair's judgement), is bounded by
//!   Z3 resource units, and its answer, decided or not, is a function of the query, the units
//!   and the Z3 build (k-rust's `docs/compatibility.md`, "Execute", clock-free solver mode),
//!   which the context's `budget.smt` names; a clock-bounded solver turns tier 1 off;
//! - an end that is no value kink compares (a symbolic term, a collection kink cannot compare,
//!   a mix of crashes), or that is not data under the other side's definition (kink-campaign
//!   `judge_across`): a function of the ends and of the two definitions;
//! - the one-sided rule (re-pin L1-2): a poll-bound run kills when one of its stuck ground
//!   terminals is outside the baseline's set, and stays `unknown` otherwise, a function of the
//!   run and of the rule's version (`kink.one_sided` in the context);
//! - the baseline's side: a baseline end the pair's judgement finds not data under the mutant's
//!   definition (`judge_across`), or a pattern slot whose baseline side is no value (kink-flow's
//!   slots are state slots, so not here): functions of the baseline run, which the record's
//!   `baseline_run_sha256` names, and of the two definitions.
//!
//! The run's stop (`[stop]`, the context's `stop`), the projection (`oracles`, `not_compared`),
//! the build (`kink_build`, `kink`, `profile`) and the definition (`execution_digest`) are in
//! the context too. What is not a fact of the run is excluded: a judgement of the run the backend
//! refused (kink-campaign `RunNotes::unjudged`: a refused stack segment, solver initialization or
//! prelude makes its slots `unknown`, possibly for the host's reason; and a definition whose
//! full check ran out of native stack admits no end as data, for a reason of the thread), so such
//! an outcome is not written. Every other inconclusive outcome is not written either: a `timeout` slot (the
//! watchdog's clock), an `error` slot (an untrustworthy backend result, which can come from the
//! host), an `incomparable` slot (whose status is `error`), every failed test (a run the watchdog
//! stopped, an infrastructure failure, the host exclusions: stack stop, load stack stop,
//! allowance refusal; and the exclusions of the definition or the run, which are facts of the
//! key but whose row's `reason` and diagnostics a live call gives; and `Indeterminate` and
//! `ResourceLimit`, which would be facts of the key too, but which the runner does not produce
//! and which stay uncached, conservatively), a skipped test, and every
//! test of a call that ended in a corpus error or whose plan carries a mutant-scope failure
//! (decisions D14-2 and D14-3).
//!
//! An `unknown` record keeps the live executed entry's `cause` (and every record the run's
//! undecided-answer counts), so a cached unknown reports why, as the live one does, and whether
//! that cause is an open application of an edited function (`open_application`), so that a row's
//! `reason` is the same whether its unknowns were read live or from the cache.
//!
//! The Execute promise (k-rust `docs/compatibility.md`, "Execute"; re-pin finding B-02) is what
//! makes a cached outcome a function of its key, and it excludes runs: a token cancelled before
//! return, a step timeout, a nonzero `stackStops`, a Bytes allowance refusal, a load stack stop,
//! and in Z3 builds any run in which a query can time out. Each of them is excluded for the whole
//! test, both sides and every slot, before anything here sees it: a cancelled run is a timeout;
//! kink sets no step timeout; a stack stop, a load stack stop or an allowance refusal on either
//! side makes that side's run `failed` (kink-native `exclusion`), so the test is not compared, and
//! on the baseline the program is not comparable; and under the Z3 profile every query of kink's
//! backends is bounded by Z3 resource units, never by the clock (`[budget] smt_resource_limit`),
//! so none times out: an undecided answer is a function of the query, the units and the Z3 build,
//! which the context names, and the promise covers such a run. kink's own queries outside a run
//! (leaf feasibility, the observation decider) are bounded the same way, so an outcome they
//! decide is a function of the context too; with a solver the clock bounds, or a Z3 build that
//! cannot be named, tier 1 is off (`search::tier1_refusal`).
//!
//! `<cache>/outcomes/<context digest>/<mutation identity>.json` holds one mutation's records:
//! `{schema: "kink-flow-outcomes", version: 9, context, context_sha256, mutation_identity,
//! mutation_id, removed_claims, witness, records: {<record key>: {program_id,
//! baseline_run_sha256, outcome, slots, mutant_run_sha256, difference, cause, open_application,
//! smt_unknowns, decider_smt_unknowns, allowance_bytes, observation?, polls, extent, request?,
//! stops?, record_sha256}}, withdrawn?: {<program digest>: {program_id, baseline_run_sha256,
//! polls, claims, record_sha256}}}`, a record key the program digest or, for a `cut` record made
//! under a narrower stop set, `<program digest>@<set digest>` ([`record_key`]).
//!
//! `removed_claims` is the row's (`report::claims_value`):
//! the claims the mutant every record ran on does not carry (re-pin R0c-fix-2).
//! It is informational, a function of the specification, the mutation
//! and the `claim_removal` version of the context's kink identity,
//! and is neither read back nor in a record digest.
//!
//! `witness` (version 3) is the mutant's compiled edit as a ground program witnesses it, read
//! through the baseline's rule authors (`search::EditWitness`: `{reading, global, matched,
//! applied}`, the baseline sentences whose coverage witnesses the edit by k-rust `matched` and by
//! `applied`), from the live call that wrote the records, or null. `reading` is
//! `ground-programs`: the edit is the claim-free mutant's, or the mutant as written's when only
//! definedness claims were withdrawn from it (kink-campaign `CompiledEdit::for_ground_tests`).
//! A file written before `reading` was read from the claim-free side alone; its `witness` is read
//! when the row's `removed_claims` names no withdrawn claim or one that is not a definedness
//! claim, where it is the same edit, and is otherwise not read.
//! It is a function of the key: the mutant as written and the claim-free mutant are compiled
//! from the mutation's patch under the context's kink identity, and the baseline's rule authors
//! from the definition the execution digest names, so it rests on the compile determinism every
//! record rests on.
//! A row tier 1 decides with no compile reads it for its `witnesses` and for which of several
//! cached killers it names; it decides no status and orders no call (a live call orders its
//! programs by its own compiled edit), so it is outside every record digest, and a file whose
//! `witness` does not decode gives no `witnesses` and names the first cached killer in O.
//! `run --verify` compares it with the cold call's compiled edit and reports a difference in the
//! run document's `mismatches`.
//!
//! `allowance_bytes` is k-rust's `Allowance::of_process().bytes()`
//! of the process that wrote the record, for diagnosis only:
//! it is neither in the key nor in the record digest (re-pin decision 5, finding B-07):
//! an allowance only refuses Bytes results,
//! a refused run is excluded, and no excluded run is cached.
//!
//! `difference` (CF-16, version 2) is a `killed` record's kill evidence ([`crate::evidence`]):
//! the first differing cell path of the killing test's ends and both values as K text, bounded;
//! null on an `agree` record.
//! It is outside the key, which it is a function of (the key names every input of both runs),
//! and inside the record digest,
//! so a record whose evidence was altered is ignored like any other altered record.
//! Nothing reads it but the report, so it decides no verdict.
//! A version 1 file (no `difference`) is not current and is ignored,
//! so its records are recomputed, never read as records without evidence.
//! Since version 4 the evidence names its format (`format`: kink's own `kink-k/1`, or a front
//! end's, which the context names as `evidence`; [`crate::evidence`], "The format of the
//! evidence"); a file of an earlier version is not current, so its records are recomputed with
//! evidence that names its format.
//!
//! `cause` (version 5) is an `unknown` record's cause (null on any other), and `smt_unknowns` and
//! `decider_smt_unknowns` the run's undecided solver answers: outside the key, of which they are
//! functions, and inside the record digest (domain v3).
//!
//! `open_application` (version 6) is whether an `unknown` record's program is undecided because
//! the ends of the mutant's run hold open applications of a function the mutation edits
//! (`report::open_application_cause`; false on any other record): a function of the run, so of
//! the key, outside the key and inside the record digest (domain v4). A row folds its `reason`
//! `open-application` from it for a cached unknown as from the census for a live one; a version 5
//! record, which does not keep it, is not current and is recomputed.
//!
//! `observation` is, under `[observe]` (whose declaration the context names), what the
//! observation slot reported beside its outcome: `{position: {channel, index, at_end}}` on a
//! record whose slot distinguished, `{horizon: {<channel>: n}}` on one whose slot agreed up to the
//! baseline's horizons, `{cause}` on one whose slot was unknown. It is absent from a record whose
//! context has no `observe`, and inside the record digest as a member of `report` only where
//! present, so every record without it has the bytes and digest it had: no version moves, since
//! no stored file has a context that names `observe`. A record under such a context has one slot
//! more, the observation slot, after the end slots.
//!
//! **Extent** (Foldiboy round 2, R2-1). A mutant's request of a program ends at its first
//! decided difference only where every projection judged on the program is decided there (the
//! program's stop set, `search`'s `stop_sets`); elsewhere it goes on, and a narrower projection
//! is judged from the run past that difference. So a record names how far its request went,
//! `extent`: `cut` where it stopped reading its channels at a difference (a decided difference of
//! its stop set ended it at a point, or, with every channel in its set, it found one where a path
//! ended or at a return, where a request without a set stops reading the other channels),
//! `complete` where it went as far as its paths, a return or a bound of polls let it and read
//! every channel there. Which record serves which request:
//! - a `complete` record serves every request of its key. A complete request is the same request
//!   whatever stop set it ran under (no difference on a channel of its set ended it, every
//!   difference on a channel outside it was latched, and a set, or the absence of any difference,
//!   closes every channel at its end, as under the empty set), and the run's own
//!   slots it gives are those of its first decided difference, judged on the facts the most
//!   complete record knows: they are the cut request's, except where a contradicted claim the
//!   request found past that difference withdraws its kill (kink-campaign `Outcome::withdrawn`),
//!   and such a run, excluded, is never recorded;
//! - a `cut` record serves exactly the stop set it was made under: one of a request with every
//!   channel only such a request, one made under a narrower set (step 4b: it keeps that set,
//!   `stops`, in its key, and its request at the cut) only a request under that set, since
//!   under another set the first difference that ends the request comes earlier or later.
//!
//! A `cut` record of a request with every channel in its stop set is the one every such request
//! makes (one that found no difference is `complete`); one of a request under a narrower set
//! that a difference of the set ended names the set; any other request under a narrower set is
//! recorded only where it
//! is complete and its part past the first difference is a function of the key (no side or slot
//! of it timed out or failed, its judgement was not refused, it contradicted no claim), since one
//! a channel of its set cut is not the request every channel gives, and one the clock stopped
//! past its first difference rests on the host there ([`record_extent`]). A complete record
//! under `[observe]` keeps the request past the run's first difference (`request`: its end slots,
//! whether it proved the mutant's run never ends, each channel judged alone with its first
//! difference, its count and how it closed), which the judgement under a narrower projection
//! reads ([`crate::projected::Request`]); its ends are in the mutant ends store. A `cut` record
//! does not replace a `complete` one of the same run. Both are inside the record digest, as
//! members of its report, so `run --verify` re-derives them: it re-proves a complete record by a
//! request with the empty stop set and a cut one by a request with every channel.
//!
//! **Withdrawals** (R2-1 step 4b). A complete request that finds, past the run's first decided
//! difference, a contradicted claim of the definition withdraws the kill that difference would
//! give (kink-campaign `Outcome::withdrawn`): the run is excluded (`contradicted-claim`). That is
//! a fact of the mutant and the program, its run reaching a false claim within its bound, not of
//! the clock, so the file keeps it (`withdrawn`, by program digest, with the request's polls and
//! the claims as diagnostics), and it supersedes every record of the same run (the same baseline
//! run, a bound of polls its polls serve): writing it removes them, and no `cut` record of that run
//! is written beside it. The withdrawal is not a record a status is read from: like every
//! excluded run, the row's `reason` and its diagnostics come from a live call (the rule above),
//! so a program with a known withdrawal is served by no record and its request is made complete,
//! whatever its stop set, which gives the withdrawal again live. So a flow that lists no
//! narrower projection, sharing the cache, reads the withdrawal too, and a cut `killed` record it
//! contradicts never serves again. `run --verify` does not re-prove a withdrawal: it decides no
//! status, only that the program's request is the complete one, the most complete request there
//! is.
//!
//! [`OutcomeStore::read`] returns only the records that pass every check that needs no corpus
//! (schema, version, context, record digest, outcome consistent with its slots, a cause exactly
//! on an `unknown` record, `open_application` true only on one);
//! the kill search then requires the program to be a current comparable candidate
//! whose result record has the record's `baseline_run_sha256`.
//! Anything else is ignored, never trusted, and deleting `outcomes/` is always safe.

use crate::{digest::context_sha256, projected::Request, results::ORACLE_SLOTS};
use kink_campaign::{Extent, OracleOutcome, RunNotes, TestRun};
use kink_corpus::{Store, StoreError};
use kink_patch::{Sha256Digest, canonical_json, payload_digest};
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

/// The `schema` field of an outcome file.
pub const OUTCOMES_SCHEMA: &str = "kink-flow-outcomes";
/// The outcome file's version: 2 since CF-16 added each record's `difference`; 3 since the file
/// keeps the mutant's compiled edit (`witness`, module doc); 4 since each record's `difference`
/// names its format, and is a front end's evidence where the context names one (`evidence`); 5
/// since a record's outcome can be `unknown` (CF-33d) and every record carries `cause`,
/// `smt_unknowns` and `decider_smt_unknowns`; 6 since an `unknown` record keeps whether its cause
/// is an open application of an edited function (`open_application`); 7 since every record keeps
/// the polls of the mutant's run (`polls`: its count, the bound it ran under and whether it ended
/// there, FB45-KINK), which decide the bounds the record serves, and the context no longer names
/// the work budget; 8 (Foldiboy round 2, R2-1) since every record names how far the mutant's
/// request went (`extent`, `cut` or `complete`), which decides the needs it serves, and a
/// `complete` record under `[observe]` keeps the request past the run's first difference
/// (`request`: its end slots, whether it diverged, each channel judged alone); 9 (Foldiboy round
/// 2, R2-1 step 4b) since a `cut` record made under a narrower stop set names it (`stops`, and a
/// record key `<program digest>@<set digest>`) and serves exactly that set, and the file keeps
/// the known withdrawals of the mutant (`withdrawn`), which supersede every cut record of the run.
pub const OUTCOMES_VERSION: u64 = 9;
/// Domain of a record's integrity digest: v2 since CF-16 added `difference` to the digest; v3
/// since CF-33d added the record's report (`cause`, `smt_unknowns`, `decider_smt_unknowns`); v4
/// since the report holds `open_application`; v5 since the digest holds `polls`; v6 (Foldiboy
/// round 2, R2-1) since the report holds `extent` and, on a `complete` record under `[observe]`,
/// `request`; v7 (R2-1 step 4b) since the report holds a narrower set's `stops` and the digest
/// takes the record's key in place of the program digest.
pub const RECORD_DOMAIN: &str = "kink-flow/outcome-record/v7";

/// The polls of a recorded mutant run (FB45-KINK, `[budget] work_factor`): what it counted
/// (k-rust `polls`), the bound it ran under (`max_polls`, `max(work_factor × P, P_max)` when it
/// ran) and whether it ended there (`cut`: its last leaf is `poll-bound`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RunPolls {
    pub count: u64,
    pub bound: u64,
    pub cut: bool,
}

impl RunPolls {
    /// The polls of the run whose evidence notes are `notes`, when it ran under a bound and
    /// returned a count.
    #[must_use]
    pub const fn of(notes: &RunNotes) -> Option<Self> {
        match (notes.polls, notes.max_polls) {
            (Some(count), Some(bound)) => Some(Self {
                count,
                bound,
                cut: notes.poll_bound,
            }),
            _ => None,
        }
    }

    /// Whether the recorded run is the run a request under the bound of polls `bound` makes, so
    /// its outcome is that request's. A cut run is the run of its own bound only: under another
    /// it ends elsewhere, or not at all. A run that ended is the run without a bound (a bound
    /// only refuses a poll past it, and refused none), and so the run of every bound under which
    /// no poll it made is refused: every bound at least the smaller of the bound it ran under and
    /// its count (k-rust `docs/compatibility.md`, "Poll budget": a bound at least a run's count
    /// changes nothing in it). So raising `work_factor` re-runs only the cut runs, and lowering it
    /// re-runs the runs that ended above the new bound.
    #[must_use]
    pub const fn serves(self, bound: u64) -> bool {
        if self.cut {
            self.bound == bound
        } else {
            bound
                >= if self.count < self.bound {
                    self.count
                } else {
                    self.bound
                }
        }
    }

    /// `{count, bound, cut}`, as a record holds it.
    #[must_use]
    pub fn value(self) -> Value {
        json!({"count": self.count, "bound": self.bound, "cut": self.cut})
    }

    /// The polls a record holds (`{count, bound, cut}`), when it holds them.
    #[must_use]
    pub fn from_value(value: &Value) -> Option<Self> {
        Some(Self {
            count: value.get("count")?.as_u64()?,
            bound: value.get("bound")?.as_u64()?,
            cut: value.get("cut")?.as_bool()?,
        })
    }
}
/// The tier-1 directory's name in the cache directory.
pub const OUTCOMES_DIRECTORY: &str = "outcomes";

/// A cacheable outcome of one mutant on one program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CachedOutcome {
    /// Some oracle slot proved a difference: the program kills the mutant.
    Killed,
    /// Every oracle slot agreed on complete evidence.
    Agree,
    /// No slot distinguished, some slot is `unknown` and every other agreed, on evidence that is
    /// a function of the context (module doc, "Unknown outcomes"; CF-33d).
    Unknown,
}

impl CachedOutcome {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Killed => "killed",
            Self::Agree => "agree",
            Self::Unknown => "unknown",
        }
    }

    fn parse(text: &str) -> Option<Self> {
        match text {
            "killed" => Some(Self::Killed),
            "agree" => Some(Self::Agree),
            "unknown" => Some(Self::Unknown),
            _ => None,
        }
    }

    /// The outcome compared slots give, when they can be cached: `killed` iff some slot is
    /// `distinguish`, `agree` iff every slot is `agree`, `unknown` iff every slot is `agree` or
    /// `unknown` and some is `unknown`; `None` otherwise (a `timeout`, `error` or `incomparable`
    /// slot, or no slot). Whether an `unknown` is cached also depends on the run's notes
    /// ([`cacheable`]).
    pub fn of_slots(slots: &[OracleOutcome]) -> Option<Self> {
        if slots.contains(&OracleOutcome::Distinguish) {
            Some(Self::Killed)
        } else if slots.is_empty() {
            None
        } else if slots.iter().all(|slot| *slot == OracleOutcome::Agree) {
            Some(Self::Agree)
        } else if slots
            .iter()
            .all(|slot| matches!(slot, OracleOutcome::Agree | OracleOutcome::Unknown))
        {
            Some(Self::Unknown)
        } else {
            None
        }
    }
}

/// The cacheable outcome of one test's mutant run and its slots, or `None` (module doc): a
/// compared test whose slots give `killed` or `agree`, or `unknown` when the mutant's evidence
/// `notes` say the run was judged (`RunNotes::unjudged` false: no judgement of it was refused by
/// the backend, which can be the host's doing) and carry nothing an excluded run carries (no
/// contradicted claim, no counting short-circuit reading: such a run is excluded, never compared,
/// so this is defensive). A failed or skipped test is never cacheable.
pub fn cacheable<'r>(
    run: &'r TestRun,
    notes: Option<&RunNotes>,
) -> Option<(CachedOutcome, &'r [OracleOutcome])> {
    let TestRun::Compared(slots) = run else {
        return None;
    };
    let outcome = CachedOutcome::of_slots(slots)?;
    let judged = |notes: &RunNotes| {
        !notes.unjudged
            && notes.contradicted_claims.is_empty()
            && notes.short_circuit_readings.is_empty()
    };
    (outcome != CachedOutcome::Unknown || notes.is_some_and(judged))
        .then_some((outcome, slots.as_slice()))
}

/// An oracle slot outcome as the run document and the outcome records name it.
pub const fn slot_name(outcome: OracleOutcome) -> &'static str {
    match outcome {
        OracleOutcome::Agree => "agree",
        OracleOutcome::Distinguish => "distinguish",
        OracleOutcome::Incomparable => "incomparable",
        OracleOutcome::Timeout => "timeout",
        OracleOutcome::Unknown => "unknown",
        OracleOutcome::Error => "error",
    }
}

/// The slot outcome a run document or an outcome record names `text` ([`slot_name`]).
pub(crate) fn parse_slot(text: &str) -> Option<OracleOutcome> {
    [
        OracleOutcome::Agree,
        OracleOutcome::Distinguish,
        OracleOutcome::Incomparable,
        OracleOutcome::Timeout,
        OracleOutcome::Unknown,
        OracleOutcome::Error,
    ]
    .into_iter()
    .find(|outcome| slot_name(*outcome) == text)
}

/// One cached outcome of a mutation on a program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OutcomeRecord {
    /// The program's id when the record was written (informational).
    pub program_id: String,
    /// The run digest of the baseline evidence the outcome was compared with: the program's
    /// result record's `run_sha256` at the time.
    pub baseline_run_sha256: String,
    pub outcome: CachedOutcome,
    /// The slot outcomes, one per oracle slot (results::ORACLE_SLOTS).
    pub slots: Vec<OracleOutcome>,
    /// The run digest of the mutant's evidence row for the program (results::run_digest of
    /// `CampaignReport::baseline_row` of the mutant's `TestEvidence`).
    pub mutant_run_sha256: String,
    /// The kill evidence of a `killed` record ([`crate::evidence`], `EndReader::difference`);
    /// null on an `agree` record, and on a `killed` one whose sides held no whole-term value.
    /// Outside the key, inside the record digest; read only by the report.
    pub difference: Value,
    /// An `unknown` record's cause, the live executed entry's (`report::executed_cause`): why the
    /// mutant's run gave no comparable value, so that a cached unknown says why as a live one
    /// does; `None` on a `killed` or `agree` record. Outside the key (a function of it), inside
    /// the record digest; read only by the report.
    pub cause: Option<String>,
    /// Whether an `unknown` record's program is undecided because the ends of the mutant's run
    /// hold open applications of a function the mutation edits (`report::open_application_cause`),
    /// the fact a row's `open-application` reason is folded from; false on a `killed` or `agree`
    /// record. Outside the key (a function of it), inside the record digest.
    pub open_application: bool,
    /// The undecided solver answers of the mutant's run, k-rust's (`smt_unknowns`) and kink's
    /// own about it (`decider_smt_unknowns`), as the live executed entry reports them (decision
    /// D-7 (a1)). Outside the key, inside the record digest; read only by the report.
    pub smt_unknowns: u64,
    pub decider_smt_unknowns: u64,
    /// The writing process's memory allowance in bytes (k-rust `Allowance::of_process`), for
    /// diagnosis only: outside the key and the record digest; `None` in a record without it.
    pub allowance_bytes: Option<u64>,
    /// Under `[observe]`, what the observation slot reported beside its outcome
    /// ([`crate::report::observation_slot`]): `{position}` where it distinguished, `{horizon}`
    /// where it agreed up to the baseline's horizons, `{cause}` where it was unknown; null
    /// without `[observe]`. Outside the key (a function of it), inside the record digest, where
    /// it is a member of the report only when not null, so a record without it has the digest it
    /// had; read only by the report.
    pub observation: Value,
    /// The polls of the mutant's run ([`RunPolls`]): which bounds of polls the record serves,
    /// which the kill search reads before it reads the record ([`RunPolls::serves`]). Outside the
    /// key, inside the record digest.
    pub polls: RunPolls,
    /// How far the mutant's request went (Foldiboy round 2, R2-1; module doc, "Extent"): `cut`
    /// where a decided difference ended it at a point, `complete` where it went as far as its
    /// paths, a return or a bound of polls let it. Which needs the record serves
    /// ([`Self::serves`]). Inside the record digest, as a member of the report.
    pub extent: Extent,
    /// A `complete` record's request past the run's first difference ([`Request`]): its end
    /// slots, whether it diverged, each channel judged alone, which the judgement under a
    /// narrower projection reads; `None` on a `cut` record (whose own slots are all it tells) and
    /// without `[observe]` (whose own slots are the whole run). Inside the record digest, as a
    /// member of the report where present. A `cut` record made under a narrower stop set keeps
    /// it too (its channels at the cut), since that set names it ([`Self::stops`]).
    pub request: Option<Request>,
    /// Foldiboy round 2, R2-1 step 4b: the stop set a `cut` record's request ran under where it
    /// names fewer channels than `[observe]` has; `None` for a record of a request with every
    /// channel and for every `complete` record. Part of the record's key ([`record_key`]): such a
    /// request stops at the first decided difference on a channel of its set, so what it reached
    /// is a function of the key and the set. Inside the record digest, as a member of the report.
    pub stops: Option<BTreeSet<String>>,
}

/// The key of a record of program `program_digest` in a mutation's file (R2-1 step 4b): the
/// program digest for a record that serves regardless of a stop set (`complete`, or `cut` with
/// every channel), `<program digest>@<set digest>` for a `cut` record made under the narrower
/// set `stops`, the set digest the SHA-256 of its canonical JSON array of channel names.
#[must_use]
pub fn record_key(program_digest: &str, stops: Option<&BTreeSet<String>>) -> String {
    match stops {
        None => program_digest.to_owned(),
        Some(stops) => format!(
            "{program_digest}@{}",
            kink_patch::sha256(canonical_json(&json!(stops)).as_bytes())
        ),
    }
}

/// The program digest of a record key ([`record_key`]).
#[must_use]
pub fn key_program(key: &str) -> &str {
    key.split_once('@').map_or(key, |(program, _)| program)
}

/// What a record says of a test's mutant run besides its outcome (R2-1, module doc "Extent";
/// [`record_extent`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordExtent {
    pub extent: Extent,
    pub request: Option<Request>,
    pub stops: Option<BTreeSet<String>>,
}

/// A known withdrawal (R2-1 step 4b, module doc "Withdrawals"): the complete request of a
/// mutation's mutant on a program found, past the run's first decided difference, a contradicted
/// claim of the definition, which withdraws the kill that difference would give. A fact of the
/// mutant and the program (its run reaches a false claim within its bound), so of the key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Withdrawal {
    /// The program's id when written (informational).
    pub program_id: String,
    /// The baseline run the request was compared with (the program's `run_sha256`).
    pub baseline_run_sha256: String,
    /// The polls of the request, which decide the bounds the withdrawal holds under.
    pub polls: RunPolls,
    /// The contradicted claims, as the specification diagnostics give them (informational:
    /// a live complete request gives them again, with the row's reason).
    pub claims: Value,
}

/// Domain of a withdrawal's integrity digest.
pub const WITHDRAWAL_DOMAIN: &str = "kink-flow/outcome-withdrawal/v1";

impl Withdrawal {
    /// The withdrawal's integrity digest under its context, mutation and program.
    #[must_use]
    pub fn digest(
        &self,
        context_sha256: &str,
        mutation_identity: &str,
        program_digest: &str,
    ) -> Sha256Digest {
        payload_digest(
            WITHDRAWAL_DOMAIN,
            canonical_json(&json!({
                "context_sha256": context_sha256,
                "mutation_identity": mutation_identity,
                "program_digest": program_digest,
                "baseline_run_sha256": self.baseline_run_sha256,
                "polls": self.polls.value(),
                "claims": self.claims,
            }))
            .as_bytes(),
        )
    }

    /// Whether it holds for a request compared with the baseline run `baseline_run_sha256` under
    /// the bound of polls `bound` (as a record serves, [`RunPolls::serves`]).
    #[must_use]
    pub fn holds(&self, baseline_run_sha256: Option<&str>, bound: u64) -> bool {
        baseline_run_sha256 == Some(self.baseline_run_sha256.as_str()) && self.polls.serves(bound)
    }

    fn value(&self, context_sha256: &str, mutation_identity: &str, program_digest: &str) -> Value {
        json!({
            "program_id": self.program_id,
            "baseline_run_sha256": self.baseline_run_sha256,
            "polls": self.polls.value(),
            "claims": self.claims,
            "record_sha256": self
                .digest(context_sha256, mutation_identity, program_digest)
                .to_string(),
        })
    }

    fn from_value(
        value: &Value,
        context_sha256: &str,
        mutation_identity: &str,
        program_digest: &str,
    ) -> Option<Self> {
        Sha256Digest::parse(program_digest)?;
        let withdrawal = Self {
            program_id: value.get("program_id")?.as_str()?.to_owned(),
            baseline_run_sha256: value.get("baseline_run_sha256")?.as_str()?.to_owned(),
            polls: RunPolls::from_value(value.get("polls")?)?,
            claims: value.get("claims")?.clone(),
        };
        (value.get("record_sha256")?.as_str()?
            == withdrawal
                .digest(context_sha256, mutation_identity, program_digest)
                .to_string())
        .then_some(withdrawal)
    }
}

/// What a mutation's outcome file holds ([`OutcomeStore::stored`]): its valid records by key
/// ([`record_key`]), its `witness`, and its valid withdrawals by program digest.
#[derive(Clone, Debug, Default)]
pub struct Stored {
    pub records: BTreeMap<String, OutcomeRecord>,
    pub witness: Value,
    pub withdrawals: BTreeMap<String, Withdrawal>,
}

impl OutcomeRecord {
    /// Whether the record serves a request of the program under the stop set `stops` (`None`:
    /// every channel; R2-1): a `complete` record serves every request, a `cut` one exactly the
    /// set it was made under (every channel where it names none).
    #[must_use]
    pub fn serves(&self, stops: Option<&BTreeSet<String>>) -> bool {
        self.extent == Extent::Complete || self.stops.as_ref() == stops
    }

    /// The record's slot outcomes as a compared test run.
    pub fn test_run(&self) -> TestRun {
        TestRun::Compared(self.slots.clone())
    }

    fn slot_names(&self) -> Vec<&'static str> {
        self.slots.iter().map(|slot| slot_name(*slot)).collect()
    }

    /// The record's integrity digest under its context, mutation and program.
    pub fn digest(
        &self,
        context_sha256: &str,
        mutation_identity: &str,
        program_digest: &str,
    ) -> Sha256Digest {
        record_sha256(
            context_sha256,
            mutation_identity,
            program_digest,
            &self.baseline_run_sha256,
            self.outcome.as_str(),
            &self.slot_names(),
            &self.mutant_run_sha256,
            &self.difference,
            &self.report(),
            self.polls,
        )
    }

    /// The record's report, as its digest holds it: `{cause, open_application, smt_unknowns,
    /// decider_smt_unknowns}`.
    pub fn report(&self) -> Value {
        let mut report = Self::report_of(
            self.cause.as_ref(),
            self.open_application,
            self.smt_unknowns,
            self.decider_smt_unknowns,
        );
        if !self.observation.is_null() {
            report["observation"] = self.observation.clone();
        }
        with_extent(
            &mut report,
            &RecordExtent {
                extent: self.extent,
                request: self.request.clone(),
                stops: self.stops.clone(),
            },
        );
        report
    }

    /// A report of these fields ([`Self::report`]).
    pub fn report_of(
        cause: Option<&String>,
        open_application: bool,
        smt_unknowns: u64,
        decider_smt_unknowns: u64,
    ) -> Value {
        json!({
            "cause": cause,
            "open_application": open_application,
            "smt_unknowns": smt_unknowns,
            "decider_smt_unknowns": decider_smt_unknowns,
        })
    }

    /// The report of a record with no cause and no undecided answer.
    pub fn no_report() -> Value {
        Self::report_of(None, false, 0, 0)
    }

    /// The report of a stored record's JSON value, for its digest (a test that reseals a record
    /// it edited reads it back this way).
    pub fn report_value(record: &Value) -> Value {
        let mut report = json!({
            "cause": record["cause"],
            "open_application": record["open_application"],
            "smt_unknowns": record["smt_unknowns"],
            "decider_smt_unknowns": record["decider_smt_unknowns"],
        });
        if let Some(observation) = record.get("observation").filter(|value| !value.is_null()) {
            report["observation"] = observation.clone();
        }
        report["extent"] = record["extent"].clone();
        if let Some(request) = record.get("request").filter(|value| !value.is_null()) {
            report["request"] = request.clone();
        }
        if let Some(stops) = record.get("stops").filter(|value| !value.is_null()) {
            report["stops"] = stops.clone();
        }
        report
    }

    fn value(&self, context_sha256: &str, mutation_identity: &str, program_digest: &str) -> Value {
        let mut value = json!({
            "program_id": self.program_id,
            "baseline_run_sha256": self.baseline_run_sha256,
            "outcome": self.outcome.as_str(),
            "slots": self.slot_names(),
            "mutant_run_sha256": self.mutant_run_sha256,
            "difference": self.difference,
            "cause": self.cause,
            "open_application": self.open_application,
            "smt_unknowns": self.smt_unknowns,
            "decider_smt_unknowns": self.decider_smt_unknowns,
            "allowance_bytes": self.allowance_bytes,
            "polls": self.polls.value(),
            "extent": self.extent.name(),
            "record_sha256": self
                .digest(context_sha256, mutation_identity, program_digest)
                .to_string(),
        });
        if !self.observation.is_null() {
            value["observation"] = self.observation.clone();
        }
        if let Some(request) = &self.request {
            value["request"] = request.value();
        }
        if let Some(stops) = &self.stops {
            value["stops"] = json!(stops);
        }
        value
    }
}

/// `report` (a record's, [`OutcomeRecord::report`]) with the record's `extent` and, where
/// present, its `request` ([`Request::value`]) and its narrower stop set (`stops`): what `run
/// --verify` compares a live run's with.
pub fn with_extent(report: &mut Value, extent: &RecordExtent) {
    report["extent"] = json!(extent.extent.name());
    if let Some(request) = &extent.request {
        report["request"] = request.value();
    }
    if let Some(stops) = &extent.stops {
        report["stops"] = json!(stops);
    }
}

/// The extent, the request and the stop set an outcome record of a test's mutant run keeps (R2-1,
/// module doc "Extent"), from the mutant's evidence notes; `None` where no record is written.
/// `stops`: the program's stop set where it names fewer channels than `[observe]` has.
///
/// - Without kink-campaign's outcome record (no `[observe]`, or no comparison), nothing cut the
///   request: `complete`, with no request (the run's own slots are its whole run).
/// - A request that went on to its end, whose part past the run's first difference is a function
///   of the key (its sides are there, none timed out or failed, its judgement was not refused,
///   it contradicted no claim and counted no short-circuit reading, no end slot or channel is
///   `timeout`, `error` or `incomparable`), made under a narrower set or, with every channel,
///   finding no difference: `complete`, with its request. A complete request is the same
///   whatever narrower set it ran under, and the same as under the empty set: no difference of a
///   channel in its set ended it, and every difference of one outside its set was latched. A
///   request with every channel is so only where it found no difference: one that found a
///   difference where its path ended or at a return stops reading the other channels there, as
///   a request without a set does, where a request under a set closes them all.
/// - Any other request, made with every channel in its stop set: `cut`, with no request. Its own
///   slots are what the request with every channel gives, a function of the key.
/// - A request made under a narrower set that a decided difference on a channel of the set ended
///   at a point (step 4b): `cut`, with its request and its set, which is part of its key. It is
///   not the request every channel gives (an earlier difference was latched), but it is the one
///   that set gives, whatever the flow.
/// - Any other request, made under a narrower set: no record. One the clock or a failure stopped
///   past its first difference rests on the host past that point.
#[must_use]
pub fn record_extent(notes: &RunNotes, stops: Option<&BTreeSet<String>>) -> Option<RecordExtent> {
    let narrow = stops.is_some();
    let record = |extent, request, stops: Option<&BTreeSet<String>>| {
        Some(RecordExtent {
            extent,
            request,
            stops: stops.cloned(),
        })
    };
    let Some(outcome) = notes.outcome.as_deref() else {
        return record(Extent::Complete, None, None);
    };
    let decided = |slot: &OracleOutcome| {
        !matches!(
            slot,
            OracleOutcome::Timeout | OracleOutcome::Error | OracleOutcome::Incomparable
        )
    };
    let past = match &outcome.evidence {
        // The request is the run's own, whose cacheable slots the caller checked.
        None => true,
        Some(request) => {
            let judged = !request.notes.unjudged
                && request.notes.contradicted_claims.is_empty()
                && request.notes.short_circuit_readings.is_empty();
            let sides = match &request.run {
                kink_campaign::SideRun::Sides { sides } => sides.iter().all(|side| {
                    !matches!(
                        side,
                        kink_campaign::OracleSide::Timeout | kink_campaign::OracleSide::Error
                    )
                }),
                kink_campaign::SideRun::Failed(_) => false,
            };
            judged && sides && !outcome.outcomes.is_empty() && outcome.outcomes.iter().all(decided)
        }
    };
    // A request with every channel in its set that found a difference (where a path ended, or
    // at a return, which ends it whatever the set) reads its channels as a request without a set
    // does, stopping at that difference, where a request under a set closes every channel: it is
    // not the request the empty set makes, so it is recorded `cut`. One that found none is.
    let found = outcome
        .channels
        .iter()
        .any(|channel| channel.difference.is_some());
    let complete = outcome.extent == Extent::Complete
        && past
        && (narrow || !found)
        && outcome
            .channels
            .iter()
            .all(|channel| decided(&channel.verdict.outcome));
    let channels_decided = outcome
        .channels
        .iter()
        .all(|channel| decided(&channel.verdict.outcome));
    if complete {
        record(Extent::Complete, Some(Request::of(outcome)), None)
    } else if !narrow {
        record(Extent::Cut, None, None)
    } else if outcome.extent == Extent::Cut && channels_decided {
        record(Extent::Cut, Some(Request::of(outcome)), stops)
    } else {
        None
    }
}

/// The withdrawal a test's mutant run gives (R2-1 step 4b, [`Withdrawal`]): where its request
/// completed and found a contradicted claim past the run's first difference
/// (kink-campaign `Outcome::withdrawn`), with the request's polls; `None` otherwise.
#[must_use]
pub fn withdrawal_of(
    notes: &RunNotes,
) -> Option<(
    RunPolls,
    &[k_rust::backend::ContradictedClaimOutput<k_rust::kore::ast::Pattern>],
)> {
    notes
        .outcome
        .as_deref()
        .filter(|outcome| outcome.withdrawn)
        .and_then(|_| Some((RunPolls::of(notes)?, notes.contradicted_claims.as_slice())))
}

/// `record_sha256 = payload_digest("kink-flow/outcome-record/v6", canonical JSON of
/// {context_sha256, mutation_identity, program_digest, baseline_run_sha256, outcome, slots,
/// mutant_run_sha256, difference, report, polls})`, where `report` is `{cause, open_application,
/// smt_unknowns, decider_smt_unknowns, extent, observation?, request?}` and `polls` `{count,
/// bound, cut}`. It detects corruption
/// and a record moved under another key, not forgery (README 7.5.1).
#[allow(clippy::too_many_arguments)]
pub fn record_sha256(
    context_sha256: &str,
    mutation_identity: &str,
    program_digest: &str,
    baseline_run_sha256: &str,
    outcome: &str,
    slots: &[&str],
    mutant_run_sha256: &str,
    difference: &Value,
    report: &Value,
    polls: RunPolls,
) -> Sha256Digest {
    payload_digest(
        RECORD_DOMAIN,
        canonical_json(&json!({
            "context_sha256": context_sha256,
            "mutation_identity": mutation_identity,
            "program_digest": program_digest,
            "baseline_run_sha256": baseline_run_sha256,
            "outcome": outcome,
            "slots": slots,
            "mutant_run_sha256": mutant_run_sha256,
            "difference": difference,
            "report": report,
            "polls": polls.value(),
        }))
        .as_bytes(),
    )
}

/// The tier-1 store of one command: its context and the directory the context's digest names.
#[derive(Clone, Debug)]
pub struct OutcomeStore {
    directory: PathBuf,
    context: Value,
    context_sha256: String,
}

impl OutcomeStore {
    /// The store of `context` (digest::outcome_context) under the cache directory `cache`.
    pub fn new(cache: &Path, context: Value) -> Self {
        let context_sha256 = context_sha256(&context).to_string();
        Self {
            directory: cache.join(OUTCOMES_DIRECTORY).join(&context_sha256),
            context,
            context_sha256,
        }
    }

    pub fn context(&self) -> &Value {
        &self.context
    }

    pub fn context_sha256(&self) -> &str {
        &self.context_sha256
    }

    /// The outcome file of the mutation with `identity`.
    pub fn path(&self, identity: Sha256Digest) -> PathBuf {
        self.directory.join(format!("{identity}.json"))
    }

    /// The records of the mutation's file, by program digest, that pass every check needing
    /// no corpus: the file's schema, version, context and identity are the current ones, the
    /// record's digest recomputes, and its outcome agrees with its slots. A missing or
    /// unreadable file has none.
    pub fn read(&self, identity: Sha256Digest) -> BTreeMap<String, OutcomeRecord> {
        self.read_with_witness(identity).0
    }

    /// [`Self::read`]'s records and the file's `witness` (module doc), null when the file is
    /// missing, not current or has none.
    pub fn read_with_witness(
        &self,
        identity: Sha256Digest,
    ) -> (BTreeMap<String, OutcomeRecord>, Value) {
        let stored = self.stored(identity);
        (stored.records, stored.witness)
    }

    /// Everything valid the mutation's file holds ([`Stored`]): its records by key, its
    /// `witness`, and its withdrawals (module doc, "Withdrawals") by program digest.
    pub fn stored(&self, identity: Sha256Digest) -> Stored {
        let Some(mut file) = self.file(identity) else {
            return Stored {
                witness: Value::Null,
                ..Stored::default()
            };
        };
        let records = file
            .get("records")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
            .filter_map(|(key, value)| Some((key.clone(), self.record(identity, key, value)?)))
            .collect();
        let identity_text = identity.to_string();
        let withdrawals = file
            .get("withdrawn")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
            .filter_map(|(program, value)| {
                Some((
                    program.clone(),
                    Withdrawal::from_value(value, &self.context_sha256, &identity_text, program)?,
                ))
            })
            .collect();
        Stored {
            records,
            witness: file.remove("witness").unwrap_or(Value::Null),
            withdrawals,
        }
    }

    /// The mutation's file when its own fields are current.
    fn file(&self, identity: Sha256Digest) -> Option<Map<String, Value>> {
        let text = fs::read_to_string(self.path(identity)).ok()?;
        let value = kink_patch::parse_json(&text).ok()?;
        let current = value["schema"] == OUTCOMES_SCHEMA
            && value["version"] == OUTCOMES_VERSION
            && value["context"] == self.context
            && value["context_sha256"] == self.context_sha256.as_str()
            && value["mutation_identity"] == identity.to_string();
        if !current {
            return None;
        }
        match value {
            Value::Object(file) => Some(file),
            _ => None,
        }
    }

    /// One stored record, if it passes the integrity checks.
    fn record(&self, identity: Sha256Digest, key: &str, value: &Value) -> Option<OutcomeRecord> {
        let field = |key: &str| value.get(key)?.as_str().map(str::to_owned);
        Sha256Digest::parse(key_program(key))?;
        let slots = value
            .get("slots")?
            .as_array()?
            .iter()
            .map(|slot| parse_slot(slot.as_str()?))
            .collect::<Option<Vec<_>>>()?;
        // Under `[observe]` (the context names it) the observation slot follows the end slots.
        let observed = self.context.get("observe").is_some();
        if slots.len() != ORACLE_SLOTS.len() + usize::from(observed) {
            return None;
        }
        let outcome = CachedOutcome::parse(&field("outcome")?)?;
        if CachedOutcome::of_slots(&slots) != Some(outcome) {
            return None;
        }
        // An `unknown` record says why; no other record has a cause.
        let cause = match value.get("cause")? {
            Value::String(cause) if outcome == CachedOutcome::Unknown => Some(cause.clone()),
            Value::Null if outcome != CachedOutcome::Unknown => None,
            _ => return None,
        };
        // Only an `unknown` record can be undecided by an open application.
        let open_application = value.get("open_application")?.as_bool()?;
        if open_application && outcome != CachedOutcome::Unknown {
            return None;
        }
        let record = OutcomeRecord {
            program_id: field("program_id")?,
            baseline_run_sha256: field("baseline_run_sha256")?,
            outcome,
            slots,
            mutant_run_sha256: field("mutant_run_sha256")?,
            difference: value.get("difference")?.clone(),
            cause,
            open_application,
            smt_unknowns: value.get("smt_unknowns")?.as_u64()?,
            decider_smt_unknowns: value.get("decider_smt_unknowns")?.as_u64()?,
            allowance_bytes: value.get("allowance_bytes").and_then(Value::as_u64),
            observation: value.get("observation").cloned().unwrap_or(Value::Null),
            polls: RunPolls::from_value(value.get("polls")?)?,
            extent: match value.get("extent")?.as_str()? {
                "cut" => Extent::Cut,
                "complete" => Extent::Complete,
                _ => return None,
            },
            request: match value.get("request") {
                None | Some(Value::Null) => None,
                Some(request) => Some(Request::from_value(request)?),
            },
            stops: match value.get("stops") {
                None | Some(Value::Null) => None,
                Some(stops) => Some(
                    stops
                        .as_array()?
                        .iter()
                        .map(|channel| channel.as_str().map(str::to_owned))
                        .collect::<Option<BTreeSet<_>>>()?,
                ),
            },
        };
        // A stop set only on a cut record, under the key it names; a request only on a complete
        // record or a cut one with its set.
        if (record.stops.is_some() && record.extent != Extent::Cut)
            || record_key(key_program(key), record.stops.as_ref()) != key
            || (record.request.is_some()
                && record.extent != Extent::Complete
                && record.stops.is_none())
        {
            return None;
        }
        let digest = record.digest(&self.context_sha256, &identity.to_string(), key);
        (field("record_sha256")? == digest.to_string()).then_some(record)
    }

    /// Add `records` (by program digest) to the mutation's file: read, keep the stored records
    /// that pass the integrity checks (records of programs absent from the corpus are kept),
    /// replace or add the new ones (the last of several with one program digest), and write
    /// the file atomically (kink-corpus `Store`). The file's `witness` is `witness` when it is not
    /// null, else the stored one. Returns the number of records written: the number of distinct
    /// programs in `records` (flow F-16).
    pub fn write(
        &self,
        store: &Store,
        identity: Sha256Digest,
        mutation_id: &str,
        removed_claims: &Value,
        witness: &Value,
        records: &[(String, OutcomeRecord)],
    ) -> Result<usize, StoreError> {
        self.write_with(
            store,
            identity,
            &Written {
                mutation_id,
                removed_claims,
                witness,
                records,
                withdrawals: &[],
            },
        )
        .map(|stored| stored.count)
    }

    /// [`Self::write`] with the withdrawals a live call found (R2-1 step 4b, module doc
    /// "Withdrawals"): each record goes under its key ([`record_key`]); the most complete fact of a
    /// run decides, so a `cut` record is not written where a `complete` record or a withdrawal of
    /// the same run (the same baseline run, a bound of polls it serves) is stored, and a
    /// `complete` record or a withdrawal removes every `cut` record of the program's same run. A
    /// withdrawal also removes a `complete` record of the same run, which no request can give
    /// beside it. Returns the number of programs written and those whose new record was stored.
    ///
    /// # Errors
    ///
    /// The store's refusal to write the file.
    pub fn write_with(
        &self,
        store: &Store,
        identity: Sha256Digest,
        written: &Written<'_>,
    ) -> Result<WriteOutcome, StoreError> {
        let Stored {
            records: mut all,
            witness: stored_witness,
            withdrawals: mut withdrawn,
        } = self.stored(identity);
        let witness = if written.witness.is_null() {
            &stored_witness
        } else {
            written.witness
        };
        let same_run = |baseline: &str, polls: RunPolls, other: &str, bound: u64| {
            baseline == other && polls.serves(bound)
        };
        for (program, withdrawal) in written.withdrawals {
            all.retain(|key, stored| {
                key_program(key) != program
                    || stored.baseline_run_sha256 != withdrawal.baseline_run_sha256
            });
            withdrawn.insert(program.clone(), withdrawal.clone());
        }
        let mut stored = BTreeSet::new();
        for (program, record) in written.records {
            let superseded = record.extent == Extent::Cut
                && (withdrawn.get(program).is_some_and(|withdrawal| {
                    same_run(
                        &withdrawal.baseline_run_sha256,
                        withdrawal.polls,
                        &record.baseline_run_sha256,
                        record.polls.bound,
                    )
                }) || all.iter().any(|(key, other)| {
                    key_program(key) == program
                        && other.extent == Extent::Complete
                        && same_run(
                            &other.baseline_run_sha256,
                            other.polls,
                            &record.baseline_run_sha256,
                            record.polls.bound,
                        )
                }));
            if superseded {
                continue;
            }
            if record.extent == Extent::Complete {
                all.retain(|key, other| {
                    key_program(key) != program
                        || other.extent == Extent::Complete
                        || other.baseline_run_sha256 != record.baseline_run_sha256
                });
                withdrawn.remove(program);
            }
            all.insert(record_key(program, record.stops.as_ref()), record.clone());
            stored.insert(program.clone());
        }
        let identity_text = identity.to_string();
        let values = all
            .iter()
            .map(|(key, record)| {
                (
                    key.clone(),
                    record.value(&self.context_sha256, &identity_text, key),
                )
            })
            .collect::<Map<_, _>>();
        let withdrawals = withdrawn
            .iter()
            .map(|(program, withdrawal)| {
                (
                    program.clone(),
                    withdrawal.value(&self.context_sha256, &identity_text, program),
                )
            })
            .collect::<Map<_, _>>();
        let count = written
            .records
            .iter()
            .map(|(program, _)| program)
            .chain(written.withdrawals.iter().map(|(program, _)| program))
            .collect::<BTreeSet<_>>()
            .len();
        let mut file = json!({
            "schema": OUTCOMES_SCHEMA,
            "version": OUTCOMES_VERSION,
            "context": self.context,
            "context_sha256": self.context_sha256,
            "mutation_identity": identity_text,
            "mutation_id": written.mutation_id,
            "removed_claims": written.removed_claims,
            "witness": witness,
            "records": values,
        });
        if !withdrawals.is_empty() {
            file["withdrawn"] = Value::Object(withdrawals);
        }
        store.write_json(&self.path(identity), &file)?;
        Ok(WriteOutcome { count, stored })
    }
}

/// What [`OutcomeStore::write_with`] writes: the row's `mutation_id`, `removed_claims` and
/// `witness`, the records by program digest, the withdrawals by program digest.
pub struct Written<'w> {
    pub mutation_id: &'w str,
    pub removed_claims: &'w Value,
    pub witness: &'w Value,
    pub records: &'w [(String, OutcomeRecord)],
    pub withdrawals: &'w [(String, Withdrawal)],
}

/// What [`OutcomeStore::write_with`] did: the number of programs written, and the programs whose
/// new record the file now holds (one a more complete fact superseded is not among them).
pub struct WriteOutcome {
    pub count: usize,
    pub stored: BTreeSet<String>,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// R2-1 step 4b: a record goes under its key (a narrower set's cut one under
    /// `<program>@<set>`), and the most complete fact of a run decides what the file keeps: a
    /// complete record removes the cut records of its run and a cut record is not written beside
    /// it; a withdrawal removes every record of its run and keeps a cut one from being written; a
    /// record moved under another key is not read.
    #[test]
    fn the_most_complete_fact_of_a_run_decides_what_the_file_keeps() {
        let directory =
            std::env::temp_dir().join(format!("kink-flow-extent-{}", std::process::id()));
        let _ = fs::remove_dir_all(&directory);
        let store = Store::new(&directory);
        let outcomes = OutcomeStore::new(&directory, json!({"test": "extent"}));
        let identity = kink_patch::sha256(b"mutation");
        let program = kink_patch::sha256(b"program").to_string();
        let polls = RunPolls {
            count: 10,
            bound: 100,
            cut: false,
        };
        let record = |extent, stops: Option<&[&str]>| OutcomeRecord {
            program_id: "p".into(),
            baseline_run_sha256: "0".repeat(64),
            outcome: CachedOutcome::Killed,
            slots: vec![OracleOutcome::Unknown, OracleOutcome::Distinguish],
            mutant_run_sha256: "1".repeat(64),
            difference: Value::Null,
            cause: None,
            open_application: false,
            smt_unknowns: 0,
            decider_smt_unknowns: 0,
            allowance_bytes: None,
            observation: Value::Null,
            polls,
            extent,
            request: None,
            stops: stops.map(|stops| stops.iter().map(|s| (*s).to_owned()).collect()),
        };
        let write = |records: &[(String, OutcomeRecord)], withdrawals: &[(String, Withdrawal)]| {
            outcomes
                .write_with(
                    &store,
                    identity,
                    &Written {
                        mutation_id: "m",
                        removed_claims: &Value::Null,
                        witness: &Value::Null,
                        records,
                        withdrawals,
                    },
                )
                .unwrap()
        };
        let keys = || outcomes.read(identity).into_keys().collect::<Vec<_>>();
        let set = BTreeSet::from(["emits".to_owned()]);
        let narrow = record_key(&program, Some(&set));
        assert!(narrow.starts_with(&format!("{program}@")));
        assert_eq!(key_program(&narrow), program);
        write(
            &[
                (program.clone(), record(Extent::Cut, None)),
                (program.clone(), record(Extent::Cut, Some(&["emits"]))),
            ],
            &[],
        );
        assert_eq!(keys(), [program.clone(), narrow.clone()]);
        let read = outcomes.read(identity);
        assert!(read[&narrow].serves(Some(&set)));
        assert!(!read[&narrow].serves(None));
        assert!(!read[&program].serves(Some(&set)));
        // A record moved under another key is not read.
        let path = outcomes.path(identity);
        let written_file = fs::read_to_string(&path).unwrap();
        let mut file: Value = serde_json::from_str(&written_file).unwrap();
        let narrow_value = file["records"][&narrow].clone();
        file["records"][&program] = narrow_value;
        fs::write(&path, file.to_string()).unwrap();
        assert_eq!(keys(), [narrow.clone()]);
        fs::write(&path, written_file).unwrap();
        // A complete record of the run removes both and serves every set.
        let written = write(&[(program.clone(), record(Extent::Complete, None))], &[]);
        assert_eq!(written.stored, BTreeSet::from([program.clone()]));
        assert_eq!(keys(), [program.clone()]);
        assert!(outcomes.read(identity)[&program].serves(Some(&set)));
        // A cut record of the same run is not written beside it.
        let written = write(
            &[(program.clone(), record(Extent::Cut, Some(&["emits"])))],
            &[],
        );
        assert!(written.stored.is_empty());
        assert_eq!(outcomes.read(identity)[&program].extent, Extent::Complete);
        // A withdrawal removes every record of its run and keeps cut ones out.
        let withdrawal = Withdrawal {
            program_id: "p".into(),
            baseline_run_sha256: "0".repeat(64),
            polls,
            claims: json!([]),
        };
        write(&[], &[(program.clone(), withdrawal.clone())]);
        assert!(keys().is_empty());
        assert_eq!(
            outcomes.stored(identity).withdrawals.get(&program),
            Some(&withdrawal)
        );
        assert!(withdrawal.holds(Some(&"0".repeat(64)), 100));
        assert!(!withdrawal.holds(Some(&"2".repeat(64)), 100));
        write(&[(program.clone(), record(Extent::Cut, None))], &[]);
        assert!(keys().is_empty());
        let _ = fs::remove_dir_all(&directory);
    }

    /// FB45-KINK: a cut run's record serves the bound it was cut at only; a record of a run that
    /// ended serves every bound under which no poll it made is refused (from the smaller of its
    /// bound and its count up), so raising `work_factor` re-runs the cut runs alone, and lowering
    /// it re-runs a run that ended only when the new bound is below what it used.
    #[test]
    fn a_record_serves_exactly_the_bounds_whose_run_it_is() {
        let cut = RunPolls {
            count: 145,
            bound: 145,
            cut: true,
        };
        assert!(cut.serves(145));
        assert!(!cut.serves(144));
        assert!(!cut.serves(146));
        assert!(!cut.serves(u64::MAX));
        let ended = RunPolls {
            count: 40,
            bound: 145,
            cut: false,
        };
        assert!(ended.serves(145));
        assert!(ended.serves(40));
        assert!(ended.serves(u64::MAX));
        assert!(!ended.serves(39));
        // A run that ended although its count passed its bound (polls charged after its last
        // interruption point) is the run of every bound from that bound up.
        let past = RunPolls {
            count: 150,
            bound: 145,
            cut: false,
        };
        assert!(past.serves(145));
        assert!(past.serves(150));
        assert!(!past.serves(144));
        assert_eq!(RunPolls::from_value(&cut.value()), Some(cut));
        assert_eq!(RunPolls::from_value(&json!({"count": 1})), None);
    }

    /// FB45-KINK: the bound of a mutant's run is `max(work_factor × P, P_max)`: a program whose
    /// baseline is cheap gets the corpus's largest baseline, an expensive one `work_factor` times
    /// its own, never a corpus-worth more.
    #[test]
    fn the_bound_is_the_larger_of_k_times_the_baseline_and_the_corpus_floor() {
        let budget = crate::manifest::Budget::default();
        assert_eq!(budget.work_factor, 5);
        assert_eq!(budget.poll_bound(1_234, 0), 6_170);
        assert_eq!(budget.poll_bound(1_234, 6_170), 6_170);
        assert_eq!(budget.poll_bound(1_234, 6_171), 6_171);
        assert_eq!(budget.poll_bound(10, 20_000), 20_000);
        assert_eq!(budget.poll_bound(20_000, 20_000), 100_000);
        let raised = crate::manifest::Budget {
            work_factor: 7,
            ..budget
        };
        assert_eq!(raised.poll_bound(1_234, 0), 8_638);
        assert_eq!(raised.poll_bound(u64::MAX, 0), u64::MAX);
    }
}
