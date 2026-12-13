//! `kink-flow query FLOW.toml [PATTERNS.toml]` (flow F-18): the per-input pattern checks of
//! [`crate::pattern`], with a cache of their definitive answers. The patterns are those the
//! manifest declares, or the list the command line names in their place
//! ([`crate::pattern::declared_patterns`]).
//!
//! The command admits the specification, brings the result cache up to date (`coverage` without
//! `--verify`, or with it under `query --verify`), lowers every selected pattern once, and asks
//! each pattern of each program it names (its claimed programs, then its obligation's walk:
//! "The obligation", below), unless a cached answer stands, by one of two routes
//! ([`crate::pattern::Route`]):
//! - a corpus without `[stop]`: one `search_pattern_kore` per (pattern, program), which explores
//!   the definition's own reachable states;
//! - a chain (`steps`), on either corpus: the program's run, with the corpus's stop where it has
//!   one, which matches the chain along its paths (`Searcher::run_chain`, route `chain-run`),
//!   under the work budget of a run of the program other than its baseline, as a mutant's run
//!   is bounded (`crate::pattern::ChainWork`: `max(work_factor × P, P_max)` polls);
//! - a corpus with `[stop]`: the program's run as every campaign of the command makes it (the
//!   stop's rules, the program's count and the stop's condition, in one execute request), which
//!   matches every state it reaches against the pattern (`Searcher::run_stopped`). A stop is part
//!   of a case's meaning: a path of the case ends at its last stop event, so a state past it is no
//!   state of the case. A pattern only such a state matches is a `no`, and a complete exploration
//!   of the truncated system is a complete answer, also for a program whose untruncated run never
//!   ends. A run that passed a stop (a step of a stop rule that had another successor), whose
//!   condition refused, or that some count left undecided answers `unknown`.
//!
//! `[observe]` is admitted and ignored on both routes, and the document says so (`observe`): an
//! observation channel is the instrument by which two definitions' runs are compared, and it
//! changes neither which states one definition's run reaches nor where it ends. Its one effect on
//! a query is that a program a bound cuts is `comparable-prefix`, not `comparable`, and a `no`
//! keeps requiring `comparable`.
//!
//! **The cache** holds `hit`, a final `no` and a chain's `unknown` that its run's bound of polls
//! decided (`crate::pattern`, "The chain route"), one record per (pattern, program):
//! `patterns/<execution digest>/<pattern digest>/<program digest>.json` in the cache directory,
//! written atomically, `{schema: "kink-flow-pattern", key, pattern_id, program_id, answer, witness,
//! baseline_run_sha256, cause, record_sha256}`, `cause` an `unknown`'s, null for a hit and a `no`,
//! a hit's `witness` its facts (`{depth, state, bindings,
//! rules, readings?}`, the state and the bindings as whole KORE text, `readings` the ids of the
//! decided readings the hit rests on where it took some; `crate::pattern`, "A witness"; a
//! chain's also holds its `steps`, `crate::pattern`, "The chain route"): the document prints it
//! when it is written, a cached hit as a live one, so the printing is in no
//! key. The key ([`answer_key`]) names every input an answer
//! depends on: the record's schema, the lowering version, the k-rust revision, kink's
//! evaluation identity (`evaluation`, `crate::evaluation`: the code that computes an answer, so a
//! rebuild of that code starts a new key; the executable's SHA-256 until 2026-11-30) and its
//! semantics identity (`kink`), the execution digest (`digest::execution_digest`: the
//! loaded definition without positions, the k-rust revision and the profile, so a comment or layout
//! edit keeps every answer), the program digest (its bytes, start sort and variables), the
//! pattern's digest (its KORE target and generated variables), the budget's bounds
//! (`results::budget_value`, without `time_ms`: a stored answer is a hit or the `no` of a complete
//! exploration, neither of which the clock decided; `baseline_max_work` and `baseline_max_polls`
//! each only when it is set, each a bound of the stopped run, so a key without them is the key
//! it was before they bounded it), and the search's modality (search type all,
//! state set, at most one result), and on the stopped route the program's stop
//! (`FlowManifest::program_stop`: the rules, the program's count and the condition's identity)
//! with the route's modality ([`crate::pattern::stopped_modality`]); a key without a stop keeps
//! the bytes it had before the stopped route existed. A chain's key ([`chain_answer_key`]) is
//! the same key with the chain's lowering ([`CHAIN_LOWERING_VERSION`]) in place of a pattern's,
//! the chain's digest in place of the pattern's, the chain route's modality with the cap of
//! partial occurrences per path ([`crate::pattern::chain_modality`]), the program's stop, null
//! on a corpus without `[stop]`, and the bound of polls of the chain's run in the budget
//! (`budget.max_polls`, [`ChainWork`]: `max(work_factor × P, P_max)`, from the program's and the
//! corpus's baseline polls), so it never equals a single pattern's key; its records are kept
//! beside the single patterns', under the chain's digest. A chain run the bound cut is cut at the
//! same poll on every host, so its `unknown` is a function of the key and is stored too; a run the
//! clock stopped never is. Such an `unknown` rests on the clock only where the clock stopped a
//! baseline run of the command, which on a faster host could count polls and so give another
//! bound: its row's `clock_stopped` is then `baseline`. A record is used only when its key is
//! exactly the current one and its `record_sha256` recomputes; a `no` also only while the program's current result record
//! is comparable with the baseline run digest the `no` was given against. A used record's answer is
//! judged again with the current command's facts (the definition exclusions of this command's load,
//! the initial state's exclusion, the baseline class, the profile), so a record never answers more
//! than a live search would.
//!
//! **Trust.** A cached answer stands without a search in this command. It rests on the integrity
//! of the cache directory (whoever can write it can forge an answer, as for every kink cache) and
//! on the key naming every input; it does not rest on k-rust's determinism: a `hit` and a final
//! `no` are facts about the definition and the program, which a later search can only fail to
//! re-derive (an unknown), never contradict. A cached chain `unknown` claims nothing about the
//! chain: it withholds an answer, and that a run under the same key withholds it too rests on
//! k-rust's count of polls being a function of the request, which `--verify` re-derives. `--verify` re-derives every answer of the selected
//! patterns live, compares it with each stored record a command without `--verify` would use
//! (the answer, and for a hit what is a fact of it: the witness's depth, state and readings, and
//! its bindings, rules and a chain's steps where both sides carry them, [`same_witness`]),
//! reports every difference (`mismatches`: `{pattern, program, record, cached, live}`) and exits 1
//! on one; it writes no pattern record. Each live answer is judged with the program's live
//! baseline run (`ProgramRow::live`), not with a stored result record `--verify` found different.
//! The cache is off where tier 1 is (`search::tier1_refusal`: under the Z3 profile with a solver
//! the clock bounds, or whose build cannot be named) and when kink's build identity is unknown.
//! Under the Z3 profile with kink's resource-bounded solver an answer is a function of its key,
//! which names the solver's units and Z3 build (the budget's `smt`).
//!
//! **The obligation** (FB54-WITNESS). A pattern also states "some program's run reaches a state
//! that matches it", an existential over the corpus of the shape of a mutant's "some program
//! tells it apart", and a witness discharges it as a killer discharges a mutant. Let w be the
//! pattern's recorded witness (the `[query]` section of the lock, [`crate::lock`]). The witness
//! is w when w names an eligible program of the corpus and w hits, else the first claimed program
//! (`programs`) in corpus order that hits, else the first program in corpus order that hits, else
//! none ([`obligation`]): a function of the record, the pattern's claims, and the corpus, not of
//! what was asked or in which order, so adding a program moves no witness while w still hits, and
//! deleting w re-opens the obligation. Its status is `hit`, `open` (every program answered a final
//! `no`) or `undecided`. The pattern's claims (`programs`) are asked first, then the obligation's
//! walk: w first, then claimed programs in corpus order (reusing every answer a claim gave, so a
//! hitting claim discharges the obligation with no further corpus scan), then the remaining
//! programs in corpus order, until the first hit ([`walk_order`]); `--full` asks every pair and
//! lists every hitter, with the same witness. A program
//! whose entry states that it must be rejected before it runs (`expect = { rejected = ... }`,
//! PJ-32) runs nothing by its statement: no pattern is asked of it, the walk leaves it out, the
//! obligation is `open` when every other program answered a final `no`, and a claim naming it is
//! refused with the pattern list ([`PatternList::check_programs`]). A
//! pattern's `expect = "no"` is checked against its obligation ([`pattern_expectation`]) and
//! enters no lock. With `--lock` the section is read before anything runs and settled after
//! ([`Lock::settle`]); an obligation whose value rests on a run the clock stopped keeps its
//! recorded value ([`keep`]).
//!
//! **Explanations** (FB50-EXPLAIN, `query::explain`). A refuted claim says that the program never
//! reaches the pattern, not which part of the pattern it never reaches together with the rest. An
//! explanation is the answers of patterns derived from the pattern by leaving out one of its parts
//! (`crate::pattern::explain`): each cell the pattern names (with the conjuncts of its `requires`
//! that name a variable only that cell binds), and each conjunct of its `requires`. Each derived
//! pattern matches every state the pattern matches, so where it hits and the pattern is refuted,
//! some reached state satisfies everything but the part left out, and the witness shows that
//! part's value there (the cell's content, or the dropped conjunct's variables). Each derived
//! pattern is asked as a pattern is: on the command's route, by the same matcher and judge, and
//! cached under its own digest and key, so a second query reads it from the cache; within one
//! command each (derived pattern, program) is asked once. A chain's explanation first finds the
//! longest prefix of its steps that is reached (steps 1 to k asked as a chain, one step as a single
//! pattern), then leaves out each part of step k + 1, and its `unless`, each asked as the prefix
//! followed by that step without the part. A derived pattern that matches every configuration is
//! `vacuous` and is not asked.
//! - A refuted claim (`claim` `refuted`, a final `no`) is explained on its program: the row's
//!   `explain`.
//! - An open obligation, every program a final `no`, is explained over the corpus: each derived
//!   pattern is asked in corpus order up to its first hit, the existential and the order of the
//!   obligation's witness; the obligation's `explain`. One whose pattern states `expect = "no"`
//!   is not explained, since its expectation is met.
//! - An `unknown` has its cause, and a hit, an undecided obligation and an invalid pattern are
//!   not failures of a pattern: none is explained.
//!
//! An explanation changes no answer, row, count, obligation status, exit status, lock row, key or
//! record of the explained pattern: it is computed after them, and its answers enter only `explain`
//! and the derived patterns' own records. Under `--verify` the derived patterns are asked live and
//! a difference from a record is a mismatch, as for every record a command without `--verify`
//! would use. It is on by default, since it runs only where an answer failed and costs at most one
//! answer per part (`--no-explain` turns it off).
//!
//! No answer enters a result record, an outcome record, a run document or the `[run]` and
//! `[coverage]` sections of a lock: pattern answers feed no kill and no mutation verdict. The
//! `[query]` section records each obligation, which only `query` reads.

use crate::{
    clock::Kept,
    digest::ExecutionDigest,
    evidence::EndReader,
    lock::{Lock, LockKind, Settle},
    manifest::{FlowManifest, ManifestError},
    pattern::{
        Answer, CHAIN_LOWERING_VERSION, ChainWork, Facts, INVALID_PATTERN, LOWERING_VERSION,
        LoweredChain, LoweredPattern, Lowering, PatternEntry, PatternEval, PatternExpect,
        PatternForm, PatternList, PatternSource, Route, SearchOutcome, Searcher, SearcherTemplate,
        chain_modality, judge, search_modality, stopped_modality,
    },
    progress::{Line, Sink, say},
    results::{
        BaselineRunner, ProgramRow, ResultsUpdate, StoredRuns, budget_value, cache_directory,
        runner_refusal, update_results_with,
    },
    search::tier1_refusal,
};
use kink_corpus::{Store, admission::AdmissionRecord};
use kink_native::{K_RUST_REVISION, exclusion::Exclusion, execution::SolverProfile};
use kink_patch::{Sha256Digest, canonical_json, parse_json, payload_digest};
use serde_json::{Map, Value, json};
use std::{
    collections::BTreeMap,
    fs,
    num::NonZeroUsize,
    path::{Path, PathBuf},
    sync::{
        Mutex, PoisonError,
        atomic::{AtomicUsize, Ordering},
    },
};

mod explain;

/// The query document's schema and version. Version 2 adds the refusal at stage `stop` (reason
/// `unsupported-verb`) of a corpus with `[stop]`. Added to 2 without a new version, since a
/// corpus without a case expectation or a named case has the document it had and no command
/// reads a query document back: a program row of a case with an expectation carries
/// `expectation` (`crate::expect`). Version 3 (KINK-query-no-z3) answers `no` under the Z3
/// profile where the search received no undecided solver answer, with a `cause` naming that
/// count, and names the count in the `cause` of an `unknown` it withholds a `no` for. Version 4
/// names, under the Z3 profile, the Z3 build the answers were decided on (`z3`,
/// [`crate::with_z3_build`]): whether a search's solver queries are decided within their units is
/// a function of the build that counts them, so a `hit`, a `no` and an `unknown` are too. Version
/// 5 (FB-41) admits a corpus with `[stop]`, answered by its stopped run (module docs), and one
/// with `[observe]`, which it ignores: the refusals at stages `stop` and `observe` are gone, the
/// document names the stop (`stop`, as `check`, `coverage` and `run` do) and the observation
/// (`observe`: `{declaration, ignored}`, the declaration and why the query ignores it) when the
/// manifest has them, and each row names its route (`route`: `search` or `stopped-run`); a hit's
/// witness on the stopped route has `rules` null.
/// Added to 5 without a new version, as `expectation` was added to 2: a hit's witness lists the
/// ids of the decided readings it rests on (`readings`, `crate::pattern`, "A witness"), absent
/// where it took none, so a hit that took no reading has the witness it had, and no command
/// reads a query document back.
pub const QUERY_SCHEMA: &str = "kink-flow-query";
/// A cached answer's schema, and its key's `schema_version`.
pub const RECORD_SCHEMA: &str = "kink-flow-pattern";
/// Domain of a record's digest.
pub const PATTERN_RECORD_DOMAIN: &str = "kink-flow/pattern-answer/v1";
/// The cache's directory in the cache directory.
pub const PATTERN_DIRECTORY: &str = "patterns";
/// The name a chain's `unknown` cause gives a corpus that derives no bound of polls for it
/// ([`ChainWork::derived`]).
pub const NO_WORK_BOUND: &str = "no-work-bound";
/// Every answer a row can have, in the order `counts` lists them.
pub const ANSWERS: [&str; 5] = ["hit", "no", "unknown", INVALID_PATTERN, "error"];

/// Options of the `query` command.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct QueryOptions {
    /// The ids of the patterns to ask; empty asks every pattern.
    pub only: Vec<String>,
    /// Re-derive every answer and compare it with its stored record (module docs).
    pub verify: bool,
    /// The cache directory; default `<directory of FLOW.toml>/.kink-flow`.
    pub cache: Option<PathBuf>,
    /// `--full`: ask every (pattern, program) pair, and list each obligation's `hitters`, where
    /// a query without it stops each obligation at its first hit (module docs). The witness, the
    /// status and the lock are the same either way.
    pub full: bool,
    /// `--lock FILE`: the corpus record whose `[query]` section the command reads (each
    /// pattern's recorded witness, asked first) and rewrites after a query of the whole list.
    pub lock: Option<PathBuf>,
    /// `--locked`: compare the section the query would write with the file's, and write nothing.
    pub locked: bool,
    /// `--no-explain`: explain no failed answer ("Explanations", module docs), where a query
    /// without it explains each refuted claim and each open obligation.
    pub no_explain: bool,
    /// `--jobs N|auto`: run up to N program batches at once on worker threads, admitted against
    /// `[budget] memory_mb` and `--memory-reserve`.
    pub jobs: Option<NonZeroUsize>,
    /// `--memory-reserve GIB`: memory in KiB kept free when admitting `--jobs` workers.
    pub memory_reserve_kib: Option<u64>,
}

/// The key of a cached answer (module docs); `stop` is the program's stop on the stopped route
/// (`FlowManifest::program_stop`), `None` on the search route.
pub fn answer_key(
    build: Sha256Digest,
    execution: ExecutionDigest,
    program: Sha256Digest,
    pattern: Sha256Digest,
    budget: crate::manifest::Budget,
    stop: Option<Value>,
) -> Value {
    let mut key = json!({
        "lowering": LOWERING_VERSION,
        "k_rust_revision": K_RUST_REVISION,
        "evaluation": build.to_string(),
        "kink": kink_campaign::kink_identity(),
        "execution": execution.value(),
        "program": program.to_string(),
        "pattern": pattern.to_string(),
        // The result key's budget object, so both keys name the same bounds.
        "budget": budget_value(budget),
        "modality": search_modality(),
    });
    if let Some(stop) = stop {
        key["stop"] = stop;
        key["modality"] = stopped_modality();
    }
    key
}

/// The key of a chain's cached answer (module docs): [`answer_key`] with the chain's lowering,
/// its digest `chain` in the pattern's place, the chain route's modality with `partial_cap`, the
/// cap of partial occurrences per path the run kept, `stop`, the program's stop, null on a
/// corpus without `[stop]`, and the budget's `max_polls`, the bound of polls of the run
/// (`work`, [`ChainWork`]), null where none is derived.
#[allow(clippy::too_many_arguments)]
pub fn chain_answer_key(
    build: Sha256Digest,
    execution: ExecutionDigest,
    program: Sha256Digest,
    chain: Sha256Digest,
    budget: crate::manifest::Budget,
    stop: Option<Value>,
    partial_cap: usize,
    work: Option<ChainWork>,
) -> Value {
    let mut key = answer_key(build, execution, program, chain, budget, None);
    key["budget"]["max_polls"] = json!(work.map(|work| work.bound));
    key["lowering"] = json!(CHAIN_LOWERING_VERSION);
    key["modality"] = chain_modality(partial_cap);
    key["stop"] = stop.unwrap_or(Value::Null);
    key
}

/// Where the record of (`pattern`, `program`) is kept under the execution digest `execution`.
/// The key decides what a record may be used for; the path only finds it.
pub fn answer_path(
    cache: &Path,
    execution: Sha256Digest,
    pattern: Sha256Digest,
    program: Sha256Digest,
) -> PathBuf {
    cache
        .join(PATTERN_DIRECTORY)
        .join(execution.to_string())
        .join(pattern.to_string())
        .join(format!("{program}.json"))
}

/// The digest a record carries: of its key, answer, witness, baseline run digest and cause.
pub fn record_sha256(
    key: &Value,
    answer: &str,
    witness: &Value,
    baseline_run_sha256: &Value,
    cause: &Value,
) -> Sha256Digest {
    payload_digest(
        PATTERN_RECORD_DOMAIN,
        canonical_json(&json!({
            "key": key,
            "answer": answer,
            "witness": witness,
            "baseline_run_sha256": baseline_run_sha256,
            "cause": cause,
        }))
        .as_bytes(),
    )
}

/// A stored answer that may be used (module docs): `(answer, witness, baseline_run_sha256)`.
#[derive(Clone)]
struct Stored {
    answer: String,
    witness: Value,
    baseline_run_sha256: Value,
    /// An `unknown`'s cause; null for a hit and a `no`.
    cause: Value,
}

impl Stored {
    /// The search outcome the record stands for. A `no` is stored only as `judge` gave it, on a
    /// completed search that received no undecided solver answer, so it stands for that search;
    /// an `unknown` only for a chain run its bound of polls cut, with the cause it gave.
    fn outcome(&self) -> SearchOutcome {
        match self.answer.as_str() {
            "hit" => SearchOutcome::Hit(self.witness.clone()),
            "unknown" => SearchOutcome::WorkCut(self.cause.as_str().unwrap_or_default().to_owned()),
            _ => SearchOutcome::Complete { smt_unknowns: 0 },
        }
    }
}

fn read_record(path: &Path, key: &Value) -> Option<Stored> {
    let record = parse_json(&fs::read_to_string(path).ok()?).ok()?;
    let answer = record["answer"].as_str()?.to_owned();
    let witness = record.get("witness")?.clone();
    let baseline = record.get("baseline_run_sha256")?.clone();
    let cause = record.get("cause")?.clone();
    let well_formed = match answer.as_str() {
        "hit" => witness.is_object() && baseline.is_null() && cause.is_null(),
        "no" => witness.is_null() && baseline.is_string() && cause.is_null(),
        // A chain run its bound of polls cut, which only a chain's key names.
        "unknown" => {
            witness.is_null()
                && baseline.is_null()
                && cause.is_string()
                && key["lowering"] == CHAIN_LOWERING_VERSION
        }
        _ => false,
    };
    (record["schema"] == RECORD_SCHEMA
        && record["key"] == *key
        && well_formed
        && record["record_sha256"].as_str()
            == Some(
                record_sha256(key, &answer, &witness, &baseline, &cause)
                    .to_string()
                    .as_str(),
            ))
    .then_some(Stored {
        answer,
        witness,
        baseline_run_sha256: baseline,
        cause,
    })
}

/// Why the cache is off for this command, whose backends are built with `solver`, or `None`.
fn cache_refusal(
    build: Option<Sha256Digest>,
    solver: k_rust::backend::BackendOptions,
) -> Option<String> {
    if let Some(reason) = tier1_refusal(SolverProfile::BUILD, solver) {
        return Some(format!("the pattern cache is off, as tier 1 is: {reason}"));
    }
    build.is_none().then(|| {
        "kink's build identity is unknown (the executable cannot be read): the pattern cache is \
         neither read nor written"
            .to_owned()
    })
}

/// `kink-flow query`: the query document and whether the command found no corpus or
/// infrastructure error; the exit status joins it with the status the document gives
/// (`crate::cli::query_status`).
pub fn query(manifest: &FlowManifest, list: &PatternList, options: &QueryOptions) -> (Value, bool) {
    query_with_progress(manifest, list, options, None)
}

/// [`query`], printing progress lines to `progress` when given.
pub fn query_with_progress(
    manifest: &FlowManifest,
    list: &PatternList,
    options: &QueryOptions,
    progress: Sink<'_>,
) -> (Value, bool) {
    query_with_all(
        manifest,
        list,
        options,
        &|_| {},
        kink_campaign::CHAIN_PARTIAL_CAP,
        progress,
    )
}

/// [`query`], with `adjust` applied to the definition exclusions of the searcher's load
/// before any answer is judged: the unit tests' seam for a load fact a test cannot provoke (a load
/// stack stop depends on the host's stack); and with `partial_cap` the cap of partial occurrences
/// per path every chain run keeps, kink's [`kink_campaign::CHAIN_PARTIAL_CAP`] but in the unit
/// tests' overflow of it. A chain's key names the cap, so an answer under one cap is never read
/// under another.
///
/// With `options.lock` the record's `[query]` section is read before anything runs (a record
/// that does not decode refuses the command, with or without `--locked`) and
/// settled after ([`Lock::settle`]): the document's `lock`. A query of the whole list (no
/// `--only`, no `--verify`, not refused) without `--locked` rewrites the section.
#[cfg(test)]
pub(crate) fn query_with(
    manifest: &FlowManifest,
    list: &PatternList,
    options: &QueryOptions,
    adjust: &dyn Fn(&mut kink_native::exclusion::DefinitionExclusions),
    partial_cap: usize,
) -> (Value, bool) {
    query_with_all(manifest, list, options, adjust, partial_cap, None)
}

fn query_with_all(
    manifest: &FlowManifest,
    list: &PatternList,
    options: &QueryOptions,
    adjust: &dyn Fn(&mut kink_native::exclusion::DefinitionExclusions),
    partial_cap: usize,
    progress: Sink<'_>,
) -> (Value, bool) {
    let verification;
    let named_manifest = if manifest.has_compare_only_programs() {
        verification = manifest.verification_manifest();
        &verification
    } else {
        manifest
    };
    let lock = match options.lock.as_deref() {
        None => None,
        Some(path) => match Lock::read_for(path, LockKind::Query, manifest.definition.as_deref()) {
            Ok(lock) => Some(
                lock.with_assumed_totals(&manifest.assumed_totals)
                    .with_underspecified(&manifest.underspecified_functions)
                    .with_hook_modules(&manifest.hook_modules),
            ),
            Err(detail) => {
                let mut document = refused_document(&AdmissionRecord::new(&manifest.spec.entry));
                document["spec"] = Value::Null;
                document["lock"] = crate::lock::refused_value(path, &detail);
                return (named(named_manifest, document), false);
            }
        },
    };
    let recorded = lock.as_ref().map(Lock::witnesses).unwrap_or_default();
    let (mut document, mut ok) = query_unnamed(
        manifest,
        list,
        options,
        &recorded,
        adjust,
        partial_cap,
        progress,
        None,
    );
    if let Some(lock) = &lock {
        document["lock"] = if document["spec"]["outcome"] == "admitted" {
            let store = Store::new(cache_directory(manifest, options.cache.as_deref()));
            let settle = Settle {
                locked: options.locked,
                verify: options.verify,
                only: &options.only,
                stopped: false,
            };
            let (value, written) = lock.settle(&store, &document, settle);
            ok &= written;
            value
        } else {
            lock.not_written("refused")
        };
    }
    (named(named_manifest, document), ok)
}

/// Why a query ignores `[observe]` (module docs).
pub const OBSERVE_IGNORED: &str = "a pattern query asks which states one definition's run \
     reaches; observation channels compare two definitions' runs, and change neither which states \
     a run reaches nor where it ends";

/// `document` naming the manifest's stop (`stop`), observation (`observe`: the declaration,
/// and why the query ignores it) and projections (`projections`, version 15) when it has them, as
/// every query document does, a refused one's too (version 5).
pub fn named(manifest: &FlowManifest, mut document: Value) -> Value {
    if let Some(stop) = manifest.stop_value() {
        document["stop"] = stop;
    }
    if let Some(observe) = manifest.observe_value() {
        document["observe"] = json!({"declaration": observe, "ignored": OBSERVE_IGNORED});
    }
    if let Some(projections) = manifest.projections_value() {
        document["projections"] = projections;
    }
    document
}

/// One (pattern, program) cell of the patterns' matrix (`query --full`'s, [`hit_cells`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum HitCell {
    /// The answer is a hit.
    Hit,
    /// A final `no`.
    No,
    /// Neither (`unanswered`).
    Unknown,
}

/// A command that asks pairs through the query's searcher once its document is built: what it
/// calls (`then`), and whether the query first asks its claims and walks its obligations
/// (`walk`; [`query_cells`] does neither).
pub(crate) struct AskingSession<'s, 't> {
    then: &'s mut QueryThen<'t>,
    walk: bool,
    floor: QueryFloor<'s>,
}

/// Over what a query that asks cells for a command ([`query_cells`]) takes the floor `P_max` of
/// its chain runs' bound of polls ([`ChainWork::derived`]), which the document it passes to
/// `then` states (`poll_floor`, `poll_floor_over`).
#[derive(Clone, Copy)]
pub(crate) enum QueryFloor<'a> {
    /// Its own programs', named as `run`'s document names it (`corpus` or `selection`).
    Own(&'static str),
    /// The corpus's (`run --poll-floor corpus` on a selection): its own programs' and those of
    /// the corpus it leaves out, the latter read from their stored result records alone
    /// ([`crate::results::stored_rows`]) before any baseline runs; the query is refused, naming
    /// them, where a record is absent.
    Corpus(&'a FlowManifest),
    /// `run --poll-floor N`.
    Given(u64),
}

/// What [`query_session`] calls once the query's document is built: the document, whether the
/// query found no error, and the open searcher.
pub(crate) type QueryThen<'f> = dyn FnMut(&Value, bool, &mut dyn HitCells) + 'f;

/// The cells of a query's patterns asked one at a time, after its walk, through the command's
/// own searcher ([`query_session`]).
pub(crate) trait HitCells {
    /// The cell of the selected pattern at `pattern` (its place among the selected patterns) on
    /// the manifest's program at `program`, and whether the pattern cache served it: the row a
    /// query asks the pair with (claims and walk alike: one [`ask`] under the command's route,
    /// keys and judge), so it is the answer `query --full` gives the pair, and a live answer
    /// is stored as any query stores it. A pair asked before (by the walk or an earlier ask) is
    /// answered from that row. A pattern that did not lower answers `invalid-pattern`, an
    /// unknown, with no search.
    ///
    /// # Errors
    ///
    /// The row of an answer that found an error (its `error`), which a query reports as a corpus
    /// or infrastructure error.
    fn cell(&mut self, pattern: usize, program: usize) -> Result<(HitCell, bool), Value>;

    /// Ask multiple selected `patterns` on one `program` in a single multi-pattern execution
    /// where supported (default delegates to [`Self::cell`]).
    fn cells(
        &mut self,
        patterns: &[usize],
        program: usize,
    ) -> Result<Vec<(HitCell, bool)>, Value> {
        patterns
            .iter()
            .map(|&pattern| self.cell(pattern, program))
            .collect()
    }

    /// Ask a wave of `(program, patterns)` batches, parallelized across `--jobs` workers where
    /// configured, committing every cell in `batch` (default delegates to [`Self::cells`]).
    fn cells_wave(
        &mut self,
        batch: &[(usize, Vec<usize>)],
    ) -> Result<Vec<Vec<(HitCell, bool)>>, Value> {
        batch
            .iter()
            .map(|(program, patterns)| self.cells(patterns, *program))
            .collect()
    }

    /// Stage a wave of `(program, patterns)` evaluations in memory (parallelized across `--jobs`
    /// workers where configured) without writing cache records, mutating `pattern_cache`
    /// accounting, or aborting on errors. Call [`Self::commit_staged_cell`] for accepted cells
    /// and [`Self::clear_staged`] to discard wave overshoot.
    fn stage_wave(&mut self, _batch: &[(usize, Vec<usize>)]) {}

    /// Commit one cell `(pattern, program)` staged by [`Self::stage_wave`] (falling back to
    /// [`Self::cell`] if not staged), writing its cache record and updating accounting on the
    /// calling thread.
    fn commit_staged_cell(
        &mut self,
        pattern: usize,
        program: usize,
    ) -> Result<(HitCell, bool), Value> {
        self.cell(pattern, program)
    }

    /// Discard all uncommitted cells staged by [`Self::stage_wave`].
    fn clear_staged(&mut self) {}

    /// Preferred wave width for [`Self::cells_wave`] (`jobs.ceiling`, or `1` when serial).
    fn wave_width(&self) -> usize {
        1
    }

    /// The query document's `pattern_cache` as it stands, every pair asked so far counted.
    fn pattern_cache(&self) -> Value;

    /// The `clock_stopped` of the row of a pair asked before ([`Self::cell`]): `search` or
    /// `baseline` where the answer rests on a run the clock stopped, `None` otherwise and for a
    /// pair not asked.
    fn clock_stopped(&self, pattern: usize, program: usize) -> Option<String>;
}

/// The answer of a row, as a cell ([`HitCell`]).
fn hit_cell(row: &Value) -> HitCell {
    match row["answer"].as_str() {
        Some("hit") => HitCell::Hit,
        Some("no") => HitCell::No,
        _ => HitCell::Unknown,
    }
}

/// The open searcher of a query [`query_session`] hands its continuation.
struct Session<'x, 'c, 'i> {
    context: &'x Context<'c>,
    inputs: &'x mut crate::admit::InputSession<'i>,
    spec: &'x crate::admit::AdmittedSpec,
    searcher: &'x mut Searcher,
    /// Each selected pattern's id, its lowering and its route.
    lowered: &'x [(String, Result<Lowered, String>, Route)],
    /// Every (pattern, program) answered, by the walk or an ask, with its row.
    answered: BTreeMap<(usize, usize), Value>,
    mismatches: Vec<Value>,
    accounting: &'x mut Value,
    /// The pattern cache's refusal, for [`HitCells::pattern_cache`].
    refusal: Option<&'x str>,
    prepared: &'x mut [Option<PreparedProgram>],
    admission: Option<&'x crate::jobs::Admission>,
    searcher_pool: &'x Mutex<Vec<Searcher>>,
    template: &'x SearcherTemplate,
    committed: &'x mut BTreeMap<PathBuf, (Value, Stored)>,
    /// Wave-evaluated cells awaiting selective commit ([`HitCells::stage_wave`]).
    staged: BTreeMap<(usize, usize), EvaluatedCell>,
}

impl HitCells for Session<'_, '_, '_> {
    fn cell(&mut self, pattern: usize, program: usize) -> Result<(HitCell, bool), Value> {
        if let Some(row) = self.answered.get(&(pattern, program)) {
            return Ok((hit_cell(row), row["cached"] == true));
        }
        let (id, lowered, route) = &self.lowered[pattern];
        let Ok(lowered) = lowered else {
            return Ok((HitCell::Unknown, false));
        };
        let mut row = Map::new();
        row.insert("pattern".into(), json!(id));
        row.insert(
            "program".into(),
            json!(self.context.manifest.programs[program].id),
        );
        row.insert("claimed".into(), json!(false));
        row.insert("route".into(), json!(route.name()));
        let (row, ok) = ask(
            self.context,
            self.inputs,
            self.spec,
            self.searcher,
            program,
            id,
            lowered.asked(),
            row,
            false,
            &mut self.mismatches,
            self.accounting,
            Some(self.committed),
        );
        if !ok {
            return Err(row);
        }
        let cell = (hit_cell(&row), row["cached"] == true);
        self.answered.insert((pattern, program), row);
        Ok(cell)
    }

    fn cells(
        &mut self,
        patterns: &[usize],
        program: usize,
    ) -> Result<Vec<(HitCell, bool)>, Value> {
        let mut results = self.cells_wave(&[(program, patterns.to_vec())])?;
        Ok(results.pop().unwrap_or_default())
    }

    fn stage_wave(&mut self, batch: &[(usize, Vec<usize>)]) {
        let mut to_eval: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (program, patterns) in batch {
            for &pattern in patterns {
                if self.answered.contains_key(&(pattern, *program))
                    || self.staged.contains_key(&(pattern, *program))
                {
                    continue;
                }
                if self.lowered[pattern].1.is_err() {
                    continue;
                }
                let entry = to_eval.entry(*program).or_default();
                if !entry.contains(&pattern) {
                    entry.push(pattern);
                }
            }
        }
        if to_eval.is_empty() {
            return;
        }
        let wave = to_eval.into_iter().collect::<Vec<_>>();
        // Pass `None` for progress so lazy `prune --progress` does not interleave `query:`
        // lines with `Line::PruneCell`.
        let evaluated = eval_program_batch(
            &wave,
            self.context,
            self.inputs,
            self.spec,
            self.searcher,
            self.lowered,
            self.prepared,
            self.admission,
            self.searcher_pool,
            self.template,
            None,
        );
        self.staged.extend(evaluated);
    }

    fn commit_staged_cell(
        &mut self,
        pattern: usize,
        program: usize,
    ) -> Result<(HitCell, bool), Value> {
        if let Some(row) = self.answered.get(&(pattern, program)) {
            return Ok((hit_cell(row), row["cached"] == true));
        }
        if self.lowered[pattern].1.is_err() {
            return Ok((HitCell::Unknown, false));
        }
        if let Some(cell) = self.staged.remove(&(pattern, program)) {
            let (row, ok) = commit_cell(
                self.context,
                self.spec,
                program,
                &self.lowered[pattern].0,
                self.lowered[pattern].2,
                self.lowered[pattern]
                    .1
                    .as_ref()
                    .expect("checked valid lowered pattern")
                    .asked(),
                false,
                cell,
                &mut self.mismatches,
                self.accounting,
                self.committed,
            );
            if !ok {
                return Err(row);
            }
            let out = (hit_cell(&row), row["cached"] == true);
            self.answered.insert((pattern, program), row);
            return Ok(out);
        }
        self.cell(pattern, program)
    }

    fn clear_staged(&mut self) {
        self.staged.clear();
    }

    fn cells_wave(
        &mut self,
        batch: &[(usize, Vec<usize>)],
    ) -> Result<Vec<Vec<(HitCell, bool)>>, Value> {
        self.stage_wave(batch);
        let mut out = Vec::with_capacity(batch.len());
        for (program, patterns) in batch {
            let mut row_cells = Vec::with_capacity(patterns.len());
            for &pattern in patterns {
                match self.commit_staged_cell(pattern, *program) {
                    Ok(cell) => row_cells.push(cell),
                    Err(row) => {
                        self.clear_staged();
                        return Err(row);
                    }
                }
            }
            out.push(row_cells);
        }
        self.clear_staged();
        Ok(out)
    }

    fn wave_width(&self) -> usize {
        self.admission
            .as_ref()
            .map_or(1, |admission| admission.jobs().ceiling.get())
    }

    fn clock_stopped(&self, pattern: usize, program: usize) -> Option<String> {
        self.answered
            .get(&(pattern, program))
            .and_then(|row| row["clock_stopped"].as_str())
            .map(str::to_owned)
    }

    fn pattern_cache(&self) -> Value {
        json!({
            "enabled": self.refusal.is_none(),
            "reason": self.refusal,
            "verify": self.context.verify,
            "from_cache": self.accounting["from_cache"],
            "records_written": self.accounting["records_written"],
        })
    }
}

/// [`query`] without a lock, for a command that asks the patterns for facts of its own
/// (`prune`, [`crate::prune`]): `recorded` is each pattern's recorded witness, asked first; and
/// `then`, called once the document is built (not when the specification or the list is
/// refused), with the document, whether the query found no error, and the command's searcher,
/// still open, to ask further pairs through ([`HitCells`]).
pub(crate) fn query_session(
    manifest: &FlowManifest,
    list: &PatternList,
    options: &QueryOptions,
    recorded: &BTreeMap<String, String>,
    progress: Sink<'_>,
    then: &mut QueryThen<'_>,
) -> (Value, bool) {
    let verification;
    let named_manifest = if manifest.has_compare_only_programs() {
        verification = manifest.verification_manifest();
        &verification
    } else {
        manifest
    };
    let (document, ok) = query_unnamed(
        manifest,
        list,
        options,
        recorded,
        &|_| {},
        kink_campaign::CHAIN_PARTIAL_CAP,
        progress,
        Some(AskingSession {
            then,
            walk: true,
            floor: QueryFloor::Own("corpus"),
        }),
    );
    (named(named_manifest, document), ok)
}

/// The query session of a command that asks single pairs of `list`'s patterns for facts of its
/// own (a projection's behavioral domain, `crate::domain`): the specification admitted, the
/// result cache brought up to date and every pattern lowered as `query` does, then `then` called
/// with the document (its `programs` rows, the coverage rows) and the searcher, through which
/// each pair is asked by `query`'s own asker, keys and cache ([`HitCells`]). It asks no claim,
/// runs no obligation walk and explains nothing, so the document's `rows` and `obligations` are
/// empty; `then` is not called where the specification or the list is refused.
pub(crate) fn query_cells(
    manifest: &FlowManifest,
    list: &PatternList,
    cache: Option<&Path>,
    floor: QueryFloor<'_>,
    jobs: Option<NonZeroUsize>,
    memory_reserve_kib: Option<u64>,
    then: &mut QueryThen<'_>,
) -> (Value, bool) {
    let options = QueryOptions {
        cache: cache.map(Path::to_path_buf),
        no_explain: true,
        jobs,
        memory_reserve_kib,
        ..QueryOptions::default()
    };
    query_unnamed(
        manifest,
        list,
        &options,
        &BTreeMap::new(),
        &|_| {},
        kink_campaign::CHAIN_PARTIAL_CAP,
        None,
        Some(AskingSession {
            then,
            walk: false,
            floor,
        }),
    )
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn query_unnamed(
    manifest: &FlowManifest,
    list: &PatternList,
    options: &QueryOptions,
    recorded: &BTreeMap<String, String>,
    adjust: &dyn Fn(&mut kink_native::exclusion::DefinitionExclusions),
    partial_cap: usize,
    progress: Sink<'_>,
    session: Option<AskingSession<'_, '_>>,
) -> (Value, bool) {
    crate::progress::with_env_sink(progress, |progress| {
        query_unnamed_with_progress(
            manifest,
            list,
            options,
            recorded,
            adjust,
            partial_cap,
            progress,
            session,
        )
    })
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn query_unnamed_with_progress(
    manifest: &FlowManifest,
    list: &PatternList,
    options: &QueryOptions,
    recorded: &BTreeMap<String, String>,
    adjust: &dyn Fn(&mut kink_native::exclusion::DefinitionExclusions),
    partial_cap: usize,
    progress: Sink<'_>,
    session: Option<AskingSession<'_, '_>>,
) -> (Value, bool) {
    // Whether the claims and the obligations' walk are asked: always, but for a session that asks
    // pairs of its own (`query_cells`).
    let walk = session.as_ref().is_none_or(|session| session.walk);
    let floor = session
        .as_ref()
        .map_or(QueryFloor::Own("corpus"), |session| session.floor);
    let then = session.map(|session| session.then);
    if let Err(error) = list.check_programs(manifest) {
        return (pattern_list_refused(&error), false);
    }
    let verification;
    let manifest = if walk && manifest.has_compare_only_programs() {
        verification = manifest.verification_manifest();
        &verification
    } else {
        manifest
    };
    let selected_entries: Vec<&PatternEntry> = list
        .patterns
        .iter()
        .filter(|entry| options.only.is_empty() || options.only.contains(&entry.id))
        .collect();
    if walk {
        say(
            progress,
            Line::QueryStarts {
                patterns: selected_entries.len(),
                programs: manifest.programs.len(),
                full: options.full,
            },
        );
    }
    let jobs = crate::jobs::Jobs::of(
        options.jobs,
        options.memory_reserve_kib,
        manifest.budget.memory_mb,
    );
    let cache = cache_directory(manifest, options.cache.as_deref());
    let mut admission_mismatches = Vec::new();
    let (mut record, admitted) = crate::admit::admit_spec_cached(
        manifest,
        Some(crate::admit::AdmissionCache {
            cache: &cache,
            read_only: false,
            verify: options.verify,
        }),
        crate::memo::MemoUse::On,
        &mut admission_mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        let mut doc = refused_document(&record);
        if !admission_mismatches.is_empty() {
            doc["mismatches"] = json!(admission_mismatches);
        }
        return (doc, false);
    };
    let mut inputs = inputs.session(&spec);
    let runner = match BaselineRunner::new(&spec, manifest) {
        Ok(runner) => runner,
        Err(e) => {
            record.refusal = Some(runner_refusal(e));
            return (refused_document(&record), false);
        }
    };
    // `QueryFloor::Corpus`: the left-out programs' polls, from their stored records alone, before
    // any baseline of this query runs (the corpus's verification programs, as its floor is).
    let left_out_floor = match floor {
        QueryFloor::Corpus(corpus) => {
            let left_out = corpus
                .programs
                .iter()
                .filter(|program| {
                    program.scope.includes_verification()
                        && !manifest.programs.iter().any(|own| own.id == program.id)
                })
                .collect::<Vec<_>>();
            match crate::results::stored_rows(&spec, corpus, &mut inputs, &runner, &cache, &left_out)
            {
                Ok(rows) => rows.iter().filter_map(baseline_polls).max(),
                Err(absent) => {
                    let mut document = refused_document(&record);
                    document["poll_floor"] = crate::search::floor_refusal(&absent);
                    return (document, false);
                }
            }
        }
        QueryFloor::Own(_) | QueryFloor::Given(_) => None,
    };
    let update = update_results_with(
        &spec,
        manifest,
        &mut inputs,
        &runner,
        &cache,
        options.verify,
        progress,
        jobs.as_ref(),
        StoredRuns::Kept,
    );
    // Pattern queries never reuse live baseline runs from `runner`, so release them now while
    // keeping `runner.end_reader()` and `runner.baseline_runs()`.
    runner.forget_runs();
    let mut ok = update.ok();
    let setup =
        Searcher::new(&spec, &manifest.spec.main_module, manifest.budget).and_then(|searcher| {
            Lowering::new(&spec, &manifest.spec.main_module).map(|lowering| (searcher, lowering))
        });
    let (mut searcher, lowering) = match setup {
        Ok(setup) => setup,
        Err(detail) => {
            record.refusal = Some(kink_corpus::admission::AdmissionRefusal {
                stage: "query".into(),
                reason: "search-backend".into(),
                detail,
            });
            return (refused_document(&record), false);
        }
    };
    let mut exclusions = searcher.exclusions().clone();
    adjust(&mut exclusions);
    let route = if manifest.stop.is_some() {
        Route::StoppedRun
    } else {
        Route::Search
    };
    let build = crate::evaluation::evaluation_identity().ok();
    let refusal = cache_refusal(build, manifest.budget.backend_options());
    let cache_build = build.filter(|_| refusal.is_none());
    let store = Store::new(&cache);
    let spec_digest = update.spec_digest;
    let execution = update.execution;
    let mut mismatches = admission_mismatches;
    mismatches.extend(update.mismatches.iter().cloned());
    let mut accounting = json!({"from_cache": 0, "records_written": 0});
    let mut patterns = Vec::new();
    let mut rows = Vec::new();
    let mut obligations = Vec::new();
    let cells = lowering.cell_table();
    let mut explained = BTreeMap::new();
    let mut explain_accounting = json!({"asked": 0, "from_cache": 0, "records_written": 0});
    // Each selected pattern's lowering and route, and each pair's row, for batching and `then`.
    let mut kept = Vec::with_capacity(selected_entries.len());
    let mut answered_pairs = BTreeMap::new();
    // When `query_cells` runs over a mixed manifest (e.g. `domain::resolve` for `compare` or
    // `accept`), keep `poll_floor` and `bound_clock` scoped to verification programs whenever any
    // exist so `scope = "compare"` entries cannot inflate `P_max` or diverge behavioral-domain
    // chain keys from `run`/`prune`.
    let (query_poll_floor, query_bound_clock) = if !walk && manifest.has_compare_only_programs() {
        let core: Vec<&ProgramRow> = manifest
            .programs
            .iter()
            .zip(&update.rows)
            .filter(|(program, _)| program.scope.includes_verification())
            .map(|(_, row)| row)
            .collect();
        if core.is_empty() {
            (
                poll_floor(&update.rows),
                update.rows.iter().any(|row| row.clock_stopped),
            )
        } else {
            (
                core.iter().copied().filter_map(baseline_polls).max(),
                core.iter().any(|row| row.clock_stopped),
            )
        }
    } else {
        (
            poll_floor(&update.rows),
            update.rows.iter().any(|row| row.clock_stopped),
        )
    };
    // The floor `QueryFloor` states, and over what it was taken.
    let (query_poll_floor, poll_floor_over) = match floor {
        QueryFloor::Own(over) => (query_poll_floor, over),
        QueryFloor::Corpus(_) => (query_poll_floor.max(left_out_floor), "corpus"),
        QueryFloor::Given(polls) => (Some(polls), "given"),
    };
    let context = Context {
        manifest,
        update: &update,
        cache: &cache,
        store: &store,
        build: cache_build,
        execution,
        verify: options.verify,
        exclusions: &exclusions,
        route,
        reader: runner.end_reader(),
        partial_cap,
        poll_floor: query_poll_floor,
        bound_clock: query_bound_clock,
    };
    // The programs a pattern's obligation may ask (`asked_programs`), the same for every pattern.
    let asked = asked_programs(manifest, &update.rows);
    for entry in &selected_entries {
        let lowered = match &entry.form {
            PatternForm::Single(text) => lowering
                .lower_importing(text, &entry.imports, searcher.definition())
                .map(Lowered::Pattern),
            PatternForm::Chain(steps) => lowering
                .lower_chain_importing(steps, &entry.imports, searcher.definition())
                .map(Lowered::Chain),
        };
        let claimed = entry.programs.is_some();
        let mut described = json!({
            "id": entry.id,
            "note": entry.note,
            "pattern": entry.single(),
            "outcome": if lowered.is_ok() { "valid" } else { INVALID_PATTERN },
            "detail": lowered.as_ref().err(),
            "digest": lowered.as_ref().ok().map(|l| l.asked().digest().to_string()),
            "kore": match &lowered {
                Ok(Lowered::Pattern(lowered)) => Some(lowered.kore()),
                _ => None,
            },
            "asked": if claimed { "claimed" } else { "corpus" },
            "expect": entry.expect.map(PatternExpect::as_str),
            "source": entry.source.as_ref().map(PatternSource::value),
        });
        if let PatternForm::Chain(steps) = &entry.form {
            described["steps"] = chain_steps(
                steps,
                match &lowered {
                    Ok(Lowered::Chain(chain)) => Some(chain),
                    _ => None,
                },
            );
        }
        patterns.push(described);
        let route = match entry.form {
            PatternForm::Single(_) => route,
            PatternForm::Chain(_) => Route::ChainRun,
        };
        kept.push((entry.id.clone(), lowered, route));
    }

    let template = searcher.template();
    let admission = jobs.map(crate::jobs::Admission::new);
    let searcher_pool: Mutex<Vec<Searcher>> = Mutex::new(Vec::new());
    let mut prepared: Vec<Option<PreparedProgram>> = (0..manifest.programs.len())
        .map(|_| None)
        .collect();
    let mut committed: BTreeMap<PathBuf, (Value, Stored)> = BTreeMap::new();

    if walk {
        struct SelectedWalk<'a> {
            claims: Vec<usize>,
            recorded_witness: Option<&'a str>,
            recorded_idx: Option<usize>,
            walk: Vec<usize>,
        }
        let walks: Vec<SelectedWalk<'_>> = selected_entries
            .iter()
            .enumerate()
            .map(|(pat_idx, entry)| {
                let claims = claimed_indices(manifest, entry);
                let recorded_witness = recorded.get(&entry.id).map(String::as_str);
                let recorded_idx = recorded_witness
                    .and_then(|id| manifest.programs.iter().position(|p| p.id == id))
                    .filter(|index| asked.contains(index));
                let walk = if kept[pat_idx].1.is_err() && entry.programs.is_some() {
                    Vec::new()
                } else {
                    walk_order(manifest, &asked, &claims, recorded_witness, options.full)
                };
                SelectedWalk {
                    claims,
                    recorded_witness,
                    recorded_idx,
                    walk,
                }
            })
            .collect();

        // Program-major 2-phase evaluation:
        // - Under `--full`, every valid pattern asks `claims ∪ asked`; group all pairs by program
        //   so each program executes at most once across all patterns.
        // - Without `--full`, Phase 1 evaluates all claims + recorded witnesses grouped by program
        //   (zero overshoot), and Phase 2 sweeps remaining `asked` programs in waves of `W`
        //   programs, discarding any wave overshoot past each pattern's first hit so `rows`,
        //   `counts`, `obligations`, `mismatches`, `pattern_cache`, and `kink.lock` are exact.
        let mut evaluated: BTreeMap<(usize, usize), EvaluatedCell> = BTreeMap::new();
        if options.full {
            let mut by_program: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for (pat_idx, walk_info) in walks.iter().enumerate() {
                if kept[pat_idx].1.is_err() {
                    continue;
                }
                for &program in walk_info.claims.iter().chain(&walk_info.walk) {
                    let pats = by_program.entry(program).or_default();
                    if !pats.contains(&pat_idx) {
                        pats.push(pat_idx);
                    }
                }
            }
            if !by_program.is_empty() {
                let batch = by_program.into_iter().collect::<Vec<_>>();
                evaluated = eval_program_batch(
                    &batch,
                    &context,
                    &mut inputs,
                    &spec,
                    &mut searcher,
                    &kept,
                    &mut prepared,
                    admission.as_ref(),
                    &searcher_pool,
                    &template,
                    progress,
                );
            }
        } else {
            // Phase 1: claims and recorded witnesses (grouped by program).
            let mut phase1: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for (pat_idx, walk_info) in walks.iter().enumerate() {
                if kept[pat_idx].1.is_err() {
                    continue;
                }
                for &program in walk_info.claims.iter().chain(walk_info.recorded_idx.iter()) {
                    let pats = phase1.entry(program).or_default();
                    if !pats.contains(&pat_idx) {
                        pats.push(pat_idx);
                    }
                }
            }
            if !phase1.is_empty() {
                let batch = phase1.into_iter().collect::<Vec<_>>();
                evaluated = eval_program_batch(
                    &batch,
                    &context,
                    &mut inputs,
                    &spec,
                    &mut searcher,
                    &kept,
                    &mut prepared,
                    admission.as_ref(),
                    &searcher_pool,
                    &template,
                    progress,
                );
            }
            // Patterns still open after Phase 1: valid patterns that did not hit on their
            // recorded witness or any claimed program in `asked`.
            let mut open: Vec<usize> = walks
                .iter()
                .enumerate()
                .filter(|(pat_idx, walk_info)| {
                    if kept[*pat_idx].1.is_err() {
                        return false;
                    }
                    let route = kept[*pat_idx].2;
                    let phase1_hit = walk_info
                        .recorded_idx
                        .into_iter()
                        .chain(
                            walk_info
                                .claims
                                .iter()
                                .copied()
                                .filter(|program| asked.contains(program)),
                        )
                        .any(|program| {
                            evaluated
                                .get(&(*pat_idx, program))
                                .is_some_and(|cell| cell_is_hit(cell, &context, &spec, program, route))
                        });
                    !phase1_hit
                })
                .map(|(pat_idx, _)| pat_idx)
                .collect();

            // Phase 2: sweep remaining `asked` programs in corpus order in waves of `W` programs.
            let wave_width = admission
                .as_ref()
                .map_or(1, |admission| admission.jobs().ceiling.get());
            let mut cursor = 0usize;
            while !open.is_empty() && cursor < asked.len() {
                let mut wave: Vec<(usize, Vec<usize>)> = Vec::new();
                while cursor < asked.len() && wave.len() < wave_width {
                    let program = asked[cursor];
                    cursor += 1;
                    let pats = open
                        .iter()
                        .copied()
                        .filter(|&pat_idx| !evaluated.contains_key(&(pat_idx, program)))
                        .collect::<Vec<_>>();
                    if !pats.is_empty() {
                        wave.push((program, pats));
                    }
                }
                if wave.is_empty() {
                    break;
                }
                let mut wave_results = eval_program_batch(
                    &wave,
                    &context,
                    &mut inputs,
                    &spec,
                    &mut searcher,
                    &kept,
                    &mut prepared,
                    admission.as_ref(),
                    &searcher_pool,
                    &template,
                    progress,
                );
                for (program, pats) in &wave {
                    for &pat_idx in pats {
                        if !open.contains(&pat_idx) {
                            continue;
                        }
                        if let Some(cell) = wave_results.remove(&(pat_idx, *program)) {
                            let hit =
                                cell_is_hit(&cell, &context, &spec, *program, kept[pat_idx].2);
                            evaluated.insert((pat_idx, *program), cell);
                            if hit {
                                open.retain(|&p| p != pat_idx);
                            }
                        }
                    }
                }
            }
        }

        // Serial assembly pass in exact `(pattern, claims ++ walk)` order.
        for (pat_idx, (entry, walk_info)) in selected_entries.iter().zip(walks).enumerate() {
            let route = kept[pat_idx].2;
            let mut answered: Vec<(usize, Value)> = Vec::new();
            let mut claimed_rows: Vec<(usize, usize)> = Vec::new();
            for (index, claim) in walk_info
                .claims
                .into_iter()
                .map(|index| (index, true))
                .chain(walk_info.walk.into_iter().map(|index| (index, false)))
            {
                let answer = match answered.iter().find(|(at, _)| *at == index) {
                    Some((_, row)) => row["answer"].clone(),
                    None => {
                        let (row, row_ok) = match &kept[pat_idx].1 {
                            Ok(lowered) => {
                                if let Some(cell) = evaluated.remove(&(pat_idx, index)) {
                                    commit_cell(
                                        &context,
                                        &spec,
                                        index,
                                        &entry.id,
                                        route,
                                        lowered.asked(),
                                        claim,
                                        cell,
                                        &mut mismatches,
                                        &mut accounting,
                                        &mut committed,
                                    )
                                } else {
                                    let program_id = manifest.programs[index].id.as_str();
                                    let mut row = Map::new();
                                    row.insert("pattern".into(), json!(entry.id));
                                    row.insert("program".into(), json!(program_id));
                                    row.insert("claimed".into(), json!(claim));
                                    row.insert("route".into(), json!(route.name()));
                                    ask(
                                        &context,
                                        &mut inputs,
                                        &spec,
                                        &mut searcher,
                                        index,
                                        &entry.id,
                                        lowered.asked(),
                                        row,
                                        claim,
                                        &mut mismatches,
                                        &mut accounting,
                                        Some(&mut committed),
                                    )
                                }
                            }
                            Err(detail) => {
                                let program_id = manifest.programs[index].id.as_str();
                                let mut row = Map::new();
                                row.insert("pattern".into(), json!(entry.id));
                                row.insert("program".into(), json!(program_id));
                                row.insert("claimed".into(), json!(claim));
                                row.insert("route".into(), json!(route.name()));
                                let answer = Answer {
                                    answer: INVALID_PATTERN,
                                    cause: Some(detail.clone()),
                                    witness: None,
                                };
                                let mut row = finish_row(row, &answer, false, None, claim);
                                row["clock_stopped"] = Value::Null;
                                (row, true)
                            }
                        };
                        ok &= row_ok;
                        let mut row = row;
                        row["explain"] = Value::Null;
                        let answer = row["answer"].clone();
                        answered.push((index, row.clone()));
                        if claim {
                            claimed_rows.push((index, rows.len()));
                        }
                        rows.push(row);
                        answer
                    }
                };
                if !claim && !options.full && answer == "hit" {
                    break;
                }
            }
            let mut obligation = obligation(
                manifest,
                entry,
                walk_info.recorded_witness,
                &answered,
                options.full,
                &asked,
            );
            obligation["explain"] = Value::Null;
            if !options.no_explain
                && let Ok(lowered) = &kept[pat_idx].1
            {
                let mut asker = explain::Asker {
                    context: &context,
                    inputs: &mut inputs,
                    spec: &spec,
                    searcher: &mut searcher,
                    mismatches: &mut mismatches,
                    cells: &cells,
                    answers: &mut explained,
                    accounting: &mut explain_accounting,
                };
                for (index, at) in claimed_rows {
                    if rows[at]["claim"] == "does-not-hold" {
                        rows[at]["explain"] = asker.explain(&entry.id, lowered, &[index]);
                    }
                }
                if obligation["status"] == "open" && entry.expect.is_none() {
                    obligation["explain"] = asker.explain(&entry.id, lowered, &asked);
                }
            }
            obligations.push(obligation);
            if then.is_some() {
                for (index, row) in answered {
                    answered_pairs.insert((pat_idx, index), row);
                }
            }
        }
    }
    ok &= mismatches.is_empty();
    let pattern_cache = json!({
        "enabled": refusal.is_none(),
        "reason": refusal,
        "verify": options.verify,
        "from_cache": accounting["from_cache"],
        "records_written": accounting["records_written"],
    });
    let programs = crate::results::data_marked(
        update.rows.iter().map(|row| row.row.clone()).collect(),
        &spec.data,
    );
    let mut document = document(
        &record,
        Some(spec_digest),
        programs,
        patterns,
        rows,
        mismatches,
        pattern_cache,
        runner.baseline_runs(),
    );
    document["spec"]["execution_digest"] = execution.value();
    document["data"] = spec.data.value();
    document["obligations"] = json!(obligations);
    document["full"] = json!(options.full);
    // The floor of every chain run's bound of polls, and over what it was taken.
    document["poll_floor"] = json!(context.poll_floor);
    document["poll_floor_over"] = json!(poll_floor_over);
    document["explanations"] = json!({
        "enabled": !options.no_explain,
        "asked": explain_accounting["asked"],
        "from_cache": explain_accounting["from_cache"],
        "records_written": explain_accounting["records_written"],
    });
    if let Some(then) = then {
        let mut session = Session {
            context: &context,
            inputs: &mut inputs,
            spec: &spec,
            searcher: &mut searcher,
            lowered: &kept,
            answered: answered_pairs,
            mismatches: Vec::new(),
            accounting: &mut accounting,
            refusal: refusal.as_deref(),
            prepared: &mut prepared,
            admission: admission.as_ref(),
            searcher_pool: &searcher_pool,
            template: &template,
            committed: &mut committed,
            staged: BTreeMap::new(),
        };
        then(&document, ok, &mut session);
    }
    drop(searcher_pool);
    if jobs.is_some() {
        crate::heap::release_freed();
    }
    (document, ok)
}

/// A selected pattern lowered: a single pattern or a chain.
enum Lowered {
    Pattern(LoweredPattern),
    Chain(LoweredChain),
}

impl Lowered {
    const fn asked(&self) -> Asked<'_> {
        match self {
            Self::Pattern(lowered) => Asked::Pattern(lowered),
            Self::Chain(chain) => Asked::Chain(chain),
        }
    }
}

/// What one row asks of a program: a single pattern, by the command's route, or a chain, by the
/// chain route.
#[derive(Clone, Copy)]
enum Asked<'a> {
    Pattern(&'a LoweredPattern),
    Chain(&'a LoweredChain),
}

impl Asked<'_> {
    /// The digest that keys its answers and names its records' directory.
    const fn digest(self) -> Sha256Digest {
        match self {
            Self::Pattern(lowered) => lowered.digest,
            Self::Chain(chain) => chain.digest,
        }
    }
}

/// A chain's `steps` in its document entry: each step's text and its `unless`'s (`pattern`,
/// `unless`), and their compiled targets (`kore`, `unless_kore`), null where the chain did not
/// lower (`lowered` is `None`).
fn chain_steps(steps: &[crate::pattern::StepText], lowered: Option<&LoweredChain>) -> Value {
    Value::Array(
        steps
            .iter()
            .enumerate()
            .map(|(index, step)| {
                let at = lowered.and_then(|chain| chain.steps.get(index));
                json!({
                    "pattern": step.pattern,
                    "unless": step.unless,
                    "kore": at.map(|at| at.pattern.kore()),
                    "unless_kore": at
                        .and_then(|at| at.unless.as_ref())
                        .map(|unless| unless.pattern.kore()),
                })
            })
            .collect(),
    )
}

/// The corpus indices of the programs `entry` explicitly claims (`programs`), in `entry.programs`
/// order.
fn claimed_indices(manifest: &FlowManifest, entry: &PatternEntry) -> Vec<usize> {
    entry
        .programs
        .iter()
        .flatten()
        .filter_map(|program_id| manifest.programs.iter().position(|p| &p.id == program_id))
        .collect()
}

/// The canonical witness preference order over `asked`: the recorded witness first (where it
/// names an eligible program of `asked`), then explicitly claimed programs (`claims`) in corpus
/// order, then every remaining program of `asked` in corpus order.
///
/// Both [`walk_order`] (for non-`--full` short-circuiting) and [`obligation`] (for witness
/// selection and `clock_stopped` dependency) use this exact order, so `query` and `query --full`
/// always agree on the witness and `kink.lock`.
fn preference_order(
    manifest: &FlowManifest,
    asked: &[usize],
    claims: &[usize],
    recorded: Option<&str>,
) -> Vec<usize> {
    let first = recorded
        .and_then(|id| manifest.programs.iter().position(|p| p.id == id))
        .filter(|index| asked.contains(index));
    first
        .into_iter()
        .chain(
            asked
                .iter()
                .copied()
                .filter(|index| Some(*index) != first && claims.contains(index)),
        )
        .chain(
            asked
                .iter()
                .copied()
                .filter(|index| Some(*index) != first && !claims.contains(index)),
        )
        .collect()
}

/// The order a pattern's obligation asks the corpus in: without `--full`, [`preference_order`]
/// (recorded witness, then claimed programs in corpus order, then remaining programs in corpus
/// order); under `--full`, every program of `asked` in corpus order. The order decides only what
/// is asked, not the witness ([`obligation`]). A program whose entry states that it must be
/// rejected before it runs, or whose run refutes its own expectation, is never asked
/// ([`asked_programs`]).
fn walk_order(
    manifest: &FlowManifest,
    asked: &[usize],
    claims: &[usize],
    recorded: Option<&str>,
    full: bool,
) -> Vec<usize> {
    if full {
        asked.to_vec()
    } else {
        preference_order(manifest, asked, claims, recorded)
    }
}

/// The programs a pattern can be asked of, by corpus index, in corpus order: every program but
/// those whose entry states that it must be rejected before it runs (`Program::rejected`,
/// PJ-32), which run nothing by their statement, and those whose run refutes their own
/// expectation (`crate::expect::refutes`, by `rows`, the command's program rows in corpus order):
/// a hit by such a run would rest an obligation on behaviour the ruling says is wrong.
fn asked_programs(manifest: &FlowManifest, rows: &[ProgramRow]) -> Vec<usize> {
    (0..manifest.programs.len())
        .filter(|index| manifest.programs[*index].rejected.is_none())
        .filter(|index| {
            rows.get(*index)
                .is_none_or(|row| !crate::expect::refutes(&row.row["expectation"]))
        })
        .collect()
}

/// Whether a clock-stopped row could have hit on a faster host: either its search itself was
/// stopped by the clock, or it is a chain run whose baseline-derived work bound was cut by a
/// baseline timeout. On a non-chain pattern (`search` / `stopped-run`), `clock_stopped ==
/// "baseline"` only arises after exploration already completed with no match, so a faster host can
/// license `no` / `does-not-hold` but never `hit` / `holds`.
fn clock_can_hit(row: &Value) -> bool {
    matches!(row["clock_stopped"].as_str(), Some("search"))
        || (row["clock_stopped"] == "baseline" && row["route"] == "chain-run")
}

/// The obligation of the pattern `entry` (module docs, "The obligation"), from the rows of its
/// programs it asked (`answered`, by corpus index) and its recorded witness `recorded`:
/// `{id, status, witness, recorded_witness, witness_change, hitters, unanswered, expect,
/// expectation, clock_stopped}`.
///
/// - The witness is the first hitter in [`preference_order`]: the recorded witness where it hit,
///   else the first claimed program in corpus order that hit, else the first program in corpus
///   order that hit: a function of the corpus, the pattern's claims and the record, not of what
///   else was asked or in which order, so a query and a `--full` one give the same.
/// - `status`: `hit` with a witness, `open` when every program of the corpus it can ask
///   ([`asked_programs`]) answered a final `no`, else `undecided` (no hit, and some program's answer is `unknown`, an error or
///   `invalid-pattern`).
/// - `hitters`: under `--full`, every program that hit, in corpus order; else null.
/// - `unanswered`: the programs whose answer is neither a hit nor a final `no`, in corpus order.
/// - `witness_change`: null when the witness is the recorded one, else `no-record`,
///   `not-in-corpus`, `clock-stopped` (the clock stopped the recorded witness's search, so
///   whether it still hits is not decided on this host), `no-longer-hits` (it was asked, live or
///   cached, and did not hit) or `not-run` (its search never ran: the pattern is invalid).
/// - `clock_stopped`: the runs the clock stopped that the status and witness depend on
///   (`{program, run}`, `run` `search` or `baseline`, in corpus order): for a hit by the recorded
///   witness none; for another hit each search it stopped of a program strictly ahead of the
///   witness in [`preference_order`] (it could have hit); for `undecided` each run it stopped (a
///   search could have hit, a baseline could have licensed a `no`); for `open` none.
fn obligation(
    manifest: &FlowManifest,
    entry: &PatternEntry,
    recorded: Option<&str>,
    answered: &[(usize, Value)],
    full: bool,
    asked: &[usize],
) -> Value {
    let id_of = |index: usize| manifest.programs[index].id.clone();
    let claims = claimed_indices(manifest, entry);
    // Record per-program verdicts for every explicitly claimed program from the unfiltered
    // answers (before `asked.contains(index)` filtering), sorted deterministically by program id.
    let claim_verdicts = entry.programs.as_ref().map(|_| {
        let mut entries = claims
            .iter()
            .map(|index| {
                let verdict = answered
                    .iter()
                    .find(|(at, _)| at == index)
                    .and_then(|(_, row)| row["claim"].as_str())
                    .unwrap_or("inconclusive");
                (id_of(*index), verdict.to_owned())
            })
            .collect::<Vec<_>>();
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        entries
            .into_iter()
            .map(|(program, verdict)| json!({"program": program, "verdict": verdict}))
            .collect::<Vec<_>>()
    });
    // A claimed program is answered whether or not it counts; only one that counts witnesses.
    let answered = answered
        .iter()
        .filter(|(index, _)| asked.contains(index))
        .cloned()
        .collect::<Vec<_>>();
    let answered = answered.as_slice();
    let mut by_index = answered.iter().collect::<Vec<_>>();
    by_index.sort_by_key(|(index, _)| *index);
    let hit = |row: &Value| row["answer"] == "hit";
    let priority = preference_order(manifest, asked, &claims, recorded);
    let recorded_index = recorded.and_then(|id| manifest.programs.iter().position(|p| p.id == id));
    let recorded_row = recorded_index.and_then(|at| {
        answered
            .iter()
            .find(|(index, _)| *index == at)
            .map(|(_, row)| row)
    });
    let witness_index = priority.iter().copied().find(|at| {
        answered
            .iter()
            .find(|(index, _)| *index == *at)
            .is_some_and(|(_, row)| hit(row))
    });
    let witness = witness_index.map(id_of);
    let every_no =
        by_index.len() == asked.len() && by_index.iter().all(|(_, row)| row["answer"] == "no");
    let status = if witness.is_some() {
        "hit"
    } else if every_no {
        "open"
    } else {
        "undecided"
    };
    let change = match recorded {
        _ if witness.as_deref() == recorded => None,
        None => Some("no-record"),
        Some(_) => Some(match recorded_row {
            None if recorded_index.is_none() => "not-in-corpus",
            None => "not-run",
            Some(row) if clock_can_hit(row) => "clock-stopped",
            Some(row) if row["answer"] == INVALID_PATTERN => "not-run",
            Some(_) => "no-longer-hits",
        }),
    };
    let stop = |(index, row): &&(usize, Value)| {
        row["clock_stopped"]
            .as_str()
            .map(|run| json!({"program": id_of(*index), "run": run}))
    };
    let clock_stopped: Vec<Value> = match (status, witness_index) {
        ("hit", Some(at)) if Some(at) == recorded_index => Vec::new(),
        ("hit", Some(at)) => {
            let ahead = priority
                .iter()
                .take_while(|&&index| index != at)
                .copied()
                .collect::<Vec<_>>();
            by_index
                .iter()
                .filter(|(index, row)| clock_can_hit(row) && ahead.contains(index))
                .filter_map(stop)
                .collect()
        }
        ("undecided", _) => by_index.iter().filter_map(stop).collect(),
        _ => Vec::new(),
    };
    let unanswered = by_index
        .iter()
        .filter(|(_, row)| !hit(row) && row["answer"] != "no")
        .map(|(index, _)| id_of(*index))
        .collect::<Vec<_>>();
    let hitters = full.then(|| {
        by_index
            .iter()
            .filter(|(_, row)| hit(row))
            .map(|(index, _)| id_of(*index))
            .collect::<Vec<_>>()
    });
    let mut obligation = json!({
        "id": entry.id,
        "status": status,
        "witness": witness,
        "recorded_witness": recorded,
        "witness_change": change,
        "hitters": hitters,
        "unanswered": unanswered,
        "expect": entry.expect.map(PatternExpect::as_str),
        "expectation": null,
        "clock_stopped": clock_stopped,
    });
    if let Some(claims) = claim_verdicts {
        obligation["claims"] = Value::Array(claims);
    }
    obligation["expectation"] = pattern_expectation(&obligation);
    obligation
}

/// What a `--full` query's `obligation` (one of the document's `obligations`) states of each
/// program ([`crate::prune`]): its dischargers are `hitters`, every program whose answer is a hit;
/// its unknown cells `unanswered`, every program whose answer is neither a hit nor a final `no`.
/// A pattern with `expect = "no"` states no existential: it claims that no program hits, which
/// removing a program can only keep true, so it is no obligation, and its hitters refute the
/// claim, a finding each of them is evidence of. Without `--full` (`hitters` null) the
/// obligation names only its witness, whose program stays its one decided discharger.
#[must_use]
pub fn hit_cells(obligation: &Value) -> crate::prune::Reading {
    use crate::prune::{Cells, Reading};
    let strings = |value: &Value| {
        value
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let hitters = if obligation["hitters"].is_array() {
        strings(&obligation["hitters"])
    } else {
        obligation["witness"]
            .as_str()
            .map(str::to_owned)
            .into_iter()
            .collect()
    };
    if obligation["expect"] == PatternExpect::No.as_str() {
        return if hitters.is_empty() {
            Reading::None
        } else {
            Reading::Refuted(hitters)
        };
    }
    Reading::Obligation(Cells {
        dischargers: hitters,
        unknown: strings(&obligation["unanswered"]),
        unnamed: false,
    })
}

/// The `expectation` of an obligation whose pattern states `expect` (the obligation's own
/// `expect`): `{verdict, detail}`, null for a pattern without one. `expect = "no"` claims that
/// no program of the corpus reaches a state matching the pattern: it is `met` when every program
/// answered a final `no` (`open`), `unmet` on a hit, a finding, and `inconclusive` otherwise
/// (`undecided`: some program's answer is not final).
#[must_use]
pub fn pattern_expectation(obligation: &Value) -> Value {
    if obligation["expect"] != PatternExpect::No.as_str() {
        return Value::Null;
    }
    let names = |key: &str| {
        obligation[key]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    };
    match obligation["status"].as_str() {
        Some("open") => json!({
            "verdict": "holds",
            "detail": "expected no: every program of the corpus answered a final no",
        }),
        Some("hit") => json!({
            "verdict": "does-not-hold",
            "detail": format!(
                "expected no, but {}'s run reaches a state that matches the pattern",
                obligation["witness"].as_str().unwrap_or("a program")
            ),
        }),
        _ => json!({
            "verdict": "inconclusive",
            "detail": format!(
                "expected no: no program hits, but {} answered no final no",
                names("unanswered")
            ),
        }),
    }
}

/// `document` with each obligation the clock leaves undecided given its recorded value from
/// `lock` (`crate::clock`'s rule, applied to `query`), with the stopped runs and the kept
/// entries. An obligation whose `clock_stopped` is not empty keeps its recorded `{status,
/// witness}`, unless the lock records nothing for it, the recorded status is not one a query
/// gives, the recorded witness is no program of the corpus, or the query found a hit where the
/// lock records none: each is a fact the run decided that the recorded entry contradicts, and
/// the query's own value is written.
#[must_use]
pub fn keep(lock: &Lock, document: &Value) -> Kept {
    let mut kept = Kept {
        document: document.clone(),
        stopped: Vec::new(),
        kept: Vec::new(),
        failed: Vec::new(),
    };
    let programs = document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|row| row["id"].as_str())
        .collect::<Vec<_>>();
    let mut claim_stops = std::collections::BTreeMap::<(String, String), (String, bool)>::new();
    for row in document["rows"].as_array().into_iter().flatten() {
        if row["claimed"] == true
            && let (Some(pattern), Some(program), Some(run)) = (
                row["pattern"].as_str(),
                row["program"].as_str(),
                row["clock_stopped"].as_str(),
            )
        {
            let can_hit = clock_can_hit(row);
            claim_stops.insert(
                (pattern.to_owned(), program.to_owned()),
                (run.to_owned(), can_hit),
            );
        }
    }
    let Some(obligations) = kept
        .document
        .pointer_mut("/obligations")
        .and_then(Value::as_array_mut)
    else {
        return kept;
    };
    for obligation in obligations {
        let id = obligation["id"].as_str().unwrap_or_default().to_owned();
        let stops = obligation["clock_stopped"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        for stop in &stops {
            kept.stopped
                .push(json!({"pattern": id, "program": stop["program"], "run": stop["run"]}));
        }
        let record = lock.rows.iter().find(|row| row.id == id);
        if !stops.is_empty()
            && let Some(record) = record
        {
            let status = record.status.as_deref().unwrap_or_default();
            let keepable = matches!(status, "hit" | "open" | "undecided")
                && (status == "hit")
                    == record
                        .witness
                        .as_deref()
                        .is_some_and(|witness| programs.contains(&witness));
            if keepable
                && !(obligation["status"] == "hit" && status != "hit")
                && !(status == "hit"
                    && matches!(
                        obligation["witness_change"].as_str(),
                        Some("no-longer-hits" | "not-run" | "not-in-corpus")
                    ))
            {
                let before = json!({"status": record.status, "witness": record.witness});
                let now = json!({"status": obligation["status"], "witness": obligation["witness"]});
                if now != before {
                    kept.kept
                        .push(json!({"pattern": id, "recorded": before, "now": now}));
                }
                obligation["status"] = json!(record.status);
                obligation["witness"] = json!(record.witness);
            }
        }
        // Keep recorded per-program claim verdicts individually when the clock stopped a claimed
        // program's search or baseline, even if an earlier program already witnessed the pattern.
        if let Some(claims) = obligation
            .get_mut("claims")
            .and_then(Value::as_array_mut)
        {
            for claim in claims {
                let Some(program) = claim["program"].as_str().map(str::to_owned) else {
                    continue;
                };
                let Some((run, can_hit)) = claim_stops.get(&(id.clone(), program.clone())) else {
                    continue;
                };
                let stop = json!({"pattern": id, "program": program, "run": run});
                if !kept.stopped.contains(&stop) {
                    kept.stopped.push(stop);
                }
                let Some(recorded) = record
                    .and_then(|row| row.claims.as_deref())
                    .and_then(|claims| claims.iter().find(|entry| entry.program == program))
                    .map(|entry| entry.verdict.as_str())
                else {
                    continue;
                };
                if claim["verdict"] == "inconclusive"
                    && matches!(recorded, "holds" | "does-not-hold" | "inconclusive")
                    && (*can_hit || recorded != "holds")
                {
                    if recorded != "inconclusive" {
                        kept.kept.push(json!({
                            "pattern": id,
                            "program": program,
                            "recorded": recorded,
                            "now": "inconclusive",
                        }));
                    }
                    claim["verdict"] = json!(recorded);
                }
            }
        }
    }
    kept
}

/// One line per run the clock stopped that a query's lock entry depends on, and per entry the
/// lock kept unverified ([`keep`]), as `kink-flow` prints them on stderr.
#[must_use]
pub fn clock_lines(document: &Value) -> Vec<String> {
    let lock = &document["lock"];
    let path = lock["path"].as_str().unwrap_or(crate::lock::LOCK_FILE);
    let text = |value: &Value| value.as_str().unwrap_or("?").to_owned();
    let mut lines = Vec::new();
    for stop in lock["clock_stopped"].as_array().into_iter().flatten() {
        let run = if stop["run"] == "baseline" {
            "baseline run"
        } else {
            "search"
        };
        lines.push(format!(
            "{path}: {}: the clock (budget.time_ms) stopped the {run} of {}: its entry is not \
             decided on this host",
            text(&stop["pattern"]),
            text(&stop["program"])
        ));
    }
    let side = |value: &Value| match value["witness"].as_str() {
        Some(witness) => format!("{} (witness {witness})", text(&value["status"])),
        None => text(&value["status"]),
    };
    for entry in lock["kept"].as_array().into_iter().flatten() {
        if let Some(program) = entry["program"].as_str() {
            lines.push(format!(
                "{path}: {}: claim {program}: kept {} unverified: this host gives {}",
                text(&entry["pattern"]),
                text(&entry["recorded"]),
                text(&entry["now"])
            ));
        } else {
            lines.push(format!(
                "{path}: {}: kept {} unverified: this host gives {}",
                text(&entry["pattern"]),
                side(&entry["recorded"]),
                side(&entry["now"])
            ));
        }
    }
    lines
}

struct Context<'a> {
    manifest: &'a FlowManifest,
    update: &'a ResultsUpdate,
    cache: &'a Path,
    store: &'a Store,
    /// kink's build when the cache is on.
    build: Option<Sha256Digest>,
    /// The execution digest, which keys the answers.
    execution: ExecutionDigest,
    verify: bool,
    /// The definition exclusions of the searcher's load.
    exclusions: &'a kink_native::exclusion::DefinitionExclusions,
    /// How every (pattern, program) of the command is asked.
    route: Route,
    /// The printer of a hit's witness ([`rendered`]).
    reader: &'a EndReader,
    /// The cap of partial occurrences per path every chain run keeps.
    partial_cap: usize,
    /// `P_max`, the largest baseline polls of the corpus's comparable programs, the floor of
    /// every chain run's work budget ([`ChainWork`]); `None` when no program counted any.
    poll_floor: Option<u64>,
    /// Whether the clock stopped a baseline run of this command: a faster host could give that
    /// program polls, which could change `P_max` and its own bound, so an answer a chain run's
    /// work budget decided rests on the clock ([`chain_clock`]).
    bound_clock: bool,
}

/// The polls of a program's baseline run (`P`, `ProgramResult::polls`) as the command judges it:
/// its live run under `--verify`, else its record.
fn baseline_polls(row: &ProgramRow) -> Option<u64> {
    row.live
        .as_ref()
        .or(row.record.as_ref())
        .filter(|record| crate::results::ResultClass::can_kill(&record["class"]))
        .and_then(|record| record["polls"].as_u64())
}

/// `P_max` of `rows`: the largest baseline polls of the corpus's comparable programs, `None`
/// when none counted any (as the campaign's floor of a mutant's bound, `search`).
fn poll_floor(rows: &[ProgramRow]) -> Option<u64> {
    rows.iter().filter_map(baseline_polls).max()
}

/// The `clock_stopped` of an answer a chain run's work budget decided (`unknown`, a run its
/// bound of polls cut or no bound at all): `baseline` when the clock stopped a baseline run of
/// the command, whose polls a faster host could count and so give another bound; else null.
fn chain_clock(context: &Context<'_>) -> Value {
    if context.bound_clock {
        json!("baseline")
    } else {
        Value::Null
    }
}

/// Prepared inputs and baseline metadata for one program, built once on the calling thread and
/// shared read-only across `--jobs` workers.
struct PreparedTest {
    digest: Sha256Digest,
    test: kink_campaign::TestCase,
    state_exclusion: Option<Exclusion>,
    baseline_run: Option<String>,
    work: Option<ChainWork>,
}

/// Cached preparation state for one corpus program.
enum PreparedProgram {
    NotAdmitted(String),
    Ready(PreparedTest),
}

/// Raw evaluation result for one `(pattern, program)` cell, before committing into rows,
/// `accounting`, `mismatches`, and on-disk pattern cache records.
enum EvaluatedCell {
    NotAdmitted(String),
    Cached {
        stored: Stored,
        state_exclusion: Option<Exclusion>,
    },
    NoWorkBound {
        state_exclusion: Option<Exclusion>,
    },
    Live {
        eval: PatternEval,
        stored: Option<Stored>,
        keyed: Option<(Value, PathBuf)>,
        baseline_run: Option<String>,
        default_state_exclusion: Option<Exclusion>,
    },
}

/// Worker-owned [`Searcher`] checked out from a shared pool and returned on drop unless the
/// job hit a hazard that may have tainted the backend.
struct PooledSearcher<'a> {
    pool: &'a Mutex<Vec<Searcher>>,
    searcher: Option<Searcher>,
}

impl<'a> PooledSearcher<'a> {
    fn checkout(
        pool: &'a Mutex<Vec<Searcher>>,
        template: &SearcherTemplate,
        spec: &crate::admit::AdmittedSpec,
        main_module: &str,
    ) -> Result<Self, String> {
        let existing = pool
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop();
        let searcher = match existing {
            Some(searcher) => searcher,
            None => template.build(spec, main_module)?,
        };
        Ok(Self {
            pool,
            searcher: Some(searcher),
        })
    }

    fn get_mut(&mut self) -> &mut Searcher {
        self.searcher
            .as_mut()
            .expect("pooled searcher is present while checked out")
    }

    fn discard(&mut self) {
        self.searcher = None;
    }
}

impl Drop for PooledSearcher<'_> {
    fn drop(&mut self) {
        if !std::thread::panicking()
            && let Some(searcher) = self.searcher.take()
        {
            self.pool
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(searcher);
        }
    }
}

/// Lazily prepares `prepared[index]` on the calling thread.
fn ensure_prepared(
    index: usize,
    context: &Context<'_>,
    inputs: &mut crate::admit::InputSession<'_>,
    searcher: &Searcher,
    prepared: &mut [Option<PreparedProgram>],
) {
    if prepared[index].is_some() {
        return;
    }
    let program = &context.manifest.programs[index];
    let result = &context.update.rows[index];
    let (Some(digest), Some(case)) = (result.digest, result.inputs.as_ref()) else {
        let cause = result.row["cause"]
            .as_str()
            .unwrap_or("its inputs cannot be read")
            .to_owned();
        prepared[index] = Some(PreparedProgram::NotAdmitted(cause));
        return;
    };
    let test = match &result.test {
        Some(test) => test.clone(),
        None => match inputs.test_case(program, case) {
            Ok(test) => test,
            Err(refusal) => {
                prepared[index] = Some(PreparedProgram::NotAdmitted(format!(
                    "{}/{}: {}",
                    refusal.stage, refusal.reason, refusal.detail
                )));
                return;
            }
        },
    };
    let state_exclusion = searcher.state_exclusion(&test.initial_state);
    let baseline_run = result
        .record
        .as_ref()
        .and_then(|record| record["run_sha256"].as_str())
        .map(str::to_owned);
    let work = ChainWork::derived(
        context.manifest.budget,
        baseline_polls(result),
        context.poll_floor,
    );
    prepared[index] = Some(PreparedProgram::Ready(PreparedTest {
        digest,
        test,
        state_exclusion,
        baseline_run,
        work,
    }));
}

fn facts_for_program<'a>(
    context: &'a Context<'_>,
    spec: &crate::admit::AdmittedSpec,
    index: usize,
    state: Option<Exclusion>,
    route: Route,
) -> Facts<'a> {
    let result = &context.update.rows[index];
    let baseline = result.live.as_ref().or(result.record.as_ref());
    Facts {
        exclusions: context.exclusions,
        state,
        baseline_class: baseline.and_then(|record| record["class"].as_str()),
        baseline_cause: baseline.map_or_else(
            || result.row["cause"].as_str(),
            |record| record["cause"].as_str(),
        ),
        profile: SolverProfile::BUILD,
        no_data: crate::pattern::no_data(&spec.data),
        route,
    }
}

fn cell_is_hit(
    cell: &EvaluatedCell,
    context: &Context<'_>,
    spec: &crate::admit::AdmittedSpec,
    program: usize,
    route: Route,
) -> bool {
    match cell {
        EvaluatedCell::NotAdmitted(_) | EvaluatedCell::NoWorkBound { .. } => false,
        EvaluatedCell::Cached {
            stored,
            state_exclusion,
        } => {
            let facts = facts_for_program(context, spec, program, *state_exclusion, route);
            judge(&stored.outcome(), &facts).answer == "hit"
        }
        EvaluatedCell::Live {
            eval,
            default_state_exclusion,
            ..
        } => {
            let state = match route {
                Route::Search => *default_state_exclusion,
                Route::StoppedRun | Route::ChainRun => eval.state_exclusion,
            };
            let facts = facts_for_program(context, spec, program, state, route);
            judge(&eval.outcome, &facts).answer == "hit"
        }
    }
}

/// Evaluates a batch of `(program, patterns)` pairs:
/// 1. Prepares program inputs and checks pattern cache records on the calling thread.
/// 2. Groups all uncached `Single` patterns per program into one multi-pattern job
///    (`search_many` / `run_stopped_many`), keeping `Chain` patterns as individual jobs.
/// 3. Executes jobs in parallel across `--jobs` workers (reusing per-worker [`Searcher`]s via
///    `searcher_pool`), or on the calling thread when serial / single-job.
/// 4. Re-runs any worker item flagged `retry_individually` on the calling thread after the pool
///    drains.
///
/// Writes NO cache records and mutates NO `accounting` or `mismatches`: callers commit accepted
/// cells in deterministic order via [`commit_cell`].
#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn eval_program_batch(
    batch: &[(usize, Vec<usize>)],
    context: &Context<'_>,
    inputs: &mut crate::admit::InputSession<'_>,
    spec: &crate::admit::AdmittedSpec,
    searcher: &mut Searcher,
    lowered: &[(String, Result<Lowered, String>, Route)],
    prepared: &mut [Option<PreparedProgram>],
    admission: Option<&crate::jobs::Admission>,
    searcher_pool: &Mutex<Vec<Searcher>>,
    template: &SearcherTemplate,
    progress: Sink<'_>,
) -> BTreeMap<(usize, usize), EvaluatedCell> {
    enum LiveJob {
        Singles {
            program: usize,
            patterns: Vec<usize>,
        },
        Chain {
            program: usize,
            pattern: usize,
            work: ChainWork,
        },
    }
    struct LiveMeta {
        stored: Option<Stored>,
        keyed: Option<(Value, PathBuf)>,
        baseline_run: Option<String>,
        default_state_exclusion: Option<Exclusion>,
    }

    let mut out = BTreeMap::new();
    let mut live_jobs: Vec<LiveJob> = Vec::new();
    let mut live_meta: BTreeMap<(usize, usize), LiveMeta> = BTreeMap::new();

    for (program, patterns) in batch {
        ensure_prepared(*program, context, inputs, searcher, prepared);
        let prep = prepared[*program]
            .as_ref()
            .expect("ensure_prepared populated slot");
        let PreparedProgram::Ready(prep) = prep else {
            let PreparedProgram::NotAdmitted(cause) = prep else {
                unreachable!()
            };
            for &pattern in patterns {
                out.insert((pattern, *program), EvaluatedCell::NotAdmitted(cause.clone()));
            }
            continue;
        };
        let program_entry = &context.manifest.programs[*program];
        let result = &context.update.rows[*program];
        let mut live_singles = Vec::new();
        for &pattern in patterns {
            let Ok(pat_lowered) = &lowered[pattern].1 else {
                continue;
            };
            let asked = pat_lowered.asked();
            let keyed = context.build.map(|build| {
                let budget = context.manifest.budget;
                let key = match (asked, context.route) {
                    (Asked::Pattern(lp), Route::Search) => answer_key(
                        build,
                        context.execution,
                        prep.digest,
                        lp.digest,
                        budget,
                        None,
                    ),
                    (Asked::Pattern(lp), _) => answer_key(
                        build,
                        context.execution,
                        prep.digest,
                        lp.digest,
                        budget,
                        context.manifest.program_stop(program_entry),
                    ),
                    (Asked::Chain(chain), _) => chain_answer_key(
                        build,
                        context.execution,
                        prep.digest,
                        chain.digest,
                        budget,
                        context.manifest.program_stop(program_entry),
                        context.partial_cap,
                        prep.work,
                    ),
                };
                (
                    key,
                    answer_path(
                        context.cache,
                        context.execution.digest,
                        asked.digest(),
                        prep.digest,
                    ),
                )
            });
            let stored = keyed
                .as_ref()
                .and_then(|(key, path)| read_record(path, key))
                .filter(|stored| {
                    stored.answer != "no"
                        || (result.class() == Some("comparable")
                            && stored.baseline_run_sha256.as_str()
                                == prep.baseline_run.as_deref())
                });
            if !context.verify
                && let Some(stored) = stored
            {
                out.insert(
                    (pattern, *program),
                    EvaluatedCell::Cached {
                        stored,
                        state_exclusion: prep.state_exclusion,
                    },
                );
                continue;
            }
            match asked {
                Asked::Pattern(_) => {
                    live_singles.push(pattern);
                    live_meta.insert(
                        (pattern, *program),
                        LiveMeta {
                            stored,
                            keyed,
                            baseline_run: prep.baseline_run.clone(),
                            default_state_exclusion: prep.state_exclusion,
                        },
                    );
                }
                Asked::Chain(_) => {
                    if let Some(work) = prep.work {
                        live_jobs.push(LiveJob::Chain {
                            program: *program,
                            pattern,
                            work,
                        });
                        live_meta.insert(
                            (pattern, *program),
                            LiveMeta {
                                stored,
                                keyed,
                                baseline_run: prep.baseline_run.clone(),
                                default_state_exclusion: prep.state_exclusion,
                            },
                        );
                    } else {
                        out.insert(
                            (pattern, *program),
                            EvaluatedCell::NoWorkBound {
                                state_exclusion: prep.state_exclusion,
                            },
                        );
                    }
                }
            }
        }
        if !live_singles.is_empty() {
            live_jobs.push(LiveJob::Singles {
                program: *program,
                patterns: live_singles,
            });
        }
    }

    if live_jobs.is_empty() {
        return out;
    }

    let total_jobs = live_jobs.len();
    let report_step = (total_jobs / 20).max(1);
    let stop = context.manifest.campaign_stop();
    let route = context.route;
    let partial_cap = context.partial_cap;
    let exclusions = context.exclusions;
    let main_module = context.manifest.spec.main_module.as_str();
    let prepared_slice: &[Option<PreparedProgram>] = prepared;

    let run_one = |job: LiveJob, active_searcher: &mut Searcher, on_worker: bool| -> Vec<(usize, usize, PatternEval)> {
        match job {
            LiveJob::Singles { program, patterns } => {
                let PreparedProgram::Ready(prep) =
                    prepared_slice[program].as_ref().expect("prepared")
                else {
                    unreachable!("live jobs are only created for Ready programs")
                };
                let targets = patterns
                    .iter()
                    .map(|&pat| match &lowered[pat].1 {
                        Ok(Lowered::Pattern(lp)) => lp,
                        _ => unreachable!("singles job only contains Lowered::Pattern"),
                    })
                    .collect::<Vec<_>>();
                let evals = match route {
                    Route::Search => {
                        active_searcher.search_many(prep.test.start(), &targets, on_worker)
                    }
                    Route::StoppedRun | Route::ChainRun => active_searcher.run_stopped_many(
                        stop,
                        &prep.test.id,
                        prep.test.start(),
                        &targets,
                        exclusions,
                        on_worker,
                    ),
                };
                patterns
                    .into_iter()
                    .zip(evals)
                    .map(|(pat, eval)| (pat, program, eval))
                    .collect()
            }
            LiveJob::Chain {
                program,
                pattern,
                work,
            } => {
                let PreparedProgram::Ready(prep) =
                    prepared_slice[program].as_ref().expect("prepared")
                else {
                    unreachable!("live jobs are only created for Ready programs")
                };
                let Ok(Lowered::Chain(chain)) = &lowered[pattern].1 else {
                    unreachable!("chain job only contains Lowered::Chain")
                };
                let eval = active_searcher.run_chain_checked(
                    stop,
                    &prep.test.id,
                    prep.test.start(),
                    chain,
                    partial_cap,
                    work,
                    exclusions,
                    on_worker,
                );
                vec![(pattern, program, eval)]
            }
        }
    };

    let job_results: Vec<Vec<(usize, usize, PatternEval)>> =
        if let Some(admission) = admission
            && total_jobs > 1
        {
            let finished = AtomicUsize::new(0);
            let work = |job: LiveJob| -> Vec<(usize, usize, PatternEval)> {
                let items = match PooledSearcher::checkout(searcher_pool, template, spec, main_module) {
                    Ok(mut pooled) => {
                        let items = run_one(job, pooled.get_mut(), true);
                        if items.iter().any(|(_, _, eval)| eval.retry_individually) {
                            pooled.discard();
                        }
                        items
                    }
                    Err(error) => match job {
                        LiveJob::Singles { program, patterns } => patterns
                            .into_iter()
                            .map(|pat| {
                                (
                                    pat,
                                    program,
                                    PatternEval {
                                        outcome: SearchOutcome::Failed(error.clone()),
                                        state_exclusion: None,
                                        wall_ms: 0,
                                        retry_individually: true,
                                    },
                                )
                            })
                            .collect(),
                        LiveJob::Chain {
                            program, pattern, ..
                        } => vec![(
                            pattern,
                            program,
                            PatternEval {
                                outcome: SearchOutcome::Failed(error),
                                state_exclusion: None,
                                wall_ms: 0,
                                retry_individually: true,
                            },
                        )],
                    },
                };
                let done = finished.fetch_add(1, Ordering::Relaxed) + 1;
                if done == total_jobs || done.is_multiple_of(report_step) {
                    say(
                        progress,
                        Line::QueryProgress {
                            done,
                            total: total_jobs,
                        },
                    );
                }
                items
            };
            crate::jobs::run_admitted(admission, live_jobs, &work)
        } else {
            live_jobs
                .into_iter()
                .enumerate()
                .map(|(idx, job)| {
                    let items = run_one(job, searcher, false);
                    let done = idx + 1;
                    if done == total_jobs || done.is_multiple_of(report_step) {
                        say(
                            progress,
                            Line::QueryProgress {
                                done,
                                total: total_jobs,
                            },
                        );
                    }
                    items
                })
                .collect()
        };

    // Re-run any worker items outside the concurrency determinism promise individually on the
    // calling thread after the pool drains.
    for items in job_results {
        for (pattern, program, mut eval) in items {
            if eval.retry_individually {
                let PreparedProgram::Ready(prep) =
                    prepared_slice[program].as_ref().expect("prepared")
                else {
                    unreachable!()
                };
                eval = match (&lowered[pattern].1, route) {
                    (Ok(Lowered::Pattern(lp)), Route::Search) => {
                        let (outcome, wall_ms) = searcher.search(prep.test.start(), lp);
                        PatternEval {
                            outcome,
                            state_exclusion: None,
                            wall_ms,
                            retry_individually: false,
                        }
                    }
                    (Ok(Lowered::Pattern(lp)), _) => {
                        let (outcome, state_exclusion, wall_ms) = searcher.run_stopped(
                            stop,
                            &prep.test.id,
                            prep.test.start(),
                            lp,
                            exclusions,
                        );
                        PatternEval {
                            outcome,
                            state_exclusion,
                            wall_ms,
                            retry_individually: false,
                        }
                    }
                    (Ok(Lowered::Chain(chain)), _) => {
                        let work = prep.work.expect("chain job has work bound");
                        let (outcome, state_exclusion, wall_ms) = searcher.run_chain(
                            stop,
                            &prep.test.id,
                            prep.test.start(),
                            chain,
                            partial_cap,
                            work,
                            exclusions,
                        );
                        PatternEval {
                            outcome,
                            state_exclusion,
                            wall_ms,
                            retry_individually: false,
                        }
                    }
                    (Err(_), _) => unreachable!("live jobs only contain valid patterns"),
                };
            }
            if let Some(meta) = live_meta.remove(&(pattern, program)) {
                out.insert(
                    (pattern, program),
                    EvaluatedCell::Live {
                        eval,
                        stored: meta.stored,
                        keyed: meta.keyed,
                        baseline_run: meta.baseline_run,
                        default_state_exclusion: meta.default_state_exclusion,
                    },
                );
            }
        }
    }

    out
}

/// Commits one [`EvaluatedCell`] on the calling thread: judges the outcome, records `--verify`
/// mismatches, writes its cache record (tracking in-command writes in `committed` so duplicate
/// `(pattern_digest, program_digest)` cells with the same key match serial `ask_facts` cache and
/// accounting semantics), updates `accounting`, and prints its witness for the reader
/// ([`rendered`]).
#[allow(clippy::too_many_arguments)]
fn commit_cell(
    context: &Context<'_>,
    spec: &crate::admit::AdmittedSpec,
    index: usize,
    pattern_id: &str,
    route: Route,
    asked: Asked<'_>,
    claimed: bool,
    cell: EvaluatedCell,
    mismatches: &mut Vec<Value>,
    accounting: &mut Value,
    committed: &mut BTreeMap<PathBuf, (Value, Stored)>,
) -> (Value, bool) {
    let program = &context.manifest.programs[index];
    let result = &context.update.rows[index];
    let mut row = Map::new();
    row.insert("pattern".into(), json!(pattern_id));
    row.insert("program".into(), json!(program.id));
    row.insert("claimed".into(), json!(claimed));
    row.insert("route".into(), json!(route.name()));

    let (row, ok) = match cell {
        EvaluatedCell::NotAdmitted(cause) => {
            let answer = Answer::error(format!("the program is not admitted: {cause}"));
            (
                unstopped(finish_row(row, &answer, false, None, claimed)),
                false,
            )
        }
        EvaluatedCell::Cached {
            stored,
            state_exclusion,
        } => {
            let facts = facts_for_program(context, spec, index, state_exclusion, route);
            let outcome = stored.outcome();
            let answer = judge(&outcome, &facts);
            accounting["from_cache"] =
                json!(accounting["from_cache"].as_u64().unwrap_or(0) + 1);
            let mut row = finish_row(row, &answer, true, None, claimed);
            row["clock_stopped"] = match outcome {
                SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(&cause) => {
                    chain_clock(context)
                }
                _ => Value::Null,
            };
            (row, true)
        }
        EvaluatedCell::NoWorkBound { state_exclusion } => {
            let facts = facts_for_program(context, spec, index, state_exclusion, route);
            let outcome = SearchOutcome::Incomplete(format!(
                "no program of the corpus has a comparable baseline run, so no baseline counted \
                 the polls from which a chain run's work budget is derived (max(work_factor × P, \
                 P_max), [budget] work_factor), and the chain is not run, since a run bounded by \
                 time_ms alone answers what the host allows ({NO_WORK_BOUND})"
            ));
            let answer = judge(&outcome, &facts);
            let mut row = finish_row(row, &answer, false, None, claimed);
            row["clock_stopped"] = chain_clock(context);
            (row, answer.answer != "error")
        }
        EvaluatedCell::Live {
            eval,
            stored,
            keyed,
            baseline_run,
            default_state_exclusion,
        } => {
            // If an earlier cell in this command already wrote a record at `path` under the
            // exact same `key` (e.g., two patterns with identical KORE on the same program),
            // serve it as a cache hit just like serial `ask_facts` would after reading disk.
            if !context.verify
                && let Some((key, path)) = &keyed
                && let Some((prev_key, prev_stored)) = committed.get(path)
                && prev_key == key
                && (prev_stored.answer != "no"
                    || (result.class() == Some("comparable")
                        && prev_stored.baseline_run_sha256.as_str() == baseline_run.as_deref()))
            {
                let facts =
                    facts_for_program(context, spec, index, default_state_exclusion, route);
                let outcome = prev_stored.outcome();
                let answer = judge(&outcome, &facts);
                accounting["from_cache"] =
                    json!(accounting["from_cache"].as_u64().unwrap_or(0) + 1);
                let mut row = finish_row(row, &answer, true, None, claimed);
                row["clock_stopped"] = match outcome {
                    SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(&cause) => {
                        chain_clock(context)
                    }
                    _ => Value::Null,
                };
                return (rendered(row, asked, context.reader), true);
            }
            let state = match route {
                Route::Search => default_state_exclusion,
                Route::StoppedRun | Route::ChainRun => eval.state_exclusion,
            };
            let facts = facts_for_program(context, spec, index, state, route);
            let answer = judge(&eval.outcome, &facts);
            let mut ok = answer.answer != "error";
            let clock = if answer.answer != "unknown" {
                None
            } else if matches!(&eval.outcome, SearchOutcome::ClockStopped(cause) if answer.cause.as_ref() == Some(cause))
            {
                Some("search")
            } else if matches!(&eval.outcome, SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(cause))
            {
                context.bound_clock.then_some("baseline")
            } else if matches!(eval.outcome, SearchOutcome::Complete { .. })
                && result.clock_stopped
                && judge(
                    &eval.outcome,
                    &Facts {
                        baseline_class: Some("comparable"),
                        ..facts.clone()
                    },
                )
                .answer
                    == "no"
            {
                Some("baseline")
            } else {
                None
            };
            let mut row = finish_row(row, &answer, false, Some(eval.wall_ms), claimed);
            row["clock_stopped"] = json!(clock);
            if context.verify {
                if let (Some(stored), Some((_, path))) = (&stored, &keyed)
                    && (stored.answer != answer.answer
                        || (stored.answer == "hit"
                            && !same_witness(answer.witness.as_ref(), &stored.witness)))
                {
                    let relative = path
                        .strip_prefix(context.cache)
                        .unwrap_or(path)
                        .to_string_lossy()
                        .into_owned();
                    mismatches.push(json!({
                        "pattern": pattern_id,
                        "program": program.id,
                        "record": relative,
                        "cached": {"answer": stored.answer, "witness": stored.witness},
                        "live": {"answer": answer.answer, "cause": answer.cause, "witness": answer.witness},
                    }));
                    row["verify"] = json!("mismatch");
                } else if stored.is_some() {
                    row["verify"] = json!("match");
                }
                (row, ok)
            } else {
                let cut = matches!(&eval.outcome, SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(cause));
                if let Some((key, path)) = &keyed
                    && (matches!(answer.answer, "hit" | "no") || cut)
                {
                    let witness = answer.witness.clone().unwrap_or(Value::Null);
                    let baseline = if answer.answer == "no" {
                        json!(baseline_run)
                    } else {
                        Value::Null
                    };
                    let cause = if cut {
                        json!(answer.cause)
                    } else {
                        Value::Null
                    };
                    let record = json!({
                        "schema": RECORD_SCHEMA,
                        "key": key,
                        "pattern_id": pattern_id,
                        "program_id": program.id,
                        "answer": answer.answer,
                        "witness": witness,
                        "baseline_run_sha256": baseline,
                        "cause": cause,
                        "record_sha256": record_sha256(
                            key,
                            answer.answer,
                            &witness,
                            &baseline,
                            &cause,
                        )
                        .to_string(),
                    });
                    match context.store.write_json(path, &record) {
                        Ok(()) => {
                            accounting["records_written"] =
                                json!(accounting["records_written"].as_u64().unwrap_or(0) + 1);
                            committed.insert(
                                path.clone(),
                                (
                                    key.clone(),
                                    Stored {
                                        answer: answer.answer.to_owned(),
                                        witness,
                                        baseline_run_sha256: baseline,
                                        cause,
                                    },
                                ),
                            );
                        }
                        Err(e) => {
                            row["cache_error"] =
                                json!(format!("cannot write the answer's record: {e}"));
                            ok = false;
                        }
                    }
                }
                (row, ok)
            }
        }
    };
    (rendered(row, asked, context.reader), ok)
}

/// One (pattern, program) row and whether it found no error, its witness printed for the reader
/// ([`rendered`]).
#[allow(clippy::too_many_arguments)]
fn ask(
    context: &Context<'_>,
    inputs: &mut crate::admit::InputSession<'_>,
    spec: &crate::admit::AdmittedSpec,
    searcher: &mut Searcher,
    index: usize,
    pattern_id: &str,
    asked: Asked<'_>,
    row: Map<String, Value>,
    claimed: bool,
    mismatches: &mut Vec<Value>,
    accounting: &mut Value,
    committed: Option<&mut BTreeMap<PathBuf, (Value, Stored)>>,
) -> (Value, bool) {
    let (row, ok) = ask_facts_with(
        context, inputs, spec, searcher, index, pattern_id, asked, row, claimed, mismatches,
        accounting, committed,
    );
    (rendered(row, asked, context.reader), ok)
}

/// [`ask`] with a hit's witness kept as its facts, as the record stores them.
#[allow(clippy::too_many_arguments)]
fn ask_facts(
    context: &Context<'_>,
    inputs: &mut crate::admit::InputSession<'_>,
    spec: &crate::admit::AdmittedSpec,
    searcher: &mut Searcher,
    index: usize,
    pattern_id: &str,
    asked: Asked<'_>,
    row: Map<String, Value>,
    claimed: bool,
    mismatches: &mut Vec<Value>,
    accounting: &mut Value,
) -> (Value, bool) {
    ask_facts_with(
        context, inputs, spec, searcher, index, pattern_id, asked, row, claimed, mismatches,
        accounting, None,
    )
}

#[allow(clippy::too_many_arguments)]
fn ask_facts_with(
    context: &Context<'_>,
    inputs: &mut crate::admit::InputSession<'_>,
    spec: &crate::admit::AdmittedSpec,
    searcher: &mut Searcher,
    index: usize,
    pattern_id: &str,
    asked: Asked<'_>,
    row: Map<String, Value>,
    claimed: bool,
    mismatches: &mut Vec<Value>,
    accounting: &mut Value,
    committed: Option<&mut BTreeMap<PathBuf, (Value, Stored)>>,
) -> (Value, bool) {
    let program = &context.manifest.programs[index];
    let result: &ProgramRow = &context.update.rows[index];
    let (Some(digest), Some(case)) = (result.digest, result.inputs.as_ref()) else {
        let answer = Answer::error(format!(
            "the program is not admitted: {}",
            result.row["cause"]
                .as_str()
                .unwrap_or("its inputs cannot be read")
        ));
        return (
            unstopped(finish_row(row, &answer, false, None, claimed)),
            false,
        );
    };
    let test = match &result.test {
        Some(test) => test.clone(),
        None => match inputs.test_case(program, case) {
            Ok(test) => test,
            Err(refusal) => {
                let answer = Answer::error(format!(
                    "the program is not admitted: {}/{}: {}",
                    refusal.stage, refusal.reason, refusal.detail
                ));
                return (
                    unstopped(finish_row(row, &answer, false, None, claimed)),
                    false,
                );
            }
        },
    };
    let state = searcher.state_exclusion(&test.initial_state);
    // The stored result record decides which stored no may be used (as a command without
    // --verify would); the answer is judged with this command's own baseline run, which under
    // --verify is the live run, not a stored record it may differ from.
    let baseline_run = result
        .record
        .as_ref()
        .and_then(|record| record["run_sha256"].as_str())
        .map(str::to_owned);
    let baseline = result.live.as_ref().or(result.record.as_ref());
    let mut facts = Facts {
        exclusions: context.exclusions,
        state,
        baseline_class: baseline.and_then(|record| record["class"].as_str()),
        baseline_cause: baseline.map_or_else(
            || result.row["cause"].as_str(),
            |record| record["cause"].as_str(),
        ),
        profile: SolverProfile::BUILD,
        no_data: crate::pattern::no_data(&spec.data),
        route: match asked {
            Asked::Pattern(_) => context.route,
            Asked::Chain(_) => Route::ChainRun,
        },
    };
    // The chain run's work budget, from this program's baseline polls and the corpus's largest.
    let work = ChainWork::derived(
        context.manifest.budget,
        baseline_polls(result),
        context.poll_floor,
    );
    let keyed = context.build.map(|build| {
        let budget = context.manifest.budget;
        let key = match (asked, context.route) {
            (Asked::Pattern(lowered), Route::Search) => answer_key(
                build,
                context.execution,
                digest,
                lowered.digest,
                budget,
                None,
            ),
            (Asked::Pattern(lowered), _) => answer_key(
                build,
                context.execution,
                digest,
                lowered.digest,
                budget,
                context.manifest.program_stop(program),
            ),
            (Asked::Chain(chain), _) => chain_answer_key(
                build,
                context.execution,
                digest,
                chain.digest,
                budget,
                context.manifest.program_stop(program),
                context.partial_cap,
                work,
            ),
        };
        (
            key,
            answer_path(
                context.cache,
                context.execution.digest,
                asked.digest(),
                digest,
            ),
        )
    });
    let stored = keyed
        .as_ref()
        .and_then(|(key, path)| read_record(path, key))
        .filter(|stored| {
            stored.answer != "no"
                || (result.class() == Some("comparable")
                    && stored.baseline_run_sha256.as_str() == baseline_run.as_deref())
        });
    if !context.verify
        && let Some(stored) = &stored
    {
        let outcome = stored.outcome();
        let answer = judge(&outcome, &facts);
        accounting["from_cache"] = json!(accounting["from_cache"].as_u64().unwrap_or(0) + 1);
        let mut row = finish_row(row, &answer, true, None, claimed);
        row["clock_stopped"] = match outcome {
            SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(&cause) => {
                chain_clock(context)
            }
            _ => Value::Null,
        };
        return (row, true);
    }
    let (outcome, wall_ms) = match (asked, context.route, work) {
        (Asked::Pattern(lowered), Route::Search, _) => searcher.search(test.start(), lowered),
        (Asked::Pattern(lowered), _, _) => {
            let (outcome, state, wall_ms) = searcher.run_stopped(
                context.manifest.campaign_stop(),
                &test.id,
                test.start(),
                lowered,
                context.exclusions,
            );
            // The initial state's exclusion read with the run's lists (its short-circuit
            // readings), as the baseline runner reads it.
            facts.state = state;
            (outcome, wall_ms)
        }
        (Asked::Chain(chain), _, Some(work)) => {
            let (outcome, state, wall_ms) = searcher.run_chain(
                context.manifest.campaign_stop(),
                &test.id,
                test.start(),
                chain,
                context.partial_cap,
                work,
                context.exclusions,
            );
            facts.state = state;
            (outcome, wall_ms)
        }
        // A chain whose corpus gives no bound of polls is not run (`crate::pattern`, the chain
        // route): a run bounded by the clock alone would answer what the host allows.
        (Asked::Chain(_), _, None) => {
            let outcome = SearchOutcome::Incomplete(format!(
                "no program of the corpus has a comparable baseline run, so no baseline counted \
                 the polls from which a chain run's work budget is derived (max(work_factor × P, \
                 P_max), [budget] work_factor), and the chain is not run, since a run bounded by \
                 time_ms alone answers what the host allows ({NO_WORK_BOUND})"
            ));
            let answer = judge(&outcome, &facts);
            let mut row = finish_row(row, &answer, false, None, claimed);
            row["clock_stopped"] = chain_clock(context);
            return (row, answer.answer != "error");
        }
    };
    let answer = judge(&outcome, &facts);
    let mut ok = answer.answer != "error";
    // Which run the clock stopped that this answer rests on, as the search and the baseline
    // runner state it: the search itself, when the clock stopped it and its cause is the answer's
    // (no exclusion of the load overrides it; it could have hit, or completed, on a faster host),
    // or the baseline run, when the exploration completed with no match and the baseline's class
    // is the one premise of a `no` that failed (a faster host could have given the `no`).
    let clock = if answer.answer != "unknown" {
        None
    } else if matches!(&outcome, SearchOutcome::ClockStopped(cause) if answer.cause.as_ref() == Some(cause))
    {
        Some("search")
    } else if matches!(&outcome, SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(cause))
    {
        context.bound_clock.then_some("baseline")
    } else if matches!(outcome, SearchOutcome::Complete { .. })
        && result.clock_stopped
        && judge(
            &outcome,
            &Facts {
                baseline_class: Some("comparable"),
                ..facts.clone()
            },
        )
        .answer
            == "no"
    {
        Some("baseline")
    } else {
        None
    };
    let mut row = finish_row(row, &answer, false, Some(wall_ms), claimed);
    row["clock_stopped"] = json!(clock);
    if context.verify {
        if let (Some(stored), Some((_, path))) = (&stored, &keyed)
            && (stored.answer != answer.answer
                || (stored.answer == "hit"
                    && !same_witness(answer.witness.as_ref(), &stored.witness)))
        {
            let relative = path
                .strip_prefix(context.cache)
                .unwrap_or(path)
                .to_string_lossy()
                .into_owned();
            mismatches.push(json!({
                "pattern": pattern_id,
                "program": program.id,
                "record": relative,
                "cached": {"answer": stored.answer, "witness": stored.witness},
                "live": {"answer": answer.answer, "cause": answer.cause, "witness": answer.witness},
            }));
            row["verify"] = json!("mismatch");
        } else if stored.is_some() {
            row["verify"] = json!("match");
        }
        return (row, ok);
    }
    // An `unknown` is stored only where the chain run's bound of polls decided it: the cut is a
    // function of the request, which the key names with the bound.
    let cut =
        matches!(&outcome, SearchOutcome::WorkCut(cause) if answer.cause.as_ref() == Some(cause));
    if let Some((key, path)) = &keyed
        && (matches!(answer.answer, "hit" | "no") || cut)
    {
        let witness = answer.witness.clone().unwrap_or(Value::Null);
        let baseline = if answer.answer == "no" {
            json!(baseline_run)
        } else {
            Value::Null
        };
        let cause = if cut {
            json!(answer.cause)
        } else {
            Value::Null
        };
        let record = json!({
            "schema": RECORD_SCHEMA,
            "key": key,
            "pattern_id": pattern_id,
            "program_id": program.id,
            "answer": answer.answer,
            "witness": witness,
            "baseline_run_sha256": baseline,
            "cause": cause,
            "record_sha256": record_sha256(key, answer.answer, &witness, &baseline, &cause)
                .to_string(),
        });
        match context.store.write_json(path, &record) {
            Ok(()) => {
                accounting["records_written"] =
                    json!(accounting["records_written"].as_u64().unwrap_or(0) + 1);
                if let Some(committed) = committed {
                    committed.insert(
                        path.clone(),
                        (
                            key.clone(),
                            Stored {
                                answer: answer.answer.to_owned(),
                                witness,
                                baseline_run_sha256: baseline,
                                cause,
                            },
                        ),
                    );
                }
            }
            Err(e) => {
                row["cache_error"] = json!(format!("cannot write the answer's record: {e}"));
                ok = false;
            }
        }
    }
    (row, ok)
}

/// `row` with its witness, a hit's facts, printed for the reader
/// ([`crate::pattern::rendered_witness`], [`crate::pattern::rendered_chain_witness`]); the
/// answer's own witness keeps the facts, which the record stores and `--verify` compares.
fn rendered(mut row: Value, asked: Asked<'_>, reader: &EndReader) -> Value {
    if row["witness"].is_object() {
        row["witness"] = match asked {
            Asked::Pattern(lowered) => {
                crate::pattern::rendered_witness(&row["witness"], lowered, reader)
            }
            Asked::Chain(chain) => {
                crate::pattern::rendered_chain_witness(&row["witness"], chain, reader)
            }
        };
    }
    row
}

/// `row` with `clock_stopped` null: an answer no run the clock stopped decided (a cached one, a
/// program that is not admitted).
fn unstopped(mut row: Value) -> Value {
    row["clock_stopped"] = Value::Null;
    row
}

/// Whether a live hit's witness (`live`) and a stored one agree on what is a fact of the answer,
/// both as facts (`crate::pattern::rendered_witness` prints a document's, and is compared never):
/// the matching state's depth and whole state, and the bindings, the rules and a chain's steps
/// (each step's depth, state and bindings) wherever both sides carry them as arrays. Bindings one
/// side could not produce (`{absent: reason}`, a stopped route's), the rules the stopped and
/// chain routes never report (null) and the steps a single pattern's witness has not are left
/// out, so `--verify` reports a difference only where two answers differ. The readings the hit
/// rests on (`readings`, `crate::pattern`, "A witness") are compared as they are, an absent list
/// equal only to an absent one: absence says the hit took no reading, which every run produces
/// as a fact, so a hit under other readings is another answer. A stored record compared is one
/// whose key is the current one, so of this evaluation identity (`evaluation`), whose witnesses list them.
fn same_witness(live: Option<&Value>, stored: &Value) -> bool {
    let Some(live) = live else {
        return false;
    };
    live["depth"] == stored["depth"]
        && live["state"] == stored["state"]
        && live.get("readings") == stored.get("readings")
        && ["bindings", "rules", "steps"]
            .iter()
            .all(|key| match (&live[*key], &stored[*key]) {
                (Value::Array(live), Value::Array(stored)) => live == stored,
                _ => true,
            })
}

/// A row with its answer: `{pattern, program, claimed, route, answer, cause, witness, cached,
/// wall_ms, claim}`. `claim` is null for a program the corpus form asked, else `confirmed` (hit),
/// `refuted` (no: the run reaches no state matching the pattern) or `unconfirmed`.
fn finish_row(
    mut row: Map<String, Value>,
    answer: &Answer,
    cached: bool,
    wall_ms: Option<u64>,
    claimed: bool,
) -> Value {
    row.insert("answer".into(), json!(answer.answer));
    row.insert("cause".into(), json!(answer.cause));
    row.insert(
        "witness".into(),
        answer.witness.clone().unwrap_or(Value::Null),
    );
    row.insert("cached".into(), json!(cached));
    row.insert("wall_ms".into(), json!(wall_ms));
    row.insert(
        "claim".into(),
        if claimed {
            json!(match answer.answer {
                "hit" => "holds",
                "no" => "does-not-hold",
                _ => "inconclusive",
            })
        } else {
            Value::Null
        },
    );
    Value::Object(row)
}

#[allow(clippy::too_many_arguments)]
fn document(
    record: &AdmissionRecord,
    digest: Option<Sha256Digest>,
    programs: Vec<Value>,
    patterns: Vec<Value>,
    rows: Vec<Value>,
    mismatches: Vec<Value>,
    pattern_cache: Value,
    baseline_runs: Value,
) -> Value {
    let refusal = record.refusal.as_ref();
    let counts = ANSWERS
        .iter()
        .map(|answer| {
            (
                (*answer).to_owned(),
                json!(rows.iter().filter(|row| row["answer"] == *answer).count()),
            )
        })
        .collect::<Map<_, _>>();
    let refuted = rows
        .iter()
        .filter(|row| row["claim"] == "does-not-hold")
        .map(|row| json!({"pattern": row["pattern"], "program": row["program"]}))
        .collect::<Vec<_>>();
    crate::with_z3_build(json!({
        "schema": QUERY_SCHEMA,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "kink_build": kink_campaign::kink_build().map_or(Value::Null, |b| json!(b.to_string())),
        "kink": kink_campaign::kink_identity(),
        "spec": {
            "outcome": if refusal.is_some() { "refused" } else { "admitted" },
            "stage": refusal.map(|r| &r.stage),
            "reason": refusal.map(|r| &r.reason),
            "detail": refusal.map(|r| &r.detail),
            "digest": digest.map(|d| d.to_string()),
            "execution_digest": null,
            "files": record
                .files
                .iter()
                .map(|f| json!({"name": f.name, "sha256": f.sha256.to_string()}))
                .collect::<Vec<_>>(),
        },
        "programs": programs,
        "patterns": patterns,
        "rows": rows,
        "counts": counts,
        "refuted_claims": refuted,
        "mismatches": mismatches,
        "pattern_cache": pattern_cache,
        "baseline_runs": baseline_runs,
    }))
}

fn refused_document(record: &AdmissionRecord) -> Value {
    document(
        record,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Value::Null,
        Value::Null,
    )
}

/// The query document of a pattern list that does not decode (or names a program the manifest
/// does not have).
pub fn pattern_list_refused(error: &ManifestError) -> Value {
    crate::with_z3_build(json!({
        "schema": QUERY_SCHEMA,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "pattern_list": {"outcome": "refused", "detail": error.to_string()},
    }))
}

#[cfg(test)]
// Under Z3 the one test here compiles out, since its subject is a cached `no`, and its helpers
// with it.
#[cfg_attr(feature = "z3", allow(dead_code, unused_imports))]
mod tests {
    //! A cached answer is judged again with the current command's facts (F-18 fix 1): the load
    //! facts a test cannot provoke are set through [`query_with`].
    use super::*;
    use kink_native::exclusion::{DefinitionExclusions, HookReference};

    /// `--verify` compares the readings a hit rests on as it compares its depth and state: an
    /// absent list agrees only with an absent one, and two lists only when equal, while bindings
    /// one side could not produce are still left out.
    #[test]
    fn verify_compares_a_witness_s_readings() {
        let bare = json!({"depth": 1, "state": "s", "bindings": [], "rules": []});
        let mut resting = bare.clone();
        resting["readings"] = json!(["kk:t439-kompiled-start#initializer-value"]);
        let mut other = bare.clone();
        other["readings"] = json!(["kk:t440-hookless-token-dv#distinct-elements"]);
        assert!(same_witness(Some(&bare), &bare));
        assert!(same_witness(Some(&resting), &resting));
        assert!(!same_witness(Some(&resting), &bare));
        assert!(!same_witness(Some(&bare), &resting));
        assert!(!same_witness(Some(&resting), &other));
        let mut absent = resting.clone();
        absent["bindings"] = json!({"absent": "why"});
        assert!(same_witness(Some(&absent), &resting));
    }

    /// A cell `prune` asks of the patterns ([`HitCells`]) is a hit or a final `no` only by its
    /// answer: every other answer, a chain's `unknown` with the cause of the bound of polls that
    /// cut its run (CHAIN-STOPLESS-WORK) among them, and live or cached alike, is an unknown
    /// cell, which never discharges.
    #[test]
    fn only_a_hit_and_a_final_no_are_decided_cells() {
        assert_eq!(hit_cell(&json!({"answer": "hit"})), HitCell::Hit);
        assert_eq!(hit_cell(&json!({"answer": "no"})), HitCell::No);
        for answer in ["unknown", INVALID_PATTERN, "error"] {
            let row = json!({"answer": answer, "cause": "the bound of polls cut the run",
                             "cached": true});
            assert_eq!(hit_cell(&row), HitCell::Unknown, "{answer}");
        }
    }

    fn calc() -> (FlowManifest, PatternList) {
        let dir = kink_patch::repo::kink_root().join("testdata/flow/calc");
        (
            FlowManifest::read(&dir.join("FLOW.toml")).unwrap(),
            PatternList::read(&dir.join("PATTERNS.toml")).unwrap(),
        )
    }

    /// `query_with` on calc with the cache `cache`, on a thread with the command's stack.
    fn run(
        cache: &Path,
        adjust: impl Fn(&mut DefinitionExclusions) + Send + 'static,
    ) -> (Value, bool) {
        let cache = cache.to_path_buf();
        std::thread::Builder::new()
            .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
            .spawn(move || {
                let (manifest, list) = calc();
                let options = QueryOptions {
                    cache: Some(cache),
                    ..QueryOptions::default()
                };
                query_with(
                    &manifest,
                    &list,
                    &options,
                    &adjust,
                    kink_campaign::CHAIN_PARTIAL_CAP,
                )
            })
            .unwrap()
            .join()
            .unwrap()
    }

    fn row<'a>(document: &'a Value, pattern: &str, program: &str) -> &'a Value {
        document["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["pattern"] == pattern && row["program"] == program)
            .unwrap_or_else(|| panic!("no row ({pattern}, {program}) in {document:#}"))
    }

    /// The witness fixture's manifest: programs A, B and C, in that order.
    fn witness_manifest() -> FlowManifest {
        let dir = kink_patch::repo::kink_root().join("testdata/flow/witness");
        FlowManifest::read(&dir.join("FLOW.toml")).unwrap()
    }

    /// A row of `program` answering `answer`, which the clock stopped (`clock`) or not.
    fn answered(index: usize, program: &str, answer: &str, clock: Option<&str>) -> (usize, Value) {
        (
            index,
            json!({"pattern": "p", "program": program, "answer": answer, "clock_stopped": clock}),
        )
    }

    fn entry(expect: Option<PatternExpect>) -> PatternEntry {
        PatternEntry {
            id: "p".into(),
            form: PatternForm::Single("<k> 7 </k>".into()),
            programs: None,
            expect,
            note: None,
            imports: Vec::new(),
            source: None,
        }
    }

    /// An admitted query document whose one obligation is `obligation`.
    fn obliged(obligation: Value) -> Value {
        json!({
            "schema": QUERY_SCHEMA,
            "profile": "no-z3",
            "spec": {"outcome": "admitted"},
            "programs": [{"id": "A"}, {"id": "B"}, {"id": "C"}],
            "obligations": [obligation],
        })
    }

    /// FB54-WITNESS: the witness is the recorded one while it hits, else the first hitter in
    /// corpus order, whatever was asked first; a recorded witness the clock stopped is
    /// `clock-stopped`, and the lock keeps it unverified (`undecided` under `--locked`, exit 3)
    /// rather than moving it to the program that hit on this host. A program that answered no
    /// final `no` makes a pattern without a hit `undecided`, and its `expect = "no"`
    /// inconclusive.
    #[test]
    fn the_witness_rule_and_the_clock() {
        let manifest = witness_manifest();
        // The recorded witness C hits: it stays, though B, earlier in corpus order, hits too.
        let rows = [
            answered(2, "C", "hit", None),
            answered(0, "A", "no", None),
            answered(1, "B", "hit", None),
        ];
        let kept = obligation(&manifest, &entry(None), Some("C"), &rows, true, &[0, 1, 2]);
        assert_eq!(kept["witness"], "C");
        assert!(kept["witness_change"].is_null());
        assert_eq!(kept["hitters"], json!(["B", "C"]));
        assert_eq!(kept["clock_stopped"], json!([]));
        // Without a record the first hitter in corpus order is the witness.
        let first = obligation(&manifest, &entry(None), None, &rows, false, &[0, 1, 2]);
        assert_eq!(
            (&first["witness"], &first["witness_change"]),
            (&json!("B"), &json!("no-record"))
        );
        // The recorded witness's search was stopped by the clock: C hits on this host, but the
        // entry depends on B's run.
        let rows = [
            answered(1, "B", "unknown", Some("search")),
            answered(0, "A", "no", None),
            answered(2, "C", "hit", None),
        ];
        let stopped = obligation(&manifest, &entry(None), Some("B"), &rows, false, &[0, 1, 2]);
        assert_eq!(stopped["status"], "hit");
        assert_eq!(stopped["witness"], "C");
        assert_eq!(stopped["witness_change"], "clock-stopped");
        assert_eq!(
            stopped["clock_stopped"],
            json!([{"program": "B", "run": "search"}])
        );
        let document = obliged(stopped);
        let text = "schema = \"kink-flow-verdicts\"\n\n[query]\nprofile = \"no-z3\"\n\n\
                    [[query.pattern]]\nid = \"p\"\nstatus = \"hit\"\nwitness = \"B\"\n";
        let dir = std::env::temp_dir().join(format!("kink-flow-query-keep-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("kink.lock");
        fs::write(&path, text).unwrap();
        let lock = Lock::read_kind(&path, LockKind::Query).unwrap();
        let kept = keep(&lock, &document);
        assert_eq!(kept.document["obligations"][0]["witness"], "B");
        assert_eq!(
            kept.kept,
            vec![
                json!({"pattern": "p", "recorded": {"status": "hit", "witness": "B"},
                        "now": {"status": "hit", "witness": "C"}})
            ]
        );
        let store = Store::new(&dir);
        let settle = Settle {
            locked: true,
            verify: false,
            only: &[],
            stopped: false,
        };
        let (value, _) = lock.settle(&store, &document, settle);
        // The record's header and comments differ from the rendering, so it is stale; a record
        // the query wrote is undecided.
        assert_eq!(value["status"], "stale", "{value:#}");
        let write = Settle {
            locked: false,
            ..settle
        };
        let (written, _) = lock.settle(&store, &document, write);
        assert_eq!(written["status"], "written", "{written:#}");
        let lock = Lock::read_kind(&path, LockKind::Query).unwrap();
        assert_eq!(lock.witnesses()["p"], "B");
        assert!(lock.killers().is_empty());
        let (value, _) = lock.settle(&store, &document, settle);
        assert_eq!(value["status"], "undecided", "{value:#}");
        assert_eq!(
            crate::cli::query_status(&json!({"lock": value})),
            crate::cli::EXIT_UNANSWERED
        );
        assert_eq!(
            clock_lines(&json!({"lock": value})),
            vec![
                format!(
                    "{}: p: the clock (budget.time_ms) stopped the search of B: its entry is not \
                     decided on this host",
                    path.display()
                ),
                format!(
                    "{}: p: kept hit (witness B) unverified: this host gives hit (witness C)",
                    path.display()
                ),
            ]
        );

        // Chain pattern whose recorded witness gets `clock_stopped == "baseline"` (baseline polls
        // set the chain's work bound): `obligation()` classifies it as `clock-stopped` (not
        // `no-longer-hits`) and `keep()` restores both `{status: "hit", witness: "B"}` and the
        // claimed verdict `holds` consistently.
        let mut chain_entry = entry(None);
        chain_entry.programs = Some(vec!["B".into()]);
        let chain_rows = [
            (
                1,
                json!({
                    "pattern": "p",
                    "program": "B",
                    "route": "chain-run",
                    "claimed": true,
                    "answer": "unknown",
                    "claim": "inconclusive",
                    "clock_stopped": "baseline",
                }),
            ),
            (
                0,
                json!({
                    "pattern": "p",
                    "program": "A",
                    "route": "chain-run",
                    "claimed": false,
                    "answer": "no",
                    "clock_stopped": null,
                }),
            ),
        ];
        let chain_ob = obligation(&manifest, &chain_entry, Some("B"), &chain_rows, false, &[0, 1]);
        assert_eq!(chain_ob["status"], "undecided");
        assert_eq!(chain_ob["witness_change"], "clock-stopped");
        assert_eq!(
            chain_ob["clock_stopped"],
            json!([{"program": "B", "run": "baseline"}])
        );
        let chain_doc = json!({
            "spec": {"outcome": "admitted"},
            "profile": "no-z3",
            "programs": [{"id": "A"}, {"id": "B"}, {"id": "C"}],
            "rows": [chain_rows[0].1.clone(), chain_rows[1].1.clone()],
            "obligations": [chain_ob],
        });
        let chain_lock_text = "schema = \"kink-flow-verdicts\"\n\n[query]\nprofile = \"no-z3\"\n\n\
                               [[query.pattern]]\nid = \"p\"\nstatus = \"hit\"\nwitness = \"B\"\n\
                               claims = [\n  { program = \"B\", verdict = \"holds\" },\n]\n";
        let chain_lock_path = dir.join("chain.lock");
        fs::write(&chain_lock_path, chain_lock_text).unwrap();
        let chain_lock = Lock::read_kind(&chain_lock_path, LockKind::Query).unwrap();
        let chain_kept = keep(&chain_lock, &chain_doc);
        assert_eq!(chain_kept.document["obligations"][0]["status"], "hit");
        assert_eq!(chain_kept.document["obligations"][0]["witness"], "B");
        assert_eq!(
            chain_kept.document["obligations"][0]["claims"],
            json!([{"program": "B", "verdict": "holds"}])
        );
        // A recorded witness gone from the corpus is not kept, whatever the clock stopped.
        let mut gone = document.clone();
        gone["programs"] = json!([{"id": "A"}, {"id": "C"}]);
        fs::write(&path, text).unwrap();
        let lock = Lock::read_kind(&path, LockKind::Query).unwrap();
        assert_eq!(
            keep(&lock, &gone).document["obligations"][0]["witness"],
            "C"
        );
        // A pattern no program hits, one of whose answers is no final no, is undecided.
        let rows = [
            answered(0, "A", "no", None),
            answered(1, "B", "unknown", None),
            answered(2, "C", "no", None),
        ];
        let undecided = obligation(
            &manifest,
            &entry(Some(PatternExpect::No)),
            None,
            &rows,
            false,
            &[0, 1, 2],
        );
        assert_eq!(undecided["status"], "undecided");
        assert_eq!(undecided["unanswered"], json!(["B"]));
        assert_eq!(undecided["expectation"]["verdict"], "inconclusive");
        assert_eq!(undecided["clock_stopped"], json!([]));
        let _ = fs::remove_dir_all(&dir);
    }

    /// Claimed-first witness selection: recorded witness first, then explicitly claimed programs
    /// in corpus order, then remaining programs in corpus order; `clock_stopped` tracks only
    /// searches strictly ahead of the witness in that preference order.
    #[test]
    fn claimed_first_witness_priority_and_clock_stopped() {
        let manifest = witness_manifest(); // A (0), B (1), C (2)
        let mut claimed = entry(None);
        claimed.programs = Some(vec!["C".into(), "B".into()]);

        // Without a record, claimed programs come before unclaimed corpus programs in corpus order.
        assert_eq!(
            walk_order(&manifest, &[0, 1, 2], &[2, 1], None, false),
            vec![1, 2, 0]
        );
        // Recorded witness still comes first, even when unclaimed.
        assert_eq!(
            walk_order(&manifest, &[0, 1, 2], &[2, 1], Some("A"), false),
            vec![0, 1, 2]
        );
        // `--full` walks in corpus order regardless of claims or recorded witness.
        assert_eq!(
            walk_order(&manifest, &[0, 1, 2], &[2, 1], Some("A"), true),
            vec![0, 1, 2]
        );

        // A, B, and C all hit: without a record, B (first claimed in corpus order) wins over A.
        let all_hit = [
            answered(0, "A", "hit", None),
            answered(1, "B", "hit", None),
            answered(2, "C", "hit", None),
        ];
        let picked = obligation(&manifest, &claimed, None, &all_hit, true, &[0, 1, 2]);
        assert_eq!(picked["witness"], "B");
        assert_eq!(picked["hitters"], json!(["A", "B", "C"]));
        // With recorded witness A, A still wins over claimed programs.
        let kept = obligation(&manifest, &claimed, Some("A"), &all_hit, true, &[0, 1, 2]);
        assert_eq!(kept["witness"], "A");
        assert!(kept["witness_change"].is_null());

        // Timeout on earlier unclaimed program A does not taint claimed witness C when B is `no`.
        let unclaimed_timeout = [
            answered(0, "A", "unknown", Some("search")),
            answered(1, "B", "no", None),
            answered(2, "C", "hit", None),
        ];
        let clean = obligation(
            &manifest,
            &claimed,
            None,
            &unclaimed_timeout,
            true,
            &[0, 1, 2],
        );
        assert_eq!(clean["witness"], "C");
        assert_eq!(clean["clock_stopped"], json!([]));

        // Timeout on earlier claimed program B DOES taint later claimed witness C.
        let claimed_timeout = [
            answered(0, "A", "no", None),
            answered(1, "B", "unknown", Some("search")),
            answered(2, "C", "hit", None),
        ];
        let tainted = obligation(
            &manifest,
            &claimed,
            None,
            &claimed_timeout,
            true,
            &[0, 1, 2],
        );
        assert_eq!(tainted["witness"], "C");
        assert_eq!(
            tainted["clock_stopped"],
            json!([{"program": "B", "run": "search"}])
        );
    }

    /// The cap of partial occurrences per path is counted. countdown's path keeps one
    /// partial occurrence of `countdown-rises` per count it reaches, six, so under a cap of 2 its
    /// run evicts some and the answer is `unknown` (`chain-partial-cap`), never a hit; fork keeps
    /// none and is a `no`. A chain's key names the cap, so the `no` given under a cap of 2 is not
    /// read under kink's own cap, under which countdown's answer is a `no` too.
    #[test]
    fn a_chain_beyond_its_cap_is_unknown_and_the_cap_is_keyed() {
        let cache =
            std::env::temp_dir().join(format!("kink-flow-query-chain-cap-{}", std::process::id()));
        let _ = fs::remove_dir_all(&cache);
        let ask = |partial_cap: usize| {
            let cache = cache.clone();
            std::thread::Builder::new()
                .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
                .spawn(move || {
                    let dir = kink_patch::repo::kink_root().join("testdata/flow/chain");
                    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
                    let list = PatternList::read(&dir.join("PATTERNS.toml")).unwrap();
                    let options = QueryOptions {
                        only: vec!["countdown-rises".into()],
                        cache: Some(cache),
                        ..QueryOptions::default()
                    };
                    query_with(&manifest, &list, &options, &|_| {}, partial_cap)
                })
                .unwrap()
                .join()
                .unwrap()
        };
        let (capped, ok) = ask(2);
        assert!(ok, "{capped:#}");
        let overflowed = row(&capped, "countdown-rises", "countdown");
        assert_eq!(overflowed["answer"], "unknown", "{overflowed:#}");
        let cause = overflowed["cause"].as_str().unwrap();
        for part in [
            "(chain-partial-cap)",
            "beyond its cap of 2 per path on 1 path(s)",
        ] {
            assert!(cause.contains(part), "{part:?} in {cause}");
        }
        let fork = row(&capped, "countdown-rises", "fork");
        assert_eq!(
            (&fork["answer"], &fork["cached"]),
            (&json!("no"), &json!(false))
        );

        let (kink, _) = ask(kink_campaign::CHAIN_PARTIAL_CAP);
        for program in ["countdown", "fork"] {
            let row = row(&kink, "countdown-rises", program);
            assert_eq!(
                (&row["answer"], &row["cached"]),
                (&json!("no"), &json!(false)),
                "{row:#}"
            );
        }
        let (again, _) = ask(kink_campaign::CHAIN_PARTIAL_CAP);
        for program in ["countdown", "fork"] {
            assert_eq!(row(&again, "countdown-rises", program)["cached"], true);
        }
        let _ = fs::remove_dir_all(&cache);
    }

    mod kink_tier {
        use super::*;

        // In both profiles: calc's searches ask no solver query, so under Z3 too each completed
        // one counts no undecided answer and its answer is a `no`.
        #[test]
        #[ignore = "kink"]
        fn a_cached_answer_is_judged_with_the_current_facts() {
            let cache = std::env::temp_dir()
                .join(format!("kink-flow-query-rejudge-{}", std::process::id()));
            let _ = fs::remove_dir_all(&cache);
            let (first, ok) = run(&cache, |_| {});
            assert!(ok, "{first:#}");
            assert_eq!(row(&first, "result-three", "add")["answer"], "hit");
            assert_eq!(row(&first, "result-four", "add")["answer"], "no");
            assert_eq!(row(&first, "result-four", "add")["cached"], false);

            // The same facts: both answers come from the cache.
            let (second, _) = run(&cache, |_| {});
            for (pattern, answer) in [("result-three", "hit"), ("result-four", "no")] {
                let row = row(&second, pattern, "add");
                assert_eq!(row["answer"], answer, "{row:#}");
                assert_eq!(row["cached"], true, "{row:#}");
            }

            // This command's load counts a stack stop: neither cached answer stands.
            let (stopped, _) = run(&cache, |exclusions| exclusions.load_stack_stops = 1);
            for pattern in ["result-three", "result-four"] {
                let row = row(&stopped, pattern, "add");
                assert_eq!(row["cached"], true, "{row:#}");
                assert_eq!(row["answer"], "unknown", "{row:#}");
                assert!(
                    row["cause"].as_str().unwrap().contains("load-stack-stop"),
                    "{row:#}"
                );
            }

            // This command's census flags a hook: the cached no is unknown, the cached hit stands.
            let (census, _) = run(&cache, |exclusions| {
                exclusions.implementation_chosen.push(HookReference {
                    module: "M".into(),
                    sentence: "r".into(),
                    symbol: "Lblkeys'Unds'list".into(),
                    hook: "MAP.keys_list".into(),
                });
            });
            let no = row(&census, "result-four", "add");
            assert_eq!(
                (no["cached"].clone(), no["answer"].clone()),
                (json!(true), json!("unknown"))
            );
            assert!(
                no["cause"]
                    .as_str()
                    .unwrap()
                    .contains("implementation-chosen-hook"),
                "{no:#}"
            );
            let hit = row(&census, "result-three", "add");
            assert_eq!(
                (hit["cached"].clone(), hit["answer"].clone()),
                (json!(true), json!("hit"))
            );
            let _ = fs::remove_dir_all(&cache);
        }
    }
}
