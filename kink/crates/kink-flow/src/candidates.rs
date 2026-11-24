//! `kink-flow admit FLOW.toml FILE... [--found-by TEXT] [--reason TEXT] [--cache DIR]
//! [--mutations MUTATIONS [--lock FILE] [--only ID]...] [--compare]`: what the flow says of each
//! candidate case found elsewhere (an implementation-side fuzzer, a person), and what it would
//! add to the corpus. It writes nothing but, with `--compare`, the implementations' answers in
//! the cache (PJ-22).
//!
//! # Candidates
//!
//! Each FILE is a case document, of one case or of named cases, read by the flow's own case
//! reader inside its case root ([`FlowManifest::document_cases`]): a case document and the files
//! its inputs name are relative to the root and stay inside it, so a FILE outside the root is
//! refused (it need not match a `cases` pattern). Each case of the document is one candidate,
//! whose id is the id a `cases` pattern matching the document would give it. A FILE the reader
//! refuses is not a case of the flow: its row is `refused` at stage `case-document`, and the
//! command exits 2. A document given twice is read once.
//!
//! # Outcomes
//!
//! Each candidate is admitted by the flow's own admission and its baseline run, as `coverage`
//! admits and runs a program ([`crate::coverage::coverage_front`]), and its row says:
//!
//! - `refused`: today's admission refuses it (`inputs`/`parse`, `inputs`/`input-value`, ...),
//!   with that stage, reason and detail. This is an answer about the candidate, and decides no
//!   exit status;
//! - `accepted` or `rejected`: by compare's acceptance rule ([`crate::compare`], PJ-02) over its
//!   baseline's ends. An end reached at the corpus's stop, or of a declared `finished` class, is
//!   accepted; one of a declared `refused` class, or `none`, is rejected, where the definition
//!   declares a `finished` end ([`outcome`]). A rejected candidate's `stage` is `end`, except a
//!   candidate that states it is rejected before it runs (a K case document, whose texts are
//!   parsed): it is `rejected` at the stage it states where admission rejects it there, and
//!   `accepted`, its statement unmet, where admission admits it;
//! - `unknown`: anything else, with the reason (an end with no declared class, which every end of
//!   kink-flow's own K front end is without `[stop]`; ends of both kinds; a baseline that is not
//!   `comparable`).
//!
//! # Newly discharged obligations
//!
//! An obligation is one of the corpus's existential obligations, as `prune` reads them
//! ([`crate::prune`]), among those a baseline run decides: the tier-1 coverage families, the
//! argued items' evidence (`arguments`) and the declared patterns (`patterns`). Condition flips
//! need mutant runs, so they are not computed, and the document says so; the kills of a mutation
//! list are computed only where `--mutations` names one (below, "Kills"). A candidate newly discharges an obligation when its decided cell discharges it and no
//! case of the corpus does. The corpus is the flow's programs without the cases of the
//! candidates' own documents, and each candidate is judged against the corpus alone, so the
//! answer does not depend on the other candidates or their order. A pair obligation (a
//! unique-cause requirement) is newly discharged when a pair over the corpus and the candidate
//! discharges it and no pair over the corpus does. Corpus cases whose cell is unknown, a case of
//! an undecided baseline among them, are named beside the entry (`corpus_unknown`), since they
//! may discharge it too.
//!
//! # Kills
//!
//! With `--mutations MUTATIONS`, each admitted candidate whose baseline is `comparable` (the
//! programs a mutant runs on) is judged on every mutation of the list as `run` judges a case
//! added to the corpus: the mutation's cell on the candidate alone, under every `[run] projections`
//! projection whose domain holds it ([`mutation_kills`]); with `--only ID`, on the mutations
//! it selects alone, as `run --only` selects them (the corpus's verdicts are then those of the
//! selected mutations, and `families.mutations.only` names the selection). Its row lists `kills` (`{mutation,
//! projection, direction}`), `newly_killed`, those of its kills whose mutation no corpus case
//! kills under that projection today (each with `corpus`, the corpus's status there, read from
//! `--lock`'s `[run]` section or computed by `run`'s first-kill search of the corpus), and
//! `kills_undecided`, the cells neither a kill nor an agreement (`unknown`, `timeout`, `error`
//! with its reason). A candidate whose met statement says the specification rejects it at parse
//! is judged too: a grammar mutant whose grammar parses it runs it alone, so it can kill it
//! (`mutant-accepts`), and no other mutant runs it. Every other admitted candidate is run by no
//! mutant, so it kills nothing and its lists are empty. A flow that declares no projection names
//! its one projection `default`.
//!
//! # Comparing implementations
//!
//! With `--compare`, every `[[implementation]]` of the flow is run on each admitted candidate as
//! `compare` runs it on a corpus program, by one run of compare's own over an overlay that holds
//! the candidates alone ([`crate::compare::candidates`]): the same request, the same views and
//! domains, the same reading of the answer, `exhausted` and the failure kinds included. A
//! candidate is no corpus case, so the committed answer records (`[[implementation]] answers`)
//! are neither read nor written, and no `[[implementation.difference]]` applies, since each names
//! a corpus program: a candidate's verdicts are plain. `agrees_with` pairs apply. The answers are
//! cached in the flow's cache (`--cache`) and read from it, as `compare` caches them: an answer
//! is a function of the request and the build, so a later run of the same request reads it.
//!
//! Each admitted candidate's row has `compare: {rows, pairs, summary, not_run}`, compare's rows
//! and pair verdicts of that candidate and compare's summary counted over them
//! ([`crate::compare::program_part`]), `not_run` null. A candidate that states that the
//! definition rejects it before it runs, and that admission admits (its statement unmet), runs
//! nothing, so no implementation is asked of it: its part has no row and no pair, and `not_run`
//! says why (`{reason: "unmet-statement", detail}`). A refused candidate has no `compare`, as it
//! has no `kills`. A `different` or `could-not-apply` verdict and a `disagree` pair are answers
//! about the candidate and decide no status; a verdict that could not be asked (status 2: a
//! failure such as `spawn` or `unavailable`) or was not decided (status 3: `exhausted`, an
//! undecided reason) joins the command's status ([`crate::compare::answered_status`]), but for a
//! required view's `pending`: a snapshot view, or a metric view judged against its baseline, is
//! `pending` where no value or baseline is accepted for the program, and a candidate has no
//! accepted past, so the view asks nothing of it (the row keeps `pending`, and the summary counts
//! it); a snapshot that cannot be read or a metric not measured keeps its status. A flow with no
//! `[[implementation]]` refuses the command before any candidate runs (stage `admit`, reason
//! `no-implementation`), as does a flow whose front end cannot compare an implementation or one
//! of whose identities cannot be read ([`crate::compare::declared_refusal`]); whatever else
//! refuses `compare` refuses the command once the candidates have run. Each is at stage `compare`
//! with compare's reason and detail, but for `no-implementation`.
//!
//! # Writing nothing
//!
//! Every manifest the command runs is an overlay held in memory, and every run uses a scratch
//! cache directory, removed on every path. The scratch is seeded with a symbolic link to each file
//! of the flow's cache ([`Scratch::mirror`]), so stored records are read and not recomputed. A
//! record a run writes is published by rename in the scratch, which replaces the link and never
//! its target. Nothing under the flow's directory or the corpus root changes, and nothing under
//! `--cache` but, with `--compare`, the cached answers of the implementations
//! (`implementation-answers/`), which change no verdict of a later command: the baselines'
//! records and the definition traces stay in the scratch.

use crate::{
    RejectedStage,
    cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, FrontEnd, exit_join},
    compare::{Acceptance, row_acceptance},
    coverage::{CoverageOptions, Tier},
    lock::Lock,
    manifest::{FlowManifest, Program, Provenance},
    mutation::MutationList,
    pattern::{PatternExpect, PatternList},
    prune::{Cells, PairCells, Reading},
    query::QueryOptions,
    results::{ResultClass, cache_directory},
    search::{KillCells, Recorded, RunMode, RunOptions},
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use toml::Table;

/// The document's `schema`.
pub const ADMIT_SCHEMA: &str = "kink-flow-admit";
/// The document's `version`. v2 (PJ-36): a candidate may state that it is rejected before it
/// runs (a K case document), so `rejected` may have the stage `parse` or `input` (with the
/// refusal's `reason` and `detail`, and no `ends`) and `accepted` may be an unmet statement (its
/// `expectation` unmet, exit 1); both rows carry `provenance` and `fragment`.
/// v3 (reply W5): with `--mutations`, each admitted candidate's row has `kills`, `newly_killed`
/// and `kills_undecided` (each mutation of the list judged on the candidate alone under every
/// listed projection, [`mutation_kills`]), and `families.mutations` is computed, naming the list
/// (`list`) and where the corpus's verdicts were read (`corpus`: `lock` or `run`); a command that
/// names no list writes version 2's document but for its version.
/// v4 (Foldiboy round 2, R2-1): each mutation's cells on a candidate are judged as the run
/// document's version 49 judges them: under a projection that reads less than the search's slots
/// from the mutant's run past its first decided difference, so `kills` may hold a cell and
/// `kills_undecided` lose one where it was undecided, and a mutant whose one path returns to an
/// earlier state of itself with nothing new observed is killed where the baseline has ends. A
/// flow without `[observe]` writes version 3's document but for its version.
/// v5 (Foldiboy round 3, R3-1 and R3-3): the cells are judged as the run document's version 50
/// judges them: a kill at a mark stands on the facts known at its point, and a cell under a
/// definition metric is a kill where the mutant's one path passes the baseline's closed count. A
/// flow without `[observe]` writes version 4's document but for its version.
/// v6 (RTB-1): a candidate's outcome reads its ends by `compare`'s acceptance rule
/// (`crate::compare::ends_acceptance_of`): every end of a declared `refused` class is
/// `rejected` (stage `end`) whatever else the definition declares, where version 5 made it
/// `unknown` (`no-finished-end`) over a definition with no `finished` end; an end off the stop
/// of no declared class is still `unknown` there, now reason `no-finished-end` also where the
/// definition declares no end at all (version 5: `undecided`). Each mutation's cells are judged
/// as the run document's version 52 judges them. A definition that declares a `finished` end
/// gives version 5's document but for its version.
/// v7 (KCore feedback kc1, R8): `--only ID` judges only the mutations it selects, as `run`'s
/// does, and `families.mutations` then has `only`, the ids as given (absent without `--only`);
/// a command without `--only` writes version 6's document but for its version.
/// Still 7 (KC-A) since a K flow may declare its ends (`[[end]]`, `crate::declared_ends`):
/// kink-flow's own front end then fills a candidate's outcome by the classes of its ends as a front
/// end that reads declared ends does, with the same keys and meanings, and admission may refuse the
/// declaration at stage `ends`. A K flow without `[[end]]` writes the document it wrote, and
/// `[[end]]` did not decode before, so no document written before changes.
/// Still 7 (KC-D) since a candidate's `fragment` states `provenance` first, as one inline table,
/// then `inputs`, `expect` and `expect_for` ([`fragment`]), where its keys were in sorted order:
/// the text reads as the same TOML document, so every member keeps its meaning.
/// v8 (kc2 KC2-A, D5 and R10): a candidate's `ends` and `expectation` are its coverage row's, as
/// the coverage document's version 32 writes them: a refused end with no reason function states
/// no reason, so its `reason_text` is null where version 7 wrote `""` (`reason` was null
/// already), under either front end; and a K flow's unmet expectation has `configuration`, the
/// end printed as kill evidence prints a value (`crate::expect::ends::K_ENDS_FORMAT`), beside its
/// index `end` in its `kink-k-ends/1` difference. A corpus with no such refused end and no unmet K
/// flow expectation writes version 7's document but for its version.
/// v9 (kc3, KC3-D): `--compare` runs every `[[implementation]]` of the flow on each admitted
/// candidate as `compare` runs it on a corpus program, and the candidate's row has `compare`,
/// `{rows, pairs, summary, not_run}`, compare's rows and pair verdicts of the candidate with no
/// expected difference applied, its summary counted over them, and `not_run` where an unmet
/// statement asks no implementation (module docs, "Comparing implementations"); a disagreement is
/// an answer about the candidate (status 0), a verdict not asked or not decided joins the status
/// (2, 3), but for a required view's `pending` (no value or baseline accepted for the candidate,
/// which has no accepted past: status 0, the row and the summary as compare writes them). A
/// refusal of `--compare` states its `reason` (`no-implementation`, at stage `admit`;
/// compare's own, at stage `compare`). A command without `--compare` writes version 8's document
/// but for its version.
/// v10 (R23) since a K pattern that writes a variable spelled as a token of a sort where it
/// stands does not lower (`crate::pattern`, "Tokens and variables"): a K flow's candidate whose
/// `[expect] ends` writes one is refused (`inputs`/`expectation-value`, as the coverage
/// document's version 33 refuses such a case), and under `--compare` an answer's cell or reason
/// text that writes one is `malformed` with that detail, as compare's version 21 gives it. A
/// corpus and answers with no such variable write version 9's document but for its version.
/// v11 (KN-1) since rule H of the declaration census passes `STRING.token2string` at
/// `(T) -> String` and `STRING.string2token` at `(String) -> T`, `T` a `[token]` sort of the
/// definition with no sort hook (kink-native `census::natural_token_hook`, census v3): a
/// specification that declares one is admitted where version 10 refused it at stage
/// `declaration-census` (`vi-t13`), and the detail of a refusal of either hook at another sort
/// names that signature beside the reference's. Also in 11 (KN-1): an element of a K flow's
/// `[expect] ends` may state cells by name and content, `{ cells = { <cell> = "<content>" } }`
/// (`crate::expect::ends::EndPattern`): a case stating one is admitted where version 10 refused it
/// (`inputs`/`expectation-value`), and an unmet expectation's `kink-k-ends/1` difference prints the
/// element as the table written, as a candidate's `fragment` writes it. A corpus whose expectations
/// are all strings, over a definition that declares neither hook other than at the reference's
/// signatures, writes version 10's document but for its version.
pub const ADMIT_VERSION: u64 = 11;

/// The coverage families a baseline run decides, in the document's order (`flips`, tier 2, is
/// not among them).
const TIER_ONE: [&str; 5] = [
    "rules",
    "requirements",
    "syntax",
    "rule_windows",
    "syntax_paths",
];

/// Why the kills of a mutation list are not computed.
const MUTATIONS_NOT_COMPUTED: &str = "a kill needs a mutant run, and admit runs each candidate's \
     baseline only and names no mutation list: run the flow's `run` once the case is added";
/// Why the condition flips are not computed.
const FLIPS_NOT_COMPUTED: &str = "a flip is discharged by a mutant run, and admit runs each \
     candidate's baseline only: run the flow's `coverage` (tier 2) once the case is added";

/// Options of the `admit` command.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AdmitOptions {
    /// The candidates: case documents, in the order the command line gives them.
    pub candidates: Vec<PathBuf>,
    /// `--found-by` and `--reason`: the members each printed fragment's `provenance` takes in
    /// place of the candidate's own.
    pub provenance: Provenance,
    /// The cache directory whose records are read; default `<directory of FLOW.toml>/.kink-flow`.
    /// Only `--compare` writes to it: the answers of the implementations, as `compare` caches
    /// them.
    pub cache: Option<PathBuf>,
    /// `--mutations MUTATIONS`: the mutation list each admitted candidate's kills are judged
    /// on ([`mutation_kills`]); none, no kill is computed.
    pub mutations: Option<PathBuf>,
    /// `--lock FILE` (with `--mutations` only): the corpus record whose `[run]` section states
    /// what the corpus kills today; none, a `run` of the corpus computes it.
    pub lock: Option<PathBuf>,
    /// `--only ID` (with `--mutations` only): judge only these mutations of the list, each a
    /// mutation's id, a generated grammar set's (every row of the set) or a row's, as `run`'s
    /// `--only` selects; empty: every mutation.
    pub only: Vec<String>,
    /// `--compare`: run every `[[implementation]]` of the flow on each admitted candidate, as
    /// `compare` runs it on a corpus program ([`crate::compare::candidates`]); the row's
    /// `compare` (module docs, "Comparing implementations").
    pub compare: bool,
    /// `--progress`: a line on stderr as each phase starts and as each row of its runs is decided
    /// ([`FrontEnd::progress`]), which the command line also prints when stderr is a terminal.
    pub progress: bool,
}

/// A scratch cache directory, removed when dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let path =
            std::env::temp_dir().join(format!("kink-flow-admit-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    /// Seed the scratch with a symbolic link to each regular file under `cache` (the flow's
    /// cache), at the same relative path, in directories of the scratch's own. A store publishes
    /// a record by renaming a file of its directory over the path, which replaces the link, so no
    /// write reaches `cache`. A cache that does not exist seeds nothing.
    fn mirror(&self, cache: &Path) -> std::io::Result<()> {
        let mut pending = vec![PathBuf::new()];
        while let Some(relative) = pending.pop() {
            let Ok(entries) = fs::read_dir(cache.join(&relative)) else {
                continue;
            };
            fs::create_dir_all(self.0.join(&relative))?;
            for entry in entries {
                let entry = entry?;
                let kind = entry.file_type()?;
                let path = relative.join(entry.file_name());
                if kind.is_dir() {
                    pending.push(path);
                } else if kind.is_file() {
                    link(&fs::canonicalize(entry.path())?, &self.0.join(path))?;
                }
            }
        }
        Ok(())
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
fn link(target: &Path, at: &Path) -> std::io::Result<()> {
    std::os::unix::fs::symlink(target, at)
}

#[cfg(not(unix))]
fn link(target: &Path, at: &Path) -> std::io::Result<()> {
    fs::copy(target, at).map(|_| ())
}

/// One candidate case read from a FILE.
struct Candidate {
    /// The FILE as the command line gives it.
    file: String,
    program: Program,
    /// The case as a document of one case states it.
    table: Table,
}

/// A row of a FILE that is not a case of the flow.
fn unread_row(file: &str, detail: String) -> Value {
    json!({
        "file": file,
        "id": null,
        "outcome": "refused",
        "stage": "case-document",
        "reason": "case-document",
        "detail": detail,
    })
}

/// The `refused` document of a command that could not ask its question at `stage`.
fn refused(stage: &str, detail: &str, spec: Option<&Value>, candidates: Vec<Value>) -> Value {
    json!({
        "schema": ADMIT_SCHEMA,
        "version": ADMIT_VERSION,
        "k_rust_revision": crate::k_rust_revision(),
        "spec": spec.cloned().unwrap_or(Value::Null),
        "refusal": {"stage": stage, "detail": detail},
        "candidates": candidates,
    })
}

/// [`refused`] with the refusal's `reason` where it states one, as the refusals of `--compare` do
/// but for a behavioral domain's (stage `projection`, as `--mutations` refuses one).
fn refused_for(
    stage: &str,
    reason: Option<&str>,
    detail: &str,
    spec: Option<&Value>,
    candidates: Vec<Value>,
) -> Value {
    let mut document = refused(stage, detail, spec, candidates);
    if let Some(reason) = reason {
        document["refusal"] = json!({"stage": stage, "reason": reason, "detail": detail});
    }
    document
}

/// `kink-flow admit`: the admit document and the exit status (module docs).
#[must_use]
pub fn command(
    manifest: &FlowManifest,
    options: &AdmitOptions,
    front: &FrontEnd<'_>,
) -> (Value, u8) {
    let mut status = EXIT_YES;
    let mut unread = BTreeMap::new();
    let mut candidates = Vec::new();
    let mut documents = BTreeSet::new();
    for (index, path) in options.candidates.iter().enumerate() {
        let file = path.display().to_string();
        match manifest.document_cases(path) {
            Err(error) => {
                status = EXIT_UNASKED;
                unread.insert(index, unread_row(&file, error.to_string()));
            }
            Ok(cases) => {
                let document = cases
                    .first()
                    .and_then(|(program, _)| program.case.clone())
                    .unwrap_or_default();
                if !documents.insert(document) {
                    continue;
                }
                for (program, table) in cases {
                    candidates.push((
                        index,
                        Candidate {
                            file: file.clone(),
                            program,
                            table,
                        },
                    ));
                }
            }
        }
    }
    let corpus: Vec<Program> = manifest
        .programs
        .iter()
        .filter(|program| {
            program
                .case
                .as_ref()
                .is_none_or(|case| !documents.contains(case))
        })
        .cloned()
        .collect();
    // A candidate whose id a listed program of the corpus gives cannot be told from it.
    let corpus_ids: BTreeSet<&str> = corpus.iter().map(|p| p.id.as_str()).collect();
    candidates.retain(|(index, candidate)| {
        if corpus_ids.contains(candidate.program.id.as_str()) {
            status = EXIT_UNASKED;
            unread.insert(
                *index,
                unread_row(
                    &candidate.file,
                    format!(
                        "a program of the corpus has the id `{}`, which the candidate would have",
                        candidate.program.id
                    ),
                ),
            );
            false
        } else {
            true
        }
    });
    let ordered = |rows: Vec<(usize, Value)>, unread: &BTreeMap<usize, Value>| {
        let mut all: Vec<(usize, Value)> = unread
            .iter()
            .map(|(index, row)| (*index, row.clone()))
            .chain(rows)
            .collect();
        all.sort_by_key(|(index, _)| *index);
        all.into_iter().map(|(_, row)| row).collect::<Vec<_>>()
    };
    if candidates.is_empty() {
        let document = refused(
            "case-document",
            "no FILE is a case document of the flow",
            None,
            ordered(Vec::new(), &unread),
        );
        return (document, EXIT_UNASKED);
    }
    // The mutation list and the corpus record are read before anything runs: one that cannot be
    // read refuses the command, as it refuses `run`.
    let kill_list = match options
        .mutations
        .as_deref()
        .map(|path| KillList::read(manifest, path, options.lock.as_deref()))
        .transpose()
    {
        Ok(list) => list,
        Err((stage, detail)) => {
            return (
                refused(stage, &detail, None, ordered(Vec::new(), &unread)),
                EXIT_UNASKED,
            );
        }
    };
    // `--compare` needs an implementation to run, which no candidate changes.
    if options.compare && manifest.implementations.is_empty() {
        return (
            refused_for(
                "admit",
                Some("no-implementation"),
                "--compare runs the flow's implementations on each admitted candidate, and the \
                 manifest declares no [[implementation]]",
                None,
                ordered(Vec::new(), &unread),
            ),
            EXIT_UNASKED,
        );
    }
    // What refuses compare's run before it asks anything, and reads only the declarations, is
    // asked before any candidate runs (`crate::compare::declared_refusal`).
    if options.compare
        && let Some((reason, detail)) = crate::compare::declared_refusal(
            manifest,
            front
                .implementations
                .map(|vocabulary| vocabulary as &dyn crate::compare::Vocabulary),
        )
    {
        return (
            refused_for(
                "compare",
                Some(reason),
                &detail,
                None,
                ordered(Vec::new(), &unread),
            ),
            EXIT_UNASKED,
        );
    }
    let scratch = match Scratch::new().and_then(|scratch| {
        scratch
            .mirror(&cache_directory(manifest, options.cache.as_deref()))
            .map(|()| scratch)
    }) {
        Ok(scratch) => scratch,
        Err(error) => {
            let detail = format!("no scratch cache for the candidates' runs: {error}");
            return (
                refused("cache", &detail, None, ordered(Vec::new(), &unread)),
                EXIT_UNASKED,
            );
        }
    };
    let cache = Some(scratch.0.clone());

    // One tier-1 coverage of the corpus followed by every candidate.
    if let Some(progress) = front.progress {
        progress(&format!(
            "admit: the tier-1 coverage of the corpus's {} and {}",
            crate::search::plural(corpus.len(), "case"),
            crate::search::plural(candidates.len(), "candidate"),
        ));
    }
    let mut overlay = manifest.clone();
    overlay.programs = corpus.clone();
    overlay
        .programs
        .extend(candidates.iter().map(|(_, c)| c.program.clone()));
    let (coverage, _) = crate::coverage::coverage_front(
        &overlay,
        &CoverageOptions {
            cache: cache.clone(),
            tier: Tier::One,
            ..CoverageOptions::default()
        },
        front,
        None,
    );
    let mut coverage = front.annotated(coverage);
    crate::coverage::derive(&mut coverage, front.spelling);
    if coverage["spec"]["outcome"] == "refused" {
        let detail = coverage["spec"]["detail"]
            .as_str()
            .unwrap_or_default()
            .to_owned();
        return (
            refused(
                "specification",
                &detail,
                Some(&coverage["spec"]),
                ordered(Vec::new(), &unread),
            ),
            EXIT_UNASKED,
        );
    }
    let corpus_set: BTreeSet<String> = corpus.iter().map(|p| p.id.clone()).collect();
    let rows: BTreeMap<String, Value> = coverage["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|row| row["id"].as_str().map(|id| (id.to_owned(), row.clone())))
        .collect();
    let admitted: Vec<&Candidate> = candidates
        .iter()
        .map(|(_, candidate)| candidate)
        .filter(|candidate| {
            rows.get(&candidate.program.id).is_some_and(|row| {
                row["class"] != ResultClass::Refused.as_str()
                    && !ResultClass::states_rejection(&row["class"])
            })
        })
        .collect();
    let mut newly = coverage_newly(&coverage, &corpus_set);
    let mut families = coverage_families(&coverage);
    match pattern_newly(
        manifest,
        front,
        &corpus,
        &admitted,
        cache.as_deref(),
        &corpus_set,
    ) {
        Ok((entries, family)) => {
            for (id, list) in entries {
                newly.entry(id).or_default().extend(list);
            }
            families.insert("patterns".into(), family);
        }
        Err((stage, detail)) => {
            return (
                refused(
                    stage,
                    &detail,
                    Some(&coverage["spec"]),
                    ordered(Vec::new(), &unread),
                ),
                EXIT_UNASKED,
            );
        }
    }
    // A corpus case whose baseline is undecided holds no record, so each of its cells is
    // unknown (`prune`, "What is never prunable"): it may discharge what a candidate does.
    let undecided: Vec<String> = corpus
        .iter()
        .filter(|program| {
            rows.get(&program.id).is_some_and(|row| {
                row["class"] == ResultClass::Timeout.as_str()
                    || row["class"] == ResultClass::Unknown.as_str()
            })
        })
        .map(|program| program.id.clone())
        .collect();
    // Whether the definition declares a `finished` end: a K flow's `[[end]]` or the front end
    // says so (`compare`'s vocabulary), or a run shows one.
    let declares_finished = manifest.declares_finished_end()
        || front
            .implementations
            .is_some_and(crate::compare::Vocabulary::declares_finished_end)
        || rows.values().any(|row| {
            row["ends"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|end| end["declared"] == "finished")
        });
    // The kills of the mutation list, judged on each candidate a mutant runs: one whose baseline
    // is comparable, and one whose met statement says the specification rejects it at parse
    // (a grammar mutant that parses it runs it alone).
    let mut kills = match &kill_list {
        None => BTreeMap::new(),
        Some(list) => {
            let comparable: Vec<&Candidate> = candidates
                .iter()
                .map(|(_, candidate)| candidate)
                .filter(|candidate| {
                    rows.get(&candidate.program.id).is_some_and(|row| {
                        row["class"] == ResultClass::Comparable.as_str()
                            || (row["class"] == ResultClass::Rejected.as_str()
                                && candidate.program.rejected == Some(RejectedStage::Parse))
                    })
                })
                .collect();
            let only = &options.only;
            match mutation_kills(
                manifest,
                front,
                &corpus,
                &comparable,
                &scratch.0,
                list,
                only,
            ) {
                Ok(kills) => kills,
                Err((stage, detail)) => {
                    return (
                        refused(
                            stage,
                            &detail,
                            Some(&coverage["spec"]),
                            ordered(Vec::new(), &unread),
                        ),
                        EXIT_UNASKED,
                    );
                }
            }
        }
    };
    if let Some(list) = &kill_list {
        let mut family = json!({
            "computed": true,
            "reason": null,
            "list": list.path,
            "corpus": if list.lock.is_some() { "lock" } else { "run" },
        });
        if !options.only.is_empty() {
            family["only"] = json!(options.only);
        }
        families.insert("mutations".into(), family);
    }
    // Compare's run of the flow's implementations on the candidates it asks about.
    let mut compared = match options.compare {
        false => None,
        true => match candidates_compared(manifest, front, &candidates, &rows, options, &scratch.0)
        {
            Ok(compared) => Some(compared),
            Err((stage, reason, detail)) => {
                return (
                    refused_for(
                        stage,
                        reason.as_deref(),
                        &detail,
                        Some(&coverage["spec"]),
                        ordered(Vec::new(), &unread),
                    ),
                    EXIT_UNASKED,
                );
            }
        },
    };
    let mut out = Vec::new();
    for (index, candidate) in &candidates {
        let row = rows
            .get(&candidate.program.id)
            .cloned()
            .unwrap_or(Value::Null);
        let (mut value, row_status) = candidate_row(candidate, &row, options, declares_finished);
        if value["outcome"] != "refused" {
            let mut entries = newly.remove(&candidate.program.id).unwrap_or_default();
            for entry in &mut entries {
                with_undecided(entry, &undecided);
            }
            value["newly_discharged"] = Value::Array(entries);
            if kill_list.is_some() {
                let judged = kills.remove(&candidate.program.id).unwrap_or_default();
                value["kills"] = Value::Array(judged.kills);
                value["newly_killed"] = Value::Array(judged.newly_killed);
                value["kills_undecided"] = Value::Array(judged.undecided);
            }
            if let Some(compared) = &mut compared {
                let (part, part_status) = compared
                    .remove(&candidate.program.id)
                    .unwrap_or((Value::Null, EXIT_UNASKED));
                value["compare"] = part;
                status = exit_join(status, part_status);
            }
        }
        status = exit_join(status, row_status);
        out.push((*index, value));
    }
    let cached = coverage["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|row| {
            row["id"].as_str().is_some_and(|id| corpus_set.contains(id)) && row["cached"] == true
        })
        .count();
    let document = json!({
        "schema": ADMIT_SCHEMA,
        "version": ADMIT_VERSION,
        "k_rust_revision": crate::k_rust_revision(),
        "spec": coverage["spec"],
        "result_cache": coverage["result_cache"],
        "corpus": {"programs": corpus.len(), "cached": cached},
        "families": families,
        "candidates": ordered(out, &unread),
    });
    (document, status)
}

/// `entry`'s `corpus_unknown` with the corpus cases of an undecided baseline, `undecided`.
fn with_undecided(entry: &mut Value, undecided: &[String]) {
    if undecided.is_empty() {
        return;
    }
    let mut unknown: Vec<String> = entry["corpus_unknown"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|id| id.as_str().map(str::to_owned))
        .collect();
    for id in undecided {
        if !unknown.contains(id) {
            unknown.push(id.clone());
        }
    }
    entry["corpus_unknown"] = json!(unknown);
}

/// What the flow says of a candidate whose baseline row is `row` and that today's admission
/// admitted: `(outcome, stage, reason, detail)`, by `compare`'s acceptance of the definition's
/// ends (`crate::compare::ends_acceptance_of`, `declares_finished` whether the definition
/// declares a `finished` end): an end reached at the corpus's stop is accepted by the stop and
/// one of a declared `refused` class is rejected by the declaration, whatever else the
/// definition declares; an end of no declared class (`none`, a gap) is rejected only where the
/// definition declares a `finished` end, and without one it is not told from an end the run
/// completed at, so the candidate is `unknown` (`no-finished-end`).
fn outcome(
    row: &Value,
    declares_finished: bool,
) -> (
    &'static str,
    Option<&'static str>,
    Option<String>,
    Option<String>,
) {
    let class = row["class"].as_str().unwrap_or("error");
    if class != ResultClass::Comparable.as_str() {
        let reason = if class == ResultClass::ComparablePrefix.as_str() {
            "no-end"
        } else {
            class
        };
        return (
            "unknown",
            None,
            Some(reason.to_owned()),
            row["cause"].as_str().map(str::to_owned),
        );
    }
    match row_acceptance(row, declares_finished) {
        Acceptance::Accepted => ("accepted", None, None, None),
        Acceptance::Rejected => ("rejected", Some("end"), None, None),
        Acceptance::NotCompared(why) => (
            "unknown",
            None,
            Some(why.reason().to_owned()),
            Some(why.detail()),
        ),
    }
}

/// The row of `candidate`, whose baseline row in the overlay's coverage is `row`, and its status
/// (`declares_finished` as [`outcome`]).
fn candidate_row(
    candidate: &Candidate,
    row: &Value,
    options: &AdmitOptions,
    declares_finished: bool,
) -> (Value, u8) {
    let class = row["class"].as_str().unwrap_or("error");
    let mut value = json!({
        "file": candidate.file,
        "id": candidate.program.id,
        "class": class,
        "cause": row["cause"],
    });
    if class == ResultClass::Refused.as_str() {
        // `results::program_row` writes a refusal's cause as `STAGE/REASON: DETAIL`.
        let cause = row["cause"].as_str().unwrap_or_default();
        let (head, detail) = cause.split_once(": ").unwrap_or(("", cause));
        let (stage, reason) = head.split_once('/').unwrap_or((head, ""));
        value["outcome"] = json!("refused");
        value["stage"] = json!(stage);
        value["reason"] = json!(reason);
        value["detail"] = json!(detail);
        return (value, EXIT_YES);
    }
    // A case that states its rejection before its run (a case document at the K level, whose
    // texts are parsed; krs's case reader refuses `rejected`, PJ-32) has the class `rejected` or
    // `accepted`, and its outcome is admission's: rejected at the stage it states (`parse` or
    // `input`, as `end` is the stage of a rejection read from the ends), with the refusal's reason
    // and detail from its cause (`STAGE/REASON: DETAIL`, as a refusal's), or accepted, an unmet
    // statement, with its expectation.
    let status = if class == ResultClass::Rejected.as_str() {
        let cause = row["cause"].as_str().unwrap_or_default();
        let (head, detail) = cause.split_once(": ").unwrap_or(("", cause));
        let reason = head.split_once('/').map_or("", |(_, reason)| reason);
        value["outcome"] = json!("rejected");
        value["stage"] = json!(candidate.program.rejected.map(RejectedStage::as_str));
        value["reason"] = json!(reason);
        value["detail"] = json!(detail);
        value["expectation"] = row["expectation"].clone();
        EXIT_YES
    } else if class == ResultClass::Accepted.as_str() {
        value["outcome"] = json!("accepted");
        value["expectation"] = row["expectation"].clone();
        EXIT_NO
    } else {
        ends_row(&mut value, row, class, declares_finished)
    };
    let (fragment, provenance) = fragment(&candidate.table, &options.provenance);
    if let Some(provenance) = provenance {
        value["provenance"] = provenance.value();
    }
    value["fragment"] = json!(fragment);
    (value, status)
}

/// The members of `value`, the row of a candidate whose baseline row is `row` (of class `class`,
/// neither refused nor stated rejected), read from its ends ([`outcome`]), with its expectation;
/// returns its exit status.
fn ends_row(value: &mut Value, row: &Value, class: &str, declares_finished: bool) -> u8 {
    let mut status = EXIT_YES;
    let (outcome, stage, reason, detail) = outcome(row, declares_finished);
    if outcome == "unknown" {
        status = if class == ResultClass::Error.as_str() {
            EXIT_UNASKED
        } else {
            EXIT_UNANSWERED
        };
    }
    value["outcome"] = json!(outcome);
    value["stage"] = json!(stage);
    value["reason"] = json!(reason);
    value["detail"] = json!(detail);
    if !row["ends"].is_null() {
        value["ends"] = row["ends"].clone();
    }
    if let Some(expectation) = row.get("expectation") {
        status = exit_join(
            status,
            match expectation["verdict"].as_str() {
                Some("unmet") => EXIT_NO,
                Some("inconclusive") => EXIT_UNANSWERED,
                _ => EXIT_YES,
            },
        );
        value["expectation"] = expectation.clone();
    }
    status
}

/// The printed fragment of a candidate whose case, as a document of one case, is `table`: that
/// document with `provenance` the candidate's own, each member `flags` states replaced by the
/// flag's; none where neither states one, since a case document refuses an empty one. Returns
/// the TOML text and the provenance it carries.
///
/// The text states `provenance` first, as one inline table (`provenance = { .. }`), then the
/// case's other plain keys (`start_sort`), then its tables in the order `inputs`, `expect`,
/// `expect_for`, then any other in key order: the fragment is pasted as a case document, read
/// from where the case came from to what it states. A TOML table encodes its keys in sorted
/// order, so each part is encoded alone and the parts are joined: every key line comes before
/// the first table header, where it belongs to the document's root, and each table part starts
/// at its own header, so the joined text is one document of the same keys.
#[must_use]
pub fn fragment(table: &Table, flags: &Provenance) -> (String, Option<Provenance>) {
    let own = table.get("provenance").and_then(toml::Value::as_table);
    let member = |key: &str, flag: &Option<String>| {
        flag.clone().or_else(|| {
            own.and_then(|own| own.get(key))
                .and_then(toml::Value::as_str)
                .map(str::to_owned)
        })
    };
    let provenance = Provenance {
        found_by: member("found_by", &flags.found_by),
        reason: member("reason", &flags.reason),
    };
    let provenance = (provenance != Provenance::default()).then_some(provenance);
    let mut table = table.clone();
    table.remove("provenance");
    let encode = |part: &Table| toml::to_string(part).expect("a case document's values encode");
    let mut parts = Vec::new();
    if let Some(provenance) = &provenance {
        let members = provenance
            .table()
            .into_iter()
            .map(|(key, value)| format!("{key} = {value}"))
            .collect::<Vec<_>>()
            .join(", ");
        parts.push(format!("provenance = {{ {members} }}\n"));
    }
    let (tables, plain): (Table, Table) =
        table.into_iter().partition(|(_, value)| value.is_table());
    if !plain.is_empty() {
        parts.push(encode(&plain));
    }
    let mut tables = tables.into_iter().collect::<Vec<_>>();
    let rank = |key: &str| {
        ["inputs", "expect", "expect_for"]
            .iter()
            .position(|first| *first == key)
            .unwrap_or(usize::MAX)
    };
    tables.sort_by(|(a, _), (b, _)| rank(a).cmp(&rank(b)).then_with(|| a.cmp(b)));
    for (key, value) in tables {
        parts.push(encode(&Table::from_iter([(key, value)])));
    }
    (parts.join("\n"), provenance)
}

/// What the overlay's coverage document says of each family a baseline run decides, and of
/// those it does not compute (`mutations`, `flips`).
fn coverage_families(coverage: &Value) -> serde_json::Map<String, Value> {
    let mut families = serde_json::Map::new();
    families.insert(
        "mutations".into(),
        json!({"computed": false, "reason": MUTATIONS_NOT_COMPUTED}),
    );
    for family in TIER_ONE {
        let value = &coverage["families"][family];
        families.insert(
            family.into(),
            if value.is_null() || !value["items"].is_array() {
                json!({
                    "computed": false,
                    "reason": value["reason"].as_str().unwrap_or(
                        "coverage derives no item of the family under the flow's settings \
                         (rule windows and syntax paths need [coverage] depth above 1)"
                    ),
                })
            } else {
                json!({"computed": true, "reason": null})
            },
        );
    }
    families.insert(
        "flips".into(),
        json!({"computed": false, "reason": FLIPS_NOT_COMPUTED}),
    );
    families.insert(
        "arguments".into(),
        json!({"computed": true, "reason": null}),
    );
    families
}

/// The newly discharged obligations of each candidate, by its id.
type Newly = BTreeMap<String, Vec<Value>>;

/// One newly discharged obligation, as a candidate's row lists it.
fn entry(family: &str, item: &Value, corpus_unknown: &[String]) -> Value {
    let mut entry = json!({"family": family, "item": item});
    if !corpus_unknown.is_empty() {
        entry["corpus_unknown"] = json!(corpus_unknown);
    }
    entry
}

/// The obligations of the overlay's coverage document that each program not in `corpus` newly
/// discharges, by program id (module docs).
fn coverage_newly(coverage: &Value, corpus: &BTreeSet<String>) -> Newly {
    let mut newly: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    let rules = coverage["families"]["rules"]["items"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    for family in TIER_ONE {
        let value = &coverage["families"][family];
        let binders = value["binders"].as_array().map_or(&[][..], Vec::as_slice);
        for item in value["items"].as_array().into_iter().flatten() {
            let reading = crate::coverage::cover_cells(family, item, binders, rules);
            for (id, unknown) in newly_by(&reading, corpus) {
                newly
                    .entry(id)
                    .or_default()
                    .push(entry(family, &item["id"], &unknown));
            }
        }
    }
    for family in crate::coverage::FAMILIES {
        for item in coverage["families"][family]["items"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let reading = crate::coverage::argument_cells(item);
            for (id, unknown) in newly_by(&reading, corpus) {
                newly
                    .entry(id)
                    .or_default()
                    .push(entry("arguments", &item["id"], &unknown));
            }
        }
    }
    newly
}

/// The programs not in `corpus` that newly discharge the obligation `reading` states, each with
/// the corpus cases whose cell on it is unknown. A program newly discharges a single-case
/// obligation when it is a decided discharger and no corpus case is; a pair obligation when a
/// pair over the corpus and it discharges it and no pair over the corpus does. An obligation that
/// names no discharger (`unnamed`) is attributed to none.
fn newly_by(reading: &Reading, corpus: &BTreeSet<String>) -> Vec<(String, Vec<String>)> {
    let in_corpus = |ids: &[String]| {
        ids.iter()
            .filter(|id| corpus.contains(*id))
            .cloned()
            .collect::<Vec<_>>()
    };
    match reading {
        Reading::Obligation(Cells {
            dischargers,
            unknown,
            unnamed,
        }) => {
            if *unnamed || dischargers.iter().any(|id| corpus.contains(id)) {
                return Vec::new();
            }
            let unknown = in_corpus(unknown);
            dischargers
                .iter()
                .map(|id| (id.clone(), unknown.clone()))
                .collect()
        }
        Reading::Pairs(PairCells { pairs, unknown, .. }) => {
            let over = |side: &[String], with: Option<&str>| {
                side.iter()
                    .any(|id| corpus.contains(id) || with == Some(id.as_str()))
            };
            if pairs
                .iter()
                .any(|[held, refuted]| over(held, None) && over(refuted, None))
            {
                return Vec::new();
            }
            let unknown = in_corpus(unknown);
            let mut programs = BTreeSet::new();
            for [held, refuted] in pairs {
                for id in held
                    .iter()
                    .chain(refuted)
                    .filter(|id| !corpus.contains(*id))
                {
                    if over(held, Some(id)) && over(refuted, Some(id)) {
                        programs.insert(id.clone());
                    }
                }
            }
            programs
                .into_iter()
                .map(|id| (id, unknown.clone()))
                .collect()
        }
        Reading::None | Reading::Refuted(_) => Vec::new(),
    }
}

/// The patterns family: the declared patterns each admitted candidate newly discharges, by
/// candidate id, and the family's entry. A lazy query of the corpus alone gives each pattern's
/// corpus dischargers; a `--full` query of the admitted candidates alone, of the patterns the
/// corpus does not discharge, gives each candidate's hits. Claims (`programs`) name corpus
/// programs and state nothing of a candidate, and `expect = "no"` states no obligation, so the
/// queries ask each pattern without them. The error is the stage and the detail of a refusal.
fn pattern_newly(
    manifest: &FlowManifest,
    front: &FrontEnd<'_>,
    corpus: &[Program],
    admitted: &[&Candidate],
    cache: Option<&Path>,
    corpus_set: &BTreeSet<String>,
) -> Result<(Newly, Value), (&'static str, String)> {
    let mut newly: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    if manifest.patterns.is_empty() {
        return Ok((
            newly,
            json!({"computed": false, "reason": "the manifest declares no patterns"}),
        ));
    }
    let list = crate::pattern::declared_patterns(manifest, None, front.krs_patterns)
        .map_err(|error| ("patterns", error.to_string()))?;
    let obligations: Vec<_> = list
        .patterns
        .iter()
        .filter(|entry| entry.expect != Some(PatternExpect::No))
        .map(|entry| crate::pattern::PatternEntry {
            programs: None,
            expect: None,
            ..entry.clone()
        })
        .collect();
    if admitted.is_empty() || obligations.is_empty() {
        return Ok((newly, json!({"computed": true, "reason": null})));
    }
    let verb = front.spelling.verb(crate::Verb::Query);
    let ask = |programs: Vec<Program>, patterns: Vec<crate::pattern::PatternEntry>, full: bool| {
        let mut overlay = manifest.clone();
        overlay.programs = programs;
        let (document, _) = crate::query::query_spelled(
            &overlay,
            &PatternList { patterns },
            &QueryOptions {
                cache: cache.map(Path::to_path_buf),
                full,
                no_explain: true,
                ..QueryOptions::default()
            },
            &verb,
        );
        if document["spec"]["outcome"] == "refused" {
            return Err((
                "patterns",
                format!(
                    "the query of the patterns is refused: {}",
                    document["spec"]["detail"].as_str().unwrap_or_default()
                ),
            ));
        }
        Ok(document)
    };
    let mut corpus_unknown: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut open = Vec::new();
    if corpus.is_empty() {
        open.clone_from(&obligations);
    } else {
        let document = ask(corpus.to_vec(), obligations.clone(), false)?;
        for obligation in document["obligations"].as_array().into_iter().flatten() {
            let Reading::Obligation(cells) = crate::query::hit_cells(obligation) else {
                continue;
            };
            if cells.unnamed || cells.dischargers.iter().any(|id| corpus_set.contains(id)) {
                continue;
            }
            if let Some(entry) = obligations
                .iter()
                .find(|entry| obligation["id"] == entry.id.as_str())
            {
                open.push(entry.clone());
                corpus_unknown.insert(entry.id.clone(), cells.unknown);
            }
        }
    }
    if open.is_empty() {
        return Ok((newly, json!({"computed": true, "reason": null})));
    }
    let programs = admitted.iter().map(|c| c.program.clone()).collect();
    let document = ask(programs, open, true)?;
    for obligation in document["obligations"].as_array().into_iter().flatten() {
        let Reading::Obligation(cells) = crate::query::hit_cells(obligation) else {
            continue;
        };
        let id = obligation["id"].as_str().unwrap_or_default();
        let unknown = corpus_unknown.get(id).cloned().unwrap_or_default();
        for program in cells.dischargers {
            newly
                .entry(program)
                .or_default()
                .push(entry("patterns", &obligation["id"], &unknown));
        }
    }
    Ok((newly, json!({"computed": true, "reason": null})))
}

/// Why compare asks nothing of a candidate that states that the definition rejects it before it
/// runs where admission admits it (class `accepted`: its statement is unmet).
const UNMET_NOT_RUN: &str = "the candidate states that the definition rejects it before it runs, \
     and admission admits it: by its statement it runs nothing, so the definition states neither \
     an end nor whether it accepts the candidate, and no implementation is asked";

/// What a refusal of `--compare` states: its stage, its reason where it has one, its detail.
type CompareRefusal = (&'static str, Option<String>, String);

/// What compare says of each candidate it asks about, by id, with its status (module docs,
/// "Comparing implementations"): `{rows, pairs, summary, not_run}`, its part of one compare run
/// of the flow's implementations on every candidate whose baseline row (`rows`, by id) is neither
/// refused nor an unmet statement ([`crate::compare::candidates`], [`crate::compare::program_part`]),
/// over the scratch cache `scratch` and caching the answers in the flow's cache. An unmet
/// statement's part has no row and no pair, and `not_run` says why; every other's `not_run` is
/// null.
fn candidates_compared(
    manifest: &FlowManifest,
    front: &FrontEnd<'_>,
    candidates: &[(usize, Candidate)],
    rows: &BTreeMap<String, Value>,
    options: &AdmitOptions,
    scratch: &Path,
) -> Result<BTreeMap<String, (Value, u8)>, CompareRefusal> {
    let class = |candidate: &Candidate| {
        rows.get(&candidate.program.id)
            .and_then(|row| row["class"].as_str())
            .map(str::to_owned)
    };
    let asked = candidates
        .iter()
        .map(|(_, candidate)| candidate)
        .filter(|candidate| {
            class(candidate).is_some_and(|class| {
                class != ResultClass::Refused.as_str() && class != ResultClass::Accepted.as_str()
            })
        })
        .collect::<Vec<_>>();
    if let Some(progress) = front.progress {
        progress(&format!(
            "admit: compare's run of the flow's implementations on {}",
            crate::search::plural(asked.len(), "candidate")
        ));
    }
    // The overlay holds the candidates alone, its behavioral domains resolved over them as a
    // `compare` of a corpus resolves them over its programs.
    let mut overlay = unresolved(manifest);
    overlay.programs = asked.iter().map(|c| c.program.clone()).collect();
    let overlay = match crate::domain::resolve(&overlay, front.pattern_sources(), Some(scratch)) {
        Ok(resolved) => resolved.unwrap_or(overlay),
        Err(error) => return Err(("projection", None, error.to_string())),
    };
    let answers = cache_directory(manifest, options.cache.as_deref());
    let document = crate::compare::candidates(
        &overlay,
        scratch,
        &answers,
        front
            .implementations
            .map(|vocabulary| vocabulary as &dyn crate::compare::Vocabulary),
    );
    // What refuses `compare` refuses the command: it could not ask.
    let refusal = &document["refusal"];
    if refusal.is_object() {
        return Err((
            "compare",
            refusal["reason"].as_str().map(str::to_owned),
            refusal["detail"].as_str().unwrap_or_default().to_owned(),
        ));
    }
    if document["spec"]["outcome"] == "refused" {
        return Err((
            "specification",
            None,
            document["spec"]["detail"]
                .as_str()
                .unwrap_or_default()
                .to_owned(),
        ));
    }
    if document["cache_error"] == true {
        return Err((
            "compare",
            Some("cache".to_owned()),
            "a record of a candidate's baseline could not be written in the command's scratch \
             cache"
                .to_owned(),
        ));
    }
    let mut out = BTreeMap::new();
    for (_, candidate) in candidates {
        let id = candidate.program.id.as_str();
        let mut part = crate::compare::program_part(&overlay, &document, id);
        let status = if asked.iter().any(|asked| asked.program.id == id) {
            part["not_run"] = Value::Null;
            crate::compare::answered_status(&part)
        } else if class(candidate).as_deref() == Some(ResultClass::Accepted.as_str()) {
            part["not_run"] = json!({"reason": "unmet-statement", "detail": UNMET_NOT_RUN});
            EXIT_YES
        } else {
            continue;
        };
        out.insert(id.to_owned(), (part, status));
    }
    Ok(out)
}

/// The mutation list `--mutations` names, read and checked against the flow, with the corpus
/// record `--lock` names, if any ([`mutation_kills`]).
struct KillList {
    list: MutationList,
    /// The list's path as the command line gives it.
    path: String,
    lock: Option<Lock>,
}

impl KillList {
    /// Read the list at `path` and the record at `lock`. A list that does not decode or names a
    /// projection the flow does not have is refused at `mutations`, as `run` refuses it; a record
    /// that does not decode, is another definition's or records no `[run]` section, at `lock`.
    fn read(
        manifest: &FlowManifest,
        path: &Path,
        lock: Option<&Path>,
    ) -> Result<Self, (&'static str, String)> {
        let list = MutationList::read(path)
            .and_then(|list| list.check_projections(manifest).map(|()| list))
            .map_err(|error| ("mutations", error.to_string()))?;
        let lock = lock
            .map(|file| {
                let lock = Lock::read(file)
                    .and_then(|lock| lock.for_definition(manifest.definition.as_deref()))
                    .map_err(|detail| ("lock", detail))?;
                if lock.records() {
                    Ok(lock)
                } else {
                    Err((
                        "lock",
                        format!(
                            "{}: it records no [run] section, so it states nothing the corpus \
                             kills; run the flow's `run` with this --lock first, or leave --lock \
                             out to compute it",
                            file.display()
                        ),
                    ))
                }
            })
            .transpose()?;
        Ok(Self {
            list,
            path: path.display().to_string(),
            lock,
        })
    }
}

/// The projection name of a flow that declares none: its one projection is the run's own row
/// (prune reads `expect = { default = .. }` so).
const DEFAULT_PROJECTION: &str = "default";

/// One verdict of a run row under one projection: its `(projection, status, reason, direction)`.
type Verdict = (String, String, Value, Value);

/// The verdicts of a `run` row under each projection the run judged: the entries of its
/// `projections` in a flow that declares `[[projection]]` (`declares`; none where every
/// projection is a snapshot), else the row's own under [`DEFAULT_PROJECTION`]. A row with no
/// `projections` in such a flow is one no program decides (a refusal before any run, such as an
/// invalid mutation's), which has its status under every projection the run lists: those `listed`
/// names. A direction is the entry's where it states one, the row's in a flow that declares none
/// (a grammar row's), and null otherwise (a rule mutant's kill has none).
fn row_verdicts(row: &Value, declares: bool, listed: &[String]) -> Vec<Verdict> {
    let text = |value: &Value| value.as_str().unwrap_or_default().to_owned();
    let direction = |value: &Value| value.get("direction").cloned().unwrap_or(Value::Null);
    if declares {
        let Some(entries) = row["projections"].as_array() else {
            return listed
                .iter()
                .map(|name| {
                    (
                        name.clone(),
                        text(&row["status"]),
                        row["reason"].clone(),
                        Value::Null,
                    )
                })
                .collect();
        };
        entries
            .iter()
            .map(|entry| {
                (
                    text(&entry["name"]),
                    text(&entry["status"]),
                    entry["reason"].clone(),
                    direction(entry),
                )
            })
            .collect()
    } else {
        vec![(
            DEFAULT_PROJECTION.to_owned(),
            text(&row["status"]),
            row["reason"].clone(),
            direction(row),
        )]
    }
}

/// What the corpus kills today: each (mutation, projection)'s status, and the killers a candidate's
/// search starts from.
struct CorpusVerdicts {
    statuses: BTreeMap<(String, String), String>,
    recorded: Recorded,
}

impl CorpusVerdicts {
    /// As the record `lock`'s `[run]` section states them, read as recorded: a row's status in a
    /// flow that declares no projection (`declares`), else its entry's under each projection.
    fn of_lock(lock: &Lock, declares: bool) -> Self {
        let mut statuses = BTreeMap::new();
        for row in &lock.rows {
            if declares {
                for entry in row.projections.iter().flatten() {
                    if let Some(status) = &entry.status {
                        statuses.insert((row.id.clone(), entry.name.clone()), status.clone());
                    }
                }
            } else if let Some(status) = &row.status {
                statuses.insert(
                    (row.id.clone(), DEFAULT_PROJECTION.to_owned()),
                    status.clone(),
                );
            }
        }
        Self {
            statuses,
            recorded: Recorded {
                killers: lock.killers(),
                projections: lock.projection_killers(),
            },
        }
    }

    /// As a `run` of the corpus, whose document is `document`, gives them.
    fn of_run(document: &Value, declares: bool) -> Self {
        let mut statuses = BTreeMap::new();
        let mut recorded = Recorded::default();
        for row in document["mutations"].as_array().into_iter().flatten() {
            let id = row["id"].as_str().unwrap_or_default().to_owned();
            for (projection, status, _, _) in row_verdicts(row, declares, &[]) {
                statuses.insert((id.clone(), projection), status);
            }
            if let Some(killer) = row["killer"].as_str() {
                recorded.killers.insert(id.clone(), killer.to_owned());
            }
            for entry in row["projections"].as_array().into_iter().flatten() {
                if let (Some(name), Some(killer)) =
                    (entry["name"].as_str(), entry["killer"].as_str())
                {
                    recorded
                        .projections
                        .entry(id.clone())
                        .or_default()
                        .insert(name.to_owned(), killer.to_owned());
                }
            }
        }
        Self { statuses, recorded }
    }
}

/// What the mutation list says of one candidate ([`mutation_kills`]): its `kills`,
/// `newly_killed` and `kills_undecided` entries.
#[derive(Default)]
struct CandidateKills {
    kills: Vec<Value>,
    newly_killed: Vec<Value>,
    undecided: Vec<Value>,
}

/// The refusal of a `run` document whose search did not judge the list: a refused specification
/// (`specification`), or a corpus error that stopped it (`mutations`).
fn run_refusal(document: &Value) -> Option<(&'static str, String)> {
    if document["spec"]["outcome"] == "refused" {
        return Some((
            "specification",
            document["spec"]["detail"]
                .as_str()
                .unwrap_or_default()
                .to_owned(),
        ));
    }
    let stopped = &document["stopped"];
    (!stopped.is_null()).then(|| {
        (
            "mutations",
            format!(
                "a corpus error stopped the kill search at `{}` ({})",
                stopped["mutation"].as_str().unwrap_or_default(),
                stopped["reason"].as_str().unwrap_or("no reason")
            ),
        )
    })
}

/// `manifest` with no behavioral domain resolved (`crate::domain`): a session over other programs
/// resolves its own.
fn unresolved(manifest: &FlowManifest) -> FlowManifest {
    let mut manifest = manifest.clone();
    for projection in &mut manifest.projections {
        if let Some(domain) = projection.domain.as_mut() {
            domain.resolved = None;
        }
    }
    manifest
}

/// The kills of `list` on each candidate of `judged` (module docs, "Kills"), by candidate id.
///
/// Each candidate is judged by one `run` session (first-kill, no lock, no stored report, in the
/// scratch cache `cache`) over the corpus and that candidate, which asks each mutation's cell on
/// the candidate ([`KillCells::cell_row`]): the mutation's row over an O that holds the candidate
/// alone, under every listed projection, as `run --full` judges it; for a candidate that states
/// its rejection at parse, a grammar mutant's row over that case alone, judged by its run alone
/// (no other mutant runs it, and has no cell of it). The session holds the corpus
/// because a mutant's bound of polls has the corpus's largest baseline polls as its floor
/// (`run`'s work budget), and it holds no other candidate so that none moves that floor: each
/// candidate is judged as `run` judges it once it alone is added. A projection whose domain does
/// not hold the candidate gives it no cell (the session document's `projection_domains`).
///
/// What the corpus kills today is read from the record's `[run]` section, or computed by a
/// first-kill `run` session of the corpus alone, and its killers are each candidate session's
/// recorded killers, so that its own search starts from them; a candidate session's rows are
/// never read for it, since the candidate may kill first there.
fn mutation_kills(
    manifest: &FlowManifest,
    front: &FrontEnd<'_>,
    corpus: &[Program],
    judged: &[&Candidate],
    cache: &Path,
    kills: &KillList,
    only: &[String],
) -> Result<BTreeMap<String, CandidateKills>, (&'static str, String)> {
    if judged.is_empty() {
        return Ok(BTreeMap::new());
    }
    let declares = !manifest.projections.is_empty();
    let options = RunOptions {
        cache: Some(cache.to_path_buf()),
        only: only.to_vec(),
        ..RunOptions::default()
    };
    let tell = |line: String| {
        if let Some(progress) = front.progress {
            progress(&line);
        }
    };
    // A behavioral domain's ids are checked once, against the flow's pattern list
    // (`crate::domain`); each session resolves its own overlay, so a candidate's membership is
    // decided on its own baseline as a corpus case's is.
    let sources = front.pattern_sources();
    crate::domain::check(&unresolved(manifest), sources)
        .map_err(|error| ("projection", error.to_string()))?;
    let session = |programs: Vec<Program>,
                   recorded: Option<Recorded>,
                   then: Option<&mut crate::search::RunThen<'_>>| {
        let mut overlay = unresolved(manifest);
        overlay.programs = programs;
        let overlay = match crate::domain::resolve(&overlay, sources, Some(cache)) {
            Ok(Some(resolved)) => resolved,
            // The ids were checked above against the same list.
            Ok(None) | Err(_) => overlay,
        };
        let (document, _) = crate::search::run_session(
            &overlay,
            &kills.list,
            &options,
            RunMode::Search,
            front,
            false,
            recorded,
            then,
        );
        document
    };
    let corpus_verdicts = match &kills.lock {
        Some(lock) => CorpusVerdicts::of_lock(lock, declares),
        None => {
            tell(format!(
                "admit: the corpus's kill search of the list (no --lock), on {}",
                crate::search::plural(corpus.len(), "case")
            ));
            let document = session(corpus.to_vec(), None, None);
            if let Some(refusal) = run_refusal(&document) {
                return Err(refusal);
            }
            CorpusVerdicts::of_run(&document, declares)
        }
    };
    let mut out = BTreeMap::new();
    for (place, candidate) in judged.iter().enumerate() {
        let id = candidate.program.id.as_str();
        tell(format!(
            "admit: candidate {} of {}, `{id}`: its cells of the list's mutations",
            place + 1,
            judged.len()
        ));
        let mut judged = CandidateKills::default();
        let mut failed = None;
        let mut then = |document: &Value, _: bool, cells: &mut dyn KillCells| {
            let held = |projection: &str| match &document["projection_domains"][projection] {
                Value::Array(ids) => ids.iter().any(|held| held == id),
                _ => true,
            };
            // The candidate's membership of a behavioral domain not decided (the session's
            // `projection_domains_undecided`): its cells there are no kill and no agreement.
            let undecided = |projection: &str| {
                document["projection_domains_undecided"][projection]
                    .as_array()
                    .is_some_and(|entries| entries.iter().any(|entry| entry["program"] == id))
            };
            for own in document["mutations"].as_array().into_iter().flatten() {
                let mutation = own["id"].as_str().unwrap_or_default();
                // The row's place in the list (`--only` leaves the other mutations out of the
                // document's rows).
                let Some(index) = cells.list_index(mutation) else {
                    failed = Some((
                        "mutations",
                        format!("the run's row `{mutation}` is no mutation of the list"),
                    ));
                    return;
                };
                let row = match cells.cell_row(index, id) {
                    Ok(Some(row)) if row["id"] == mutation => row,
                    Ok(Some(row)) => {
                        failed = Some((
                            "mutations",
                            format!(
                                "the cell asked of `{mutation}` is the row of `{}`",
                                row["id"].as_str().unwrap_or_default()
                            ),
                        ));
                        return;
                    }
                    Ok(None) => continue,
                    Err(row) => {
                        failed = Some((
                            "mutations",
                            format!(
                                "a corpus error met judging `{mutation}` on `{id}`: {}",
                                row["reason"].as_str().unwrap_or("no reason")
                            ),
                        ));
                        return;
                    }
                };
                // The session's own row lists the projections the run judges under.
                let listed = own["projections"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|entry| entry["name"].as_str().map(str::to_owned))
                    .collect::<Vec<_>>();
                for (projection, status, reason, direction) in row_verdicts(&row, declares, &listed)
                {
                    if undecided(&projection) {
                        judged.undecided.push(json!({
                            "mutation": mutation,
                            "projection": projection,
                            "status": "unknown",
                            "reason": crate::projected::DOMAIN_UNDECIDED_VERDICT,
                        }));
                        continue;
                    }
                    if !held(&projection) {
                        continue;
                    }
                    match status.as_str() {
                        "killed" => {
                            let corpus = corpus_verdicts
                                .statuses
                                .get(&(mutation.to_owned(), projection.clone()))
                                .map_or("not-recorded", String::as_str);
                            let entry = json!({
                                "mutation": mutation,
                                "projection": projection,
                                "direction": direction,
                            });
                            if corpus != "killed" {
                                let mut newly = entry.clone();
                                newly["corpus"] = json!(corpus);
                                judged.newly_killed.push(newly);
                            }
                            judged.kills.push(entry);
                        }
                        "unknown" | "timeout" | "error" | "undecided" => {
                            judged.undecided.push(json!({
                                "mutation": mutation,
                                "projection": projection,
                                "status": status,
                                "reason": reason,
                            }));
                        }
                        _ => {}
                    }
                }
            }
        };
        let mut programs = corpus.to_vec();
        programs.push(candidate.program.clone());
        let document = session(
            programs,
            Some(corpus_verdicts.recorded.clone()),
            Some(&mut then),
        );
        if let Some(refusal) = run_refusal(&document).or(failed) {
            return Err(refusal);
        }
        out.insert(id.to_owned(), judged);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ids(ids: &[&str]) -> Vec<String> {
        ids.iter().map(|id| (*id).to_owned()).collect()
    }

    /// A candidate newly discharges a single-case obligation only where no corpus case is a
    /// decided discharger; a corpus case's unknown cell is named beside it; an unnamed discharge
    /// is attributed to no one.
    #[test]
    fn a_single_obligation_is_newly_discharged_only_without_a_corpus_discharger() {
        let corpus: BTreeSet<String> = ids(&["a", "b"]).into_iter().collect();
        let reading = |dischargers: &[&str], unknown: &[&str], unnamed| {
            Reading::Obligation(Cells {
                dischargers: ids(dischargers),
                unknown: ids(unknown),
                unnamed,
            })
        };
        assert_eq!(
            newly_by(&reading(&["c1", "c2"], &["b", "c3"], false), &corpus),
            [
                ("c1".to_owned(), ids(&["b"])),
                ("c2".to_owned(), ids(&["b"]))
            ]
        );
        assert!(newly_by(&reading(&["a", "c1"], &[], false), &corpus).is_empty());
        assert!(newly_by(&reading(&[], &[], true), &corpus).is_empty());
        assert!(newly_by(&Reading::Refuted(ids(&["c1"])), &corpus).is_empty());
    }

    /// A pair obligation is newly discharged by a candidate that completes a pair with the
    /// corpus, or holds both sides itself, and by none where the corpus already holds a pair.
    #[test]
    fn a_pair_obligation_is_newly_discharged_by_a_candidate_that_completes_a_pair() {
        let corpus: BTreeSet<String> = ids(&["a", "b"]).into_iter().collect();
        let pairs = |pairs: &[(&[&str], &[&str])]| {
            Reading::Pairs(PairCells {
                pairs: pairs
                    .iter()
                    .map(|(held, refuted)| [ids(held), ids(refuted)])
                    .collect(),
                sides: Vec::new(),
                unknown: Vec::new(),
            })
        };
        // `a` holds one side, `c1` the other; `c2` both; `c3` pairs with nothing of the corpus.
        assert_eq!(
            newly_by(
                &pairs(&[(&["a"], &["c1"]), (&["c2"], &["c2", "c3"])]),
                &corpus
            ),
            [("c1".to_owned(), Vec::new()), ("c2".to_owned(), Vec::new())]
        );
        assert!(newly_by(&pairs(&[(&["a"], &["b"]), (&["c1"], &["c1"])]), &corpus).is_empty());
    }

    /// A rejection read from a gap (`none`) needs a declared `finished` end; one read from a
    /// declared `refused` end is a rejection by the declaration whatever else the definition
    /// declares (RTB-1); an end at the stop is accepted whatever the definition declares; a
    /// baseline that is not comparable is unknown with its class.
    #[test]
    fn a_declared_rejection_needs_a_declared_finished_end() {
        let row = |ends: Value| json!({"class": "comparable", "ends": ends});
        let gap = row(json!([{"declared": "none"}]));
        assert_eq!(outcome(&gap, true), ("rejected", Some("end"), None, None));
        let (word, _, reason, _) = outcome(&gap, false);
        assert_eq!(
            (word, reason.as_deref()),
            ("unknown", Some("no-finished-end"))
        );
        let refused = row(json!([{"declared": "refused"}]));
        assert_eq!(
            outcome(&refused, false),
            ("rejected", Some("end"), None, None)
        );
        let (word, _, reason, _) = outcome(&row(json!([{"halt": "own"}])), false);
        assert_eq!(
            (word, reason.as_deref()),
            ("unknown", Some("no-finished-end"))
        );
        let stopped = row(json!([{"halt": "stop"}]));
        assert_eq!(outcome(&stopped, false).0, "accepted");
        let (word, _, reason, _) = outcome(&json!({"class": "timeout", "cause": "t"}), true);
        assert_eq!((word, reason.as_deref()), ("unknown", Some("timeout")));
    }

    /// FX2 (after FX1): a baseline whose run accepts at every listed end and takes an undefined
    /// step on another path is not known to accept the candidate (the undefined step may reject):
    /// `unknown`, reason `undecided`, never `accepted`; one that rejects at every listed end
    /// rejects it whatever the undefined step is.
    #[test]
    fn an_undefined_step_beside_accepted_ends_is_no_acceptance() {
        let undefined =
            |ends: Value| json!({"class": "comparable", "ends": ends, "undefined_steps": true});
        for ends in [json!([{"halt": "stop"}]), json!([{"declared": "finished"}])] {
            let (word, _, reason, detail) = outcome(&undefined(ends), true);
            assert_eq!((word, reason.as_deref()), ("unknown", Some("undecided")));
            assert!(detail.unwrap_or_default().contains("undefined step"));
        }
        assert_eq!(
            outcome(&undefined(json!([{"declared": "none"}])), true),
            ("rejected", Some("end"), None, None)
        );
    }

    /// A row of a program whose entry states that it must be rejected before it runs (PJ-32,
    /// which no case document states) is read as admission decided it: `rejected` at the stage
    /// its entry states, exit 0, or `accepted` with its unmet expectation, exit 1.
    #[test]
    fn a_row_rejected_before_it_runs_is_read_as_admission_decided_it() {
        let candidate = Candidate {
            file: "c.toml".into(),
            program: crate::Program {
                id: "c".into(),
                source: None,
                start_sort: None,
                variables: Vec::new(),
                inputs: Table::new(),
                case: None,
                case_file: None,
                expect: None,
                expect_for: crate::manifest::ExpectFor::default(),
                provenance: None,
                rejected: Some(crate::RejectedStage::Parse),
                stop_count: None,
            },
            table: Table::new(),
        };
        let options = AdmitOptions::default();
        let met = json!({"verdict": "met", "detail": "d", "difference": null});
        let (value, status) = candidate_row(
            &candidate,
            &json!({"class": "rejected", "cause": "inputs/parse: no parse", "expectation": met}),
            &options,
            true,
        );
        assert_eq!(status, EXIT_YES);
        assert_eq!(
            (
                &value["outcome"],
                &value["stage"],
                &value["reason"],
                &value["detail"]
            ),
            (
                &json!("rejected"),
                &json!("parse"),
                &json!("parse"),
                &json!("no parse")
            )
        );
        assert_eq!(value["expectation"], met);
        let unmet = json!({"verdict": "unmet", "detail": "d", "difference": null});
        let (value, status) = candidate_row(
            &candidate,
            &json!({"class": "accepted", "cause": "d", "expectation": unmet}),
            &options,
            true,
        );
        assert_eq!(status, EXIT_NO);
        assert_eq!(value["outcome"], "accepted");
        assert_eq!(value["expectation"], unmet);
    }

    /// The fragment is a document of one case whose `provenance` takes each member a flag
    /// states in place of the candidate's own, keeps the other, and is absent where neither
    /// states one; the rest of the case is kept as written, and the text reads back as TOML.
    #[test]
    fn the_fragment_carries_the_flags_provenance_over_the_candidates_own() {
        let table: Table = toml::from_str(
            "provenance = { found_by = \"old\", reason = \"kept\" }\n[inputs]\nn = 1\n",
        )
        .unwrap();
        let flags = Provenance {
            found_by: Some("cargo-fuzz decode".into()),
            reason: None,
        };
        let (text, provenance) = fragment(&table, &flags);
        assert_eq!(
            provenance,
            Some(Provenance {
                found_by: Some("cargo-fuzz decode".into()),
                reason: Some("kept".into()),
            })
        );
        let read: Table = toml::from_str(&text).unwrap();
        assert_eq!(read["inputs"]["n"].as_integer(), Some(1));
        assert_eq!(
            read["provenance"]["found_by"].as_str(),
            Some("cargo-fuzz decode")
        );
        assert_eq!(read["provenance"]["reason"].as_str(), Some("kept"));

        let bare: Table = toml::from_str("[inputs]\nn = 2\n").unwrap();
        let (text, provenance) = fragment(&bare, &Provenance::default());
        assert_eq!(provenance, None);
        let read: Table = toml::from_str(&text).unwrap();
        assert!(!read.contains_key("provenance"));
        let (_, provenance) = fragment(
            &bare,
            &Provenance {
                found_by: None,
                reason: Some("why".into()),
            },
        );
        assert_eq!(provenance.unwrap().found_by, None);
    }

    /// KN-1: a table element of `[expect] ends` is written back as a table, alone in its list or
    /// beside a string, and the fragment reads back as the case it came from.
    #[test]
    fn the_fragment_writes_a_table_element_of_ends_as_a_table() {
        for ends in [
            "[{ cells = { answer = \"done(#token(\\\"Ann\\\", \\\"Name\\\"), 1)\" } }]",
            "[\"<k> .K </k>\", { cells = { answer = \"done(N, 2)\", steps = \"1\" } }]",
        ] {
            let table: Table = toml::from_str(&format!(
                "[inputs]\nPGM = \"say Ann\"\n[expect]\nends = {ends}\n"
            ))
            .unwrap();
            let (text, _) = fragment(&table, &Provenance::default());
            let read: Table = toml::from_str(&text).unwrap_or_else(|e| panic!("{e}: {text}"));
            assert_eq!(read, table, "{text}");
            let elements = read["expect"]["ends"].as_array().unwrap();
            assert!(
                elements.last().unwrap()["cells"]["answer"].is_str(),
                "{text}"
            );
        }
    }

    /// The fragment states `provenance` first, as one inline table, then the case's keys: a
    /// root key (`start_sort`) stays the root's, not the provenance's, and members holding a
    /// quote, a backslash or a line break read back as written.
    #[test]
    fn the_fragment_states_provenance_first() {
        let table: Table = toml::from_str(
            "start_sort = \"Pgm\"\n[inputs]\nPGM = \"coin 3 ; refund\"\n[expect]\nends = [\"<k> .K </k>\"]\n",
        )
        .unwrap();
        let flags = Provenance {
            found_by: Some("a \"field\" report".into()),
            reason: Some("two\nlines \\ and a backslash".into()),
        };
        let (text, _) = fragment(&table, &flags);
        let read: Table = toml::from_str(&text).unwrap_or_else(|e| panic!("{e}: {text}"));
        assert!(text.starts_with("provenance = {"), "{text}");
        let at = |needle: &str| {
            text.find(needle)
                .unwrap_or_else(|| panic!("{needle}: {text}"))
        };
        assert!(at("start_sort") < at("[inputs]"), "{text}");
        assert!(at("[inputs]") < at("[expect]"), "{text}");
        assert_eq!(read["start_sort"].as_str(), Some("Pgm"));
        assert_eq!(read["provenance"].as_table().unwrap().len(), 2);
        assert_eq!(
            read["provenance"]["found_by"].as_str(),
            flags.found_by.as_deref()
        );
        assert_eq!(
            read["provenance"]["reason"].as_str(),
            flags.reason.as_deref()
        );
        assert_eq!(read, {
            let mut whole = table.clone();
            whole.insert("provenance".into(), toml::Value::Table(flags.table()));
            whole
        });

        // A plain case: the text a person pastes.
        let table: Table = toml::from_str("[inputs]\nPGM = \"coin 3 ; refund\"\n").unwrap();
        let flags = Provenance {
            found_by: Some("a field report".into()),
            reason: Some("credit left".into()),
        };
        assert_eq!(
            fragment(&table, &flags).0,
            "provenance = { found_by = \"a field report\", reason = \"credit left\" }\n\n\
             [inputs]\nPGM = \"coin 3 ; refund\"\n"
        );
    }
}
