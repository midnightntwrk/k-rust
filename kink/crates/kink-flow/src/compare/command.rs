//! The `compare` command and its run over the corpus.

use super::jobs::{Pass, Runs};
use super::*;

/// The refusal of a flow a front end binds whose front end gives no [`Vocabulary`]; a K flow's
/// refusal names what needs the cell vocabulary (`crate::own_vocabulary::refusal`).
pub const UNSUPPORTED_FRONT_END: &str = "an implementation states its end in the definition's \
     cell vocabulary, values a front end that reads the definition's values reads (the krs front \
     end, `krs kink compare`); kink-flow's own front end reads K terms and has no such \
     vocabulary";

/// Why a front end cannot compare an implementation: the refusal's reason and detail, at stage
/// `implementation` ([`front_end_compares`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrontEndRefusal {
    pub reason: &'static str,
    pub detail: String,
}

/// Whether the front end whose cell vocabulary is `vocabulary` (`None`: it has none) can compare
/// `implementation` of `manifest` with the definition: the one rule `compare` (and so `accept`,
/// which runs compare's comparison) and `check` both apply, so `check` reports refused exactly
/// the declarations `compare` refuses. An end view compares cells in the vocabulary, a trace view
/// asks channels in it and `start` is a document in it, so a front end with none compares only
/// what kink-flow's own front end states in K text: on a K flow, an implementation given
/// `inputs` that omits no cell and has acceptance and metric views and end views of K cells (`crate::own_vocabulary::refusal`, which kink-flow's
/// own front end then compares); anything else is `unsupported-front-end`.
///
/// # Errors
///
/// The refusal, naming the implementation.
pub fn front_end_compares(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
    vocabulary: Option<&dyn Vocabulary>,
) -> Result<(), FrontEndRefusal> {
    match vocabulary {
        // A front end's vocabulary compares an answer with the definition's side; what a
        // comparison of two answers needs is the checks' (`checks_compare`).
        Some(_) => Ok(()),
        None => match crate::own_vocabulary::refusal(manifest, [implementation]) {
            None => Ok(()),
            Some(detail) => Err(FrontEndRefusal {
                reason: "unsupported-front-end",
                detail,
            }),
        },
    }
}

/// Whether the front end whose cell vocabulary is `vocabulary` (`None`: kink-flow's own, which
/// compares two answers' K cells) can compare the subjects of `checks` of `manifest` with each
/// other: the one rule `compare` and `check` both apply, at stage `check`. A check with two
/// implementation subjects under an `end` projection needs a comparison of two answers' cells
/// ([`Vocabulary::compares_answer_cells`]): without one it would compare nothing between them and
/// report no difference ([`claims::check_refusal`]).
///
/// # Errors
///
/// The refusal, naming the check.
pub fn checks_compare<'c>(
    manifest: &FlowManifest,
    checks: impl IntoIterator<Item = &'c CheckSection>,
    vocabulary: Option<&dyn Vocabulary>,
) -> Result<(), FrontEndRefusal> {
    let compares_cells = vocabulary.is_none_or(Vocabulary::compares_answer_cells);
    match claims::check_refusal(manifest, checks, compares_cells) {
        None => Ok(()),
        Some(detail) => Err(FrontEndRefusal {
            reason: "unsupported-front-end",
            detail,
        }),
    }
}

/// The corpus programs selected by `options` (`--program` and `--programs-from`): `Ok(None)` when
/// neither option is given, else `Ok(Some(ids))` in corpus order without duplicates. Accepts both
/// verification-scoped and `scope = "compare"` programs.
///
/// # Errors
///
/// The refusal `(reason, detail)` when `--locked` is combined with a selection, `--programs-from`
/// fails to read, or a named id matches no program of `manifest`.
pub fn program_selection(
    manifest: &FlowManifest,
    options: &CompareOptions,
) -> Result<Option<Vec<String>>, (&'static str, String)> {
    if !options.selects_programs() {
        return Ok(None);
    }
    if options.locked {
        return Err((
            "locked",
            "--locked compares the run with its lock, and a compare on a selection of programs \
             writes no lock: drop --locked or the selection"
                .to_owned(),
        ));
    }
    let named = |id: &str| manifest.programs.iter().any(|program| program.id == id);
    let mut selected = BTreeSet::new();
    for id in &options.programs {
        if !named(id) {
            return Err((
                "unknown-program",
                format!("--program {id}: no program of the corpus has this id"),
            ));
        }
        selected.insert(id.clone());
    }
    if let Some(path) = &options.programs_from {
        let ids = crate::compare::summary::programs_from_file(path)
            .map_err(|detail| ("programs-from", detail))?;
        for id in ids {
            if !named(&id) {
                return Err((
                    "unknown-program",
                    format!(
                        "--programs-from {}: names the program {id}, which no program of the \
                         corpus has as its id",
                        path.display()
                    ),
                ));
            }
            selected.insert(id);
        }
    }
    Ok(Some(
        manifest
            .programs
            .iter()
            .filter(|program| selected.contains(&program.id))
            .map(|program| program.id.clone())
            .collect(),
    ))
}

/// `compare` on `manifest` with the front end's `vocabulary` (module documentation): the
/// document, whose status is [`compare_status`]. A result record that could not be written sets
/// its `cache_error`, which fails the command as it fails `coverage`. With `options.lock` the
/// record's `[compare]` section is read before anything runs (a record that does not decode
/// refuses the command, with or without `--locked`) and settled after ([`Lock::settle`]): the
/// document's `lock`.
pub fn command(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
) -> Value {
    command_with_progress(manifest, options, vocabulary, None)
}

/// [`command`], reporting progress lines through `progress` when given.
pub fn command_with_progress(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
    progress: crate::progress::Sink<'_>,
) -> Value {
    let lock = match options.lock.as_deref() {
        None => None,
        Some(path) => match Lock::read_for(path, LockKind::Compare, manifest.definition.as_deref())
        {
            Ok(lock) => Some(
                lock.with_assumed_totals(&manifest.assumed_totals)
                    .with_underspecified(&manifest.underspecified_functions)
                    .with_hook_modules(&manifest.hook_modules),
            ),
            Err(detail) => return named(manifest, lock_refused(manifest, path, &detail)),
        },
    };
    let records = if options.locked {
        RecordMode::Locked
    } else {
        RecordMode::Write
    };
    let mut document = named(
        manifest,
        compared(
            manifest,
            options,
            vocabulary,
            Subjects::Corpus(records),
            &mut Vec::new(),
            progress,
        ),
    );
    if let Some(lock) = &lock {
        document["lock"] = if document["refusal"].is_object()
            || document["spec"].is_null()
            || document["spec"]["outcome"] == "refused"
        {
            lock.not_written("refused")
        } else if options.selects_programs() {
            lock.not_written(crate::search::PROGRAMS_REASON)
        } else {
            let store = Store::new(cache_directory(manifest, options.cache.as_deref()));
            let settle = Settle {
                locked: options.locked,
                verify: false,
                only: &options.only,
                stopped: false,
            };
            lock.settle(&store, &document, settle).0
        };
    }
    document
}

/// [`command`] without its lock, with the value each snapshot view judged
/// ([`SnapshotObserved`]), in the order compare judged them: the run `accept` writes the values
/// of ([`crate::accept`]). The run is compare's own (requests, the answer records, the answer
/// cache, the result cache), so the values are those a `compare` of the same flow, cache and
/// build judges; it reads the answer records and writes none, since `accept` writes nothing
/// under the flow but snapshots.
pub(crate) fn observed_snapshots(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
) -> (Value, Vec<SnapshotObserved>) {
    let mut observed = Vec::new();
    let document = named(
        manifest,
        compared(
            manifest,
            options,
            vocabulary,
            Subjects::Corpus(RecordMode::Read),
            &mut observed,
            None,
        ),
    );
    (document, observed)
}

/// `document` naming the projections the flow declares (`projections`,
/// [`FlowManifest::projections_value`]), a refused document's too; absent without
/// `[[projection]]`. A view that names a projection names it in `implementations` (`projection`),
/// so a reader finds there the observation each such view measured under.
fn named(manifest: &FlowManifest, mut document: Value) -> Value {
    if let Some(projections) = manifest.projections_value() {
        document["projections"] = projections;
    }
    document
}

/// The document of a command whose lock at `path` does not decode: it names the refused lock
/// (`lock: {path, outcome: "refused", detail}`), and has no specification and no row, since the
/// lock is read before anything runs.
fn lock_refused(manifest: &FlowManifest, path: &Path, detail: &str) -> Value {
    let mut document = head(&AdmissionRecord::new(&manifest.spec.entry), None);
    document["spec"] = Value::Null;
    document["lock"] = crate::lock::refused_value(path, detail);
    document
}

/// Whose programs a run of compare asks about, which decides what it reads and writes beside the
/// result cache.
#[derive(Clone, Copy)]
pub(super) enum Subjects<'a> {
    /// The flow's corpus: the committed answer records are read and written as the mode says
    /// ([`crate::answer_records`]), and each view waiver is read against its verdict
    /// ([`claims`]).
    Corpus(RecordMode),
    /// Candidates `admit --compare` asks about ([`crate::candidates`]), no corpus cases: no
    /// answer record is read or written and no view waiver applies, since both name
    /// corpus cases. The answers are cached in `answers`, the flow's cache, while the baselines'
    /// records and the definition traces stay in the run's cache (`--cache`, admit's scratch).
    Candidates { answers: &'a Path },
}

/// [`command`] without its lock.
pub(super) fn compared(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
    subjects: Subjects<'_>,
    observed: &mut Vec<SnapshotObserved>,
    progress: crate::progress::Sink<'_>,
) -> Value {
    // A behavioral domain the command line's dispatch did not resolve (a caller of this module's
    // functions) is resolved here, with no front end's pattern list (`crate::domain`).
    let resolved = if options.selects_programs() {
        match program_selection(manifest, options) {
            Ok(Some(ids)) => match crate::domain::resolve_for_ids(
                manifest,
                &ids,
                crate::domain::PatternSources::default(),
                options.cache.as_deref(),
                None,
            ) {
                Ok(resolved) => resolved,
                Err(error) => return crate::cli::Verb::Compare.manifest_refused(&error),
            },
            Ok(None) | Err(_) => None,
        }
    } else {
        match crate::domain::resolve(
            manifest,
            crate::domain::PatternSources::default(),
            options.cache.as_deref(),
        ) {
            Ok(resolved) => resolved,
            Err(error) => return crate::cli::Verb::Compare.manifest_refused(&error),
        }
    };
    let manifest = resolved.as_ref().unwrap_or(manifest);
    compared_selected(manifest, options, vocabulary, subjects, observed, progress)
}

/// Why a trace view of a program whose baseline has several paths is not compared.
pub(super) const SEVERAL_PATHS: &str = "the definition's run of the program has several paths: its record \
     holds the paths' prefix sets and no one sequence of elements, and one answer against several \
     paths is a question of inclusion, which compare does not decide";

/// The values of the channels `channels` of `program`'s baseline run
/// (`BaselineRunner::observed_values`), whose observation record is `observed`: the entry the
/// definition trace cache holds under `key` for that record ([`TraceKey`]), else a value run,
/// whose values are then stored under it.
#[allow(clippy::too_many_arguments)]
fn value_run(
    runner: &BaselineRunner<'_>,
    inputs: &mut crate::admit::InputSession<'_>,
    program: &Program,
    row: &ProgramRow,
    observed: Option<&Observed>,
    channels: &[String],
    key: Option<&TraceKey>,
    store: &Store,
) -> Result<Vec<ChannelValues>, ValuesRefusal> {
    let Some(Observed::Record(record)) = observed else {
        return Err(ValuesRefusal::Capture(
            "the baseline's observation record was not read".to_owned(),
        ));
    };
    cached_values(key, store, record, || {
        let test = match (&row.test, &row.inputs) {
            (Some(test), _) => test.clone(),
            (None, Some(case)) => inputs
                .test_case(program, case)
                .map_err(|refusal| ValuesRefusal::Capture(refusal.detail))?,
            (None, None) => {
                return Err(ValuesRefusal::Capture(
                    "the program's inputs cannot be read".to_owned(),
                ));
            }
        };
        runner.observed_values(test, record, channels)
    })
}

/// The values of the channels of a baseline run whose observation record is `recorded`: the
/// entry stored under `key` for that record, else what `run`, the value run, gives, which is
/// then stored under `key`. Only values are stored: a value run that gave none (it was refused,
/// stopped, or is not the recorded run) leaves no entry, and is made again by the next command.
/// Without a key every call runs.
pub(super) fn cached_values(
    key: Option<&TraceKey>,
    store: &Store,
    recorded: &Value,
    run: impl FnOnce() -> Result<Vec<ChannelValues>, ValuesRefusal>,
) -> Result<Vec<ChannelValues>, ValuesRefusal> {
    if let Some(values) = key.and_then(|key| key.read(recorded)) {
        return Ok(values);
    }
    let values = run()?;
    if let Some(key) = key {
        key.write(store, recorded, &values);
    }
    Ok(values)
}

/// The views of `implementation` whose domain holds `program` (`domains`: per view, the
/// projection it names where that projection has a `domain`; [`ProjectionSection::holds`]):
/// `None` where every view's holds it, so the implementation is asked and judged as declared;
/// otherwise the declaration with only those views, its trace views' channels and shapes (from
/// `shapes`, `None` where none of its trace views holds the program), and per declared view its
/// `outside-domain` row where its domain does not hold the program.
pub(super) type Applying = (
    Option<ImplementationSection>,
    Option<Option<(Vec<String>, Vec<Value>)>>,
    Option<Vec<Option<Value>>>,
);

pub(super) fn applying_views(
    implementation: &ImplementationSection,
    domains: &[Option<ProjectionSection>],
    shapes: &Option<(Vec<String>, Vec<Value>)>,
    program: &Program,
    manifest: &FlowManifest,
) -> Applying {
    let outside = implementation
        .views
        .iter()
        .zip(domains)
        .map(|(view, projection)| {
            let projection = projection.as_ref()?;
            let reason = match projection.membership(program) {
                Membership::Held => return None,
                Membership::Outside => NotCompared::OutsideDomain {
                    projection: projection.name.clone(),
                    domain: projection
                        .domain
                        .as_ref()
                        .map(ProjectionDomain::describe)
                        .unwrap_or_default(),
                },
                Membership::Undecided { detail, .. } => NotCompared::DomainUndecided {
                    projection: projection.name.clone(),
                    detail,
                },
            };
            let mut row = view_row(view);
            not_compared_row(&mut row, &reason);
            Some(row)
        })
        .collect::<Vec<_>>();
    if outside.iter().all(Option::is_none) {
        return (None, None, None);
    }
    let applying = ImplementationSection {
        views: implementation
            .views
            .iter()
            .zip(&outside)
            .filter(|(_, outside)| outside.is_none())
            .map(|(view, _)| view.clone())
            .collect(),
        ..implementation.clone()
    };
    let kept = traced_channels(&applying, manifest.observe.as_ref());
    let shapes = shapes
        .as_ref()
        .filter(|_| !kept.is_empty())
        .map(|(channels, shapes)| {
            channels
                .iter()
                .zip(shapes)
                .filter(|(channel, _)| kept.contains(channel))
                .map(|(channel, shape)| (channel.clone(), shape.clone()))
                .unzip()
        });
    (Some(applying), Some(shapes), Some(outside))
}

/// The run the clock stopped that one of an implementation's views' domain memberships of
/// `program` rests on (`domains`: per view, the projection it names where that projection has a
/// `domain`): `baseline` where it is the program's baseline, `domain` where it is a pattern's
/// search (`crate::domain`); `None` where no membership the clock left undecided.
fn domain_clock(domains: &[Option<ProjectionSection>], program: &Program) -> Option<&'static str> {
    let clocks = domains
        .iter()
        .flatten()
        .filter_map(|projection| match projection.membership(program) {
            Membership::Undecided {
                clock_stopped: Some(clock),
                ..
            } => Some(clock),
            _ => None,
        })
        .collect::<Vec<_>>();
    if clocks.iter().any(|clock| clock == "baseline") {
        Some("baseline")
    } else if clocks.is_empty() {
        None
    } else {
        Some("domain")
    }
}

/// `row`, an (implementation, program) row judged under the views that apply to the program,
/// with every declared non-peer view of `implementation` in the declaration's order: its
/// `outside-domain` row where `outside` has one, else its judged row where it has one.
fn with_outside_rows(
    manifest: &FlowManifest,
    row: &mut Value,
    implementation: &ImplementationSection,
    outside: &[Option<Value>],
) {
    let judged = row["views"].take();
    let judged = judged.as_array().map_or(&[][..], Vec::as_slice);
    let views = implementation
        .views
        .iter()
        .zip(outside)
        .filter_map(|(view, outside)| {
            if is_peer_view(manifest, view) {
                return None;
            }
            outside.clone().or_else(|| {
                judged
                    .iter()
                    .find(|judged| judged["view"] == view.name.as_str())
                    .cloned()
            })
        })
        .collect::<Vec<_>>();
    row["views"] = json!(views);
}

/// What stops the trace views of an answer from being compared.
enum Trouble {
    /// The answer's `observations` is malformed: the run failed.
    Malformed(String),
    /// The command fails: the refusal's reason and detail.
    Command(&'static str, String),
}

/// [`compared`]'s document; each value a snapshot view judged is
/// pushed on `observed_values`.
fn compared_selected(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
    subjects: Subjects<'_>,
    observed_values: &mut Vec<SnapshotObserved>,
    progress: crate::progress::Sink<'_>,
) -> Value {
    let selection = match program_selection(manifest, options) {
        Ok(selection) => selection,
        Err((reason, detail)) => return refused_at(manifest, "compare", reason, detail),
    };
    let corpus_manifest = manifest;
    let narrowed;
    let manifest = match &selection {
        Some(ids) => {
            let wanted: BTreeSet<&str> = ids.iter().map(String::as_str).collect();
            narrowed = FlowManifest {
                programs: manifest
                    .programs
                    .iter()
                    .filter(|program| wanted.contains(program.id.as_str()))
                    .cloned()
                    .collect(),
                ..manifest.clone()
            };
            &narrowed
        }
        None => manifest,
    };
    let selected_programs_value = selection.as_ref().map(|ids| {
        json!({
            "programs": ids,
            "from": options
                .programs_from
                .as_ref()
                .map(|path| path.display().to_string()),
        })
    });
    // Without a front end's vocabulary, kink-flow's own compares a K flow's implementations in K
    // text (`crate::own_vocabulary`); `front_end_compares` refuses the rest.
    let own = OwnVocabulary::new(manifest);
    if manifest.implementations.is_empty() {
        return refused(
            manifest,
            "no-implementation",
            "the manifest declares no [[implementation]]: nothing to compare".to_owned(),
        );
    }
    if let Some(name) = options
        .only
        .iter()
        .find(|name| !manifest.implementations.iter().any(|i| &i.name == *name))
    {
        return refused(
            manifest,
            "unknown-implementation",
            format!(
                "--only {name}: the manifest declares no implementation of this name (it \
                 declares {})",
                manifest
                    .implementations
                    .iter()
                    .map(|i| format!("`{}`", i.name))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        );
    }
    let selected = manifest
        .implementations
        .iter()
        .filter(|i| options.only.is_empty() || options.only.contains(&i.name))
        .collect::<Vec<_>>();
    if let Some(refusal) = selected
        .iter()
        .find_map(|implementation| front_end_compares(manifest, implementation, vocabulary).err())
    {
        return refused(manifest, refusal.reason, refusal.detail);
    }
    // The checks whose implementation subjects are all selected (`claims`), and whether the
    // front end compares what they compare.
    let checks = claims::selected_checks(manifest, &selected);
    if let Err(refusal) = checks_compare(manifest, checks.iter().copied(), vocabulary) {
        return refused_at(manifest, "check", refusal.reason, refusal.detail);
    }
    // `front_end_compares` admits an implementation without a vocabulary only on a K flow, where
    // kink-flow's own front end compares it.
    let front_end_given = vocabulary.is_some();
    let vocabulary = vocabulary.unwrap_or(&own);
    let Ok(root) = std::fs::canonicalize(&manifest.directory) else {
        return refused(
            manifest,
            "manifest-directory",
            "the manifest's directory is unavailable".to_owned(),
        );
    };
    // An implementation's command and identity are a function of one build, beside the flow;
    // the cases its requests state are read from the case root.
    let cases = match case_root(manifest) {
        Ok(cases) => cases,
        Err(refusal) => return refused(manifest, "manifest-directory", refusal.detail),
    };
    // Per selected implementation: whether a check reads its answer, and whether it is asked
    // where the definition gives no end, which it is as a subject of a check with two or more
    // implementation subjects: there the check can still split them, while one implementation
    // beside the specification would give `too-few-answers` and cost a run that decides nothing.
    let in_check = selected
        .iter()
        .map(|implementation| {
            checks
                .iter()
                .any(|check| check.subjects.contains(&implementation.name))
        })
        .collect::<Vec<_>>();
    let asked_without_end = selected
        .iter()
        .map(|implementation| {
            checks.iter().any(|check| {
                check.implementations().count() >= 2
                    && check.subjects.contains(&implementation.name)
            })
        })
        .collect::<Vec<_>>();
    let mut checked = Vec::new();
    let mut declared = Vec::new();
    // Per selected implementation with a trace view: the channels its requests ask for and
    // their shapes, which no program changes.
    let mut traced = Vec::new();
    // Per selected implementation, per view: the projection it names where that projection has
    // a `domain`, which decides the programs the view applies to.
    let mut domains = Vec::new();
    for implementation in &selected {
        domains.push(
            implementation
                .views
                .iter()
                .map(|view| {
                    view.projection
                        .as_deref()
                        .and_then(|name| manifest.projection(name))
                        .filter(|projection| projection.domain.is_some())
                })
                .collect::<Vec<_>>(),
        );
        // What of the declaration depends on the flow, before what depends on the definition.
        if let Err(detail) = implementation.declaration(manifest.observe.as_ref()) {
            return refused(
                manifest,
                "declaration",
                format!("implementation `{}`: {detail}", implementation.name),
            );
        }
        let front = without_metric_views(manifest, implementation);
        if let Err(detail) = vocabulary.check(front.as_ref().unwrap_or(implementation)) {
            return refused(
                manifest,
                "declaration",
                format!("implementation `{}`: {detail}", implementation.name),
            );
        }
        let channels = traced_channels(implementation, manifest.observe.as_ref());
        traced.push(if channels.is_empty() {
            None
        } else {
            match channel_shapes(vocabulary, &channels) {
                Ok(shapes) => Some((channels, shapes)),
                Err(detail) => {
                    return refused(
                        manifest,
                        "declaration",
                        format!("implementation `{}`: {detail}", implementation.name),
                    );
                }
            }
        });
        let mut value = implementation.value();
        match identity_of(&root, implementation) {
            Ok(Some(sha256)) => value["identity"]["sha256"] = json!(sha256),
            Ok(None) => {}
            Err(detail) => return refused(manifest, "identity", detail),
        }
        match calls_identity_of(&root, implementation) {
            Ok(Some(sha256)) => value["calls"]["identity"]["sha256"] = json!(sha256),
            Ok(None) => {}
            Err(detail) => return refused(manifest, "identity", detail),
        }
        declared.push(value);
    }
    // The committed answer records of the implementations that declare `answers`, read before
    // the cache (`crate::answer_records`); a candidate's are none, but for an implementation
    // whose backend calls are memoized (`super::staged`): a call record is keyed by the call's
    // bytes, the program's none, so it serves a candidate's same call. Candidates only read them:
    // a call with no record is made, and nothing is written.
    let (record_mode, corpus) = match subjects {
        Subjects::Corpus(mode) => (mode, true),
        Subjects::Candidates { .. } => (RecordMode::Read, false),
    };
    let miss = if corpus {
        super::staged::Miss::Stop
    } else {
        super::staged::Miss::Live
    };
    let mut records = Records::new(
        record_mode,
        &root,
        manifest
            .programs
            .iter()
            .map(|program| program.id.clone())
            .collect(),
        selected
            .iter()
            .zip(&declared)
            .filter(|(_, value)| corpus || value["calls"]["identity"]["sha256"].is_string())
            .map(|(implementation, value)| (*implementation, value["identity"]["sha256"].as_str())),
    )
    .with_partial_programs(selection.is_some());
    for (implementation, value) in selected.iter().zip(&declared) {
        if let Some(identity) = value["calls"]["identity"]["sha256"].as_str() {
            records.staged(&implementation.name, identity);
        }
    }
    crate::progress::say(
        progress,
        crate::progress::Line::CompareStarts {
            implementations: selected.len(),
            programs: manifest.programs.len(),
            fill: options.fill,
        },
    );
    crate::progress::say(progress, crate::progress::Line::CompareAdmitting);
    let cache = cache_directory(manifest, options.cache.as_deref());
    let mut admission_mismatches = Vec::new();
    let (mut record, admitted) = crate::admit::admit_spec_cached(
        manifest,
        Some(crate::admit::AdmissionCache {
            cache: &cache,
            read_only: false,
            verify: false,
        }),
        crate::memo::MemoUse::On,
        &mut admission_mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        return head(&record, None);
    };
    own.admitted(&spec);
    // An end view's cells are named against the configuration once it is admitted.
    if !front_end_given && let Some(detail) = own.undeclared_cell(selected.iter().copied()) {
        return refused(manifest, "declaration", detail);
    }
    let mut inputs = inputs.session(&spec);
    // `--fill`: the requests are made and their answers kept, with no baseline of the
    // definition run and nothing judged (`super::fill`).
    if options.fill {
        let filling = super::fill::Filling {
            manifest,
            options,
            vocabulary,
            front_end_given,
            selected: &selected,
            declared: &declared,
            domains: &domains,
            root: &root,
            cases: &cases,
            cache: &cache,
            progress,
            selected_programs: selected_programs_value.as_ref(),
        };
        return super::fill::filled(&filling, records);
    }
    // Whether any selected implementation view, check, start input or `--explain` requires running
    // the specification's baselines. Pure peer-to-peer flows (`relation = "peers"`) given `inputs`
    // skip `BaselineRunner` and `update_results_with` completely.
    let needs_definition = options.explain
        || selected.iter().any(|implementation| {
            implementation.given == Given::Start
                || implementation
                    .views
                    .iter()
                    .any(|view| !is_peer_view(manifest, view))
        })
        || checks.iter().any(|check| {
            check
                .subjects
                .iter()
                .any(|subject| subject == crate::manifest::SPECIFICATION)
        });
    let (runner, update) = if needs_definition {
        crate::progress::say(
            progress,
            crate::progress::Line::ComparePreparingBaselineRunner,
        );
        let runner = match BaselineRunner::new(&spec, manifest) {
            Ok(runner) => runner,
            Err(error) => {
                record.refusal = Some(runner_refusal(error));
                return head(&record, None);
            }
        };
        // The definition's baselines, with `--jobs` above one made on worker threads under the
        // declared peak of one baseline run (`[budget] memory_mb`), as `run --jobs` makes them
        // ([`crate::results::update_results_with`]): every row and record is the serial update's.
        let baseline_jobs = crate::jobs::Jobs::of(
            options.jobs,
            options.memory_reserve_kib,
            manifest.budget.memory_mb,
        );
        let update = crate::results::update_results_with(
            &spec,
            manifest,
            &mut inputs,
            &runner,
            &cache,
            false,
            progress,
            baseline_jobs.as_ref(),
            crate::results::StoredRuns::Kept,
        );
        (Some(runner), update)
    } else {
        let update = crate::results::ResultsUpdate {
            spec_digest: crate::digest::spec_digest(manifest, &spec.loaded.files),
            execution: crate::digest::execution_digest(manifest, &spec),
            rows: manifest
                .programs
                .iter()
                .map(|program| ProgramRow {
                    row: json!({
                        "id": program.id,
                        "class": "not-run",
                        "cause": null,
                        "cached": false,
                        "ends": [],
                    }),
                    record: None,
                    live: None,
                    failed: false,
                    digest: None,
                    inputs: None,
                    test: None,
                    clock_stopped: false,
                })
                .collect(),
            mismatches: Vec::new(),
        };
        (None, update)
    };
    let not_compared = spec.result.not_compared.clone();
    let observable_left_out = spec.result.observable_left_out.clone();
    // `--explain`: the mutants whose recorded ends explain each difference (`explain`).
    let mut explainer = if options.explain {
        let explain_rows;
        let (explain_manifest, rows_for_explain) = if selection.is_some() {
            let runner = runner
                .as_ref()
                .expect("explain requires the baseline runner");
            let selected_by_id: BTreeMap<&str, usize> = manifest
                .programs
                .iter()
                .enumerate()
                .map(|(idx, program)| (program.id.as_str(), idx))
                .collect();
            let unselected: Vec<&Program> = corpus_manifest
                .programs
                .iter()
                .filter(|program| {
                    program.scope.includes_verification()
                        && !selected_by_id.contains_key(program.id.as_str())
                })
                .collect();
            let mut stored = crate::results::stored_rows_available(
                &spec,
                corpus_manifest,
                &mut inputs,
                runner,
                &cache,
                &unselected,
            );
            explain_rows = corpus_manifest
                .programs
                .iter()
                .map(|program| {
                    if let Some(&idx) = selected_by_id.get(program.id.as_str()) {
                        ProgramRow {
                            row: update.rows[idx].row.clone(),
                            record: update.rows[idx].record.clone(),
                            live: None,
                            failed: update.rows[idx].failed,
                            digest: update.rows[idx].digest,
                            inputs: None,
                            test: None,
                            clock_stopped: update.rows[idx].clock_stopped,
                        }
                    } else if let Some(row) = stored.remove(&program.id) {
                        row
                    } else {
                        ProgramRow {
                            row: json!({
                                "id": program.id,
                                "class": "not-run",
                                "cause": null,
                                "cached": false,
                                "ends": [],
                            }),
                            record: None,
                            live: None,
                            failed: false,
                            digest: None,
                            inputs: None,
                            test: None,
                            clock_stopped: false,
                        }
                    }
                })
                .collect::<Vec<_>>();
            (corpus_manifest, explain_rows.as_slice())
        } else {
            (manifest, update.rows.as_slice())
        };
        match explain::Explainer::new(
            explain_manifest,
            options,
            &spec,
            &cache,
            update.execution,
            rows_for_explain,
        ) {
            Ok(explainer) => Some(explainer),
            Err((reason, detail)) => return refused_at(manifest, "explain", reason, detail),
        }
    } else {
        None
    };
    // The result cache, which holds the definition traces, and the cache of the implementations'
    // answers: one directory but for candidates ([`Subjects::Candidates`]).
    let store = Store::new(&cache);
    let answers = match subjects {
        Subjects::Corpus(_) => Store::new(&cache),
        Subjects::Candidates { answers } => Store::new(answers),
    };
    // kink's build where a baseline's result is a function of its key: the definition trace
    // cache is on exactly where the result cache is.
    let build = result_store(manifest.budget.backend_options()).ok();
    // Every channel some selected implementation's trace view names, in `[observe]`'s order: a
    // program's one value run reads them all.
    let observed_channels = manifest
        .observe
        .iter()
        .flat_map(ObserveSection::channel_names)
        .filter(|name| {
            traced
                .iter()
                .flatten()
                .any(|(channels, _)| channels.iter().any(|channel| channel == name))
        })
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let several_paths = NotCompared::SeveralPaths(SEVERAL_PATHS.to_owned());
    // Whether the definition declares a `finished` end, without which an end off the stop of no
    // declared `refused` class decides no acceptance ([`ends_acceptance_of`]).
    let finished = vocabulary.declares_finished_end();
    // The ends the flow declares incomplete, at which a side gives the program no value yet.
    let incomplete = manifest.incomplete_ends();
    let mut document = head(&record, Some(update.spec_digest.to_string()));
    // The execution digest the definition's baselines were run under (`digest::execution_digest`,
    // which keys the result cache), as a run document states it: with the specification digest
    // it names the baselines this document judged against, so a reader matches a compare document
    // to the run document whose baselines it shares (a8, 2026-12-03: each base pairs
    // `run --baselines-only` with a compare over the same cache).
    document["spec"]["execution_digest"] = update.execution.value();
    let mut rows = Vec::new();
    let mut programs = Vec::new();
    // The runs of the implementations: with `--jobs` above one, a first pass queues each run no
    // record or cache answers, and the pass every N makes judges the rows in order
    // ([`super::jobs`]).
    let mut runs = Runs::new(options.jobs, options.memory_reserve_kib);
    // The servers of the legs that declare `serve` (`super::serve`), shared with the walks.
    let servers = runs.servers();
    // With runs at once, the selected implementations that declare no peak (`memory_mb`),
    // whose runs memory admits on the reserve alone; with one run at a time the document is
    // the one it was before admission existed.
    if runs.ahead() {
        let undeclared = selected
            .iter()
            .filter(|implementation| implementation.memory_mb.is_none())
            .map(|implementation| implementation.name.as_str())
            .collect::<Vec<_>>();
        if !undeclared.is_empty() {
            document[ADMITTED_ON_RESERVE] = json!(undeclared);
        }
    }
    let passes: &[Pass] = if runs.ahead() {
        &[Pass::Queue, Pass::Judge]
    } else {
        &[Pass::Judge]
    };
    // Per program, what the definition's side and a request read of the definition's runs,
    // made once: the first pass keeps them for the judging pass, which so builds the requests
    // the first one queued, and takes them, so that a program's are freed once it is judged.
    let mut definitions: Vec<Option<Definition>> = manifest.programs.iter().map(|_| None).collect();
    let mut observed_records: Vec<Option<Observed>> =
        manifest.programs.iter().map(|_| None).collect();
    let mut request_parts_of: Vec<Option<RequestParts>> =
        manifest.programs.iter().map(|_| None).collect();
    let total_programs = manifest.programs.len();
    for &pass in passes {
        rows.clear();
        programs.clear();
        let judge_started = Instant::now();
        let queued_for_heartbeat = (pass == Pass::Judge && runs.ahead())
            .then(|| runs.queued_count())
            .filter(|&queued| queued > 0);
        let counter = queued_for_heartbeat.and_then(|_| runs.progress_counter());
        let heartbeat_line = queued_for_heartbeat.and(progress);
        let heartbeat_queued = queued_for_heartbeat.unwrap_or(0);
        crate::search::progress::with_compare_heartbeat(
            heartbeat_line,
            heartbeat_queued,
            judge_started,
            &|| counter.as_ref().map_or((0, 0), super::jobs::ProgressCounter::counts),
            || {
                for (index, (program, row)) in manifest.programs.iter().zip(&update.rows).enumerate() {
            programs.push(json!({
                "id": program.id,
                "class": row.row["class"],
                "cause": row.row["cause"],
                "cached": row.row["cached"],
                "not_cached": row.row.get("not_cached"),
                "cache_error": row.row.get("cache_error"),
            }));
            // The clock stopped the program's baseline run: it has no end on this host.
            let baseline_stopped = crate::clock::baseline_stopped(&row.row);
            let definition = definitions[index].take().unwrap_or_else(|| match &runner {
                Some(runner) => {
                    definition_side(manifest, runner, update.execution, program, row, &cache)
                }
                None => Definition::None {
                    class: "not-run".to_owned(),
                    cause: None,
                },
            });
            // Whether the definition accepts the program, which its acceptance views (and, where it
            // refuses the program at every end, its end views) compare.
            let acceptance = definition_acceptance(&definition, &row.row, finished);
            // A program rejected before it runs states no end either: its end views ask whether the
            // answer rejects it too.
            let rejected_before_run = definition.rejected_before_run();
            let refused_everywhere = rejected_before_run.is_some()
                || matches!(definition, Definition::Ends { refused: true, .. });
            // The readings the definition's side rests on, which a difference from it carries where
            // an answer's differ; a program rejected before it runs has no run, so none.
            let definition_readings = if rejected_before_run.is_some() {
                BTreeSet::new()
            } else {
                definition_readings(
                    row.row["ends"]
                        .as_array()
                        .map(Vec::as_slice)
                        .unwrap_or_default(),
                )
            };
            // The baseline's end summaries, with their declared classes, which say whether the
            // definition's run ends at an incomplete end (`silence`).
            let summaries = row.row["ends"].as_array().map_or(&[][..], Vec::as_slice);
            // Whether it is not decided that the definition does not refuse the program at every
            // end, so that its end views' agreements stand under neither reading alone.
            let refusal_undecided = refused_everywhere_undecided(summaries);
            // The request's parts every implementation shares: its inputs and the start, each
            // read once.
            let mut shared = request_parts_of[index].take();
            // The definition's observation record and the values of its channels, each read once,
            // and only where an implementation with a trace view needs it.
            let mut observed = observed_records[index].take();
            let mut values: Option<Result<Vec<ChannelValues>, ValuesRefusal>> = None;
            // The rows of this program's (implementation, program) pairs start here, one per
            // selected implementation; per pair, the rows of its views outside their domain.
            let first = rows.len();
            let mut outside = Vec::new();
            // Each selected implementation's answer on the program, where a check reads it.
            let mut sides: Vec<claims::Side> = vec![None; selected.len()];
            // Each selected implementation's request-building refusal, where a check reads it.
            let mut unasked_reasons: Vec<Option<NotCompared>> = vec![None; selected.len()];
            // Each selected implementation's answer on the program, where `--explain` reads it.
            let mut explained: Vec<claims::Side> = vec![None; selected.len()];
            let checked_first = checked.len();
            for (((implementation, declaration), shapes), domains) in
                selected.iter().zip(&declared).zip(&traced).zip(&domains)
            {
                let declared_implementation: &ImplementationSection = implementation;
                // The implementation is asked, and judged, under the views whose domain holds the
                // program: the declaration itself where every view's does.
                let (applying, applying_shapes, outside_rows) =
                    applying_views(implementation, domains, shapes, program, manifest);
                let implementation = applying.as_ref().unwrap_or(*implementation);
                // What the front end sees of it: its views but the metric views, which compare no
                // cell.
                let front = without_metric_views(manifest, implementation);
                let front = front.as_ref().unwrap_or(implementation);
                let shapes = applying_shapes.as_ref().unwrap_or(shapes);
                outside.push(outside_rows);
                let mut out = json!({
                    "implementation": implementation.name,
                    "program": program.id,
                    "required": implementation.has_required_view(),
                    "request_sha256": null,
                    "answer": null,
                    "cached": false,
                    "answer_source": null,
                    "failure": null,
                    "wall_ms": null,
                    "clock_stopped": null,
                    "views": [],
                });
                // No view applies to the program: nothing is asked.
                if implementation.views.is_empty() {
                    rows.push(out);
                    continue;
                }
                // Whether a check compares this implementation's answer with another's where the
                // definition has no end (`claims`, "Who is asked").
                let position = rows.len() - first;
                let asked_for_checks = asked_without_end[position];
                // Where the definition has no end, the rows of the implementation's non-peer
                // views: they say why, and nothing is asked but for a check, whose answer leaves
                // these rows as they are (`held`). Pure-peer implementations have no non-peer
                // views and are always asked.
                let non_peer = non_peer_views(manifest, implementation);
                let no_end_rows = if non_peer.views.is_empty() {
                    None
                } else {
                    match &definition {
                        Definition::None { class, cause } => {
                            Some(json!(definition_rows(&non_peer, class, cause.as_deref())))
                        }
                        // No trace view: nothing of the program is compared against the definition.
                        Definition::Prefix if shapes.is_none() => {
                            Some(json!(not_compared_rows(&non_peer, &no_end(&non_peer))))
                        }
                        _ => None,
                    }
                };
                let mut held = None;
                if let Some(views) = no_end_rows {
                    if baseline_stopped {
                        out["clock_stopped"] = json!("baseline");
                    }
                    if !asked_for_checks {
                        out["views"] = views;
                        rows.push(out);
                        continue;
                    }
                    held = Some(views);
                }
                let (ends, observable_ends) = match &definition {
                    Definition::Ends {
                        ends,
                        observable_ends,
                        words,
                        ..
                    } => (Some((ends, words)), Some(observable_ends)),
                    Definition::None { .. } | Definition::Prefix | Definition::Rejected { .. } => {
                        (None, None)
                    }
                };
                // The channels to ask for with their positions, or why the trace views are not
                // compared on this program; `None` for an implementation without a trace view.
                // An implementation asked only for a check is asked for no channel: nothing compares
                // its trace views on a program whose definition has no end, or no trace.
                let trace = shapes.as_ref().filter(|_| held.is_none()).map(|(channels, _)| {
                if let Some(stage) = rejected_before_run {
                    return Err(NotCompared::RejectedBeforeRun(format!(
                        "the definition rejects the program before it runs (at `{}`): it has no \
                         run, so no channel of it has an element to compare",
                        stage.as_str()
                    )));
                }
                let observed = observed.get_or_insert_with(|| {
                    observed_record(
                        manifest,
                        runner
                            .as_ref()
                            .expect("trace views require the baseline runner"),
                        update.execution,
                        program,
                        row,
                        &cache,
                    )
                });
                match observed {
                    Observed::Record(record) => {
                        asked_channels(record, channels).map_err(NotCompared::Unreadable)
                    }
                    Observed::SeveralPaths => Err(several_paths.clone()),
                    Observed::Unreadable(detail) => Err(NotCompared::Unreadable(detail.clone())),
                }
            });
                let asked = trace.as_ref().and_then(|trace| trace.as_ref().ok());
                let unasked = trace.as_ref().and_then(|trace| trace.as_ref().err());
                let end_views = front.has_end_view();
                // Some non-peer view asks for an answer whatever its trace: an end view or an
                // acceptance view.
                let answered_views = non_peer.views.iter().any(|view| !view.is_trace());
                // A program rejected before it runs has no end, and its end views are judged by
                // acceptance.
                if let Some(reason) = unasked
                    && ((ends.is_none() && rejected_before_run.is_none()) || !answered_views)
                {
                    // No non-peer view can be compared: the trace views for their reason, an end
                    // view because the definition has no end. Skip asking unless a check needs the
                    // implementation's answer (`held`).
                    let views = non_peer
                        .views
                        .iter()
                        .map(|view| {
                            let mut row = view_row(view);
                            if view.is_trace() {
                                not_compared_row(&mut row, reason);
                            } else {
                                not_compared_row(&mut row, &no_end(&non_peer));
                            }
                            row
                        })
                        .collect::<Vec<_>>();
                    if !asked_for_checks {
                        out["views"] = json!(views);
                        rows.push(out);
                        continue;
                    }
                    held = Some(json!(views));
                }
                let parts = shared.get_or_insert_with(|| {
                    request_parts(
                        vocabulary,
                        &mut inputs,
                        &cases,
                        program,
                        row,
                        rejected_before_run
                            .or_else(|| runner.is_none().then_some(program.rejected).flatten()),
                        selected.iter().any(|i| i.given == Given::Start),
                    )
                });
                let observe = asked
                    .zip(shapes.as_ref())
                    .map(|(asked, (_, shapes))| observe_value(shapes, asked));
                let request = match parts {
                    Err(reason) => Err(reason.clone()),
                    Ok((typed, start)) => resolve_auxiliary(&cases, program, implementation)
                        .and_then(|auxiliary| {
                            request(
                                manifest,
                                program,
                                implementation,
                                typed,
                                start.as_ref(),
                                observe,
                                auxiliary,
                            )
                        }),
                };
                let request = match request {
                    Ok(request) => request,
                    Err(reason) => {
                        if matches!(reason, NotCompared::ClockStopped(_)) {
                            out["clock_stopped"] = json!("start");
                        }
                        unasked_reasons[position] = Some(reason.clone());
                        out["views"] = held
                            .take()
                            .unwrap_or_else(|| json!(not_compared_rows(&non_peer, &reason)));
                        rows.push(out);
                        continue;
                    }
                };
                let bytes = canonical_json(&request).into_bytes();
                let request_sha256 = digest(&bytes);
                out["request_sha256"] = json!(request_sha256);
                let limit = Duration::from_millis(
                    implementation.time_ms.unwrap_or(manifest.budget.time_ms),
                );
                // Where the implementation names its build, the answer of an earlier run of the same
                // build on the same request (module documentation); never for an implementation
                // measured under a host-dependent metric, whose value is each run's alone.
                // An implementation whose backend calls are memoized (`super::staged`): its answer
                // is derived on every compare from its recorded calls, never cached, and no
                // reference runs under a compare of the corpus (a candidate's call with no record
                // is made, admitted as a run made now is, and kept nowhere).
                let staged = declaration["calls"]["identity"]["sha256"].as_str();
                let key = declaration["identity"]["sha256"]
                    .as_str()
                    .filter(|_| staged.is_none())
                    .filter(|_| !measures_host(manifest, declared_implementation))
                    .map(|identity| AnswerKey::new(implementation, identity, &request_sha256));
                let mut staged_note = None;
                let staged_answer = staged.and_then(|identity| {
                    let stage = super::staged::Stage {
                        implementation,
                        identity,
                        root: &root,
                        limit,
                        miss,
                        servers: &servers,
                    };
                    // The first pass queues the leg's walk (`super::staged`, "The schedule"); the
                    // judging pass takes it, or converses now.
                    if pass == Pass::Queue {
                        let walk = super::staged::Walk::of(
                            &stage,
                            &records,
                            &program.id,
                            &request,
                            &request_sha256,
                        );
                        runs.queue_walk(
                            (index, position),
                            super::serve::row_memory_mb(implementation),
                            walk,
                        );
                        return None;
                    }
                    let walked = runs.walked((index, position), &request_sha256);
                    let (source, stdout, note) = super::staged::answer(
                        &stage,
                        &mut records,
                        &runs,
                        &program.id,
                        &request,
                        &request_sha256,
                        walked,
                    );
                    staged_note = note;
                    Some((source, stdout))
                });
                // Its committed record first, then the cache, then a run.
                let stored = key.as_ref().and_then(|key| {
                    records
                        .read(&implementation.name, &program.id, key)
                        .map(|stdout| (AnswerSource::Record, stdout))
                        .or_else(|| {
                            key.read(&answers)
                                .map(|stdout| (AnswerSource::Cache, stdout))
                        })
                });
                let source = staged_answer.as_ref().map_or_else(
                    || {
                        stored
                            .as_ref()
                            .map_or(AnswerSource::Run, |(source, _)| *source)
                    },
                    |(source, _)| *source,
                );
                out["answer_source"] = json!(source.as_str());
                out["cached"] = json!(matches!(source, AnswerSource::Record | AnswerSource::Cache));
                if pass == Pass::Queue {
                    // The first pass asks for the run and judges nothing: the row is the judging
                    // pass's.
                    if stored.is_none() && staged.is_none() {
                        runs.queue(
                            (index, position),
                            &request_sha256,
                            key.as_ref().map(|key| key.name.as_str()),
                            &implementation.command,
                            implementation.serve.as_deref(),
                            &root,
                            bytes,
                            limit,
                            super::serve::row_memory_mb(implementation),
                        );
                    }
                    rows.push(out);
                    continue;
                }
                let stdout = match (staged_answer, stored) {
                    (Some((_, stdout)), _) => stdout,
                    (None, Some((_, stdout))) => Ok(stdout),
                    (None, None) => runs
                        .run(
                            (index, position),
                            &request_sha256,
                            &implementation.command,
                            implementation.serve.as_deref(),
                            &root,
                            bytes,
                            limit,
                            super::serve::row_memory_mb(implementation),
                        )
                        .map(|ran| {
                            out["wall_ms"] = json!(ran.wall_ms);
                            ran.stdout
                        }),
                };
                let fresh = source == AnswerSource::Run;
                // The answer a record may hold: one the protocol reads, or an `exhausted` one.
                let mut readable = None;
                let asks = Asked {
                    observe: asked.is_some(),
                    end_view: end_views,
                };
                let answer = stdout.and_then(|stdout| {
                    let (keeps, answer) =
                        read_whole_answer(&stdout, asks, vocabulary, front, asked, &incomplete);
                    if keeps {
                        if fresh && let Some(key) = &key {
                            // A cache that cannot be written costs the next run a start, nothing else.
                            key.write(&answers, &stdout);
                        }
                        readable = Some(stdout);
                    }
                    answer
                });
                match answer {
                    // Asked only for a check: its answer is the check's, its failure the row's,
                    // and its views keep the rows the definition's side gives them.
                    Err(failure) if held.is_some() => {
                        if failure.kind == "timeout" && out["clock_stopped"].is_null() {
                            out["clock_stopped"] = json!("implementation");
                        }
                        out["failure"] = failure.value();
                        out["views"] = held.take().unwrap_or_default();
                    }
                    Ok((stated, refused)) if held.is_some() => {
                        sides[position] = Some((stated.clone(), refused));
                        with_answer(&mut out, &stated);
                        out["views"] = held.take().unwrap_or_default();
                    }
                    Err(failure) => {
                        if failure.kind == "timeout" {
                            out["clock_stopped"] = json!("implementation");
                        }
                        out["failure"] = failure.value();
                        // A crash (a failure of kind `exit`: a failure status or a signal) on a
                        // program whose acceptance the definition states disagrees on it (README
                        // D1): the acceptance views judge it, the row keeps its failure.
                        if failure.kind == "exit" {
                            // A snapshot view of an `accepts` projection judges the crash as a
                            // value of its own ([`snapshot::crashed`]).
                            let snapshots = snapshot_rows(
                                manifest,
                                implementation,
                                program,
                                &Observation::Crash(&failure),
                                observed_values,
                            );
                            let crashed = implementation
                                .views
                                .iter()
                                .zip(snapshots)
                                .filter_map(|(view, snapshot)| {
                                    if is_peer_view(manifest, view) {
                                        return None;
                                    }
                                    snapshot.or_else(|| {
                                        if view.accepts && snapshot_kind(manifest, view).is_none() {
                                            crashed_row(view, &acceptance)
                                        } else {
                                            None
                                        }
                                    })
                                })
                                .collect::<Vec<_>>();
                            if !crashed.is_empty() {
                                let decided = implementation.views.iter().all(|view| {
                                    !view.required
                                        || crashed
                                            .iter()
                                            .any(|row| row["view"] == view.name.as_str())
                                });
                                out["failure"]["decided"] = json!(decided);
                                out["views"] = json!(crashed);
                            }
                        }
                    }
                    Ok((stated, refused)) => {
                        if in_check[position] {
                            sides[position] = Some((stated.clone(), refused.clone()));
                        }
                        if explainer.is_some() {
                            explained[position] = Some((stated.clone(), refused.clone()));
                        }
                        // The trace views' side: the front end's comparison of the answer's
                        // observations with the values of the definition's channels, which one
                        // more run of the program's baseline reads, once per program.
                        let side = match (unasked, asked, &stated.observations) {
                            (Some(reason), ..) => Ok(Some(TraceSide::Not(reason))),
                            (None, Some(asked), Some(observations)) => {
                                let definition = values.get_or_insert_with(|| {
                                    let key = trace_key(
                                        manifest,
                                        build,
                                        update.execution,
                                        program,
                                        row,
                                        &cache,
                                        &observed_channels,
                                    );
                                    value_run(
                                        runner
                                            .as_ref()
                                            .expect("trace views require the baseline runner"),
                                        &mut inputs,
                                        program,
                                        row,
                                        observed.as_ref(),
                                        &observed_channels,
                                        key.as_ref(),
                                        &store,
                                    )
                                });
                                match definition {
                                    Err(ValuesRefusal::SeveralPaths) => {
                                        Ok(Some(TraceSide::Not(&several_paths)))
                                    }
                                    Err(ValuesRefusal::Capture(why)) => Err(Trouble::Command(
                                        "trace-capture",
                                        format!("trace-capture:{}: {why}", program.id),
                                    )),
                                    Ok(definition) => {
                                        let question = TraceQuestion {
                                            implementation,
                                            channels: asked,
                                            observations,
                                            definition,
                                        };
                                        match judge_trace(vocabulary, &question) {
                                            Err(detail) => Err(Trouble::Command(
                                                "front-end",
                                                format!(
                                                    "implementation `{}`, program `{}`: {detail}",
                                                    implementation.name, program.id
                                                ),
                                            )),
                                            Ok(Err(detail)) => Err(Trouble::Malformed(detail)),
                                            Ok(Ok(judged)) => Ok(Some(TraceSide::Judged {
                                                judged,
                                                asked,
                                                definition,
                                            })),
                                        }
                                    }
                                }
                            }
                            // An answer of `could-not-apply`, or an implementation with no trace
                            // view.
                            _ => Ok(None),
                        };
                        match side {
                            Err(Trouble::Malformed(detail)) => {
                                out["failure"] =
                                    Failure::new("malformed", format!("`observations`: {detail}"))
                                        .value();
                            }
                            Err(Trouble::Command(reason, detail)) => {
                                with_answer(&mut out, &stated);
                                document["refusal"] = json!({
                                    "stage": "compare",
                                    "reason": reason,
                                    "detail": detail,
                                });
                            }
                            Ok(side) => {
                                with_answer(&mut out, &stated);
                                // The refusal's comparison, where the answer names one and the
                                // definition rejects the program.
                                // What a snapshot stores of the answer: on a K flow, its
                                // refusal as kink read it, so that no spelling of one reason is
                                // another value; every other answer as written.
                                let observed_answer = match (&stated.end, &refused) {
                                    (StatedEnd::Rejected { message, .. }, Some(canonical))
                                        if manifest.definition.is_none() =>
                                    {
                                        Stated {
                                            end: StatedEnd::Rejected {
                                                message: message.clone(),
                                                refused: Some(canonical.clone()),
                                            },
                                            ..stated.clone()
                                        }
                                    }
                                    _ => stated.clone(),
                                };
                                // The sides that end at an incomplete end, whose views compare
                                // nothing (`silence`).
                                let silence = Silence::of(
                                    &incomplete,
                                    &definition,
                                    summaries,
                                    &acceptance,
                                    &stated,
                                    refused.as_ref(),
                                )
                                .map(|silence| {
                                    silence.with_ticket_document(
                                        |canonical| vocabulary.refusal_reason_document(canonical),
                                        refused.as_ref(),
                                    )
                                });
                                // Two tickets are never compared as two reasons.
                                let compares_refusal =
                                    acceptance == Acceptance::Rejected && silence.is_none();
                                let refusal = match (&stated.end, refused, observable_ends) {
                                    (
                                        StatedEnd::Rejected {
                                            refused: Some(written),
                                            ..
                                        },
                                        Some(canonical),
                                        Some(observable_ends),
                                    ) if compares_refusal => vocabulary
                                        .judge_refusal(&RefusalQuestion {
                                            refused: written,
                                            ends: observable_ends,
                                            not_compared: &observable_left_out,
                                        })
                                        .map(|judged| Some((canonical, judged))),
                                    // A program the definition rejects before it runs has no end,
                                    // so its rejection states no part of a declared class: an
                                    // answer's `refused` is compared with nothing (README D2).
                                    _ => Ok(None),
                                };
                                // Snapshot views judge the answer alone; peer views are judged by
                                // `[[check]]` only; the other views are judged against the
                                // definition's side.
                                let snapshots = snapshot_rows(
                                    manifest,
                                    implementation,
                                    program,
                                    &Observation::Answer(&observed_answer),
                                    observed_values,
                                );
                                let judged = without_snapshot_or_peer_views(
                                    manifest,
                                    implementation,
                                    &snapshots,
                                );
                                let rows = refusal.and_then(|refusal| {
                                    answered_rows(
                                        vocabulary,
                                        judged.as_ref().unwrap_or(implementation),
                                        &stated,
                                        ends,
                                        &not_compared,
                                        side,
                                        Some(&AcceptanceSide {
                                            definition: &acceptance,
                                            refused_everywhere,
                                            refusal_undecided,
                                            refusal: refusal.as_ref(),
                                            silence: silence.as_ref(),
                                        }),
                                    )
                                    .map(|mut views| {
                                        // Snapshot views judge the answer alone, and have no
                                        // definition's side whose readings a difference names.
                                        with_definition_readings(
                                            &mut views,
                                            &definition_readings,
                                            &stated,
                                        );
                                        // Nor a value the definition names, so no pick of the
                                        // answer bears on them either.
                                        with_registry(&mut views, &stated);
                                        with_snapshot_rows(
                                            manifest,
                                            implementation,
                                            snapshots,
                                            views,
                                        )
                                    })
                                });
                                match rows {
                                    Ok(views) => {
                                        out["views"] = json!(views);
                                    }
                                    Err(detail) => {
                                        document["refusal"] = json!({
                                            "stage": "compare",
                                            "reason": "front-end",
                                            "detail": format!("implementation `{}`, program `{}`: {detail}", implementation.name, program.id),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                // Its record, once the row has read the whole answer: a failure is never written.
                if let (Some(key), Some(stdout)) = (&key, &readable) {
                    records.settle(&implementation.name, &program.id, key, source, stdout, &out);
                }
                if let Some(note) = staged_note {
                    super::staged::settle(
                        &mut records,
                        &implementation.name,
                        &program.id,
                        note,
                        readable.as_deref(),
                        false,
                    );
                }
                rows.push(out);
            }
            if pass == Pass::Queue {
                // Kept for the judging pass, which builds the same requests from them.
                definitions[index] = Some(definition);
                request_parts_of[index] = shared;
                observed_records[index] = observed;
                continue;
            }
            debug_assert_eq!(rows.len(), first + selected.len());
            for (((row, implementation), outside), domains) in rows[first..]
                .iter_mut()
                .zip(&selected)
                .zip(outside)
                .zip(&domains)
            {
                if let Some(outside) = outside {
                    with_outside_rows(manifest, row, implementation, &outside);
                }
                // A view whose domain membership the clock left undecided rests on a run the clock
                // stopped: the row is not decided on this host (`keep`).
                if row["clock_stopped"].is_null()
                    && let Some(clock) = domain_clock(domains, program)
                {
                    row["clock_stopped"] = json!(clock);
                }
            }
            if !checks.is_empty() {
                let (ends, observable_ends) = match &definition {
                    Definition::Ends {
                        ends,
                        observable_ends,
                        words,
                        ..
                    } => (Some((ends, words)), Some(observable_ends)),
                    Definition::None { .. } | Definition::Prefix | Definition::Rejected { .. } => {
                        (None, None)
                    }
                };
                // An answer's view row against the definition's side, judged as above: the
                // refusal's comparison where the answer names one and the definition rejects the
                // program, then the view's.
                let judge = |implementation: &ImplementationSection,
                             stated: &Stated,
                             canonical: Option<&Value>|
                 -> Result<Value, String> {
                    let refusal = match (&stated.end, canonical, observable_ends) {
                        (
                            StatedEnd::Rejected {
                                refused: Some(written),
                                ..
                            },
                            Some(canonical),
                            Some(observable_ends),
                        ) if acceptance == Acceptance::Rejected => Some((
                            canonical.clone(),
                            vocabulary.judge_refusal(&RefusalQuestion {
                                refused: written,
                                ends: observable_ends,
                                not_compared: &observable_left_out,
                            })?,
                        )),
                        _ => None,
                    };
                    let mut views = answered_rows(
                        vocabulary,
                        implementation,
                        stated,
                        ends,
                        &not_compared,
                        None,
                        Some(&AcceptanceSide {
                            definition: &acceptance,
                            refused_everywhere,
                            refusal_undecided,
                            refusal: refusal.as_ref(),
                            // A check judges only subjects that give a value: a silent one stands
                            // beside its classes (`claims`), so no side here is silent.
                            silence: None,
                        }),
                    )?;
                    // Judged again on the answer cut to the common part, a difference still carries
                    // both sides' readings, as the view's own row does.
                    with_definition_readings(&mut views, &definition_readings, stated);
                    views.into_iter().next().ok_or_else(|| {
                        format!("the view of `{}` was not judged", implementation.name)
                    })
                };
                let specification = claims::Specification {
                    definition: &definition,
                    acceptance: &acceptance,
                    baseline_stopped,
                    summaries: row.row["ends"].as_array().map_or(&[][..], Vec::as_slice),
                    judge: &judge,
                };
                match claims::program_checks(
                    manifest,
                    vocabulary,
                    &checks,
                    &selected,
                    program,
                    &rows[first..],
                    &sides,
                    &unasked_reasons,
                    &specification,
                    &not_compared,
                    corpus,
                ) {
                    Ok(verdicts) => checked.extend(verdicts),
                    Err(detail) => {
                        document["refusal"] = json!({
                            "stage": "compare",
                            "reason": "front-end",
                            "detail": format!("program `{}`: {detail}", program.id),
                        });
                    }
                }
            }
            // After the answer records are settled and the checks judged: an explanation enters
            // neither.
            if let Some(explainer) = explainer.as_mut() {
                explainer.program(
                    vocabulary,
                    &selected,
                    &mut rows[first..],
                    &explained,
                    &mut checked[checked_first..],
                    row,
                    &not_compared,
                    &incomplete,
                    finished,
                );
            }
            crate::search::progress::compare_done(
                progress,
                index + 1,
                total_programs,
                &program.id,
                judge_started.elapsed(),
            );
        }
            },
        );
        if pass == Pass::Queue {
            crate::progress::say(
                progress,
                crate::progress::Line::CompareQueued {
                    queued: runs.queued_count(),
                    ceiling: runs.ceiling(),
                },
            );
        }
    }
    // The pool's runs have all been read: no process of an implementation outlives the rows.
    drop(runs);
    // Each view waiver read against its verdict, and each check waiver against its row
    // (`claims`); none names a candidate.
    let selected_program_set: Option<BTreeSet<&str>> = selection
        .as_ref()
        .map(|ids| ids.iter().map(String::as_str).collect());
    let waivers = if corpus {
        let mut waivers =
            claims::with_waivers(&selected, &mut rows, selected_program_set.as_ref());
        waivers.extend(claims::check_waivers(
            &checks,
            &checked,
            selected_program_set.as_ref(),
        ));
        waivers
    } else {
        Vec::new()
    };
    document["implementations"] = json!(declared);
    document["programs"] = json!(programs);
    if let Some(selected_programs) = selected_programs_value {
        document[crate::search::PROGRAMS_SELECTED] = selected_programs;
    }
    if let Some(stop) = manifest.stop_value() {
        document["stop"] = stop;
    }
    document["result"] = json!({"not_compared": not_compared});
    // A flow without a `[[check]]` or a waiver of a view or a check has neither member, so its
    // document is the one it was before checks existed.
    let declares_checks = !manifest.checks.is_empty();
    document["summary"] = summarized(
        manifest,
        &document["implementations"],
        &rows,
        declares_checks.then_some(checked.as_slice()),
        (!waivers.is_empty()).then_some(waivers.as_slice()),
    );
    if declares_checks {
        document[claims::CHECK_DECLARATIONS] = json!(
            manifest
                .checks
                .iter()
                .map(CheckSection::value)
                .collect::<Vec<_>>()
        );
        document[claims::CHECKS] = json!(checked);
    }
    if !waivers.is_empty() {
        document["waivers"] = json!(waivers);
    }
    document["rows"] = json!(rows);
    if let Some(explainer) = &explainer {
        document[explain::EXPLANATIONS] = explainer.value();
    }
    if let Some(records) = records.value() {
        document["records"] = records;
    }
    if programs_failed(&update) && document["refusal"].is_null() {
        document["cache_error"] = json!(true);
    }
    document
}

/// The reading of `stdout`, an implementation's answer to a request that asked `asks` (and the
/// channels `asked`, where it asked for a trace), by the protocol and then by the front end's
/// `vocabulary` as `front` declares the implementation: the answer and its rejection's canonical
/// `refused`, or the failure. The flag says whether the cache and a record keep the answer: one
/// the protocol reads, or an `exhausted` one (the build's answer to the request within its own
/// budget, which gives no verdict). An `unavailable` answer is a failure the protocol reads first,
/// so it is never kept: it is a fact of this host, which a host where the implementation is set
/// up must not read. `compare` and `compare --fill` read every answer by this one reading, so a
/// record either writes is the one the other writes.
pub(super) fn read_whole_answer(
    stdout: &[u8],
    asks: Asked,
    vocabulary: &dyn Vocabulary,
    front: &ImplementationSection,
    asked: Option<&Vec<AskedChannel>>,
    incomplete: &[&str],
) -> (bool, Result<(Stated, Option<Value>), Failure>) {
    let read = read_answer(stdout, asks);
    let keeps = read
        .as_ref()
        .map_or_else(|failure| failure.kind == EXHAUSTED, |_| true);
    let answer = read.and_then(|stated| {
        if let Some(cells) = &stated.cells {
            vocabulary
                .read_answer(front, cells)
                .map_err(|detail| Failure::new("malformed", format!("`cells`: {detail}")))?;
        }
        if let (Some(asked), Some(observations)) = (asked, &stated.observations) {
            stated_channels(observations, asked)
                .map_err(|detail| Failure::new("malformed", format!("`observations`: {detail}")))?;
        }
        // A rejection's `refused` names a refusal of the definition, read in its vocabulary: its
        // canonical document, which a lock row holds.
        let refused = match &stated.end {
            StatedEnd::Rejected {
                refused: Some(refused),
                ..
            } => Some(
                vocabulary
                    .read_refusal_of(front, refused)
                    .map_err(|detail| Failure::new("malformed", format!("`refused`: {detail}")))?,
            ),
            _ => None,
        };
        // A rejection at an incomplete end names its ticket (`silence`).
        if let (
            StatedEnd::Rejected {
                refused: Some(written),
                ..
            },
            Some(canonical),
        ) = (&stated.end, &refused)
            && let Some(detail) = silence::unticketed(written, canonical, incomplete)
        {
            return Err(Failure::new("malformed", detail));
        }
        Ok((stated, refused))
    });
    (keeps, answer)
}

/// A compare document's `summary` over `rows`, the rows of the implementations `declared`
/// (`implementations`, their declarations as the document states them), with the counts of
/// `checks` and `waivers` where the document has those members (`None`: it has not).
fn summarized(
    manifest: &FlowManifest,
    declared: &Value,
    rows: &[Value],
    checks: Option<&[Value]>,
    waivers: Option<&[Value]>,
) -> Value {
    let declarations = json!({
        "implementations": declared,
        "projections": manifest.projections_value(),
    });
    let snapshots = snapshot_views(&declarations);
    let metrics = metric_views(&declarations);
    let mut summary = summary(
        rows,
        &snapshots,
        &metrics,
        !manifest.incomplete_ends().is_empty(),
    );
    let [check_counts, waiver_counts] = claims::counts(checks, waivers);
    if let Some(counts) = check_counts {
        summary[claims::CHECKS] = counts;
    }
    if let Some(counts) = waiver_counts {
        summary["waivers"] = counts;
    }
    summary
}

/// `compare` of `manifest`'s programs, candidates `admit --compare` asks about, no corpus cases
/// ([`crate::candidates`]): compare's own run with `cache` as its result cache (admit's scratch,
/// whose records of the candidates' baselines admit's coverage wrote), caching the answers in
/// `answers` (the flow's cache, read and written as `compare` reads and writes it), and reading
/// and writing no committed answer record and no view waiver ([`Subjects::Candidates`]).
/// [`program_part`] gives what it says of each candidate.
pub(crate) fn candidates(
    manifest: &FlowManifest,
    cache: &Path,
    answers: &Path,
    vocabulary: Option<&dyn Vocabulary>,
) -> Value {
    let options = CompareOptions {
        cache: Some(cache.to_path_buf()),
        ..CompareOptions::default()
    };
    compared(
        manifest,
        &options,
        vocabulary,
        Subjects::Candidates { answers },
        &mut Vec::new(),
        None,
    )
}

/// What `document`, a compare document of `manifest`, says of `program`: `{rows, checks,
/// summary}`, its rows and its check rows as the document states them (`checks` empty where the
/// document has none), and the document's `summary` counted over them alone. No verdict of a
/// program depends on another's, so the part is what a compare of `program` alone gives.
pub(crate) fn program_part(manifest: &FlowManifest, document: &Value, program: &str) -> Value {
    let of = |member: &str| {
        document[member]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|entry| entry["program"] == program)
            .cloned()
            .collect::<Vec<_>>()
    };
    let rows = of("rows");
    let checks = of(claims::CHECKS);
    let waivers = of("waivers");
    let summary = summarized(
        manifest,
        &document["implementations"],
        &rows,
        document.get(claims::CHECKS).map(|_| checks.as_slice()),
        document.get("waivers").map(|_| waivers.as_slice()),
    );
    json!({"rows": rows, "checks": checks, "summary": summary})
}

/// Whether a program's record could not be written (its row's `cache_error`), which fails the
/// command as it fails `coverage`.
pub(crate) fn programs_failed(update: &crate::results::ResultsUpdate) -> bool {
    update.rows.iter().any(|row| {
        row.row["cache_error"]
            .as_str()
            .is_some_and(|error| error != crate::results::RESULT_CACHE_NO_BUILD)
    })
}

/// A program's typed inputs and, where some implementation is given it, its start or why it has
/// none ([`request_parts`]); `Err` when its inputs have no document: why no view is compared.
type RequestParts = Result<(Value, Option<Result<Value, NotCompared>>), NotCompared>;

/// The request's typed inputs and, where some selected implementation is given it, the start
/// (or why it has none), for `program`; `Err` when its inputs have no document. `rejected` is
/// the stage at which the definition rejects the program before it runs, if it does: it then
/// has no start, and, rejected at `input`, its inputs no document where the front end writes
/// none, which no view needs to fail on.
fn request_parts(
    vocabulary: &dyn Vocabulary,
    inputs: &mut crate::admit::InputSession<'_>,
    cases: &crate::manifest::CaseRoot,
    program: &Program,
    row: &ProgramRow,
    rejected: Option<RejectedStage>,
    start: bool,
) -> RequestParts {
    let mut files = cases.case_files(program);
    let typed = vocabulary
        .inputs(program, &mut files)
        .map_err(|detail| no_inputs(rejected, &detail))?;
    if !start {
        return Ok((typed, None));
    }
    if let Some(stage) = rejected {
        return Ok((typed, Some(Err(no_start(stage)))));
    }
    let test = match (&row.test, &row.inputs) {
        (Some(test), _) => Ok(test.clone()),
        (None, Some(case)) => inputs
            .test_case(program, case)
            .map_err(|refusal: AdmissionRefusal| refusal.detail),
        (None, None) => Err("the program's inputs cannot be read".to_owned()),
    };
    let unreadable = |detail| {
        NotCompared::Unreadable(format!("the definition's start has no document: {detail}"))
    };
    let start = match test.and_then(|test| inputs.start(&test)) {
        Ok(Some(state)) => vocabulary.start(&state).map_err(unreadable),
        // The clock only cancels: a start it stopped is no answer on this host.
        Ok(None) => Err(NotCompared::ClockStopped(
            "the clock (budget.time_ms) stopped the definition's depth-0 run: its start is not \
             known on this host"
                .to_owned(),
        )),
        Err(detail) => Err(unreadable(detail)),
    };
    Ok((typed, Some(start)))
}

/// Why no view of a program whose inputs the front end writes no document of (`detail`) is
/// compared: the definition rejects a program rejected at `input` (`rejected`) for the value the
/// request would carry, which no view needs to fail on (`rejected-before-run`); any other
/// program's inputs decoded at admission, so their having no document is the front end's fault
/// (`unreadable`).
pub(super) fn no_inputs(rejected: Option<RejectedStage>, detail: &str) -> NotCompared {
    match rejected {
        Some(RejectedStage::Input) => NotCompared::RejectedBeforeRun(format!(
            "the definition rejects the program's input before it runs (at `input`), so the \
             request has no document of it: {detail}"
        )),
        _ => NotCompared::Unreadable(format!("the program's inputs have no document: {detail}")),
    }
}

/// Why an implementation given `start` is not asked about a program the definition rejects
/// before it runs (at `stage`): it has no start.
pub(super) fn no_start(stage: RejectedStage) -> NotCompared {
    NotCompared::RejectedBeforeRun(format!(
        "the definition rejects the program before it runs (at `{}`): it has no start to give an \
         implementation given `start`",
        stage.as_str()
    ))
}

/// Maximum `$data-file` include depth when resolving `[auxiliary]` values.
const MAX_AUXILIARY_DEPTH: usize = 64;

/// Resolve the case-level `[auxiliary]` entries requested by `implementation.auxiliary` into a
/// JSON object suitable for `request["auxiliary"]`; returns `Ok(None)` when the implementation
/// requests no auxiliary inputs.
pub(super) fn resolve_auxiliary(
    cases: &crate::manifest::CaseRoot,
    program: &Program,
    implementation: &ImplementationSection,
) -> Result<Option<Value>, NotCompared> {
    if implementation.auxiliary.is_empty() {
        return Ok(None);
    }
    let mut files = cases.case_files(program);
    let mut resolved = Map::new();
    let initial = program
        .case_file
        .as_deref()
        .or(program.case.as_deref())
        .map(|file| {
            std::fs::canonicalize(cases.directory.join(file))
                .ok()
                .and_then(|resolved| {
                    resolved
                        .strip_prefix(&cases.directory)
                        .ok()
                        .map(|rel| rel.to_string_lossy().replace('\\', "/"))
                })
                .unwrap_or_else(|| file.replace('\\', "/"))
        });
    for name in &implementation.auxiliary {
        let Some(raw) = program.auxiliary.get(name) else {
            return Err(NotCompared::MissingAuxiliary(format!(
                "implementation `{}` requests auxiliary input `{name}`, which program `{}` does \
                 not declare in `[auxiliary]`",
                implementation.name, program.id
            )));
        };
        let at = format!("auxiliary.{name}");
        let json = toml_auxiliary_to_json(raw, &at).map_err(NotCompared::MissingAuxiliary)?;
        let mut reading = initial.clone().into_iter().collect::<Vec<_>>();
        let value = resolve_auxiliary_value(json, &at, &mut files, None, &mut reading)
            .map_err(NotCompared::MissingAuxiliary)?;
        resolved.insert(name.clone(), value);
    }
    Ok(Some(Value::Object(resolved)))
}

/// Convert a TOML value from `[auxiliary]` into JSON, refusing datetimes and non-finite floats.
fn toml_auxiliary_to_json(value: &toml::Value, path: &str) -> Result<Value, String> {
    match value {
        toml::Value::String(s) => Ok(Value::String(s.clone())),
        toml::Value::Integer(n) => Ok(Value::Number((*n).into())),
        toml::Value::Float(f) => serde_json::Number::from_f64(*f)
            .map(Value::Number)
            .ok_or_else(|| format!("`{path}`: non-finite float cannot be represented in JSON")),
        toml::Value::Boolean(b) => Ok(Value::Bool(*b)),
        toml::Value::Datetime(_) => Err(format!(
            "`{path}`: TOML datetime cannot be represented in a JSON request"
        )),
        toml::Value::Array(items) => items
            .iter()
            .enumerate()
            .map(|(i, item)| toml_auxiliary_to_json(item, &format!("{path}[{i}]")))
            .collect::<Result<Vec<_>, _>>()
            .map(Value::Array),
        toml::Value::Table(table) => table
            .iter()
            .map(|(k, v)| {
                Ok((
                    k.clone(),
                    toml_auxiliary_to_json(v, &format!("{path}.{k}"))?,
                ))
            })
            .collect::<Result<Map<_, _>, String>>()
            .map(Value::Object),
    }
}

/// Recursively resolve `{ "$text-file" = path }`, `{ "$file" = path }`, and
/// `{ "$data-file" = path }` references inside an `[auxiliary]` JSON value against `files`.
fn resolve_auxiliary_value(
    value: Value,
    path: &str,
    files: &mut dyn crate::admit::InputFiles,
    from: Option<&str>,
    reading: &mut Vec<String>,
) -> Result<Value, String> {
    match value {
        Value::Object(mut map) => {
            let directive = ["$text-file", "$file", "$data-file"]
                .into_iter()
                .find(|key| map.contains_key(*key));
            if let Some(directive) = directive {
                if map.len() != 1 {
                    return Err(format!(
                        "`{path}`: a `{directive}` reference table must hold only `{directive}`"
                    ));
                }
                let Some(Value::String(target)) = map.remove(directive) else {
                    return Err(format!("`{path}.{directive}`: expected a file path string"));
                };
                if target.is_empty() {
                    return Err(format!("`{path}.{directive}`: empty file path"));
                }
                let (name, bytes) = files
                    .read(from, &target)
                    .map_err(|detail| format!("`{path}.{directive}` `{target}`: {detail}"))?;
                return match directive {
                    "$text-file" => String::from_utf8(bytes)
                        .map(Value::String)
                        .map_err(|error| {
                            format!("`{path}.$text-file` `{target}` is not UTF-8: {error}")
                        }),
                    "$file" => {
                        let mut hex = String::with_capacity(bytes.len() * 2);
                        for byte in bytes {
                            use std::fmt::Write;
                            let _ = write!(&mut hex, "{byte:02x}");
                        }
                        Ok(json!({ "$hex": hex }))
                    }
                    "$data-file" => {
                        if let Some(first) = reading.iter().position(|file| file == &name) {
                            let cycle = reading[first..]
                                .iter()
                                .chain([&name])
                                .map(|file| format!("`{file}`"))
                                .collect::<Vec<_>>()
                                .join(" includes ");
                            return Err(format!(
                                "`{path}.$data-file` `{target}` includes a file already being \
                                 read: {cycle}"
                            ));
                        }
                        if reading.len() >= MAX_AUXILIARY_DEPTH {
                            return Err(format!(
                                "`{path}.$data-file` `{target}` exceeds maximum include depth \
                                 ({MAX_AUXILIARY_DEPTH})"
                            ));
                        }
                        let extension = Path::new(&name).extension().and_then(|ext| ext.to_str());
                        let parsed = if extension
                            .is_some_and(|ext| ext.eq_ignore_ascii_case("json"))
                        {
                            serde_json::from_slice::<Value>(&bytes).map_err(|error| {
                                format!("`{path}.$data-file` `{target}` is not valid JSON: {error}")
                            })?
                        } else if extension.is_some_and(|ext| ext.eq_ignore_ascii_case("toml")) {
                            let text = String::from_utf8(bytes).map_err(|error| {
                                format!("`{path}.$data-file` `{target}` is not UTF-8: {error}")
                            })?;
                            let table: toml::Table = toml::from_str(&text).map_err(|error| {
                                format!("`{path}.$data-file` `{target}` is not valid TOML: {error}")
                            })?;
                            toml_auxiliary_to_json(&toml::Value::Table(table), path)?
                        } else {
                            return Err(format!(
                                "`{path}.$data-file` `{target}`: expected a `.json` or `.toml` \
                                 file"
                            ));
                        };
                        reading.push(name.clone());
                        let out =
                            resolve_auxiliary_value(parsed, path, files, Some(&name), reading);
                        reading.pop();
                        out
                    }
                    _ => unreachable!(),
                };
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                let child =
                    resolve_auxiliary_value(v, &format!("{path}.{k}"), files, from, reading)?;
                out.insert(k, child);
            }
            Ok(Value::Object(out))
        }
        Value::Array(items) => items
            .into_iter()
            .enumerate()
            .map(|(i, item)| {
                resolve_auxiliary_value(item, &format!("{path}[{i}]"), files, from, reading)
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Value::Array),
        other => Ok(other),
    }
}

/// The request to `implementation` for `program`: `{protocol, inputs, stop, start, observe,
/// auxiliary, answer_space}`, `protocol` [`PROTOCOL`], `stop` the corpus's count for the program
/// where it has a `[stop]`, `start` where the implementation is given it, `observe`
/// ([`observe_value`]) where a trace is asked of it, `auxiliary` where the implementation declares
/// `auxiliary = [...]`, and `answer_space = "projected"` when declared. It names no program.
pub(super) fn request(
    manifest: &FlowManifest,
    program: &Program,
    implementation: &ImplementationSection,
    typed: &Value,
    start: Option<&Result<Value, NotCompared>>,
    observe: Option<Value>,
    auxiliary: Option<Value>,
) -> Result<Value, NotCompared> {
    let mut request = Map::new();
    request.insert("protocol".into(), json!(PROTOCOL));
    // A request names no program: an answer is a function of what the request states, and the
    // id is the corpus's name for the program, which no answer may depend on.
    request.insert("inputs".into(), typed.clone());
    if let Some(stop) = &manifest.stop {
        request.insert(
            "stop".into(),
            json!({"count": program.stop_count.unwrap_or(stop.count).get()}),
        );
    }
    if implementation.given == Given::Start {
        match start {
            Some(Ok(start)) => {
                request.insert("start".into(), start.clone());
            }
            Some(Err(reason)) => return Err(reason.clone()),
            None => {
                return Err(NotCompared::Unreadable(
                    "the definition's start was not read".to_owned(),
                ));
            }
        }
    }
    if let Some(observe) = observe {
        request.insert("observe".into(), observe);
    }
    if let Some(auxiliary) = auxiliary {
        request.insert("auxiliary".into(), auxiliary);
    }
    if implementation.answer_space == crate::manifest::AnswerSpace::Projected {
        request.insert(
            "answer_space".into(),
            json!(implementation.answer_space.as_str()),
        );
    }
    Ok(Value::Object(request))
}
