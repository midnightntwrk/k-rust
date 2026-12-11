//! `compare --fill`: the answers of the selected implementations, run and kept, with nothing
//! judged (kink-flow's README, "Filling the answers").
//!
//! An answer is kept under its key ([`AnswerKey`]): the request's digest, the implementation's
//! identity and command, and the protocol. The request of an implementation given `inputs` with
//! no trace view is the program's typed inputs (and the corpus's `[stop]` count), so it rests on
//! no run of the definition. What may rest on one is whether `compare` asks at all: an
//! implementation that is a subject of no `[[check]]` with two implementation subjects is asked
//! only where the definition's baseline has an end. A fill therefore takes the implementations
//! whose every request a compare of the whole flow makes whatever the definition's runs give: each
//! one given `inputs`, with no trace view, a subject of such a check, and with an identity and no
//! host-dependent metric, so that its answers are kept. Any other is refused at stage `fill`
//! before anything runs, naming what its requests rest on.
//!
//! For each such implementation and program, the fill builds the request a compare of the whole
//! flow builds, reads its committed record and then the cache as compare reads them, and runs
//! the implementation where neither answers, under compare's `--jobs` admission
//! ([`super::jobs`]). Each answer is read by compare's own reading ([`read_whole_answer`]), the
//! cache written where compare writes it and the record settled as compare settles it
//! ([`crate::answer_records`]), so every file a fill writes is the file a compare that made the
//! same run writes, and a later compare reads it as its own. No baseline of the definition is run
//! and nothing is judged.

use super::jobs::{Pass, Runs};
use super::*;
use crate::manifest::CaseRoot;

/// The schema of the `compare --fill` document.
pub const FILL_SCHEMA: &str = "kink-flow-compare-fill";
/// Its format: one entry per selected implementation (`implementations`), the answer records'
/// member (`records`, compare's), and the refusal.
pub const FILL_FORMAT: &str = "kink-compare-fill/1";

/// What `compare --fill` reads of compare's preparation of a run ([`super::command`]): the flow,
/// its options and front end, and, per selected implementation, its declaration's value (with its
/// identity's digest) and the projections of its views that have a domain.
pub(super) struct Filling<'a> {
    pub(super) manifest: &'a FlowManifest,
    pub(super) options: &'a CompareOptions,
    pub(super) vocabulary: &'a dyn Vocabulary,
    /// Whether a front end gave the vocabulary (else kink-flow's own compares a K flow).
    pub(super) front_end_given: bool,
    pub(super) selected: &'a [&'a ImplementationSection],
    pub(super) declared: &'a [Value],
    pub(super) domains: &'a [Vec<Option<ProjectionSection>>],
    /// The flow's directory, where an implementation runs.
    pub(super) root: &'a Path,
    pub(super) cases: &'a CaseRoot,
    /// The cache directory, whose answer cache a fill reads and writes.
    pub(super) cache: &'a Path,
    /// Where `--progress` prints.
    pub(super) progress: crate::progress::Sink<'a>,
    /// The `programs_selected` object when `--program` or `--programs-from` narrowed the run.
    pub(super) selected_programs: Option<&'a Value>,
}

/// `compare --fill` on `manifest` with the front end's `vocabulary`: the document and its exit
/// status, [`EXIT_YES`] where every request was answered (by a run, its record or the cache);
/// otherwise the join of each failed run's status as compare gives it (`timeout` [`EXIT_UNANSWERED`],
/// every other failure [`EXIT_UNASKED`]) and the records' ([`crate::answer_records`]). A refused
/// fill is [`EXIT_UNASKED`].
pub fn command(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
) -> (Value, u8) {
    command_with_progress(manifest, options, vocabulary, None)
}

/// [`command`], reporting progress lines through `progress` when given.
pub fn command_with_progress(
    manifest: &FlowManifest,
    options: &CompareOptions,
    vocabulary: Option<&dyn Vocabulary>,
    progress: crate::progress::Sink<'_>,
) -> (Value, u8) {
    let options = CompareOptions {
        fill: true,
        ..options.clone()
    };
    let document = compared(
        manifest,
        &options,
        vocabulary,
        Subjects::Corpus(RecordMode::Write),
        &mut Vec::new(),
        progress,
    );
    if document["schema"] == FILL_SCHEMA {
        let status = fill_status(&document);
        return (document, status);
    }
    // Compare refused the flow before a fill began: the refusal is the fill's.
    let refusal = if document["refusal"].is_object() {
        document["refusal"].clone()
    } else {
        json!({
            "stage": document["spec"]["stage"],
            "reason": document["spec"]["reason"],
            "detail": document["spec"]["detail"],
        })
    };
    (refused_fill(refusal), EXIT_UNASKED)
}

fn refused_fill(refusal: Value) -> Value {
    json!({
        "schema": FILL_SCHEMA,
        "format": FILL_FORMAT,
        "implementations": [],
        "records": null,
        "refusal": refusal,
    })
}

fn fill_refusal(reason: &str, detail: String) -> Value {
    refused_fill(json!({"stage": "fill", "reason": reason, "detail": detail}))
}

/// The exit status of a fill document ([`command`]).
#[must_use]
pub fn fill_status(document: &Value) -> u8 {
    if document["refusal"].is_object() {
        return EXIT_UNASKED;
    }
    let failed = document["implementations"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|entry| entry["failed"].as_array().into_iter().flatten())
        .map(|failed| {
            if failed["failure"]["kind"] == "timeout" {
                EXIT_UNANSWERED
            } else {
                EXIT_UNASKED
            }
        })
        .fold(EXIT_YES, exit_join);
    let refused = document["implementations"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|entry| entry["refused"].as_array().into_iter().flatten())
        .filter(|entry| {
            !matches!(
                entry["reason"].as_str(),
                Some("outside-domain" | "rejected-before-run")
            )
        })
        .map(|_| EXIT_UNASKED)
        .fold(EXIT_YES, exit_join);
    exit_join(
        exit_join(failed, refused),
        crate::answer_records::status(document),
    )
}

/// Why a fill cannot make `implementation`'s requests as a compare of the whole flow makes them
/// without a run of the definition, or keeps none of its answers: the refusal's reason and
/// detail. `checks` are the flow's checks; `identity` its identity's digest, where it declares one.
fn refusal_of(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
    identity: Option<&str>,
    checks: &[&CheckSection],
) -> Option<(&'static str, String)> {
    let name = &implementation.name;
    if identity.is_none() {
        return Some((
            "unkeyed",
            format!(
                "implementation `{name}` declares no identity, so no answer of it is kept: a \
                 fill would make runs that no later compare reads"
            ),
        ));
    }
    if measures_host(manifest, implementation) {
        return Some((
            "unkeyed",
            format!(
                "a view of implementation `{name}` measures a host-dependent metric, whose value \
                 is each run's own, so no answer of it is kept"
            ),
        ));
    }
    if implementation.given == Given::Start {
        return Some((
            "rests-on-definition",
            format!(
                "implementation `{name}` is given the definition's start, the state a run of the \
                 definition reaches: its requests rest on that run (run `compare --only {name}`)"
            ),
        ));
    }
    if implementation.views.iter().any(ViewSection::is_trace) {
        return Some((
            "rests-on-definition",
            format!(
                "implementation `{name}` has a trace view, whose request asks for as many \
                 positions as the definition's baseline holds: its requests rest on that run \
                 (run `compare --only {name}`)"
            ),
        ));
    }
    let asked_everywhere = implementation
        .views
        .iter()
        .all(|view| is_peer_view(manifest, view))
        || checks
            .iter()
            .any(|check| check.implementations().count() >= 2 && check.subjects.contains(name));
    if !asked_everywhere {
        return Some((
            "rests-on-definition",
            format!(
                "implementation `{name}` is a subject of no [[check]] with two implementation \
                 subjects, so compare asks it only where the definition's baseline has an end: \
                 whether it is asked rests on that run (run `compare --only {name}`)"
            ),
        ));
    }
    None
}

/// One selected implementation's part of the fill.
#[derive(Default)]
struct Tally {
    /// The programs whose request a run of this fill answered.
    ran: Vec<Value>,
    /// The programs whose request its record or the cache answered: `{program, source}`.
    present: Vec<Value>,
    /// The programs compare asks nothing of it: `{program, reason, detail}`.
    refused: Vec<Value>,
    /// The programs whose answer failed: `{program, failure}`.
    failed: Vec<Value>,
    /// Its `could-not-apply` answers (by a run, its record or the cache) by the class each states
    /// ([`read_class`]): evidence for the corpus's inventory, never a count of `counts`.
    classes: BTreeMap<String, usize>,
    /// Its `could-not-apply` answers that state no class.
    unclassed: usize,
}

/// The fill's document ([`command`]) over compare's preparation `filling`, writing the answers
/// in `records` and the cache.
pub(super) fn filled(filling: &Filling<'_>, mut records: Records) -> Value {
    let Filling {
        manifest,
        options,
        vocabulary,
        front_end_given,
        selected,
        declared,
        domains,
        root,
        cases,
        cache,
        progress,
        selected_programs,
    } = *filling;
    // The checks of a compare of the whole flow, which decide who it asks whatever the
    // definition's runs give.
    let every = manifest.implementations.iter().collect::<Vec<_>>();
    let checks = claims::selected_checks(manifest, &every);
    if let Err(refusal) = checks_compare(
        manifest,
        checks.iter().copied(),
        front_end_given.then_some(vocabulary),
    ) {
        return refused_fill(json!({
            "stage": "check",
            "reason": refusal.reason,
            "detail": refusal.detail,
        }));
    }
    let identities = declared
        .iter()
        .map(|value| value["identity"]["sha256"].as_str())
        .collect::<Vec<_>>();
    if let Some((reason, detail)) =
        selected
            .iter()
            .zip(&identities)
            .find_map(|(implementation, identity)| {
                refusal_of(manifest, implementation, *identity, &checks)
            })
    {
        return fill_refusal(reason, detail);
    }
    let answers = Store::new(cache);
    let incomplete = manifest.incomplete_ends();
    let mut runs = Runs::new(options.jobs, options.memory_reserve_kib);
    // The servers of the legs that declare `serve` (`super::serve`), shared with the walks.
    let servers = runs.servers();
    let mut document = json!({"schema": FILL_SCHEMA, "format": FILL_FORMAT});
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
    let mut tallies = selected
        .iter()
        .map(|_| Tally::default())
        .collect::<Vec<_>>();
    // Each program's typed inputs, read once.
    let mut typed_of: Vec<Option<Result<Value, NotCompared>>> =
        manifest.programs.iter().map(|_| None).collect();
    let total_programs = manifest.programs.len();
    for &pass in passes {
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
                for (index, program) in manifest.programs.iter().enumerate() {
            for (position, ((declared_implementation, identity), domains)) in
                selected.iter().zip(&identities).zip(domains).enumerate()
            {
                let tally = &mut tallies[position];
                let not_asked = |tally: &mut Tally, reason: &str, detail: String| {
                    if pass == Pass::Judge {
                        tally.refused.push(json!({
                            "program": program.id,
                            "reason": reason,
                            "detail": detail,
                        }));
                    }
                };
                // Asked under the views whose domain holds the program, as compare asks it.
                let (applying, _, _) =
                    applying_views(declared_implementation, domains, &None, program, manifest);
                let implementation = applying.as_ref().unwrap_or(*declared_implementation);
                if implementation.views.is_empty() {
                    not_asked(
                        tally,
                        "outside-domain",
                        "no view of the implementation applies to the program (each view's \
                         domain leaves it out): compare asks nothing"
                            .to_owned(),
                    );
                    continue;
                }
                let typed = typed_of[index].get_or_insert_with(|| {
                    vocabulary
                        .inputs(program, &mut cases.case_files(program))
                        .map_err(|detail| no_inputs(program.rejected, &detail))
                });
                let request = match typed {
                    Err(reason) => Err(reason.clone()),
                    Ok(typed) => {
                        resolve_auxiliary(cases, program, implementation).and_then(|auxiliary| {
                            request(
                                manifest,
                                program,
                                implementation,
                                typed,
                                None,
                                None,
                                auxiliary,
                            )
                        })
                    }
                };
                let request = match request {
                    Ok(request) => request,
                    Err(reason) => {
                        not_asked(tally, reason.reason(), reason.detail());
                        continue;
                    }
                };
                let bytes = canonical_json(&request).into_bytes();
                let request_sha256 = digest(&bytes);
                let limit = Duration::from_millis(
                    implementation.time_ms.unwrap_or(manifest.budget.time_ms),
                );
                let Some(identity) = identity else {
                    continue;
                };
                // An implementation whose backend calls are memoized (`super::staged`): its calls
                // served from their records or made now, its answer derived and never cached. Its
                // walk is queued ahead (misses `stop`: no backend, so on a slot of the pool); in
                // the row's turn a walk every call of which had a record stands, and otherwise
                // the adapter converses with this thread under `record`, admitted as a run made
                // now is (`Runs::permit`; `super::staged`, "The schedule").
                let staged = declared[position]["calls"]["identity"]["sha256"].as_str();
                let stage = staged.map(|calls_identity| super::staged::Stage {
                    implementation,
                    identity: calls_identity,
                    root,
                    limit,
                    miss: super::staged::Miss::Record,
                    servers: &servers,
                });
                if pass == Pass::Queue
                    && let Some(stage) = &stage
                {
                    let walk = super::staged::Walk::of(
                        stage,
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
                    continue;
                }
                let mut staged_note = None;
                let staged_answer = stage.map(|stage| {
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
                    (source, stdout)
                });
                let key = staged
                    .is_none()
                    .then(|| AnswerKey::new(implementation, identity, &request_sha256));
                // Its committed record first, then the cache, then a run, as compare reads them.
                let stored = key.as_ref().and_then(|key| {
                    records
                        .read(&implementation.name, &program.id, key)
                        .map(|stdout| (AnswerSource::Record, stdout))
                        .or_else(|| {
                            key.read(&answers)
                                .map(|stdout| (AnswerSource::Cache, stdout))
                        })
                });
                if pass == Pass::Queue {
                    if stored.is_none() {
                        runs.queue(
                            (index, position),
                            &request_sha256,
                            key.as_ref().map(|key| key.name.as_str()),
                            &implementation.command,
                            implementation.serve.as_deref(),
                            root,
                            bytes,
                            limit,
                            super::serve::row_memory_mb(implementation),
                        );
                    }
                    continue;
                }
                let source = staged_answer.as_ref().map_or_else(
                    || {
                        stored
                            .as_ref()
                            .map_or(AnswerSource::Run, |(source, _)| *source)
                    },
                    |(source, _)| *source,
                );
                let stdout = match (staged_answer, stored) {
                    (Some((_, stdout)), _) => stdout,
                    (None, Some((_, stdout))) => Ok(stdout),
                    (None, None) => runs
                        .run(
                            (index, position),
                            &request_sha256,
                            &implementation.command,
                            implementation.serve.as_deref(),
                            root,
                            bytes,
                            limit,
                            super::serve::row_memory_mb(implementation),
                        )
                        .map(|ran| ran.stdout),
                };
                let front = without_metric_views(manifest, implementation);
                let front = front.as_ref().unwrap_or(implementation);
                let asks = Asked {
                    observe: false,
                    end_view: front.has_end_view(),
                };
                let mut readable = None;
                let answer = stdout.and_then(|stdout| {
                    let (keeps, answer) =
                        read_whole_answer(&stdout, asks, vocabulary, front, None, &incomplete);
                    if keeps {
                        if source == AnswerSource::Run
                            && let Some(key) = &key
                        {
                            key.write(&answers, &stdout);
                        }
                        readable = Some(stdout);
                    }
                    answer
                });
                // A `could-not-apply` answer, counted by the class its adapter states, whatever
                // gave it.
                if let Ok((stated, _)) = &answer
                    && matches!(stated.end, StatedEnd::CouldNotApply(_))
                {
                    match &stated.class {
                        Some(class) => *tally.classes.entry(class.clone()).or_default() += 1,
                        None => tally.unclassed += 1,
                    }
                }
                let failure = answer.err();
                // What of the row compare settles the record by: its failure.
                let row = json!({"failure": failure.as_ref().map(Failure::value)});
                if let (Some(stdout), Some(key)) = (&readable, &key) {
                    records.settle(&implementation.name, &program.id, key, source, stdout, &row);
                }
                if let Some(note) = staged_note {
                    super::staged::settle(
                        &mut records,
                        &implementation.name,
                        &program.id,
                        note,
                        readable.as_deref(),
                        true,
                    );
                }
                match (&failure, source) {
                    // An `exhausted` answer is the build's answer to the request: kept, as compare
                    // keeps it.
                    (Some(failure), _) if failure.kind != EXHAUSTED => {
                        tally.failed.push(json!({
                            "program": program.id,
                            "source": source.as_str(),
                            "failure": failure.value(),
                        }));
                    }
                    (_, AnswerSource::Run) => tally.ran.push(json!(program.id)),
                    (_, source) => tally.present.push(json!({
                        "program": program.id,
                        "source": source.as_str(),
                    })),
                }
            }
            if pass == Pass::Judge {
                crate::search::progress::compare_done(
                    progress,
                    index + 1,
                    total_programs,
                    &program.id,
                    judge_started.elapsed(),
                );
            }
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
    drop(runs);
    if let Some(selected_programs) = selected_programs {
        document[crate::search::PROGRAMS_SELECTED] = selected_programs.clone();
    }
    document["implementations"] = json!(
        selected
            .iter()
            .zip(tallies)
            .map(|(implementation, tally)| {
                json!({
                    "implementation": implementation.name,
                    "counts": {
                        "ran": tally.ran.len(),
                        "present": tally.present.len(),
                        "refused": tally.refused.len(),
                        "failed": tally.failed.len(),
                    },
                    "could_not_apply": {
                        "classes": tally.classes,
                        "unclassed": tally.unclassed,
                    },
                    "ran": tally.ran,
                    "present": tally.present,
                    "refused": tally.refused,
                    "failed": tally.failed,
                })
            })
            .collect::<Vec<_>>()
    );
    document["records"] = records.value().unwrap_or(Value::Null);
    document["refusal"] = Value::Null;
    document
}

/// The `--output text` rendering of a fill document: one line per implementation with its
/// counts, one with its `could-not-apply` answers by class where it has any (`could-not-apply:
/// backend-refused 3, adapter-refused 1; 2 without a class`), one per failed or refused program
/// under it, and the records' line.
///
/// # Errors
///
/// When `document` is no fill document.
pub fn text(document: &Value) -> Result<String, String> {
    if document["schema"] != FILL_SCHEMA {
        return Err("not a compare --fill document".to_owned());
    }
    let mut out = String::new();
    if let Some(refusal) = document["refusal"].as_object() {
        out.push_str(&format!(
            "compare --fill refused at {}: {}: {}\n",
            refusal["stage"].as_str().unwrap_or("?"),
            refusal["reason"].as_str().unwrap_or("?"),
            refusal["detail"].as_str().unwrap_or("")
        ));
        return Ok(out);
    }
    for entry in document["implementations"].as_array().into_iter().flatten() {
        let counts = &entry["counts"];
        out.push_str(&format!(
            "{}: {} ran, {} present, {} refused, {} failed\n",
            entry["implementation"].as_str().unwrap_or("?"),
            counts["ran"],
            counts["present"],
            counts["refused"],
            counts["failed"],
        ));
        let could_not_apply = &entry["could_not_apply"];
        let classes = could_not_apply["classes"]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(class, count)| format!("{class} {count}"))
            .collect::<Vec<_>>();
        let unclassed = could_not_apply["unclassed"].as_u64().unwrap_or(0);
        if !classes.is_empty() || unclassed > 0 {
            let mut line = format!("  could-not-apply: {}", classes.join(", "));
            if unclassed > 0 {
                if !classes.is_empty() {
                    line.push_str("; ");
                }
                line.push_str(&format!("{unclassed} without a class"));
            }
            out.push_str(&line);
            out.push('\n');
        }
        for failed in entry["failed"].as_array().into_iter().flatten() {
            out.push_str(&format!(
                "  failed {}: {}: {}\n",
                failed["program"].as_str().unwrap_or("?"),
                failed["failure"]["kind"].as_str().unwrap_or("?"),
                failed["failure"]["detail"].as_str().unwrap_or(""),
            ));
        }
        for refused in entry["refused"].as_array().into_iter().flatten() {
            out.push_str(&format!(
                "  not asked {}: {}: {}\n",
                refused["program"].as_str().unwrap_or("?"),
                refused["reason"].as_str().unwrap_or("?"),
                refused["detail"].as_str().unwrap_or(""),
            ));
        }
    }
    let records = &document["records"];
    if records.is_object() {
        let count = |member: &str| records[member].as_array().map_or(0, Vec::len);
        out.push_str(&format!(
            "records: {} written, {} unwritten, {} unreadable\n",
            count("written"),
            count("unwritten"),
            count("unreadable"),
        ));
    }
    Ok(out)
}
