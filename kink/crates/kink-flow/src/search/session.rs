//! `run`, its session over the mutations, and a derived search's cells.

use super::*;
use crate::progress::{Line, say};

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
    // A `--candidates` list's ids are the run's mutations (`--only`, which the command line
    // refuses beside it, so an empty `only` here is the list's to fill).
    let filled;
    let options = match &options.candidates {
        Some(listed) if options.only.is_empty() => {
            filled = RunOptions {
                only: listed.rows.keys().cloned().collect(),
                ..options.clone()
            };
            &filled
        }
        _ => options,
    };
    // A behavioral domain the command line's dispatch did not resolve (a caller of this
    // function) is resolved here, with the front end's pattern list (`crate::domain`):
    // - `--baselines-only` never evaluates projections, so skip domain resolution;
    // - `--program` / `--programs-from` resolves only the selected programs (leaving invalid
    //   selections to `run_session`'s refusal);
    // - otherwise resolve verification-scoped programs alone so `scope = "compare"` entries never
    //   trigger baseline runs.
    let resolved = if mode == RunMode::BaselinesOnly {
        None
    } else {
        let domain_result = if options.selects_programs() {
            match program_selection(manifest, options, mode) {
                Ok(Some(ids)) => crate::domain::resolve_for_ids(
                    manifest,
                    &ids,
                    front.pattern_sources(),
                    options.cache.as_deref(),
                    options.poll_floor,
                ),
                Ok(None) | Err(_) => Ok(None),
            }
        } else {
            crate::domain::resolve_for_verification(
                manifest,
                front.pattern_sources(),
                options.cache.as_deref(),
            )
        };
        match domain_result {
            Ok(resolved) => resolved,
            Err(error) => {
                let mut document = crate::cli::Verb::Run.manifest_refused(&error);
                document["schedule"] = json!(schedule_name(options.schedule));
                document["matrix"] = Value::Null;
                return (front.annotated(document), false);
            }
        }
    };
    let manifest = resolved.as_ref().unwrap_or(manifest);
    // `--prune` decides, for this command, what `[run] prune` does: also whether its baseline
    // runs collect agreement pruning's telemetry and which stored records answer it
    // (`results::record_holds_prune_telemetry`).
    let overridden;
    let manifest = match options.prune {
        Some(prune) if prune != manifest.run_prune => {
            overridden = FlowManifest {
                run_prune: prune,
                ..manifest.clone()
            };
            &overridden
        }
        _ => manifest,
    };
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
/// specification is refused, nor under [`RunMode::BaselinesOnly`] (no search was made).
///
/// Under [`RunMode::BaselinesOnly`] `list` is not read: the run is the baseline phase alone
/// ([`baselines_only_document`]), and it stores no report, so the cache's last run report stays
/// that of the last run of a list, which `report` prints and `fuzz --kill` reads.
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
    let baselines_only = mode == RunMode::BaselinesOnly;
    // A baselines-only run reads no list and judges no mutation, so it stores no report: the
    // last run report stays the last list's.
    let empty = MutationList::default();
    let (list, store_report) = if baselines_only {
        (&empty, false)
    } else {
        (list, store_report)
    };
    // `--jobs` above one ([`crate::jobs`]); `None`: the serial run.
    let jobs = crate::jobs::Jobs::of(
        options.jobs,
        options.memory_reserve_kib,
        manifest.budget.memory_mb,
    );
    // With jobs at once and no declared peak (`[budget] memory_mb`), the document says that
    // every job was admitted on the memory reserve alone, as `compare`'s does; with one job at
    // a time the document is the one it was before admission existed. It is a member of the
    // document only, never of the lock's rendering, which is settled before it is added.
    let on_reserve = jobs.as_ref().is_some_and(crate::jobs::Jobs::on_reserve);
    let annotated = |mut document: Value| {
        if on_reserve {
            document[crate::compare::ADMITTED_ON_RESERVE] = json!(true);
        }
        if let Some(annotate) = front.annotate {
            annotate(&mut document);
        }
        document
    };
    // A baselines-only run says so in every document it gives, and names what it did not check.
    let annotated = |mut document: Value| {
        if baselines_only {
            baselines_only_document(&mut document, manifest, options.lock.is_some());
        }
        annotated(document)
    };
    if baselines_only && let Some(conflict) = baselines_only_conflict(options) {
        return (annotated(baselines_only_refused(conflict)), false);
    }
    // A selection of programs (`--program`, `--programs-from`) is read before anything runs: a
    // summary that does not read, or an id that names no program of the corpus, refuses the run.
    let selection = match program_selection(manifest, options, mode) {
        Ok(selection) => selection,
        Err(detail) => {
            return (
                annotated(selection_refused(&detail, options.schedule)),
                false,
            );
        }
    };
    let try_killers = match try_killers_map(manifest, list, options, mode) {
        Ok(hints) => hints,
        Err(detail) => {
            return (annotated(try_refused(&detail, options.schedule)), false);
        }
    };
    // The selection the document's head names (absent without one).
    let selected = selection.as_ref().map(|ids| {
        let mut value = json!({
            "programs": ids,
            "from": options.programs_from.as_ref().map(|path| path.display().to_string()),
        });
        if let Some(listed) = &options.candidates {
            value["candidates"] = json!(listed.path.display().to_string());
        }
        value
    });
    // A document of a run on a selection names it, counts its rows not killed or undecided on it,
    // and its
    // kill matrix holds the selected programs alone, each of whose members is of the selection.
    let annotated = |mut document: Value| {
        if let Some(selected) = &selected {
            document[PROGRAMS_SELECTED] = selected.clone();
            let by_candidates = options
                .candidates
                .is_some()
                .then_some(NOT_KILLED_BY_CANDIDATES);
            for status in [NOT_KILLED_ON_SELECTION, UNDECIDED_ON_SELECTION]
                .into_iter()
                .chain(by_candidates)
            {
                let count = document["mutations"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|row| row["status"] == status)
                    .count();
                if let Some(counts) = document.get_mut("counts").and_then(Value::as_object_mut) {
                    counts.insert(status.to_owned(), json!(count));
                }
            }
            if let Some(programs) = document
                .get_mut("matrix")
                .and_then(|matrix| matrix.get_mut("programs"))
                .and_then(Value::as_array_mut)
            {
                programs.retain(|program| {
                    selected["programs"]
                        .as_array()
                        .is_some_and(|ids| ids.contains(&program["id"]))
                });
            }
        }
        annotated(document)
    };
    // A selection makes or reads the baselines of its own programs alone (a8, 2026-12-02: a
    // `--program` confirmation of one kill is one program's work, not the corpus's): from here on
    // the run is the run of a corpus that holds the selected programs only. The one corpus fact a
    // cell rests on beyond its own program is the floor of polls, `P_max`, the largest baseline
    // polls of the comparable programs ([`poll_floor`]); here it is the selection's, at most the
    // corpus's, so each mutant's bound `max(work_factor × P, P_max)` is at most a full run's. A
    // cut is never a kill and polls are deterministic, so a kill under the smaller bound is the
    // full run's kill and a decided not-killed the full run's too; only a run the smaller bound
    // cuts may be undecided on the selection where a full run decides. The document states the
    // floor and what it was taken over (`poll_floor_over`). No record is keyed by the floor (each
    // names the bound its run was made under, `outcomes::RunPolls::serves`), so a cell of a
    // selection never serves a request it does not answer, and a run of a selection writes no
    // lock and composes into none (`crate::compose`).
    let outside = selection.as_ref().map(|ids| {
        manifest
            .programs
            .iter()
            .filter(|program| !ids.contains(&program.id))
            .map(|program| program.id.clone())
            .collect::<BTreeSet<_>>()
    });
    // The corpus's manifest, whose left-out programs `--poll-floor corpus` reads the records of.
    let corpus = manifest;
    let narrowed;
    let manifest = match &selection {
        Some(ids) => {
            narrowed = FlowManifest {
                programs: manifest
                    .programs
                    .iter()
                    .filter(|program| ids.contains(&program.id))
                    .cloned()
                    .collect(),
                ..manifest.clone()
            };
            &narrowed
        }
        None if manifest.has_compare_only_programs() => {
            narrowed = manifest.verification_manifest();
            &narrowed
        }
        None => manifest,
    };
    // The killer record is an input: read after the manifest and the list decode, before
    // admission; one that does not decode refuses the run, as a list that does not decode does,
    // with or without `--locked`.
    let read = |path: &Path| {
        Lock::read_for(
            path,
            crate::lock::LockKind::Run,
            manifest.definition.as_deref(),
        )
        .map(|lock| {
            lock.with_assumed_totals(&manifest.assumed_totals)
                .with_underspecified(&manifest.underspecified_functions)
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
    say(
        front.progress,
        Line::RunStarts {
            baselines_only,
            mutations: selected_count,
            programs: manifest.programs.len(),
        },
    );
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
                pending: &list.pending,
                waivers: &manifest.mutation_waivers,
                programs: &manifest.programs,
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
        crate::evaluation::evaluation_identity(),
    ) {
        (MemoUse::On, None, Ok(build)) => Some(build),
        _ => None,
    };
    let mut startup_mismatches = Vec::new();
    say(front.progress, Line::AdmittingSpecification);
    let (mut record, admitted) = crate::admit::admit_spec_cached(
        manifest,
        Some(crate::admit::AdmissionCache {
            cache: &cache,
            read_only: false,
            verify,
        }),
        options.memo,
        &mut startup_mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        return refused(&record, &startup_mismatches);
    };
    say(front.progress, Line::PreparingBaselineRunner);
    let runner = match BaselineRunner::new(&spec, manifest) {
        Ok(runner) => runner,
        Err(e) => {
            record.refusal = Some(runner_refusal(e));
            return refused(&record, &startup_mismatches);
        }
    };
    // The kill search keeps every program's baseline run for the command's life, so each is
    // stored slimmed to what a reuse reads ([`BaselineRunner::slim_store`]): without it a run
    // of the whole corpus held tens of GB of coverage no reuse reads.
    runner.slim_store();
    runner.keep_prepared_mutants();
    // k-rust's whole-text answer about the definition the input backend loaded: asked once,
    // before any program runs, so outside every run's clock and poll budget. A report only
    // ([`crate::whole_text`]): it decides no row, verdict, record or key. Persisted under
    // `memo/whole_text/<spec>.json` with the same key and verification contract as `memo/census/`.
    // A run on a selection (`--only`, `--program`, `--programs-from`), such as a confirm of one
    // mutant on its expected killer, asks for no report of the definition: such a document has no
    // `definition_whole_text`. Under `--verify`, any stored `memo/whole_text/<spec>.json` on disk
    // is still verified against a live read so a tampered record cannot go undetected.
    let want_whole_text = selection.is_none() && options.only.is_empty();
    let whole_text = if want_whole_text {
        Some(if let Some(build) = memo_build {
            let spec_key = spec_digest(manifest, &spec.loaded.files);
            let (key, path) = (
                memo::whole_text_key(spec_key, build, manifest.budget),
                memo::whole_text_path(&cache, spec_key),
            );
            let stored = memo::read_whole_text(&path, &key);
            if !verify && let Some(cached) = stored {
                cached
            } else {
                say(front.progress, Line::ReadingWholeText);
                let live = inputs.whole_text();
                match (&live, stored) {
                    (live, None) if !verify && live.memoisable() => {
                        memo::write_whole_text(&store, &path, &key, live);
                    }
                    (live, Some(stored)) if *live != stored => {
                        startup_mismatches.push(json!({
                            "mutation": null,
                            "program": null,
                            "cached": {"whole_text": stored.value()},
                            "live": {"whole_text": live.value()},
                        }));
                    }
                    _ => {}
                }
                live
            }
        } else {
            say(front.progress, Line::ReadingWholeText);
            inputs.whole_text()
        })
    } else {
        if verify && let Some(build) = memo_build {
            let spec_key = spec_digest(manifest, &spec.loaded.files);
            let (key, path) = (
                memo::whole_text_key(spec_key, build, manifest.budget),
                memo::whole_text_path(&cache, spec_key),
            );
            if let Some(stored) = memo::read_whole_text(&path, &key) {
                say(front.progress, Line::ReadingWholeText);
                let live = inputs.whole_text();
                if live != stored {
                    startup_mismatches.push(json!({
                        "mutation": null,
                        "program": null,
                        "cached": {"whole_text": stored.value()},
                        "live": {"whole_text": live.value()},
                    }));
                }
            }
        }
        None
    };
    let mut inputs = inputs.session(&spec);
    // `--poll-floor corpus`: the floor of polls is the corpus's, so the largest baseline polls of
    // the counting programs the selection leaves out are read from their stored result records,
    // before any baseline of the selection runs. No program runs for it: where a record is
    // absent the run refuses, naming the programs, and judges nothing.
    let left_out_floor = match (options.poll_floor, &outside) {
        (Some(PollFloor::Corpus), Some(outside)) => {
            let left_out = corpus
                .programs
                .iter()
                .filter(|program| {
                    outside.contains(&program.id) && program.scope.includes_verification()
                })
                .collect::<Vec<_>>();
            match crate::results::stored_rows(&spec, corpus, &mut inputs, &runner, &cache, &left_out)
            {
                Ok(rows) => rows
                    .iter()
                    .filter(|row| row.counts())
                    .filter_map(|row| row.record.as_ref()?["polls"].as_u64())
                    .max(),
                Err(absent) => {
                    return (annotated(floor_refused(&absent, options.schedule)), false);
                }
            }
        }
        _ => None,
    };
    // A stored result is never a timeout, so no cached row needs a re-run here: a
    // program whose baseline timed out was run live by this command's results update.
    let update = crate::results::update_results_with(
        &spec,
        manifest,
        &mut inputs,
        &runner,
        &cache,
        verify,
        front.progress,
        jobs.as_ref(),
        // `--baselines-only`: nothing after the rows asks for a baseline run, so no live run is
        // kept past its row, and the command's memory stays flat in the number of programs;
        // but the invariance pairs (`[[same_theory]]`) read their members' ends after the rows,
        // so a flow that declares one keeps them.
        if baselines_only && manifest.same_theory.is_empty() {
            crate::results::StoredRuns::Dropped
        } else {
            crate::results::StoredRuns::Searched
        },
    );
    // Once per command: the definition exclusion every document this run writes names.
    let exclusion = runner.definition_exclusion();
    let mut ok = update.ok();
    // The programs that owe a value (a8's ruling Q30), judged once the results are current and
    // held by the runner, whose ticket judge every mutant call reads.
    let owed = crate::results::owed_programs(manifest, &update.rows);
    let owed_value = crate::results::owed_value(manifest, &update.rows, &owed);
    runner.owe(owed.clone());
    // The programs judged by their ruling (`[ruled]`), judged once the results are current: the
    // search holds them outside O, beside the waived ones ([`waived_candidates`]).
    let ruled = crate::results::ruled_programs(manifest, &update.rows);
    let ruled_value = crate::results::ruled_value(manifest, &update.rows, &ruled);
    // The front end's evidence identity is asked for only where tier 1 could be on: it may cost
    // a pass over the front end's definition.
    let tier1 = tier1_store(
        manifest,
        &spec,
        &cache,
        update.execution,
        &owed,
        Some(&ruled),
    );
    let (tier1, tier1_reason) = match tier1 {
        Ok(store) => (Some(store), None),
        Err(reason) => (None, Some(reason)),
    };
    let ends = ends_store(manifest, &spec, &cache, tier1.as_ref());
    // The invariance pairs at the baseline (`crate::invariance`): a pair that differs is a
    // finding of the document; one that agrees judges every mutant row.
    let same_theory = crate::invariance::baseline_of_rows(
        manifest,
        &spec,
        &update.rows,
        update.execution,
        &cache,
        &|row: &crate::results::ProgramRow| {
            row.test.as_ref().and_then(|test| {
                runner
                    .run(test.clone())
                    .final_terms()
                    .map(|terms| terms.into_iter().map(str::to_owned).collect())
            })
        },
    );
    let mut program_rows = crate::results::data_marked(
        update.rows.iter().map(|row| row.row.clone()).collect(),
        &spec.data,
    );
    // Each row says the definition has no model where k-rust decides a sentence false; the rows
    // the results update stored and keyed are left as they are.
    if let Some(whole_text) = &whole_text {
        whole_text.mark_rows(&mut program_rows);
    }
    // `--baselines-only`: the baseline phase above is the whole run. Nothing below it (the
    // tier-1 store, the candidates, the stop sets, the resolution of a list, the kill search)
    // is made, and the document holds the program rows, each with its expectation verdict, as
    // the run of a list gives them.
    if baselines_only {
        let mut document = document(
            &record,
            Some(update.spec_digest),
            &program_rows,
            Vec::new(),
            None,
            Accounting {
                mismatches: &startup_mismatches,
                baseline_runs: runner.baseline_runs(),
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
                programs: &manifest.programs,
                whole_text: whole_text.as_ref(),
                owed: owed_value.clone(),
                ruled: ruled_value.clone(),
                ..Accounting::NONE
            },
        );
        crate::invariance::annotate_document(&mut document, &same_theory);
        // The lock's expectation rows are compared under `--locked`, and nothing else of it; it
        // is never written, since no mutation list was judged.
        document["lock"] = match &lock {
            None => Value::Null,
            Some(lock) if options.locked => lock.check_expectations(&document),
            Some(lock) => lock.not_written(BASELINES_ONLY),
        };
        let ok = ok && startup_mismatches.is_empty();
        return (annotated(document), ok);
    }
    let candidates = candidates(manifest, &update.rows);
    // The floor of polls is the counting programs' alone, as before a waived program could kill;
    // the programs whose expectation waiver's deviation holds follow the counting ones, outside O,
    // and only the first-kill search's waived phase runs them ([`Search::waived_kill`]). The
    // programs judged by their ruling (`[ruled]`) count, so the floor is taken before they leave
    // O, and no mutant's bound of polls moves with the list; they join the waived ones, in
    // `FLOW.toml`'s order.
    // A selection's floor is its own unless `--poll-floor` states the corpus's (the selection's
    // and the left-out programs' together) or a number.
    let floor = match options.poll_floor {
        Some(PollFloor::Given(polls)) => polls,
        _ => poll_floor(&candidates).max(left_out_floor.unwrap_or(0)),
    };
    let mut candidates = candidates;
    candidates.retain(|candidate| !ruled.contains(candidate.id));
    let waived_from = candidates.len();
    candidates.extend(waived_candidates(manifest, &update.rows, &ruled));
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
    // The selected programs' candidates: O holds the counting ones alone, and the waived phase
    // the waived ones ([`Search::waived_order`]); every candidate stays a candidate, so the floor
    // of polls, the stop sets and the tests are the full run's.
    // Under `--candidates` each mutation's O and waived phase hold its own list alone
    // ([`Selection::per_row`]); a program of a list is a selected one, so it is a candidate here.
    let per_row = options.candidates.as_ref().map(|listed| {
        listed
            .rows
            .iter()
            .map(|(mutation, programs)| {
                let indices = candidates
                    .iter()
                    .enumerate()
                    .filter(|(_, candidate)| programs.iter().any(|id| id == candidate.id))
                    .map(|(c, _)| c)
                    .collect::<BTreeSet<_>>();
                (mutation.clone(), indices)
            })
            .collect::<BTreeMap<_, _>>()
    });
    let chosen = selection.as_ref().map(|ids| Selection {
        outside: outside.clone().unwrap_or_default(),
        candidates: candidates
            .iter()
            .enumerate()
            .filter(|(_, candidate)| ids.iter().any(|id| id == candidate.id))
            .map(|(c, _)| c)
            .collect(),
        per_row,
        ids: ids.clone(),
    });
    let lock_recorded = recorded.as_ref().map_or_else(
        || lock.as_ref().map(Lock::killers).unwrap_or_default(),
        |recorded| recorded.killers.clone(),
    );
    let proj_recorded = recorded.map_or_else(
        || {
            lock.as_ref()
                .map(Lock::projection_killers)
                .unwrap_or_default()
        },
        |recorded| recorded.projections,
    );
    let support = ClaimSupport::new(spec.validator.baseline());
    let targets = BaselineTargets::new(spec.validator.baseline(), &support);
    let compare_ends = ends
        .as_ref()
        .map(|end_store| {
            let mut stores = BTreeMap::new();
            for program in &manifest.programs {
                if !program.scope.is_compare_only() {
                    continue;
                }
                if let Ok(store) = compare_program_ends_store(
                    manifest,
                    &spec,
                    &cache,
                    update.execution,
                    program,
                ) && store.context_sha256() != end_store.context_sha256()
                {
                    stores.insert(program.id.clone(), store);
                }
            }
            stores
        })
        .unwrap_or_default();
    let mut search = Search {
        spec: &spec,
        manifest,
        inputs: &mut inputs,
        runner: &runner,
        rows: &update.rows,
        same_theory,
        tests: vec![None; candidates.len()],
        starts: kink_campaign::MutantStarts::new(),
        excluded: BTreeSet::new(),
        grammar: None,
        in_grammar: false,
        floor,
        floor_given: matches!(options.poll_floor, Some(PollFloor::Given(_))),
        alone_unbounded: false,
        row_alone_unbounded: false,
        row: std::cell::RefCell::new(None),
        candidates,
        waived_from,
        mode,
        tier1,
        ends,
        compare_ends,
        recorded: lock_recorded,
        try_killers,
        store: Store::new(&cache),
        stats: Stats::default(),
        pending_pruned: Vec::new(),
        mismatches: Vec::new(),
        schedule: options.schedule,
        prune: options.prune.unwrap_or(manifest.run_prune),
        jobs: jobs.map(|jobs| std::sync::Arc::new(crate::jobs::Admission::new(jobs))),
        lead: None,
        mutant_ran: false,
        call_limit: None,
        progress: progress::Progress::new(front.progress),
        within: None,
        within_case: None,
        selection: chosen,
        support,
        targets,
        spelling: front.spelling,
        finished,
        stops,
        stop_override: BTreeMap::new(),
        projected: (mode == RunMode::Search)
            .then(|| {
                // Each (mutation, projection)'s recorded killer (decision U2, per projection):
                // the caller's where it gives them, else the lock's. (`--try` smart-seeding is
                // applied per projection at decision time without overwriting `proj_lock`.)
                Projected::of(
                    manifest,
                    front.implementations,
                    update.execution,
                    &cache,
                    proj_recorded,
                )
            })
            .flatten(),
    };
    let outcome_cache = |search: &Search<'_, '_>| search.outcome_cache(tier1_reason.as_deref());
    search.mismatches.extend(startup_mismatches);
    // Every mutation of the list is resolved first (resolution only loads), so that the report
    // lists, from its first write on, the rules no resolving mutation of the list targets
    // (flow F-13, informational only). What a mutation targets is kink-flow's resolution alone: a
    // mutation a front end refused gets the row of its refusal and is neither memoised nor run,
    // but it still targets the rules its edits resolve to, since a rule with a refused mutation
    // has one aimed at it, which the refusal row asks the user to repair. So the list is the same
    // whichever mutations a front end judged.
    //
    // Under `--only` (outside `--verify`) only the selected mutations are resolved ([`Narrowed`]):
    // a resolution loads the edited specification, which a large list makes the bulk of the
    // run, and a row is the function of its own mutation's resolution alone. What the other
    // resolutions fed, `untargeted_rules` and the targets of the refused mutations, is then not
    // computed: the document says so in `not_checked` and has `untargeted_rules` null, never a
    // list that would read an unresolved mutation as targeting nothing. `--verify` re-proves
    // every memo record of the list, the unselected ones' too (review D5), so under `--verify`
    // the whole list is resolved, `--only` or not.
    //
    // Re-pin L1-4: a mutation whose resolution memo record holds its facts under exactly the
    // current key, and that tier 1 decides with no call, is not resolved: its row is built from
    // the facts (`Search::search_memo`). Every other mutation is resolved live, as before, and
    // its facts are written. The memo is read only while every source file still has the
    // SHA-256 the admission recorded (`memo::sources_unchanged`).
    let consult = memo_build.filter(|_| memo::sources_unchanged(&manifest.directory, &spec.loaded));
    // U34h: each generated grammar set of the list expands, over the admitted specification, into
    // one mutation per generated grammar patch, after the written mutations (so that a written
    // mutation's index is the same in the list a caller holds); its rows are resolved by the
    // expansion and never memoised, as no grammar mutation is (its `generation` refuses).
    let expansions = crate::grammar_set::expand_all(manifest, &spec.loaded, list);
    if !search.try_killers.is_empty()
        && let Err(detail) = expand_try_killers(&mut search.try_killers, list, &expansions)
    {
        return (annotated(try_refused(&detail, options.schedule)), false);
    }
    // A `--candidates` list that names a generated grammar set gives each of its rows the set's
    // candidates (a row the list names itself keeps its own).
    if let Some(per_row) = search
        .selection
        .as_mut()
        .and_then(|selection| selection.per_row.as_mut())
    {
        for expansion in &expansions {
            if let Some(listed) = per_row.get(&expansion.id).cloned() {
                for row in &expansion.rows {
                    per_row
                        .entry(row.mutation.id.clone())
                        .or_insert_with(|| listed.clone());
                }
            }
        }
    }
    let generated = expansions
        .iter()
        .flat_map(|expansion| &expansion.rows)
        .map(|row| (row.mutation.id.clone(), row.generated.clone()))
        .collect::<BTreeMap<_, _>>();
    let only = crate::grammar_set::selected_ids(&options.only, &expansions);
    let narrowed = Narrowed(!only.is_empty() && !verify);
    let selects = |mutation: &Mutation| only.is_empty() || only.contains(&mutation.id);
    let considered = list
        .mutations
        .iter()
        .filter(|mutation| !narrowed.0 || selects(mutation))
        .count();
    say(
        front.progress,
        Line::Resolving {
            narrowed: narrowed.0,
            considered,
            listed: list.mutations.len(),
        },
    );
    // A run of a selection records what `run --from` needs to compose the lock from it and the
    // runs of the list's other parts ([`crate::compose`]): the selection, the written list's
    // identity, and every id of the list it judged, the generated ones included, in list order.
    let list_part = (!only.is_empty()).then(|| {
        json!({
            "only": options.only,
            "list_sha256": list.identity_sha256(),
            "list": list
                .mutations
                .iter()
                .map(|mutation| mutation.id.as_str())
                .chain(expansions.iter().flat_map(|expansion| {
                    expansion.rows.iter().map(|row| row.mutation.id.as_str())
                }))
                .collect::<Vec<_>>(),
        })
    });
    let expanded = crate::grammar_set::expanded_list(list, &expansions);
    let mut resolution_mismatches = BTreeMap::new();
    // On the calling thread first: a mutation `--only` leaves unresolved, one a front end
    // refused, and one whose memo record tier 1 decides with no call, is settled here (the memo
    // read and `Search::decided` read the search's state, which stays on this thread). Every
    // other mutation is resolved live, and so is every refused one outside `--only`, whose
    // resolution gives `refused_targets` its rules and nothing else (no memo record, no row).
    let settled = list
        .mutations
        .iter()
        .map(|mutation| {
            if narrowed.0 && !selects(mutation) {
                return Settled::Unselected;
            }
            if let Some(refusal) = front.refused.get(&mutation.id) {
                return Settled::Refused(refusal);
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
                return Settled::Memo(facts.clone());
            }
            Settled::Live { memo, stored }
        })
        .collect::<Vec<_>>();
    // Then every live resolution, on the command's jobs where `--jobs` gives them
    // ([`resolve_live`]); each is a function of the manifest, the admitted load and its
    // mutation alone, so it is the same whichever thread made it.
    let mut live = {
        let live = list
            .mutations
            .iter()
            .zip(&settled)
            .filter(|(_, settled)| settled.resolves_live(narrowed))
            .map(|(mutation, _)| mutation)
            .collect::<Vec<_>>();
        let from_memo = settled
            .iter()
            .filter(|settled| matches!(settled, Settled::Memo(_)))
            .count();
        say(
            front.progress,
            Line::SettledFromMemo {
                from_memo,
                considered,
            },
        );
        // The resolutions' own admission: the command's jobs, each resolution charged
        // `[budget] resolve_memory_mb` where declared ([`crate::jobs::Jobs::for_resolutions`]).
        // Every resolution is made before any mutation runs, so this pool has the jobs to itself.
        let resolutions = jobs.map(|jobs| {
            crate::jobs::Admission::new(jobs.for_resolutions(manifest.budget.resolve_memory_mb))
        });
        let before = kink_patch::bubble_parse_stats();
        let resolved = resolve_live(
            manifest,
            &spec.loaded,
            &live,
            resolutions.as_ref(),
            front.progress,
        );
        say(
            front.progress,
            Line::BubbleParses {
                live: live.len(),
                before,
                after: kink_patch::bubble_parse_stats(),
            },
        );
        resolved.into_iter()
    };
    // Last, on the calling thread in list order, each live resolution's generation, facts, memo
    // record and `--verify` comparison, exactly as when it was resolved here.
    let mut refused_resolved = Vec::with_capacity(list.mutations.len());
    let mut resolutions = list
        .mutations
        .iter()
        .zip(settled)
        .enumerate()
        .map(|(index, (mutation, settled))| {
            let resolves_live = settled.resolves_live(narrowed);
            let (memo, stored) = match settled {
                Settled::Unselected => {
                    refused_resolved.push(None);
                    return Resolution::Unresolved;
                }
                Settled::Refused(refusal) => {
                    refused_resolved.push(if resolves_live { live.next() } else { None });
                    return Resolution::Live(Err(refusal.clone()));
                }
                Settled::Memo(facts) => {
                    refused_resolved.push(None);
                    return Resolution::Memo(facts);
                }
                Settled::Live { memo, stored } => {
                    refused_resolved.push(None);
                    (memo, stored)
                }
            };
            let live = live.next().expect("every live mutation was resolved");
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
    // The rules every mutation of the list targets, refused ones included, or `None` where some
    // mutation was not resolved (`--only`, [`Narrowed`]): then which rules no mutation targets is
    // not known, and the document says it was not checked ([`only_document`]). A written mutation
    // keeps its index in the expanded list, so a refused one takes the resolution made above; a
    // generated row refused by its id is resolved here.
    let targets = (!narrowed.0)
        .then(|| {
            resolutions
                .iter()
                .map(Resolution::rules)
                .collect::<Option<Vec<_>>>()
        })
        .flatten()
        .map(|resolved| {
            let refused_targets = list
                .mutations
                .iter()
                .enumerate()
                .filter(|(_, mutation)| front.refused.contains_key(&mutation.id))
                .filter_map(|(index, mutation)| {
                    refused_resolved
                        .get_mut(index)
                        .and_then(Option::take)
                        .unwrap_or_else(|| resolve(manifest, &spec.loaded, mutation))
                        .ok()
                })
                .flat_map(|resolved| resolved.rules.into_iter().map(|rule| rule.at));
            resolved
                .into_iter()
                .flatten()
                .map(|rule| rule.at.clone())
                .chain(refused_targets)
                .collect::<BTreeSet<_>>()
        });
    let untargeted_checked = targets.is_some();
    let untargeted = targets.map_or(Value::Null, |targets| {
        Value::Array(untargeted_rules(
            &rule_texts(manifest, &spec.loaded),
            &targets,
        ))
    });
    // The document as a run of `--only` that resolved only its selection states it
    // ([`only_document`]); every other run's is the document as built.
    let scoped = |mut document: Value| {
        if !untargeted_checked {
            only_document(&mut document);
        }
        document
    };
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
    // `run --jobs`: the leads of the mutations to come, made on worker threads while the
    // calling thread runs the mutations before them ([`super::ahead::Leads`]), as many
    // mutations ahead as the ceiling, on one worker fewer (one at least); every lead and every
    // job of a call's own pool is admitted by the command's one admission.
    //
    // The window does not grow with the rest made ahead. The runs budget bounds the runs held
    // ahead, but it does not bound the loads: each lead made and not yet taken holds its mutant's
    // load, and work ahead is admitted only while the jobs in flight and the loads held are fewer
    // than the ceiling ([`crate::jobs::Admission::enter_ahead`]). A lead is queued as soon as its
    // turn enters the window, and its rest only once it is made, so a wider window spends the
    // ceiling's slots on farther turns' leads and their loads. Those slots would otherwise go to
    // the nearer turns' rest, whose programs are the slow ones a turn waits for. With the window
    // at the ceiling, the leads held can still leave no slot ahead.
    let leads = search.jobs.clone().map(|admission| {
        let window = admission.jobs().ceiling.get();
        super::ahead::Leads::new(admission, window, search.lead_runs())
    });
    let parts = search.worker_parts();
    std::thread::scope(|scope| {
        // However the loop ends (a corpus error stops it), the workers end with it.
        let _closing = leads.as_ref().map(super::ahead::Leads::closing);
        if let Some(leads) = &leads {
            for worker in 0..leads.window().saturating_sub(1).max(1) {
                // A worker that cannot be started leaves its leads waiting, dropped at their
                // turn.
                let _ = std::thread::Builder::new()
                    .name(format!("kink-flow-lead-{worker}"))
                    .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
                    .spawn_scoped(scope, || leads.work(&parts));
            }
        }
        for (position, &(index, mutation, resolution)) in selected.iter().enumerate() {
            if workers > 1 && position % chunk == 0 {
                drop(ahead.take());
                let patches = selected[position..selected.len().min(position + chunk)]
                    .iter()
                    .flat_map(|(_, mutation, resolution)| match resolution {
                        Resolution::Live(resolution) => search.live_compiles(mutation, resolution),
                        // Tier 1 decides it with no call (or it is resolved live at its turn).
                        Resolution::Memo(_) => Vec::new(),
                        // Resolved at its turn (a selected mutation never is unresolved).
                        Resolution::Unresolved => Vec::new(),
                    })
                    .collect::<Vec<_>>();
                ahead = Some(spec.validator.compile_ahead(&patches, workers));
            }
            if let Some(leads) = &leads {
                let window_end = selected.len().min(position + 1 + leads.window());
                for (turn, &(_, next, resolution)) in selected
                    .iter()
                    .enumerate()
                    .take(window_end)
                    .skip(position + 1)
                {
                    if let Resolution::Live(Ok(resolved)) = resolution
                        && !leads.queued(turn)
                        && let Some(job) = search.lead_job(turn, next, resolved)
                    {
                        leads.push(job);
                    }
                }
                #[cfg(test)]
                if let Some(settle) = crate::results::SETTLE_BEFORE_TAKE
                    .with(|settles| settles.borrow().get(&position).copied())
                {
                    leads.settle(position, settle);
                }
                search.lead = leads.take(position);
            }
            search
                .progress
                .start_mutation(position, selected.len(), &mutation.id);
            search.row_alone_unbounded = false;
            // The row's own candidates under `--candidates` ([`Selection::per_row`]).
            search.row.replace(Some(mutation.id.clone()));
            let (mut row, corpus_error) = match resolution {
                Resolution::Live(resolution) => search.search_one(mutation, resolution),
                Resolution::Memo(facts) => {
                    search.search_memo(mutation, facts).unwrap_or_else(|| {
                        search.search_one(mutation, &resolve(manifest, &spec.loaded, mutation))
                    })
                }
                // `--only` leaves only the mutations it does not select unresolved, and selects
                // every one it runs; one left unresolved is resolved here, at its turn.
                Resolution::Unresolved => {
                    search.search_one(mutation, &resolve(manifest, &spec.loaded, mutation))
                }
            };
            // A lead no call of the mutation took is dropped unread.
            #[cfg(test)]
            if search.lead.is_some() {
                crate::results::UNFOLLOWED_LEADS.with(|leads| leads.set(leads.get() + 1));
            }
            search.lead = None;
            if let Some(mismatch) = resolution_mismatches.remove(&index) {
                search.mismatches.push(mismatch);
                row = resolution_mismatch(row);
            }
            search.record_fields(&mut row, mutation);
            if let Some(value) = generated.get(&mutation.id) {
                row["generated"] = value.clone();
            }
            search.fill_projections(&mut row);
            if search.selection.is_some() {
                let floor_over = if search.row_alone_unbounded {
                    "unbounded"
                } else {
                    PollFloor::over(options.poll_floor, true)
                };
                on_selection(&mut row, floor_over);
                if let Some(listed) = &options.candidates {
                    on_candidates(&mut row, listed);
                }
            }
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
                say(
                    Some(progress),
                    Line::MutationRow {
                        position,
                        count: selected_count,
                        id: &mutation.id,
                        status: row["status"].as_str(),
                    },
                );
                search.progress.mutation_done(position + 1, selected_count);
                // `run --jobs`: what work ahead did so far, which depends on the schedule and no
                // output reads ([`crate::jobs::AheadStats`]).
                if leads.is_some()
                    && let Some(admission) = &search.jobs
                {
                    say(Some(progress), Line::AheadSoFar(admission.ahead_stats()));
                }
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
                let document = annotated(scoped(document(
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
                        pending: &list.pending,
                        waivers: &manifest.mutation_waivers,
                        programs: &manifest.programs,
                        whole_text: whole_text.as_ref(),
                        owed: owed_value.clone(),
                        ruled: ruled_value.clone(),
                    },
                )));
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
    });
    // Past the rows, the selection is its union again.
    search.row.replace(None);
    #[cfg(test)]
    if let Some(admission) = &search.jobs {
        crate::results::HELD_LEAD_RUNS.with(|held| held.set(admission.lead_runs_most()));
        crate::results::CANCELLED_PAST_KILL
            .with(|cancelled| cancelled.set(admission.ahead_stats().cancelled));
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
    let mut document = scoped(document(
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
            pending: &list.pending,
            waivers: &manifest.mutation_waivers,
            programs: &manifest.programs,
            whole_text: whole_text.as_ref(),
            owed: owed_value.clone(),
            ruled: ruled_value.clone(),
        },
    ));
    crate::invariance::annotate_document(&mut document, &search.same_theory);
    // FB45-KINK: the work budget the verdicts were decided under (`[budget] work_factor`), which
    // the verdicts rendering and so the lock name, and the floor of its bound of polls, the
    // corpus's largest baseline polls.
    document["work_factor"] = json!(manifest.budget.work_factor);
    // A run alone goes unbounded only where the floor is 0 (no comparable baseline), so a
    // recorded floor of 0 would name a bound no run had, whether or not the selection also holds
    // candidates (a waived program beside stated parse-rejected cases).
    if search.alone_unbounded {
        document["poll_floor"] = Value::Null;
        document["poll_floor_over"] = json!("unbounded");
    } else {
        document["poll_floor"] = json!(search.floor);
        // Over what the floor was taken: the corpus's counting programs, a selection's alone, or
        // the number `--poll-floor` gave (`given`).
        document["poll_floor_over"] = json!(PollFloor::over(
            options.poll_floor,
            search.selection.is_some()
        ));
    }
    // The floor of the chain runs that resolved the listed projections' behavioral domains
    // (`crate::domain`), where the command resolved one: the same rule as the mutants' floor, so
    // the document names the floor of every bound of polls the run used. Absent where no domain
    // was resolved.
    if let Some(floor) = manifest
        .projections
        .iter()
        .find_map(|projection| projection.domain.as_ref()?.resolved_floor)
    {
        document["domain_poll_floor"] = json!({
            "poll_floor": floor.poll_floor,
            "poll_floor_over": floor.over,
        });
    }
    if let Some(part) = &list_part {
        document[crate::compose::SELECTION] = part.clone();
    }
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
    if let Some(lock) = lock.as_ref().filter(|_| selection.is_some()) {
        // A run on a selection of programs decides no whole-corpus verdict, so the lock is read
        // (its killers name each row's `recorded_killer`) and neither compared nor written.
        document["lock"] = lock.not_written(PROGRAMS_REASON);
    } else if let Some(lock) = &lock {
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
    /// from it. A waived program (at its `reaches`, or judged by its ruling) is in no O: its cell
    /// is the waived phase's over it alone (`Search::waived_alone`), a kill where the phase
    /// kills and unknown where the ruling cannot judge the difference, as `run --full`'s row
    /// gives it. A program that is no candidate (not comparable) has no cell of the matrix and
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
        // A waived or ruled program's difference the ruling cannot judge is no kill and no
        // agreement, as the kill matrix reads it (`report::row_kill_cells`).
        let undecided = ["waiver_undecided", "ruled_undecided"].iter().any(|key| {
            row[*key]
                .as_array()
                .is_some_and(|programs| programs.iter().any(|undecided| undecided == program))
        });
        let cell = match entry.map(|entry| &entry["outcome"]) {
            _ if killed => KillCell::Kill,
            _ if undecided => KillCell::Unknown,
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
        // A waived program (one whose waiver holds at its `reaches`, or one judged by its
        // ruling) is in no O: its cell is the waived phase's ([`Search::waived_kill`]), which
        // `run --full` runs on every row (DEEPREVIEW K015, K020).
        let position = self.search.position(program);
        let waived = position.filter(|c| *c >= self.search.waived_from);
        let candidate = position.filter(|c| *c < self.search.waived_from);
        let stated = position.is_none() && self.search.stated_at_parse(program);
        if candidate.is_none() && waived.is_none() && !stated {
            return Ok(None);
        }
        let entry = &self.list.mutations[mutation];
        let (manifest, spec) = (self.search.manifest, self.search.spec);
        let resolution = match &self.resolutions[mutation] {
            Resolution::Live(resolution) => resolution,
            // A row built from the memo's facts, or one `--only` did not resolve (whose cells
            // a caller does not ask, as it has no row): resolved when a cell is first asked.
            Resolution::Memo(_) | Resolution::Unresolved => self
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
        if let Some(waived) = waived {
            // The waived phase over this program alone: a selection of it, whose O is empty, so
            // the row is the phase's (`Search::waived_alone`), its floor of polls the search's
            // (taken once, at its start) and its verdict on the program the one a `run --full`
            // row gives it, since the phase judges each waived program by its own run. A row the
            // phase does not judge (a mutant that parses the cases again, or leaves programs
            // out) is the empty O's `no-comparable-program`, as `run --full` runs no waived
            // program on it: no cell.
            let (schedule, selection) = (self.search.schedule, self.search.selection.take());
            self.search.schedule = ScheduleMode::Full;
            self.search.selection = Some(Selection {
                candidates: BTreeSet::from([waived]),
                // The phase's selection is this one program for every mutation, so no row
                // narrows it further.
                per_row: None,
                ids: vec![program.to_owned()],
                outside: BTreeSet::new(),
            });
            let (row, corpus_error) = self.search.search_one(entry, resolution);
            self.search.schedule = schedule;
            self.search.selection = selection;
            if corpus_error || row.get("cache_error").is_some() {
                return Err(row);
            }
            if row["reason"] == "no-comparable-program" {
                return Ok(None);
            }
            return Ok(Some(row));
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
    pub try_killers: BTreeMap<String, String>,
    pub spelling: &'a dyn CommandSpelling,
    /// The front end's vocabulary, which says whether the definition declares a `finished` end
    /// (`crate::cli::FrontEnd::implementations`).
    pub vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
    /// Bounded parallel jobs (`--jobs`, [`crate::jobs::Jobs`]); `None` runs serially.
    pub jobs: Option<crate::jobs::Jobs>,
    /// How many threads compile flip mutants ahead of their turn (`--compile-workers`; `None`:
    /// [`DEFAULT_COMPILE_WORKERS`]).
    pub compile_workers: Option<usize>,
    /// Progress sink (`--progress`, [`crate::progress::Sink`]).
    pub progress: crate::progress::Sink<'a>,
}

/// The kill search of a list a front end derived ([`crate::cli::FrontEnd::derived`]), each
/// mutation with its resolution, by the search `run` makes of an authored list (module
/// documentation, steps 1-7, first-kill schedule): the same programs O, the same tier-1 store
/// under the same outcome context, the same order C, the same fold and the same records. An
/// outcome record is keyed by the mutation's identity, its patch digest, and never by its id or
/// by which list holds it, so a derived mutation equal to an authored one reads and writes the
/// authored one's records: what either learns of a program, the other decides from the cache.
///
/// Mutants compile ahead when `compile_workers` allows (`DEFAULT_COMPILE_WORKERS` by default), and
/// when `jobs` is set, bounded parallel program execution within each flip and work-ahead leads
/// across flips share the command's one admission, as in `run --jobs`. Neither moves a row, cache
/// key, or lock entry. Each row carries `recorded_killer` and `killer_change` against `recorded`,
/// as a run's row does ([`Search::record_fields`]). Nothing is written but the outcome records: no
/// run report, and no lock, which the caller settles ([`crate::lock::Lock::settle`]).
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
        try_killers,
        spelling,
        vocabulary,
        jobs,
        compile_workers,
        progress,
    } = context;
    let verify = mode == RunMode::Verify;
    let owed = crate::results::owed_programs(manifest, &update.rows);
    runner.owe(owed.clone());
    // As `run`'s kill search ([`run_session`]): a row's admission and calls prepare its mutant
    // once, and give that preparation to the row's lead and `--jobs` jobs.
    runner.keep_prepared_mutants();
    // `coverage`'s flips keep the programs `[ruled]` lists in O (they count towards coverage's
    // obligations and its flips' kills, `crate::manifest::RuledSection`), so its records are
    // those of a flow without the list.
    let (tier1, tier1_reason) =
        match tier1_store(manifest, spec, cache, update.execution, &owed, None) {
            Ok(store) => (Some(store), None),
            Err(reason) => (None, Some(reason)),
        };
    let ends = ends_store(manifest, spec, cache, tier1.as_ref());
    // `coverage`'s kills: a program whose run ends at an end the flow declares incomplete covers
    // nothing (`crate::results::covers`), so it is no killer of a flip, and O leaves it out. The
    // floor of polls stays `run`'s, the corpus's, so each program's bound, and with it every
    // outcome record a run of it writes or reads, is the one `run` uses.
    let candidates = candidates(manifest, &update.rows);
    let floor = poll_floor(&candidates);
    let candidates = candidates
        .into_iter()
        .filter(|candidate| update.rows[candidate.index].covers())
        .collect::<Vec<_>>();
    let support = ClaimSupport::new(spec.validator.baseline());
    let targets = BaselineTargets::new(spec.validator.baseline(), &support);
    let mut search = Search {
        spec,
        manifest,
        inputs,
        runner,
        same_theory: Vec::new(),
        rows: &update.rows,
        tests: vec![None; candidates.len()],
        starts: kink_campaign::MutantStarts::new(),
        excluded: BTreeSet::new(),
        grammar: None,
        in_grammar: false,
        floor,
        floor_given: false,
        alone_unbounded: false,
        row_alone_unbounded: false,
        row: std::cell::RefCell::new(None),
        waived_from: candidates.len(),
        candidates,
        mode,
        tier1,
        ends,
        compare_ends: BTreeMap::new(),
        recorded,
        try_killers,
        store: Store::new(cache),
        stats: Stats::default(),
        pending_pruned: Vec::new(),
        mismatches: Vec::new(),
        schedule: ScheduleMode::FirstKill,
        prune: manifest.run_prune,
        within: None,
        within_case: None,
        selection: None,
        support,
        targets,
        spelling,
        projected: None,
        jobs: jobs.map(|jobs| std::sync::Arc::new(crate::jobs::Admission::new(jobs))),
        lead: None,
        mutant_ran: false,
        call_limit: None,
        progress: progress::Progress::for_flips(progress),
        finished: Finished::new(vocabulary, manifest),
        // A derived search judges under no projection, so every request is cut at its first
        // decided difference, as without projections.
        stops: BTreeMap::new(),
        stop_override: BTreeMap::new(),
    };
    let workers = spec
        .validator
        .compile_workers(compile_workers.unwrap_or(DEFAULT_COMPILE_WORKERS));
    let chunk = workers * kink_native::AHEAD_PER_WORKER;
    let mut ahead = None;
    let leads = search.jobs.clone().map(|admission| {
        let window = admission.jobs().ceiling.get();
        super::ahead::Leads::new(admission, window, search.lead_runs())
    });
    let parts = search.worker_parts();
    let mut rows = Vec::new();
    let mut stopped = None;
    let mut ok = true;
    std::thread::scope(|scope| {
        let _closing = leads.as_ref().map(super::ahead::Leads::closing);
        if let Some(leads) = &leads {
            for worker in 0..leads.window().saturating_sub(1).max(1) {
                let _ = std::thread::Builder::new()
                    .name(format!("kink-flow-flip-lead-{worker}"))
                    .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
                    .spawn_scoped(scope, || leads.work(&parts));
            }
        }
        for (position, &(mutation, resolution)) in mutations.iter().enumerate() {
            if workers > 1 && position % chunk == 0 {
                drop(ahead.take());
                let patches = mutations[position..mutations.len().min(position + chunk)]
                    .iter()
                    .flat_map(|(mutation, resolution)| search.live_compiles(mutation, resolution))
                    .collect::<Vec<_>>();
                ahead = Some(spec.validator.compile_ahead(&patches, workers));
            }
            if let Some(leads) = &leads {
                let window_end = mutations.len().min(position + 1 + leads.window());
                for (turn, &(next, resolution)) in mutations
                    .iter()
                    .enumerate()
                    .take(window_end)
                    .skip(position + 1)
                {
                    if let Ok(resolved) = resolution
                        && !leads.queued(turn)
                        && let Some(job) = search.lead_job(turn, next, resolved)
                    {
                        leads.push(job);
                    }
                }
                search.lead = leads.take(position);
            }
            search
                .progress
                .start_mutation(position, mutations.len(), &mutation.id);
            let (mut row, corpus_error) = search.search_one(mutation, resolution);
            search.lead = None;
            search.record_fields(&mut row, mutation);
            if let Some(progress) = progress {
                let status = match row["status"].as_str() {
                    Some("killed") => Some(crate::flips::DISTINGUISHED),
                    Some("survived") => Some(crate::flips::UNDISTINGUISHED),
                    Some("equivalent" | "unkillable") => Some(crate::flips::EQUIVALENT),
                    Some(INVALID_MUTATION | "not-admitted") => Some(crate::flips::REFUSED),
                    Some(_) => Some(crate::flips::UNKNOWN),
                    None => None,
                };
                say(
                    Some(progress),
                    Line::CoverageFlipRow {
                        position,
                        count: mutations.len(),
                        id: &mutation.id,
                        status,
                    },
                );
                search.progress.mutation_done(position + 1, mutations.len());
                if leads.is_some()
                    && let Some(admission) = &search.jobs
                {
                    say(Some(progress), Line::AheadSoFar(admission.ahead_stats()));
                }
            }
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
    });
    drop(ahead);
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
/// evidence depends on; every mutation then runs live. `owed` is the programs that owe a value
/// (`crate::results::owed_programs`), which the context names where the flow declares `[owed]`.
pub(crate) fn tier1_store(
    manifest: &FlowManifest,
    spec: &AdmittedSpec,
    cache: &Path,
    execution: crate::digest::ExecutionDigest,
    owed: &BTreeSet<String>,
    ruled: Option<&BTreeSet<String>>,
) -> Result<OutcomeStore, String> {
    if let Some(reason) = tier1_refusal(SolverProfile::BUILD, manifest.budget.backend_options()) {
        return Err(reason.to_owned());
    }
    let build = crate::evaluation::evaluation_identity().map_err(|e| {
        format!(
            "tier 1 is disabled: kink's evaluation identity is unknown ({e}); every mutation runs live"
        )
    })?;
    let evidence = manifest.end_renderer.evidence().map_err(|e| {
        format!(
            "tier 1 is disabled: the front end cannot name what its kill evidence depends on \
             ({e}); every mutation runs live"
        )
    })?;
    let mut context = outcome_context(
        build,
        execution,
        manifest.budget,
        &spec.result,
        manifest.stop_value().as_ref(),
        evidence.as_ref(),
        manifest.observe_value().as_ref(),
    );
    // `[run] determinacy` gives every pair a slot more, so a record under it is no record of a
    // context without it; absent when not set, so every context without the key keeps its bytes
    // and digest, and every store its records.
    if manifest.run_determinacy {
        context["determinacy"] = serde_json::json!(true);
    }
    // The ends the flow declares incomplete: kink-campaign's ticket rule makes every pair with a
    // side at one unknown (a8's ruling, 2026-12-01: a ticket answer is never a kill), so a
    // `killed` record decided before the rule, or under other declarations, must not decide.
    // Absent where the flow declares none, so such a context keeps its bytes, digest and records.
    if let Some(ends) = spec.ends.as_deref() {
        crate::digest::with_incomplete_ends(&mut context, &ends.incomplete_items());
    }
    // The programs that owe a value: on them a mutant's ticket against the baseline's value is
    // compared as any pair, and kills (a8's ruling Q30), so a record decided under another set,
    // or before `[owed]`, must not decide. Absent where the flow declares no `[owed]`, so such a
    // context keeps its bytes, digest and records.
    if manifest.owed.is_some() {
        crate::digest::with_owed(&mut context, owed);
    }
    // The programs judged by their ruling (`[ruled]`): outside O, their pairs left by the ticket
    // rule to the waived phase, so a record decided under another set must not decide. `None`
    // for a search whose O holds them (`coverage`'s flips), whose records are those of a flow
    // without the list; absent where the flow declares no `[ruled]`.
    if let Some(ruled) = ruled.filter(|_| manifest.ruled.is_some()) {
        crate::digest::with_ruled(&mut context, ruled);
    }
    Ok(OutcomeStore::new(cache, context))
}

/// The mutant ends store of a command on `spec` ([`crate::mutant_ends`]), under the cache
/// directory `cache`: on exactly where tier 1 is (`tier1`, [`tier1_store`]), its context the
/// tier-1 context with no projection in it ([`crate::digest::mutant_ends_context`]).
pub(crate) fn ends_store(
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

/// The canonical per-program ends store for a `scope = "compare"` program (`[program]` alone,
/// empty `[owed]` and empty `[ruled]`), shared by `search` (mirroring multi-program `--program`
/// / `--programs-from` writes) and `compare --explain`.
pub(crate) fn compare_program_ends_store(
    manifest: &FlowManifest,
    spec: &AdmittedSpec,
    cache: &Path,
    execution: crate::digest::ExecutionDigest,
    program: &crate::manifest::Program,
) -> Result<MutantEndStore, String> {
    let narrowed = FlowManifest {
        programs: vec![program.clone()],
        ..manifest.clone()
    };
    let empty = BTreeSet::new();
    tier1_store(&narrowed, spec, cache, execution, &empty, Some(&empty)).map(|tier1| {
        ends_store(&narrowed, spec, cache, Some(&tier1))
            .expect("a tier-1 store gives an ends store")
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

/// The programs of `rows` whose expectation the flow waives and whose baseline reaches what the
/// waiver states (`crate::expect::waived_at_reaches`), and those judged by their ruling (`ruled`,
/// `crate::results::ruled_programs`), with a record whose class can kill, as candidates in
/// `FLOW.toml`'s order: killers only where the mutant's ends miss the ruling
/// ([`Search::waived_kill`]).
fn waived_candidates<'r>(
    manifest: &'r FlowManifest,
    rows: &'r [ProgramRow],
    ruled: &BTreeSet<String>,
) -> Vec<Candidate<'r>> {
    manifest
        .programs
        .iter()
        .zip(rows)
        .enumerate()
        .filter(|(_, (program, row))| {
            crate::expect::waived_at_reaches(&row.row["expectation"]) || ruled.contains(&program.id)
        })
        .filter_map(|(index, (program, row))| comparable(index, &program.id, row))
        .collect()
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

/// How `run` settles a written mutation of its list on the calling thread before any live
/// resolution: refused by its front end, decided from its resolution memo record, or resolved
/// live, with its memo key and path (where the memo is consulted) and the record stored there.
enum Settled<'a> {
    /// Not selected by `--only`, which resolves only its selection ([`Narrowed`]).
    Unselected,
    Refused(&'a InvalidMutation),
    Memo(Facts),
    Live {
        memo: Option<(Value, std::path::PathBuf)>,
        stored: Option<Facts>,
    },
}

impl Settled<'_> {
    /// Whether the mutation is resolved live: every one neither left unresolved by `--only` nor
    /// settled from the memo, except a refused one under `--only`, whose resolution would give
    /// only the refused targets that `--only` does not compute.
    fn resolves_live(&self, narrowed: Narrowed) -> bool {
        match self {
            Self::Unselected | Self::Memo(_) => false,
            Self::Refused(_) => !narrowed.0,
            Self::Live { .. } => true,
        }
    }
}

/// Whether the run resolves only the mutations `--only` selects (`run --only` outside
/// `--verify`), so that what the whole list's resolution gives, `untargeted_rules` and the
/// refused mutations' targets, is not computed ([`only_document`]).
#[derive(Clone, Copy)]
struct Narrowed(bool);

/// The live resolution of each of `mutations` over `loaded`, at its place. With `admission`
/// (`run --jobs`) each is a job of the command's admission ([`crate::jobs::run_admitted`]),
/// charged the declared peak of one job as every job of the command is; without it the calling
/// thread resolves them one after another.
///
/// A resolution reads only `manifest`, `loaded` and its mutation, so where k-rust promises that
/// a load is a function of its request (k-rust `docs/compatibility.md`, "Determinism and
/// concurrency") its answer is the same on any thread. A load stopped for lack of stack is
/// outside that promise, and kink-flow does not tell a stack stop from the other failures of a
/// resolution (a load may report one among its errors, a refused segment as k-rust's
/// `TermTooDeep`; `host-stack-refused` is one); so every resolution a worker made that failed is
/// made again on the calling thread once the pool has drained, as the serial run makes it
/// ([`crate::jobs`]). A failed resolution is rare, and a successful one is a load that completed.
///
/// `progress` gets `run: resolved n of N` as each resolution is made, n counted under one lock,
/// so the lines are `1 of N` to `N of N` in order whatever thread made each: they depend on the
/// list and the cache (which mutations the memo settled), never on time. No output reads them.
pub(crate) fn resolve_live(
    manifest: &FlowManifest,
    loaded: &kink_corpus::LoadedSource,
    mutations: &[&Mutation],
    admission: Option<&crate::jobs::Admission>,
    progress: Option<&(dyn Fn(&str) + Sync)>,
) -> Vec<Result<ResolvedMutation, InvalidMutation>> {
    let total = mutations.len();
    // The resolutions made.
    let made = std::sync::Mutex::new(0usize);
    let work = |mutation: &Mutation| {
        let resolved = resolve(manifest, loaded, mutation);
        if let Some(progress) = progress {
            let mut made = made
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            *made += 1;
            say(Some(progress), Line::Resolved { made: *made, total });
        }
        resolved
    };
    let Some(admission) = admission.filter(|_| total > 1) else {
        return mutations.iter().map(|mutation| work(mutation)).collect();
    };
    let mut answers = crate::jobs::run_admitted(admission, mutations.to_vec(), &work);
    let again = answers.iter().filter(|answer| answer.is_err()).count();
    say(progress, Line::ResolvingAgain { again });
    for (answer, mutation) in answers.iter_mut().zip(mutations) {
        if answer.is_err() {
            *answer = resolve(manifest, loaded, mutation);
        }
    }
    answers
}

/// `count` and `noun`, plural when `count` is not 1 (`1 mutation`, `3 programs`).
pub(crate) fn plural(count: usize, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

/// The document member that names a run's selection of programs (`run --full --program`,
/// [`RunOptions::programs`]): `{programs, from}`, the selected ids in corpus order and the summary
/// `--programs-from` read (null without it). Absent from a run of every program.
pub const PROGRAMS_SELECTED: &str = "programs_selected";

/// The `lock.reason` of a run on a selection of programs: the lock is read and left unwritten.
pub const PROGRAMS_REASON: &str = "programs";

/// The programs `options` selects ([`RunOptions::programs`], [`RunOptions::programs_from`]), in
/// corpus order, each once; `None` where it selects none (every program runs). The error is the
/// refusal's detail: a selection without `--full`, under `--verify` or `--locked`, a summary that
/// does not read, or an id that names no program of the corpus.
pub(crate) fn program_selection(
    manifest: &FlowManifest,
    options: &RunOptions,
    mode: RunMode,
) -> Result<Option<Vec<String>>, String> {
    if !options.selects_programs() {
        return Ok(None);
    }
    if let Some(conflict) = selection_conflict(options.schedule, mode, options.locked) {
        return Err(conflict.to_owned());
    }
    let named = |id: &str| manifest.programs.iter().any(|program| program.id == id);
    let mut selected = BTreeSet::new();
    for id in &options.programs {
        if !named(id) {
            return Err(format!(
                "--program {id}: no program of the corpus has this id"
            ));
        }
        selected.insert(id.clone());
    }
    if let Some(path) = &options.programs_from {
        for id in crate::compare::summary::selected_programs(path)? {
            if !named(&id) {
                return Err(format!(
                    "--programs-from {}: the summary names the program {id}, which no program of \
                     the corpus has as its id",
                    path.display()
                ));
            }
            selected.insert(id);
        }
    }
    if let Some(listed) = &options.candidates {
        for (mutation, programs) in &listed.rows {
            for id in programs {
                if !named(id) {
                    return Err(format!(
                        "--candidates {}: mutation {mutation} lists the program {id}, which no \
                         program of the corpus has as its id",
                        listed.path.display()
                    ));
                }
                selected.insert(id.clone());
            }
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

/// Why a selection of programs cannot be asked with `schedule`, `mode` and `--locked`: it selects
/// the cells of `run --full`, or under `--baselines-only` the baselines run; `--verify` re-proves
/// every valid record, of every program; and `--locked` compares the lock with a run of the whole
/// corpus, which a selection does not make.
#[must_use]
pub fn selection_conflict(
    schedule: ScheduleMode,
    mode: RunMode,
    locked: bool,
) -> Option<&'static str> {
    const LOCKED: &str = "--locked compares the lock with a run of the whole corpus, and a run on \
                          a selection of programs decides no whole-corpus verdict: drop --locked \
                          or the selection";
    if mode == RunMode::BaselinesOnly {
        return locked.then_some(LOCKED);
    }
    if schedule != ScheduleMode::Full {
        return Some(
            "--program and --programs-from select the programs of run --full, the cells of its \
             kill matrix: give --full",
        );
    }
    if mode == RunMode::Verify {
        return Some(
            "--verify re-proves every valid record, on every program: drop --program and \
             --programs-from",
        );
    }
    if locked {
        return Some(LOCKED);
    }
    None
}

/// `--poll-floor corpus` refused: the result cache holds no current record of the programs
/// `absent`, which the selection leaves out, so the corpus's floor is not known without running
/// them. The `poll_floor` member of the refused document, in place of a floor: `{outcome:
/// "refused", over: "corpus", absent, detail}`.
pub(crate) fn floor_refusal(absent: &[String]) -> Value {
    let detail = format!(
        "--poll-floor corpus reads the stored baseline of every program the selection leaves out, \
         and the result cache holds no current record of {} of them: {}; run their baselines \
         (run --baselines-only) or give --poll-floor N",
        absent.len(),
        absent.join(", ")
    );
    json!({
        "outcome": "refused",
        "over": "corpus",
        "absent": absent,
        "detail": detail,
    })
}

/// The document of a selection's run that `--poll-floor corpus` refuses ([`floor_refusal`], its
/// `poll_floor`); `programs_selected` names the selection, as on any document of a selection's
/// run.
fn floor_refused(absent: &[String], schedule: ScheduleMode) -> Value {
    let refusal = floor_refusal(absent);
    let mut document = mutation_list_refused(refusal["detail"].as_str().unwrap_or(""), schedule);
    if let Some(object) = document.as_object_mut() {
        object.remove("mutation_list");
    }
    document["poll_floor"] = refusal;
    document
}

/// The run document of a run whose selection of programs is refused
/// ([`program_selection`]): it names the schedule and the refusal (`programs_selected: {outcome:
/// "refused", detail}`), and has no specification and no mutation row, since the selection is
/// read before admission.
fn selection_refused(detail: &str, schedule: ScheduleMode) -> Value {
    let mut document = mutation_list_refused(detail, schedule);
    if let Some(object) = document.as_object_mut() {
        object.remove("mutation_list");
    }
    document[PROGRAMS_SELECTED] = json!({"outcome": "refused", "detail": detail});
    document
}

/// Why `--try` cannot be used with `options` and `mode`, or `None`.
#[must_use]
pub fn try_killers_conflict(options: &RunOptions, mode: RunMode) -> Option<String> {
    if options.try_killers.is_empty() {
        return None;
    }
    if mode == RunMode::Verify {
        return Some(
            "--verify re-proves the records of a run without ad-hoc killer hints: drop --try"
                .to_owned(),
        );
    }
    if mode == RunMode::BaselinesOnly {
        return Some(
            "--try names a killer hint for a mutation, and --baselines-only judges none".to_owned(),
        );
    }
    if options.locked {
        return Some(
            "--locked compares the run with its lock without ad-hoc killer hints: drop --locked \
             or --try"
                .to_owned(),
        );
    }
    if options.selects_programs() {
        return Some(
            "--try cannot be combined with --program or --programs-from: drop --try or the \
             selection"
                .to_owned(),
        );
    }
    let mut seen = BTreeSet::new();
    for hint in &options.try_killers {
        let mut_id = match &hint.mutation {
            Some(id) => id.as_str(),
            None if options.only.len() == 1 => options.only[0].as_str(),
            None => {
                return Some(format!(
                    "--try {} without `MUT=` requires exactly one `--only ID` (or use `--try \
                     MUT={}`)",
                    hint.program, hint.program
                ));
            }
        };
        if !seen.insert(mut_id.to_owned()) {
            return Some(format!("--try names mutation `{mut_id}` more than once"));
        }
    }
    None
}

/// Resolve `--try` hints against `manifest` and `list`, refusing unknown mutations or programs.
pub(crate) fn try_killers_map(
    manifest: &FlowManifest,
    list: &MutationList,
    options: &RunOptions,
    mode: RunMode,
) -> Result<BTreeMap<String, String>, String> {
    if options.try_killers.is_empty() {
        return Ok(BTreeMap::new());
    }
    if let Some(conflict) = try_killers_conflict(options, mode) {
        return Err(conflict);
    }
    let mut hints = BTreeMap::new();
    for hint in &options.try_killers {
        let mut_id = hint
            .mutation
            .as_deref()
            .unwrap_or_else(|| options.only[0].as_str());
        if !list.names(mut_id) {
            return Err(format!("--try: no mutation of the list has id `{mut_id}`"));
        }
        match manifest
            .programs
            .iter()
            .find(|program| program.id == hint.program)
        {
            None => {
                return Err(format!(
                    "--try: no program of the corpus has id `{}`",
                    hint.program
                ));
            }
            Some(program) if program.scope.is_compare_only() => {
                return Err(format!(
                    "--try: program `{}` has `scope = \"compare\"` and does not participate in \
                     `run`",
                    hint.program
                ));
            }
            Some(_) => {}
        }
        hints.insert(mut_id.to_owned(), hint.program.clone());
    }
    Ok(hints)
}

/// The run document of a run whose `--try` hints are refused before admission.
fn try_refused(detail: &str, schedule: ScheduleMode) -> Value {
    let mut document = mutation_list_refused(detail, schedule);
    if let Some(object) = document.as_object_mut() {
        object.remove("mutation_list");
    }
    document["options"] = json!({"outcome": "refused", "detail": detail});
    document
}

/// Expand grammar-set ids in `try_killers` after `grammar_set::expand_all` and refuse any
/// `<set>/<bogus>` id that does not match an actual expanded row.
fn expand_try_killers(
    try_killers: &mut BTreeMap<String, String>,
    list: &MutationList,
    expansions: &[crate::grammar_set::Expansion],
) -> Result<(), String> {
    let mut resolved = BTreeMap::new();
    for (id, program) in std::mem::take(try_killers) {
        if list.mutations.iter().any(|mutation| mutation.id == id) {
            if resolved.insert(id.clone(), program).is_some() {
                return Err(format!("--try names mutation `{id}` more than once"));
            }
        } else if let Some(expansion) = expansions.iter().find(|exp| exp.id == id) {
            for row in &expansion.rows {
                if resolved
                    .insert(row.mutation.id.clone(), program.clone())
                    .is_some()
                {
                    return Err(format!(
                        "--try names mutation `{}` more than once",
                        row.mutation.id
                    ));
                }
            }
        } else if expansions
            .iter()
            .any(|exp| exp.rows.iter().any(|row| row.mutation.id == id))
        {
            if resolved.insert(id.clone(), program).is_some() {
                return Err(format!("--try names mutation `{id}` more than once"));
            }
        } else {
            return Err(format!("--try: no mutation of the list has id `{id}`"));
        }
    }
    *try_killers = resolved;
    Ok(())
}

/// A row of a run on a selection of programs, restated as of the selection: a mutation no selected
/// program kills is [`NOT_KILLED_ON_SELECTION`], never `survived`, in its own status and under
/// each listed projection, since a program left out might kill it (an empty O whose selected
/// waived programs kill nothing is such a `survived` row, reason [`NO_SELECTED_COUNTING_PROGRAM`],
/// `Search::waived_alone`); an empty O with no waived program the phase judges either, where no
/// selected program can kill, is not the corpus error `no-comparable-program` (the run made no
/// baseline of a program left out, so it does not know whether the corpus has one) but such a
/// row, with reason [`NO_SELECTED_PROGRAM`]. A `timeout` or
/// `unknown` that rests on the mutant's runs of the selected programs (`executed` lists some) is
/// [`UNDECIDED_ON_SELECTION`] for the same reason, with the status those runs give as
/// `selected_status`, its reason kept, and `undecided_at` naming the floor of polls its runs were
/// bounded under (`undecided at the selection floor`, or the `corpus` or `given` one of
/// `--poll-floor`, `floor_over`); one decided before any program runs (a mutant-scope failure,
/// whose `executed` is empty) is the mutation's own and stays.
pub(super) fn on_selection(row: &mut Value, floor_over: &str) {
    if row["status"] == "survived" {
        row["status"] = json!(NOT_KILLED_ON_SELECTION);
    } else if row["status"] == "error" && row["reason"] == "no-comparable-program" {
        row["status"] = json!(NOT_KILLED_ON_SELECTION);
        row["reason"] = json!(NO_SELECTED_PROGRAM);
        row["detail"] = json!("no selected program has a comparable result");
    }
    let ran = row["executed"]
        .as_array()
        .is_some_and(|executed| !executed.is_empty());
    let undecided_at = if floor_over == "unbounded" {
        "undecided with no poll floor".to_owned()
    } else {
        format!("undecided at the {floor_over} floor")
    };
    let undecided = |entry: &mut Value| {
        if ran && (entry["status"] == "timeout" || entry["status"] == "unknown") {
            entry["selected_status"] = entry["status"].take();
            entry["status"] = json!(UNDECIDED_ON_SELECTION);
            entry["undecided_at"] = json!(undecided_at);
        }
    };
    undecided(row);
    for entry in row["projections"].as_array_mut().into_iter().flatten() {
        if entry["status"] == "survived" {
            entry["status"] = json!(NOT_KILLED_ON_SELECTION);
        }
        undecided(entry);
    }
}

/// A row of a run on its own candidates (`--candidates FILE --no-sweep`), restated after
/// [`on_selection`]: a mutation none of its candidates kills is [`NOT_KILLED_BY_CANDIDATES`] (its
/// selection is its list, so not killed on it), in its own status and under each listed projection,
/// and the row names its `candidates`. An undecided row stays [`UNDECIDED_ON_SELECTION`].
pub(super) fn on_candidates(row: &mut Value, listed: &Candidates) {
    let id = row["id"].as_str().unwrap_or_default().to_owned();
    let programs = listed
        .rows
        .get(&id)
        .or_else(|| {
            // A row of a generated grammar set the list names by the set's id.
            row["generated"]["set"]
                .as_str()
                .and_then(|set| listed.rows.get(set))
        })
        .cloned()
        .unwrap_or_default();
    if row["status"] == NOT_KILLED_ON_SELECTION {
        row["status"] = json!(NOT_KILLED_BY_CANDIDATES);
    }
    for entry in row["projections"].as_array_mut().into_iter().flatten() {
        if entry["status"] == NOT_KILLED_ON_SELECTION {
            entry["status"] = json!(NOT_KILLED_BY_CANDIDATES);
        }
    }
    row["candidates"] = json!(programs);
}
