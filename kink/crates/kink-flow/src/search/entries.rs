//! A call's executed entries, their causes and the drift of its baseline.

use super::*;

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
pub(super) fn mutant_run_sha256(run: &MutantRun, test_id: &str) -> Option<String> {
    let evidence = run.evidence.iter().find(|e| e.test_id == test_id)?;
    run_digest(&CampaignReport::baseline_row(evidence)).map(|digest| digest.to_string())
}

/// The kill evidence of each test of a live call some slot of which distinguished (CF-16,
/// [`crate::evidence`]): the first differing cell path of its two sides' ends and both values,
/// computed from the call's own evidence, by test id. A test whose sides hold no whole-term value
/// to compare has none, and nor has one only its determinacy slot distinguished (`slots`, every
/// slot's name, [`crate::report::slot_names`]): what differs there is whether the run reached a
/// value the definition leaves open, not its ends, which the mutant's run may not have.
pub(super) fn kill_differences<'a>(
    mutant: &'a MutantRun,
    baseline: &'a [TestEvidence],
    reader: &EndReader,
    slots: &[&str],
) -> BTreeMap<String, Value> {
    mutant
        .plan
        .tests
        .iter()
        .filter(|test| {
            matches!(&test.run, TestRun::Compared(outcomes) if outcomes.iter().enumerate().any(|(slot, outcome)| {
                *outcome == OracleOutcome::Distinguish
                    && slots.get(slot) != Some(&crate::report::DETERMINACY_SLOT)
            }))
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
pub(super) fn pruned_entry(program: &str, slots: &[&str]) -> Value {
    let slot_map = slots
        .iter()
        .map(|slot| ((*slot).to_owned(), json!({ "outcome": "agree" })))
        .collect::<Map<String, Value>>();
    json!({
        "program": program,
        "outcome": "agree",
        "slots": slot_map,
        "difference": null,
        "cause": null,
        "cached": false,
        "pruned": true,
        "wall_ms": null,
        "baseline_ms": null,
        "baseline_reused": null,
    })
}

pub(super) fn executed_entries(
    live: &LiveCall,
    reader: &EndReader,
    slots: &[&str],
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
                        slots,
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
            // A kill on a program that owes a value, by the mutant's ticket (a8's ruling Q30): its
            // ticket, as the outcome record keeps it, so the kill is reported apart.
            if let (TestRun::Compared(outcomes), Some(notes)) = (&test.run, notes)
                && outcomes.contains(&OracleOutcome::Distinguish)
                && let Some(owed) = crate::report::owed_ticket(&notes.across)
            {
                entry["owed"] = owed;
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
                // The backend's phase where the clock stopped the run, a diagnostic: a field of
                // its own, never part of the cause ([`entry_cause`]), which records and their
                // comparisons read. Where a clock fires depends on the host's load, so the phase
                // differs between runs of one cell where its outcome, a timeout, does not.
                if matches!(
                    test.run,
                    TestRun::Failed(kink_campaign::ExecutionFailureKind::TimeLimit)
                ) && let Some(phase) = notes.timeout_phase.as_deref()
                {
                    entry["timeout_phase"] = json!(phase);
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
    slots: &[&str],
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
        slots,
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
        (Some(evidence), TestRun::Failed(kink_campaign::ExecutionFailureKind::Infrastructure)) => {
            crate::report::append_infrastructure_detail(
                cause,
                evidence.notes.infrastructure_detail.as_deref(),
            )
        }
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
pub(super) fn entry_causes(
    live: &LiveCall,
    reader: &EndReader,
    slots: &[&str],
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
pub(super) fn count(answers: usize) -> u64 {
    u64::try_from(answers).unwrap_or(u64::MAX)
}

/// Writes on an executed entry of a live mutant run the undecided solver answers of the run that
/// `notes` describes, each count when it is not zero: k-rust's in the run (`smt_unknowns`) and
/// kink's own about the run (`decider_smt_unknowns`, its leaf feasibility and observation
/// decider). Reported, never an exclusion (decision D-7 (a1)).
pub(super) fn undecided_answers(entry: &mut Value, notes: &kink_campaign::RunNotes) {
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
pub(super) fn first_killer(live: &LiveCall) -> Option<&str> {
    live.mutant
        .report
        .killing_test_ids
        .first()
        .map(String::as_str)
}

/// The executed entry's `outcome` label of a test run.
pub(super) fn run_label(run: &TestRun) -> &'static str {
    match run {
        TestRun::Compared(outcomes) => compared_outcome(outcomes),
        TestRun::Failed(kind) => status_name(kind.status()),
        TestRun::SkippedAfterKill => "skipped",
    }
}

/// A label for a compared program's slot outcomes (for the reader; the status is the
/// runner's): `distinguish` if a slot distinguished, `agree` if every slot agreed, else the
/// first inconclusive slot's outcome.
pub(super) fn compared_outcome(outcomes: &[OracleOutcome]) -> &'static str {
    if outcomes.contains(&OracleOutcome::Distinguish) {
        "distinguish"
    } else {
        outcomes
            .iter()
            .find(|outcome| **outcome != OracleOutcome::Agree)
            .map_or("agree", |outcome| slot_name(*outcome))
    }
}
