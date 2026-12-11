//! The search's calls: the outcome cache, a candidate's call, its records and witnesses.

use super::ahead::{CallRead, Late, Made, worker_call};
use super::*;
use kink_native::execution::CancelHandle;

/// Whether a worker's mutant run is inside k-rust's promise that an execute result is the same on
/// any thread and on a fresh or a used backend (`docs/compatibility.md`, "Determinism and
/// concurrency"), read as kink reads a baseline answer (`results::BaselineAnswer`): it met no stop
/// for lack of stack (`stack-stop`, `load-stack-stop`), no refusal for the process's memory
/// allowance, which every thread shares, no failure, which can be a refused stack segment, and no
/// undecided stop condition, and no judgement of it was left unjudged; and so is the evidence of
/// the request its stop set ended (its outcome's). A timeout is kept, as a baseline's is: it
/// depends on the clock wherever it is made. A run outside the promise is not taken, and the call
/// makes it on the calling thread at its turn, as the serial call does. So is a run stopped from
/// outside (`Cancelled`, [`Search::run_ahead`]), which no session keeps or gives anyway.
fn mutant_run_inside_promise(evidence: &kink_campaign::TestEvidence) -> bool {
    use kink_campaign::{ExecutionFailureKind as Kind, SideRun};
    #[cfg(test)]
    if crate::results::STACK_STOPPED_ANSWERS.with(|ids| ids.borrow().contains(&evidence.test_id)) {
        return false;
    }
    !evidence.notes.unjudged
        && !matches!(
            evidence.run,
            SideRun::Failed(
                Kind::StackStop
                    | Kind::LoadStackStop
                    | Kind::AllowanceRefusal
                    | Kind::Infrastructure
                    | Kind::StopCondition
                    | Kind::Cancelled
            )
        )
        && evidence
            .notes
            .outcome
            .as_ref()
            .and_then(|outcome| outcome.evidence.as_ref())
            .is_none_or(mutant_run_inside_promise)
}

impl Search<'_, '_> {
    /// Every slot of the command's pairs by name, in slot order ([`crate::report::slot_names`]):
    /// the specification's end slots, the observation slot under `[observe]`, and the determinacy
    /// slot under `[run] determinacy`.
    pub(super) fn slot_names(&self) -> Vec<&'static str> {
        crate::report::slot_names(
            self.spec.result.slots(),
            self.manifest.observe_value().is_some(),
            self.manifest.run_determinacy,
        )
    }

    /// The run document's `outcome_cache`: the tier-1 store's context, whether it is used and
    /// why not (`reason`, the store's refusal where there is no store), and what it served and
    /// stored so far.
    pub(super) fn outcome_cache(&self, reason: Option<&str>) -> Value {
        let verify = self.mode == RunMode::Verify;
        let mut cache = json!({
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
        });
        // What `--verify` compared, so a run that checked nothing says so.
        if verify {
            cache["verified"] = json!({
                "records": self.stats.verified_records,
                "pruned_pairs": self.stats.verified_pruned,
                "not_run": self.stats.unverified,
            });
        }
        cache
    }

    /// The bound of polls of every mutant's run of `candidate` (FB45-KINK, `[budget]
    /// work_factor`): `max(work_factor × P, P_max)`, `P` its baseline's polls, `P_max` the
    /// corpus's largest ([`Self::floor`]); the bound the campaign call computes from the live
    /// baseline run, whose polls the drift check holds equal to the record's.
    pub(super) fn poll_bound(&self, candidate: &Candidate<'_>) -> u64 {
        self.manifest
            .budget
            .poll_bound(candidate.polls.unwrap_or(0), self.floor)
    }

    pub(super) fn test(&mut self, candidate: usize) -> Result<TestCase, CorpusError> {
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
    pub(super) fn call(
        &mut self,
        generation: &CandidateGeneration<'_>,
        order: &[usize],
        target: &EditTarget,
    ) -> (u64, Result<LiveCall, CorpusError>) {
        let started = Instant::now();
        let result = self.call_untimed(generation, order, target);
        (millis(started.elapsed()), result)
    }

    /// Candidate `c`'s stop set ([`stop_sets`], or `run --verify`'s for the row it re-proves,
    /// [`Search::stop_override`]); `None` for every channel.
    pub(super) fn stops_of(&self, c: usize) -> Option<&BTreeSet<String>> {
        match self.stop_override.get(&c) {
            Some(set) => set.as_ref(),
            None => self.stops.get(&c),
        }
    }

    /// The options of every campaign call of the search, a run alone's included.
    pub(super) fn call_options(&self) -> CampaignOptions {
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
                // `--prune off`: the admission computes no plan, so it reads nothing for one.
                prune: self.prune,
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
        target: &EditTarget,
    ) -> Result<LiveCall, CorpusError> {
        let mut tests = Vec::with_capacity(order.len());
        for &candidate in order {
            tests.push(self.test(candidate)?);
        }
        let options = self.call_options();
        let stops = order
            .iter()
            .filter_map(|&c| {
                self.stops_of(c)
                    .map(|set| (self.candidates[c].id.to_owned(), set.clone()))
            })
            .collect::<BTreeMap<_, _>>();
        // `run --jobs`: the lead made ahead for this call while the mutations before it ran
        // ([`super::ahead::Leads`]), its runs taken where they are inside k-rust's promise; then the call's other
        // mutant runs made ahead on worker threads, for the call below to take in place of
        // making them. It is the serial call in every other respect.
        // The lead's load and runs stay counted against admission until the call has run on
        // them.
        let order_ids: BTreeSet<&str> = order.iter().map(|&c| self.candidates[c].id).collect();
        let (led, mut held, mut ahead) = match self.lead.take_if(|lead| match &lead.read {
            Some(read) if !read.refused => {
                read.order.len() == order.len()
                    && read.order.len() == order_ids.len()
                    && read.order.iter().all(|id| order_ids.contains(id.as_str()))
            }
            _ => lead.order == order,
        }) {
            Some(mut lead) => {
                #[cfg(test)]
                if let Some(read) = &lead.read {
                    crate::results::LEAD_READS.with(|reads| {
                        reads.borrow_mut().push((
                            read.refused,
                            read.killed,
                            read.ran,
                            read.order.len(),
                        ));
                    });
                }
                let _taken = self.adopt_lead(lead.session);
                if let Some(admission) = &self.jobs {
                    admission.note_adopted(_taken);
                }
                #[cfg(test)]
                if _taken > 0 {
                    crate::results::ADOPTED_LEADS.with(|leads| leads.set(leads.get() + 1));
                }
                // The rest of the call made ahead: each program whose run was taken is made.
                let mut made = Made {
                    made: BTreeSet::new(),
                    late: lead.late.iter().map(|late| late.id.clone()).collect(),
                    kill: lead.kill,
                };
                let mut drawn = lead.drawn.into_iter().collect::<Vec<_>>();
                for rest in std::mem::take(&mut lead.rests) {
                    if self.adopt_rest(rest.session, false) {
                        made.made.insert(rest.id);
                    }
                    drawn.push(rest.drawn);
                }
                (
                    Some(lead.read),
                    (lead.held, drawn),
                    (made, std::mem::take(&mut lead.late)),
                )
            }
            None => (None, (None, Vec::new()), (Made::default(), Vec::new())),
        };
        let pooled = self.pooled(order).inspect(|admission| {
            self.run_ahead(
                admission,
                generation,
                order,
                &tests,
                &stops,
                target,
                led.clone().flatten(),
                &ahead.0,
                &ahead.1,
            );
        });
        // The rest jobs ahead in flight at the turn, waited for once the call's own pool has run
        // what was not made ahead ([`super::ahead::Leads::take`]); one that was not made, or was
        // cancelled past a kill ([`Search::run_ahead`]), gives nothing, and the call makes its
        // program here, as the serial call does.
        for late in std::mem::take(&mut ahead.1) {
            if let Ok(rest) = late.given.recv() {
                self.adopt_rest(rest.session, true);
                held.1.push(rest.drawn);
            }
        }
        let ahead = pooled;
        // The witness order (README 5.6 step 2): once the mutant's claim-free side compiles, the
        // runner asks which programs come first, from that side's compiled edit. The full
        // schedule keeps corpus order and only records the edit, for the row's `witnesses`.
        let full_order = self.program_order();
        let candidates = &self.candidates;
        let authors = self.runner.authors();
        let schedule = self.schedule;
        let starts_map = &self.starts;
        let mut witness = None;
        let mut first = |compiled: &CompiledEdit| {
            let read = EditWitness::of(compiled, authors);
            let first = match schedule {
                ScheduleMode::FirstKill => rank_candidates_in_context(
                    order,
                    &full_order,
                    candidates,
                    &read,
                    target,
                    starts_map,
                )
                .into_iter()
                .map(|c| candidates[c].id.to_owned())
                .collect(),
                ScheduleMode::Full => Vec::new(),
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
        // The first slice of a first-kill call ([`Search::kill_slices`]) runs only its tests of
        // the call's order; every other part of the call is the unsliced call's.
        self.runner.set_mutant_test_limit(self.call_limit);
        let run = self.runner.call_ordered(
            &tests,
            std::slice::from_ref(generation),
            &options,
            &mut first,
            &starts,
            &stops,
            &self.waived_ids(),
        );
        self.runner.set_mutant_test_limit(None);
        // What the workers made serves this call only: a later call makes its own ahead.
        if ahead.is_some() || led.is_some() {
            // A load taken by a call that made no lead of its own is the lead's made ahead.
            #[cfg(test)]
            if led
                .as_ref()
                .is_some_and(|read| ahead.is_none() || read.is_some())
            {
                crate::results::ADOPTED_LOADS.with(|loads| {
                    loads.set(loads.get() + self.runner.mutant_loads_taken());
                });
            }
            let _taken = self.runner.clear_mutant_runs();
            #[cfg(test)]
            crate::results::HELD_MUTANT_RUNS.with(|held| held.borrow_mut().push(_taken.len()));
            drop(held);
            #[cfg(test)]
            crate::results::ADOPTED_MUTANT_RUNS.with(|ids| ids.borrow_mut().extend(_taken));
        }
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
        let mut differences = kill_differences(
            &mutant,
            &run.baseline,
            self.runner.end_reader(),
            &self.slot_names(),
        );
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

    pub(super) fn ids(&self, order: &[usize]) -> Vec<&str> {
        order.iter().map(|&c| self.candidates[c].id).collect()
    }

    /// Whether the manifest's program `id` is one whose met statement says the specification
    /// rejects it at parse (`expect = { rejected = "parse" }`, class `rejected`): a case of a
    /// grammar mutation judged by the mutant's run alone ([`Search::grammar_cases`]).
    pub(super) fn stated_at_parse(&self, id: &str) -> bool {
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

    pub(super) fn position(&self, id: &str) -> Option<usize> {
        self.candidates.iter().position(|c| c.id == id)
    }

    /// The `calls` of a mutation row (the programs each campaign call ran, and its status) and
    /// its `call_wall_ms` (each call's wall time, in the same order).
    pub(super) fn calls(&self, calls: &Calls) -> (Vec<Value>, Vec<Value>) {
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
    pub(super) fn cached_entry(&self, candidate: usize, record: &OutcomeRecord) -> Value {
        let mut entry = json!({
            "program": self.candidates[candidate].id,
            "outcome": compared_outcome(&record.slots),
            "slots": slots_value(
                &self.slot_names(),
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
        // An agreement proved without a run ([`OutcomeRecord::pruned`]), as the live row marks it.
        if record.pruned {
            entry["pruned"] = json!(true);
        }
        // A kill on a program that owes a value, by the mutant's ticket (a8's ruling Q30).
        if !record.owed.is_null() {
            entry["owed"] = record.owed.clone();
        }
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
    pub(super) fn valid_records(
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
            // A waived program at its waiver's reaches is comparable, whether or not this search
            // holds it as a candidate (`search::waived`; a derived search does not): its kill is
            // no unusable one.
            if record.outcome == CachedOutcome::Killed
                && !self
                    .candidates
                    .iter()
                    .any(|c| c.digest.to_string() == program)
                && !self.rows.iter().any(|row| {
                    row.digest.is_some_and(|d| d.to_string() == program)
                        && crate::expect::waived_at_reaches(&row.row["expectation"])
                })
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
                            // `--prune off` reads no pruned record: every program it is asked on
                            // runs.
                            && (self.prune || !record.pruned)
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
    pub(super) fn assemble(
        &self,
        cached: &[(usize, OutcomeRecord)],
        live: Option<(&[usize], &MutantPlan)>,
    ) -> Result<MutantReport, CampaignFailure> {
        self.assemble_with_pruned(cached, &[], live)
    }

    /// Like [`Self::assemble`], folding `pruned` candidates as `Agree` across every slot (unless
    /// `live` failed with `MutantScopeFailure::Infrastructure`, which dominates every test).
    pub(super) fn assemble_with_pruned(
        &self,
        cached: &[(usize, OutcomeRecord)],
        pruned: &[usize],
        live: Option<(&[usize], &MutantPlan)>,
    ) -> Result<MutantReport, CampaignFailure> {
        let cached_runs = cached
            .iter()
            .map(|(c, record)| (self.candidates[*c].id.to_owned(), record.test_run()))
            .collect::<Vec<_>>();
        let pruned_ids = pruned
            .iter()
            .map(|c| self.candidates[*c].id.to_owned())
            .collect::<Vec<_>>();
        let live_ids = live.map(|(order, _)| {
            self.ids(order)
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        });
        let live_ref = live_ids.as_deref().zip(live.map(|(_, plan)| plan));
        assemble_plan_report(
            &cached_runs,
            &pruned_ids,
            live_ref,
            self.slot_names().len(),
            self.schedule,
        )
    }

    /// Folds a mutant-scope failure with no executed tests over an explicit non-empty list of
    /// program ids (used when a grammar or selection row has an empty comparable `order`).
    pub(super) fn assemble_scope_failure(
        &self,
        ids: &[String],
        failure: MutantScopeFailure,
    ) -> Result<MutantReport, CampaignFailure> {
        let plan = MutantPlan {
            selection: None,
            mutant_id: MutantId(0),
            tests: Vec::new(),
            mutant_failure: Some(failure),
            claims: Withdrawal::default(),
            inconsistent_pairs: Vec::new(),
        };
        assemble_plan_report(
            &[],
            &[],
            Some((ids, &plan)),
            self.slot_names().len(),
            self.schedule,
        )
    }

    /// Admits `generation` without executing tests, reusing any `PreparedMutant` already built by
    /// a work-ahead lead so the mutant is never compiled or loaded twice.
    pub(super) fn admit_mutant(
        &mut self,
        generation: &CandidateGeneration<'_>,
    ) -> Result<kink_campaign::AdmittedMutant, CorpusError> {
        #[cfg(test)]
        let stack_stopped = crate::results::STACK_STOPPED_LOADS.with(std::cell::Cell::get);
        #[cfg(not(test))]
        let stack_stopped = false;
        if !stack_stopped && let Some(lead) = &self.lead {
            self.runner
                .give_shared_mutant_loads(lead.session.shared_mutant_loads());
        }
        // If the lead's post-pruning order became empty (every program in the lead was pruned),
        // we have already adopted its prepared mutant load above and no call will adopt its runs.
        if self.lead.as_ref().is_some_and(|lead| {
            lead.read
                .as_ref()
                .is_some_and(|r| !r.refused && r.order.is_empty())
        }) {
            self.consume_lead_without_call();
        }
        let options = self.call_options();
        // The admission's preparation serves the row's call and every `--jobs` job of it, which
        // rebuild their runtime from it in place of loading the mutant again (a load per job
        // made the first call of a pruned run several times slower; AGREEPRUNE2 item 4): the
        // runner's session keeps it (`BaselineRunner::keep_prepared_mutants`) until the row ends.
        self.runner
            .admit_mutant(generation, &options)
            .map_err(|failure| CorpusError {
                reason: "campaign-refused".into(),
                detail: format!("the campaign runner refused mutant admission: {failure}"),
            })
    }

    /// Drops a work-ahead lead that is no longer needed because all programs were pruned or the
    /// mutant was refused at admission (recording its test-mode `LEAD_READS` when present).
    pub(super) fn consume_lead_without_call(&mut self) {
        if let Some(lead) = self.lead.take() {
            #[cfg(test)]
            if let Some(read) = &lead.read {
                crate::results::LEAD_READS.with(|reads| {
                    reads.borrow_mut().push((
                        read.refused,
                        read.killed,
                        read.ran,
                        read.order.len(),
                    ));
                });
            }
            drop(lead);
        }
    }

    /// The consecutive slices a full row's live programs `live` (L, corpus order) run in, each
    /// one campaign call whose records are written once it is done ([`Search::search_full`]):
    /// every slice holds at most [`Search::full_slice`] programs. L is one slice where tier 1 is
    /// off (a program's outcome may then depend on the programs before it in the call, and no
    /// record is written anyway) and for a grammar mutant, whose starts keep its calls whole.
    ///
    /// The cut bounds what a stopped run loses, and the workers' sessions held until the pool
    /// drains and the mutant runs the command's session takes for a call, to one slice. The
    /// row's merged call still keeps every live cell's evidence until its verdict (its executed
    /// entries and projections read it). Where L is cut changes no output: each
    /// record is a function of its key, and the slices fold into the row's one call.
    pub(super) fn full_slices(&self, live: &[usize]) -> Vec<Vec<usize>> {
        if self.tier1.is_none() || !self.starts.is_empty() || live.is_empty() {
            return vec![live.to_vec()];
        }
        live.chunks(self.full_slice())
            .map(<[usize]>::to_vec)
            .collect()
    }

    /// The most programs of one slice of a full row ([`Search::full_slices`]):
    /// [`FULL_SLICE_PER_JOB`] per job the command may run at once, at least [`FULL_SLICE_MIN`].
    /// A slice ends only once its slowest program has run, so a slice of several rounds of the
    /// pool keeps its workers busy for most of its time.
    pub(super) fn full_slice(&self) -> usize {
        #[cfg(test)]
        if let Some(slice) = crate::results::FULL_SLICE.with(std::cell::Cell::get) {
            return slice;
        }
        let ceiling = self
            .jobs
            .as_ref()
            .map_or(1, |admission| admission.jobs().ceiling.get());
        FULL_SLICE_MIN.max(FULL_SLICE_PER_JOB.saturating_mul(ceiling))
    }

    /// The mutant runs the leads made ahead across mutations may hold (`run --jobs`,
    /// [`super::ahead::Leads`]): each lead at most [`FULL_SLICE_PER_JOB`], every lead together
    /// (in flight, made, and taken until its call ends) at most one slice of a full row
    /// ([`Search::full_slice`]).
    ///
    /// The budget is one slice because a slice is the most mutant runs the command's session holds
    /// for one call of a full row by design (RUNMEM): the leads hold at most as many again, a count
    /// set by the ceiling alone, never by the corpus's size or its outcomes. The cap is a job's
    /// share of a slice, the runs one job makes one after another while its slice runs: a lead
    /// runs its tests one after another on one worker, and a turn waits for its lead in flight, so
    /// the cap keeps that wait within what one job's share of a slice costs; whatever the lead did
    /// not run, its call spreads over the pool at its turn. At the default window (the ceiling
    /// `c`) the leads draw at most `(c + 1) × cap` (the window's and the one a call holds), so the
    /// budget binds from a ceiling of 8 up, and there only once the leads ran their cap without a
    /// kill; below 8 the slice's floor ([`FULL_SLICE_MIN`]) is more than the leads can draw. It is
    /// the bound whatever the window or the cap become.
    pub(super) fn lead_runs(&self) -> crate::jobs::LeadRuns {
        #[cfg(test)]
        if let Some((cap, budget)) = crate::results::LEAD_RUNS.with(std::cell::Cell::get) {
            return crate::jobs::LeadRuns { cap, budget };
        }
        crate::jobs::LeadRuns {
            cap: FULL_SLICE_PER_JOB,
            budget: self.full_slice(),
        }
    }

    /// The programs O of a mutation (README 5.6 step 2), as candidate indices, before its mutant
    /// compiles: every candidate in corpus order (the candidates are built in manifest order), or
    /// those of a selection of programs ([`Search::selection`]), or
    /// the one candidate a cell is asked of ([`Search::within`], [`KillCells::cell`]), less the
    /// programs a grammar mutation's reparse leaves out ([`Search::excluded`], empty for a rule
    /// mutation). A
    /// first-kill call then runs first the programs whose coverage witnesses the mutant's
    /// compiled edit ([`Search::call_untimed`]); what is decided before any compile (tier 1, the
    /// compiles ahead) depends only on the set of programs, not on their order.
    pub(super) fn program_order(&self) -> Vec<usize> {
        match (self.within, &self.within_case) {
            (Some(candidate), _) => vec![candidate],
            // A cell of a stated program: no candidate is in O.
            (None, Some(_)) => Vec::new(),
            // The waived programs ([`Search::waived_from`]) are in no O.
            (None, None) => (0..self.waived_from)
                .filter(|c| !self.excluded.contains(c))
                .filter(|&c| self.selected_candidate(c))
                .collect(),
        }
    }

    /// Whether the candidate `c` may run: every candidate, or under a selection of programs a
    /// selected one ([`Selection::candidates`]), under `--candidates` one of the list of the
    /// mutation [`Search::row`] names ([`Selection::per_row`]; outside a row, the union).
    pub(super) fn selected_candidate(&self, c: usize) -> bool {
        let Some(selection) = self.selection.as_ref() else {
            return true;
        };
        if !selection.candidates.contains(&c) {
            return false;
        }
        match (&selection.per_row, self.row.borrow().as_deref()) {
            (Some(per_row), Some(id)) => per_row.get(id).is_some_and(|listed| listed.contains(&c)),
            _ => true,
        }
    }

    /// `f` with [`Search::row`] naming the mutation `id`, then restored: a call guessed or
    /// compiled ahead for a later row reads that row's candidates, not the current row's.
    pub(super) fn at_row<T>(&self, id: &str, f: impl FnOnce() -> T) -> T {
        let previous = self.row.replace(Some(id.to_owned()));
        let value = f();
        self.row.replace(previous);
        value
    }

    /// The search order C of `order` for a compiled edit and resolved edit targets: ranked
    /// universally by [`candidate_rank`], which is the exact order a first-kill call runs them in
    /// ([`Search::call_untimed`]).
    pub(super) fn search_order(
        &self,
        order: &[usize],
        witness: &EditWitness,
        target: &EditTarget,
    ) -> Vec<usize> {
        rank_candidates(order, &self.candidates, witness, target, &self.starts)
    }

    /// Whether this search judges any per-program secondary projection after the primary search.
    pub(super) fn has_secondary_projections(&self) -> bool {
        self.projected.as_ref().is_some_and(|projected| {
            projected
                .listed
                .iter()
                .any(|(projection, judge)| per_program(projection, judge))
        })
    }

    /// Resolve a program id to a counting candidate in O.
    fn candidate_in_order(&self, program: &str) -> Option<usize> {
        self.position(program)
            // A waived program is run only by the waived phase ([`Search::waived_kill`]).
            .filter(|c| *c < self.waived_from)
            .filter(|c| !self.excluded.contains(c))
            .filter(|&c| self.selected_candidate(c))
    }

    /// The `--try` killer hint of mutation `id` as a candidate, when it names a comparable
    /// program in O.
    pub(super) fn try_candidate(&self, id: &str) -> Option<usize> {
        self.try_killers
            .get(id)
            .and_then(|program| self.candidate_in_order(program))
    }

    /// The lock's killer of the mutation `id` as a candidate, when it names a comparable program.
    pub(super) fn recorded_candidate(&self, id: &str) -> Option<usize> {
        self.recorded
            .get(id)
            .and_then(|program| self.candidate_in_order(program))
    }

    /// Ordered preferred killers of mutation `id`: `--try` hint first ([`SOURCE_TRY`]), followed
    /// by the lock's recorded killer ([`SOURCE_RECORD`]) if distinct. Ensures a non-killing
    /// `--try` hint falls back to the lock's recorded killer before scanning the corpus.
    pub(super) fn preferred_candidates(&self, id: &str) -> Vec<(usize, &'static str)> {
        let mut out = Vec::with_capacity(2);
        if let Some(c) = self.try_candidate(id) {
            out.push((c, SOURCE_TRY));
        }
        if let Some(c) = self.recorded_candidate(id)
            && !out.iter().any(|(prev, _)| *prev == c)
        {
            out.push((c, SOURCE_RECORD));
        }
        out
    }

    /// Whether the program `id` may be judged: every program, or under a selection of programs
    /// ([`Search::selection`]) a selected one.
    pub(super) fn selects(&self, id: &str) -> bool {
        self.selection.as_ref().is_none_or(|selection| {
            selection.ids.iter().any(|selected| selected == id)
                && (selection.per_row.is_none()
                    || self
                        .position(id)
                        .is_some_and(|c| self.selected_candidate(c)))
        })
    }

    /// What tier 1 decides for the mutation `id` from its valid `records` ([`tier1_decision`]),
    /// with C from the compiled edit the outcome file keeps (`stored`).
    pub(super) fn tier1(
        &self,
        id: &str,
        order: &[usize],
        records: &[(usize, OutcomeRecord)],
        stored: Option<&EditWitness>,
        target: &EditTarget,
    ) -> Tier1 {
        let search = stored.map(|witness| self.search_order(order, witness, target));
        let preferred: Vec<usize> = self
            .preferred_candidates(id)
            .into_iter()
            .map(|(c, _)| c)
            .collect();
        tier1_decision(order, records, search.as_deref(), &preferred, self.schedule)
    }

    /// The first of `programs` in the search order `search` (in `order` when C is unknown, which
    /// only a row with at most one killing program meets).
    pub(super) fn first_in(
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
    pub(super) fn full_killer(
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
        for (preferred, _) in self.preferred_candidates(id) {
            if killers.contains(&preferred) {
                return Some(preferred);
            }
        }
        self.first_in(search, order, killers)
    }

    /// The row's `recorded_killer`, the lock's killer of the mutation or null, and its
    /// `killer_change`, why the row's killer is not the recorded one (README, "The corpus
    /// record"): null when they are equal, else `no-record`, `not-in-corpus`, `not-comparable`
    /// (with the row's `unusable_killer`, `source: "record"`, unless it reports a cached kill's),
    /// `clock-stopped` (the recorded killer's run was stopped by the clock, so whether it still
    /// kills is not decided on this host; the lock keeps it, `crate::clock`), `try` (a `--try`
    /// hint won while the recorded killer also distinguished), `no-longer-kills` (the recorded
    /// killer ran, live or cached, and did not distinguish) or `not-run` (no program ran it: the
    /// status was decided before any run).
    pub(super) fn record_fields(&self, row: &mut Value, mutation: &Mutation) {
        let recorded = self.recorded.get(&mutation.id).cloned();
        let killer = row["killer"].as_str().map(str::to_owned);
        let change = match &recorded {
            _ if killer == recorded => None,
            None => Some("no-record"),
            Some(id) => Some(
                match self.manifest.programs.iter().position(|p| &p.id == id) {
                    // A program of the corpus a selection left out: no program ran it.
                    None if self
                        .selection
                        .as_ref()
                        .is_some_and(|selection| selection.outside.contains(id)) =>
                    {
                        "not-run"
                    }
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
                        if self
                            .try_killers
                            .get(&mutation.id)
                            .is_some_and(|hint| killer.as_deref() == Some(hint.as_str()))
                            && row["executed"]
                                .as_array()
                                .into_iter()
                                .flatten()
                                .any(|entry| {
                                    entry["program"] == id.as_str()
                                        && entry["outcome"] == "distinguish"
                                }) =>
                    {
                        SOURCE_TRY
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
    pub(super) fn insert_witnesses(
        &self,
        row: &mut Map<String, Value>,
        order: &[usize],
        witness: &EditWitness,
    ) {
        row.insert("witnesses".into(), self.witness_programs(order, witness));
        row.insert("witnesses_global".into(), json!(witness.global));
    }

    /// The row's `witnesses`: the programs of `order` (O) whose coverage witnesses the compiled
    /// edit ([`witnesses`]), in O's order.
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
    pub(super) fn set_witnesses(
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
    pub(super) fn killed_by(&self, report: &MutantReport) -> Option<Vec<String>> {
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
        // Corpus order: a waived program's candidate follows the counting ones
        // ([`Search::waived_from`]), its program need not.
        killers.sort_unstable_by_key(|c| (self.candidates[*c].index, *c));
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
    pub(super) fn write_records(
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
            .filter(|(program, end_record)| {
                stored.contains(program)
                    && records.iter().any(|(recorded, record)| {
                        recorded == program
                            && record.program_id == end_record.program_id
                            && record.stops.is_none()
                    })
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
        // Mirror opted-in `scope = "compare"` programs' ends records into their canonical
        // per-program store when the selection's context differs (e.g. multi-program `--program`
        // or `--programs-from` with `[stop]` counts, `[owed]`, or `[ruled]`), keyed by
        // `program_id` so identical-digest programs with different `stop_count`s stay isolated.
        if !self.compare_ends.is_empty() {
            for (program, record) in &ends {
                if let Some(compare_store) = self.compare_ends.get(&record.program_id) {
                    if record.polls.cut
                        && compare_store
                            .read(identity, program)
                            .is_some_and(|existing| !existing.polls.cut)
                    {
                        continue;
                    }
                    if let Err(e) = compare_store.write(
                        &self.store,
                        identity,
                        &mutation.id,
                        &[(program.clone(), record.clone())],
                    ) {
                        row.insert(
                            "cache_error".into(),
                            json!(format!("cannot write the mutant ends records: {e}")),
                        );
                    }
                }
            }
        }
    }

    /// Keep the pruned records ([`OutcomeRecord::pruned`]) of the programs `pruned`, which the
    /// mutation's admitted plan proved agree without a run, for the end of the row
    /// ([`Self::settle_pruned`]). A pruned record is a function of its key (the mutant, the
    /// program, its baseline run and the build), but it rests on the stored baseline coverage,
    /// which a drift a later call of the row finds discredits (step 6), so it is written only
    /// once the row ends in no `error`. None under `[observe]`, whose complete records keep the
    /// request past a difference that no proof gives, under `--prune off` and under `--verify`,
    /// which re-proves records and writes none of its own.
    pub(super) fn write_pruned(
        &mut self,
        identity: Option<Sha256Digest>,
        _mutation: &Mutation,
        _row: &mut Map<String, Value>,
        pruned: &[usize],
        witness: Option<&EditWitness>,
    ) {
        if !self.prune || self.mode == RunMode::Verify || self.manifest.observe.is_some() {
            return;
        }
        let Some(identity) = identity else {
            return;
        };
        if !pruned.is_empty() {
            self.pending_pruned
                .push((identity, pruned.to_vec(), witness.cloned()));
        }
    }

    /// Write the row's pending pruned records ([`Self::write_pruned`]) where `row` ends in no
    /// `error`, and drop them where it does.
    pub(super) fn settle_pruned(&mut self, mutation: &Mutation, row: &mut Value) {
        let pending = std::mem::take(&mut self.pending_pruned);
        let Some(row) = row.as_object_mut() else {
            return;
        };
        if row.get("status").and_then(Value::as_str) == Some("error") {
            return;
        }
        for (identity, pruned, witness) in pending {
            self.write_pruned_now(identity, mutation, row, &pruned, witness.as_ref());
        }
    }

    fn write_pruned_now(
        &mut self,
        identity: Sha256Digest,
        mutation: &Mutation,
        row: &mut Map<String, Value>,
        pruned: &[usize],
        witness: Option<&EditWitness>,
    ) {
        let slots = self.slot_names().len();
        let records = pruned
            .iter()
            .filter_map(|&c| {
                let candidate = &self.candidates[c];
                Some((
                    candidate.digest.to_string(),
                    OutcomeRecord::pruned_agree(
                        candidate.id,
                        candidate.run_sha256?,
                        slots,
                        candidate.polls,
                        self.poll_bound(candidate),
                    ),
                ))
            })
            .collect::<Vec<_>>();
        self.write_records(Some(identity), mutation, row, &records, &[], witness);
    }

    /// The tier-1 records a live call gives (README 7.5.3 step 7): one per test whose outcome
    /// is cacheable ([`cacheable`]: `killed`, `agree`, or an `unknown` of a judged run), none when
    /// the call's plan carries a mutant-scope failure. A `killed` record carries the test's kill
    /// evidence from `differences` (CF-16), an `unknown` record its executed entry's cause from
    /// `causes` (CF-33d, [`entry_causes`]; none without one) and whether that cause is an open
    /// application of an edited function from `opens` ([`entry_opens`]), and every record the
    /// run's undecided-answer counts.
    pub(super) fn live_records(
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
                        ticket: outcome == CachedOutcome::Unknown
                            && opens.get(&test.test_id) == Some(&Undecided::Ticket),
                        owed: owed_of(outcome, notes),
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
                        pruned: false,
                    },
                ))
            })
            .collect()
    }

    /// The mutant ends records a live call gives ([`crate::mutant_ends`]): one per test whose run
    /// [`MutantEnds::of`] admits, by program digest, none when the call's plan carries a
    /// mutant-scope failure. [`Search::write_records`] writes those whose program also has a
    /// tier-1 record ([`Search::live_records`]).
    pub(super) fn live_ends(&self, run: &MutantRun) -> Vec<(String, MutantEnds)> {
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
    pub(super) fn live_compiles(
        &self,
        mutation: &Mutation,
        resolution: &Result<ResolvedMutation, InvalidMutation>,
    ) -> Vec<Patch> {
        // The compile is for `mutation`'s row, so its O is that row's (`--candidates`).
        self.at_row(&mutation.id, || {
            self.live_compiles_at_row(mutation, resolution)
        })
    }

    /// [`Search::live_compiles`], with [`Search::row`] naming `mutation`.
    fn live_compiles_at_row(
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
            let target = EditTarget::of(&self.targets, &resolved.rules);
            if self
                .tier1(&mutation.id, &order, &records, stored.as_ref(), &target)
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

    pub(super) fn search_one(
        &mut self,
        mutation: &Mutation,
        resolution: &Result<ResolvedMutation, InvalidMutation>,
    ) -> (Value, bool) {
        // The last mutation's preparation, kept across its calls, serves none of this one's.
        self.runner.drop_mutant_loads();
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
        // Every row settles its pruned records before it returns ([`Search::settle_pruned`]).
        debug_assert!(self.pending_pruned.is_empty(), "a row left pruned records unsettled");
        self.pending_pruned.clear();
        let mut result = if resolved.reparses() {
            self.search_grammar(mutation, row, resolved)
        } else {
            // The generation must derive from the validator's own baseline (the runner refuses any
            // other); the patch is pinned, so it applies to it as to the loaded baseline.
            match resolved.generation(self.spec.validator.baseline()) {
                Ok(generation) => {
                    let facts = self.facts(resolved, &generation);
                    self.search_facts(mutation, row, &facts, Some(&generation))
                        .expect("a live resolution's search always gives a row")
                }
                Err(e) => (invalid(row, e, json!(digest.to_string())), false),
            }
        };
        self.settle_pruned(mutation, &mut result.0);
        self.runner.drop_mutant_loads();
        result
    }
}

impl<'a> Search<'a, '_> {
    /// The jobs a call over `order` makes its mutant runs ahead with (`run --jobs` above one):
    /// only a call over more than one program (one program's run is the call's own), of a rule
    /// mutant (a grammar mutant's starts stay on the calling thread), with tier 1 on, where a
    /// program's outcome does not depend on the programs before it in the call (module
    /// documentation, step 2); `None`: the serial call.
    fn pooled(&self, order: &[usize]) -> Option<std::sync::Arc<crate::jobs::Admission>> {
        self.jobs
            .clone()
            .filter(|_| order.len() > 1 && self.starts.is_empty() && self.tier1.is_some())
    }

    /// Takes a lead's session (a worker's fork that ran the first test of a call): its mutant
    /// runs inside k-rust's promise, and its mutant load where every run kept from it is
    /// (kink-campaign `BaselineSession::adopt_mutant_runs`). Returns how many runs were taken.
    fn adopt_lead(&self, session: kink_campaign::BaselineSession<'a>) -> usize {
        #[cfg(test)]
        let session = {
            let mut session = session;
            if crate::results::STACK_STOPPED_LOADS.with(std::cell::Cell::get) {
                session.drop_mutant_loads();
            }
            session
        };
        self.runner
            .adopt_mutant_runs(session, &mutant_run_inside_promise)
    }

    /// Takes a rest job's session made ahead ([`super::ahead::Rest`]): its run where it is inside
    /// k-rust's promise, as [`Self::adopt_lead`] takes a lead's; whether a run was taken.
    fn adopt_rest(&self, session: kink_campaign::BaselineSession<'a>, _late: bool) -> bool {
        let taken = self.adopt_lead(session);
        if let Some(admission) = &self.jobs {
            admission.note_adopted(taken);
        }
        #[cfg(test)]
        crate::results::ADOPTED_REST_RUNS.with(|runs| {
            let (all, late) = runs.get();
            runs.set((all + taken, late + if _late { taken } else { 0 }));
        });
        taken > 0
    }

    /// The mutant runs of the call over `order` (its tests `tests`, under the search's call
    /// options and the stop sets `stops`) made on worker threads, admitted by `admission`, each worker's taken into the command's session
    /// where it is inside k-rust's promise ([`mutant_run_inside_promise`]), for the call to take
    /// in place of making them (kink-campaign `BaselineSession::adopt_mutant_runs`).
    ///
    /// Each job is a campaign call of the mutant on a worker's runner whose session is a fork of
    /// the command's (kink-campaign `BaselineSession::fork`: the stored baseline runs of the
    /// job's programs, so that no baseline runs again, and no count). The first job, the lead,
    /// is the call over all of `order` that runs only the first test of the call's own order
    /// (the witness order under first-kill, `order` under `--full`), so its plan names that
    /// order; `led` is the reading of the lead made ahead for this call ([`super::ahead::Leads`]),
    /// whose runs were already taken, in place of it: it ran the first tests of that order, as
    /// many as it drew or fewer. Once the lead has run, the rest of the order past the tests it
    /// ran is queued, one program per job, less what `ahead` says was made ahead or is in flight
    /// there, and under first-kill less what comes after a kill made ahead (each such program's
    /// run is the run its job here would make, under the same key),
    /// unless the mutant was refused before any test ran (every job would be refused alike) or,
    /// under first-kill, a test the lead ran killed: then the call runs no other test. Under
    /// first-kill a job whose program comes after a kill a job found, in the call's order, is not
    /// made, and one in flight then is stopped ("Cancelling past a kill" below); whatever ran
    /// there is never taken by the call, which stops at its first kill.
    ///
    /// Nothing here writes a record, a row, a statistic or a progress line, and the command's
    /// session gains only the mutant runs, never a baseline run or a count, so the call that
    /// follows is the serial call: every run it takes is the run it would make.
    ///
    /// Cancelling past a kill. Under first-kill, once a job finds a kill at a place of the call's
    /// order, every job of the call placed strictly after it and still in flight is stopped
    /// (kink-native `CancelHandle`, kink-campaign `BaselineSession::with_cancel`): the pool's own,
    /// and the rest jobs made ahead that were in flight at the turn ([`Late`]), whose handles the
    /// turn took with them. The rest jobs made ahead stop one another the same way while they run
    /// ([`super::ahead::Leads`]). A place at or before the kill is never stopped: it may kill
    /// too, and be the call's first. Under `--full` no kill is read, so nothing is stopped. A job
    /// stopped gives nothing: its call gives `None` ([`worker_call`]), its session is dropped
    /// unread, and a session whose handle was cancelled is never adopted (kink-campaign
    /// `BaselineSession::adopt_mutant_runs`), so no run it made, cancelled or complete, reaches
    /// the command's session, and through it no record, row, store or count.
    ///
    /// Why that costs work, never a row. The call itself is the calling thread's
    /// `call_ordered`, which takes a stored run only where one of its own key was adopted, and
    /// makes every other run of its order live, at its turn, as the serial call does. A kill
    /// read by a worker need not hold there: its run is adopted only inside k-rust's promise
    /// ([`mutant_run_inside_promise`]), so a kill whose run was outside it (a stack stop, a
    /// judgement left unjudged) is made again by the call, which may then find no kill at that
    /// place. The call then goes on past it, and each program a job was stopped for has no run
    /// adopted under its key, so the call makes it itself, live. Stopping a job only withdraws
    /// a run the call would otherwise take, never adds one, and a run withdrawn is made again
    /// where it is needed; which jobs were stopped, and when, changes no verdict, killer,
    /// record, document or lock.
    #[allow(clippy::too_many_arguments)]
    fn run_ahead(
        &self,
        admission: &crate::jobs::Admission,
        generation: &CandidateGeneration<'_>,
        order: &[usize],
        tests: &[TestCase],
        stops: &BTreeMap<String, BTreeSet<String>>,
        target: &EditTarget,
        led: Option<CallRead>,
        ahead: &Made,
        late: &[Late<'_>],
    ) {
        let parts = self.worker_parts();
        let candidates = &self.candidates;
        let schedule = self.schedule;
        // One job: the call over `positions` (indices into `order`), on a fresh runner with
        // `session`, running at most `limit` tests, its runs stopped by `cancel` ([`worker_call`]).
        let call = |positions: &[usize],
                    session: kink_campaign::BaselineSession<'a>,
                    limit: Option<usize>,
                    cancel: Option<&CancelHandle>| {
            let job_candidates = positions
                .iter()
                .map(|&p| &candidates[order[p]])
                .collect::<Vec<_>>();
            let job_tests = positions.iter().map(|&p| tests[p].clone()).collect();
            worker_call(
                &parts,
                generation,
                &job_candidates,
                job_tests,
                stops,
                target,
                session,
                limit,
                cancel,
            )
        };
        let ids = self.ids(order);
        // The lead made ahead for this call, its run already adopted ([`super::ahead::Leads`]), or made now.
        // A later slice of a full row ([`Search::full_slices`]) needs none: the mutant already
        // ran unrefused in an earlier slice, and a full call's order is `order`, so every program
        // is queued at once.
        let read = match led {
            Some(read) => read,
            // So does a later slice of a first-kill call ([`Search::kill_slices`]): its programs
            // are a run of consecutive places of the call's order, witnesses first, so its
            // witness order is the order it is given.
            None if self.mutant_ran => CallRead {
                order: ids.iter().map(|id| (*id).to_owned()).collect(),
                refused: false,
                killed: false,
                ran: 0,
            },
            // A call's own lead runs one test: nothing else of the call starts until it has run,
            // so the rest is spread over the pool as soon as the call's order is known.
            None => {
                let all = (0..order.len()).collect::<Vec<_>>();
                // The mutant's load its admission made, and the preparation an earlier call of it
                // kept, if any, so that the lead builds its runtime from one as the rest jobs do,
                // instead of preparing the mutant again.
                let lead_session = self
                    .runner
                    .fork_session(&ids)
                    .with_shared_mutant_loads(self.runner.shared_mutant_loads());
                let lead = crate::jobs::run_admitted(admission, vec![lead_session], &|session| {
                    call(&all, session, Some(1), None)
                })
                .pop()
                .flatten();
                // For the slice's heartbeat alone ([`program_finished`]).
                program_finished();
                let Some((read, session)) = lead else {
                    return;
                };
                self.adopt_lead(session);
                let Some(read) = read else {
                    return;
                };
                read
            }
        };
        if read.refused || (read.killed && schedule == ScheduleMode::FirstKill) {
            return;
        }
        // The rest of the call's order, each at its place in the lead's order and by position in
        // `order`: the lead's programs left out, and those made ahead or in flight there.
        // Under a limit ([`Search::kill_slices`]) only the places the call runs are queued.
        let limit = self.call_limit.unwrap_or(usize::MAX);
        let rest = read
            .order
            .iter()
            .enumerate()
            .take(limit)
            .skip(read.ran)
            .filter(|(_, id)| !ahead.made.contains(*id) && !ahead.late.contains(*id))
            .filter_map(|(place, id)| Some((place, ids.iter().position(|known| known == id)?)))
            .collect::<Vec<_>>();
        // The earliest place a job killed at (first-kill only), from a kill made ahead on.
        let earliest = std::sync::atomic::AtomicUsize::new(ahead.kill.unwrap_or(usize::MAX));
        let shared_loads = self.runner.shared_mutant_loads();
        let queued = rest
            .iter()
            .filter(|&&(place, _)| ahead.kill.is_none_or(|kill| place <= kill))
            .map(|&(place, p)| {
                let session = self
                    .runner
                    .fork_session(&[ids[p]])
                    .with_shared_mutant_loads(shared_loads.clone());
                (place, p, CancelHandle::new(), session)
            })
            .collect::<Vec<_>>();
        // Every job of the call in flight that a kill before it stops ("Cancelling past a
        // kill"): the pool's, and the rest jobs ahead in flight at the turn.
        let cancels = queued
            .iter()
            .map(|(place, _, cancel, _)| (*place, cancel.clone()))
            .chain(late.iter().map(|late| (late.place, late.cancel.clone())))
            .collect::<Vec<_>>();
        let answers =
            crate::jobs::run_admitted(admission, queued, &|(place, p, cancel, session)| {
                if earliest.load(std::sync::atomic::Ordering::SeqCst) < place {
                    return None;
                }
                let answer = call(&[p], session, None, Some(&cancel));
                // Stopped in flight past a kill: it gives nothing, and its slot is free.
                if cancel.is_cancelled() {
                    admission.note_cancelled();
                    return None;
                }
                // For the slice's heartbeat alone ([`program_finished`]).
                program_finished();
                if schedule == ScheduleMode::FirstKill
                    && let Some((Some(CallRead { killed: true, .. }), _)) = &answer
                {
                    let kill = earliest
                        .fetch_min(place, std::sync::atomic::Ordering::SeqCst)
                        .min(place);
                    for (_, past) in cancels.iter().filter(|(at, _)| *at > kill) {
                        past.cancel();
                    }
                }
                answer
            });
        for (_, session) in answers.into_iter().flatten() {
            self.runner
                .adopt_mutant_runs(session, &mutant_run_inside_promise);
        }
    }
}

/// The programs whose mutant run a live call's pool finished (`run --jobs`), counted over the
/// process for the running slice's heartbeat (`progress::with_heartbeat`), which says how many
/// of its programs finished, so a slow slice is told from a stopped one. Nothing else reads it,
/// and it decides nothing.
static FINISHED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A program of the live call's pool finished its mutant run ([`FINISHED`]).
fn program_finished() {
    FINISHED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// How many programs the live calls' pools finished so far ([`FINISHED`]).
pub(super) fn programs_finished() -> usize {
    FINISHED.load(std::sync::atomic::Ordering::Relaxed)
}

/// A `killed` record's owed ticket (`OutcomeRecord::owed`): the mutant's ticket on a program that
/// owes a value where the pair's notes `notes` record one (a8's ruling Q30,
/// `crate::report::owed_ticket`); null on any other record.
pub(super) fn owed_of(outcome: CachedOutcome, notes: Option<&kink_campaign::RunNotes>) -> Value {
    match (outcome, notes) {
        (CachedOutcome::Killed, Some(notes)) => {
            crate::report::owed_ticket(&notes.across).unwrap_or(Value::Null)
        }
        _ => Value::Null,
    }
}

/// Pure assembly core of [`Search::assemble_with_pruned`].
pub(super) fn assemble_plan_report(
    cached: &[(String, TestRun)],
    pruned: &[String],
    live: Option<(&[String], &MutantPlan)>,
    slot_count: usize,
    schedule: ScheduleMode,
) -> Result<MutantReport, CampaignFailure> {
    let infra = matches!(
        live,
        Some((_, plan)) if plan.mutant_failure == Some(MutantScopeFailure::Infrastructure)
    );
    let any_failure = matches!(live, Some((_, plan)) if plan.mutant_failure.is_some());
    let cached = if infra { &[][..] } else { cached };
    let pruned = if any_failure { &[][..] } else { pruned };
    let mut tests = cached
        .iter()
        .map(|(id, run)| TestPlan {
            test_id: id.clone(),
            run: run.clone(),
        })
        .collect::<Vec<_>>();
    let mut ids = cached.iter().map(|(id, _)| id.clone()).collect::<Vec<_>>();
    for id in pruned {
        tests.push(TestPlan {
            test_id: id.clone(),
            run: TestRun::Compared(vec![OracleOutcome::Agree; slot_count]),
        });
        ids.push(id.clone());
    }
    let (mutant_failure, mutant_id, claims, inconsistent_pairs) = match live {
        Some((order, plan)) => {
            tests.extend(plan.tests.iter().cloned());
            ids.extend(order.iter().cloned());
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
            // Under `[observe]` the observation slot follows the end slots, and under `[run]
            // determinacy` the determinacy slot every other.
            slot_count,
        })
        .collect::<Vec<_>>();
    derive_mutant_report(&plan, &manifest, schedule)
}
