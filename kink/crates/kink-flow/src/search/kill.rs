//! The kill search of a mutation, `--full` and `--verify`.

use super::*;

impl Search<'_, '_> {
    /// The facts of `resolved` that a row reads before any call ([`Facts`]; re-pin L1-4): what
    /// the resolution memo stores.
    pub(super) fn facts(
        &self,
        resolved: &ResolvedMutation,
        generation: &CandidateGeneration<'_>,
    ) -> Facts {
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
    pub(super) fn decided(&self, mutation: &Mutation, facts: &Facts) -> bool {
        if self.mode != RunMode::Search {
            return false;
        }
        // An unkillable mutation is decided by its edit alone (kink27 R5-WEAKENING).
        if !facts.weakening.is_null() {
            return true;
        }
        let order = self.program_order();
        if (!order.is_empty() || self.waived_alone(&order)) && self.gated() {
            return true;
        }
        let (records, stored) = self.valid_records(facts.identity, &order, &mut Map::new());
        let target = EditTarget::of(&self.targets, &facts.rules);
        let decision = self.tier1(&mutation.id, &order, &records, stored.as_ref(), &target);
        // A decision of no kill leaves the waived phase to run live where the stores do not
        // decide every waived program ([`Search::waived_kill`]).
        decision.decides() && !self.needs_waived(&decision, facts.identity)
    }

    /// The row of a mutation whose facts the resolution memo holds, when tier 1 decides it with
    /// no call ([`Search::decided`]): the row [`Search::search_one`] gives the live resolution
    /// of the same inputs, built from the same facts by the same code. `None` when tier 1 does
    /// not decide it; the caller then resolves the mutation live.
    pub(super) fn search_memo(
        &mut self,
        mutation: &Mutation,
        facts: &Facts,
    ) -> Option<(Value, bool)> {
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
        // Every row settles its pruned records before it returns ([`Search::settle_pruned`]).
        debug_assert!(self.pending_pruned.is_empty(), "a row left pruned records unsettled");
        self.pending_pruned.clear();
        let mut searched = self.search_facts(mutation, row, facts, None);
        match &mut searched {
            Some((row, _)) => self.settle_pruned(mutation, row),
            None => self.pending_pruned.clear(),
        }
        searched
    }

    /// The kill search for one mutation from the facts of its resolution: steps 2 to 7 of the
    /// module docs. `generation` is the live resolution's, or `None` for the facts of the
    /// resolution memo; then the search stops with `None`, before it counts or writes anything,
    /// if tier 1 does not decide after all (another command wrote the tier-1 store since
    /// [`Search::decided`] read it), and the caller resolves the mutation live.
    pub(super) fn search_facts(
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
        // A row the waived phase alone decides is no exception: the phase reads ends too.
        let waived_alone = self.waived_alone(&order);
        if (!order.is_empty() || waived_alone) && self.gated() {
            // The fold of the failure needs a nonempty manifest: an empty O's is the waived
            // programs the phase would have run.
            let over = if waived_alone {
                self.waived_order()
            } else {
                order.clone()
            };
            return Some((self.baseline_findings_row(row, &over), false));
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
        let target = EditTarget::of(&self.targets, &facts.rules);
        let decision = self.tier1(&mutation.id, &order, &records, stored.as_ref(), &target);
        // A memo's facts carry no generation (re-pin L1-4): they are used only when tier 1
        // decides with no call. Otherwise the search stops here, on the records it decides from,
        // before anything is counted or written (re-pin L1-4 fix 1, review D6), and the caller
        // resolves the mutation live.
        if generation.is_none() && (!decision.decides() || self.needs_waived(&decision, identity)) {
            return None;
        }
        if waived_alone {
            // No program of an empty O witnesses any edit; the waived phase decides the row
            // ([`Search::search_full`], the one schedule a selection runs).
            debug_assert!(self.schedule == ScheduleMode::Full && self.mode == RunMode::Search);
            row.insert("witnesses".into(), json!([]));
        } else if order.is_empty() {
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
                &target,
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
                    .map(|w| self.search_order(&order, w, &target))
                    .as_deref(),
                identity,
                &records,
                match decision {
                    Tier1::Decided { killer, .. } => killer,
                    _ => None,
                },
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
                &target,
            ));
        }

        // The search order C from the outcome file's compiled edit, until a live call gives its
        // own; every call of one mutation compiles the same mutant. The cached entries are listed
        // in it, the order a live call would run them in.
        let mut search_order = stored
            .as_ref()
            .map(|w| self.search_order(&order, w, &target));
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
                let mut executed = read
                    .iter()
                    .map(|(c, record)| self.cached_entry(*c, record))
                    .collect::<Vec<_>>();
                let mut opens = cached_opens(&read, |c| self.candidates[c].id);
                // No cached kill: the waived phase, from the stores where they decide it, else
                // live ([`Search::waived_kill`]).
                let waived = if killer.is_none() && self.waived_phase() {
                    match self.waived_kill(generation, identity) {
                        Ok(phase) => Some(phase),
                        Err(error) => {
                            return Some(self.corpus_error(row, error, &Calls::new(), executed));
                        }
                    }
                } else {
                    None
                };
                let folded = waived.as_ref().filter(|phase| phase.folds());
                let report = self
                    .assemble(&read, folded.map(|phase| (&phase.kept[..], &phase.plan)))
                    .expect("cached outcomes of executed tests form a valid plan");
                let killer = killer.or_else(|| {
                    report
                        .killing_test_ids
                        .first()
                        .and_then(|id| self.position(id))
                });
                debug_assert_eq!(report.status == MutantStatus::Killed, killer.is_some());
                let source = killer.map(|c| {
                    let cached = waived
                        .as_ref()
                        .is_none_or(|phase| phase.cached.iter().any(|(r, _)| *r == c));
                    if c < self.waived_from || cached {
                        SOURCE_OUTCOME_CACHE
                    } else {
                        SOURCE_SEARCH
                    }
                });
                let mut calls = Calls::new();
                if waived.as_ref().is_none_or(|phase| phase.call.is_none()) {
                    self.stats.mutations_from_cache += 1;
                }
                if let Some(phase) = &waived {
                    self.waived_row(
                        identity,
                        mutation,
                        &mut row,
                        phase,
                        killer,
                        &mut calls,
                        &mut executed,
                        &mut opens,
                    );
                }
                self.stats.programs_from_cache += read.len();
                let reason = open_reason(&report, &opens);
                let killer = killer.map(|c| self.candidates[c].id.to_owned());
                let calls = self.calls(&calls);
                let mut value =
                    verdict_row(row, &report, None, killer, reason, source, calls, executed);
                let judged = read
                    .iter()
                    .map(|(c, record)| (*c, Executed::of_record(record)))
                    .collect::<Vec<_>>();
                let error = self.project_row(
                    &mut value,
                    mutation,
                    generation,
                    &ProjectionInput {
                        order: &order,
                        search: search_order.clone(),
                        target: &target,
                        identity,
                        records: &records,
                        executed: &judged,
                        scope_failure: None,
                        waived: waived.as_ref(),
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
        let mut admitted_claims: Option<Withdrawal> = None;
        let mut pruned_set = BTreeSet::<usize>::new();
        let mut pruned_list = Vec::<usize>::new();
        let mut pruned_preferred = Vec::<usize>::new();
        // The admission is pruning's alone: `--prune off` makes none, and the live call admits
        // the mutant as it always has.
        if self.prune && self.starts.is_empty() && !self.in_grammar {
            match self.admit_mutant(generation) {
                Err(error) => return Some(self.corpus_error(row, error, &calls, executed)),
                Ok(kink_campaign::AdmittedMutant::Refused(_)) => {
                    // Refused at admission: leave unpruned so the live call reports the
                    // canonical mutant-scope failure, diagnostics, calls, and projections.
                }
                Ok(kink_campaign::AdmittedMutant::Admitted {
                    claims,
                    ground_witness,
                    prune_plan,
                    ..
                }) => {
                    admitted_claims = Some(claims);
                    if let Ok(authors) = self.spec.validator.baseline_rule_authors() {
                        let w = EditWitness::of(&ground_witness, &authors);
                        self.insert_witnesses(&mut row, &order, &w);
                        if search_order.is_none() {
                            search_order = Some(self.search_order(&order, &w, &target));
                        }
                        witness = Some(w);
                    }
                    if self.prune && prune_plan.is_eligible() {
                        for &c in &order {
                            if !known(c) && self.candidates[c].pruned_by(&prune_plan) {
                                pruned_set.insert(c);
                                pruned_list.push(c);
                            }
                        }
                        self.write_pruned(
                            identity,
                            mutation,
                            &mut row,
                            &pruned_list,
                            witness.as_ref(),
                        );
                    }
                }
            }
        }
        // The programs whose records and ends records the canonical call's slices wrote as each
        // finished ([`Search::kill_slices`]), by record key.
        let mut sliced = BTreeSet::<String>::new();
        let mut source = SOURCE_SEARCH;
        // The killer the row names, once a call or the records give it (its status decides
        // whether it is one).
        let mut killer = None;
        // Programs already executed live in Tier 2 (preferred killers) that did not kill: kept
        // out of the canonical call's `live_order` so they are never run twice, and folded into
        // Step 5 alongside any subsequent canonical call.
        let mut tried_live = BTreeSet::<usize>::new();
        // Tier 2: each preferred killer (`--try` hint first, then lock's recorded killer) that
        // is a program of O with no valid record, alone in order, stopping at the first kill
        // (live or already cached in `cached_kills`) or mutant-scope failure.
        for (k, preferred_source) in self.preferred_candidates(&mutation.id) {
            if cached_kills.contains(&k) {
                killer = Some(k);
                source = SOURCE_OUTCOME_CACHE;
                break;
            }
            if known(k) || tried_live.contains(&k) {
                continue;
            }
            if pruned_set.contains(&k) {
                // Proven to agree without executing: record so `record_fields` reports
                // `"no-longer-kills"` rather than `"not-run"`, and remember it so `judged`
                // keeps `row["executed"]` and `projections` in sync even if a later program kills.
                pruned_preferred.push(k);
                executed.push(entries::pruned_entry(
                    self.candidates[k].id,
                    &self.slot_names(),
                ));
                continue;
            }
            // The preferred killer alone: no slice, but a heartbeat while it runs.
            let beat = self.progress.slice_started(0, 1, 1);
            let alone = progress::with_heartbeat(beat, calls::programs_finished, || {
                self.call(generation, &[k], &target)
            });
            match alone {
                (wall_ms, Err(error)) => {
                    calls.push((vec![k], json!("error"), wall_ms));
                    return Some(self.corpus_error(row, error, &calls, executed));
                }
                (wall_ms, Ok(live)) => {
                    let status = live.mutant.report.status;
                    let mutant_failed = live.mutant.plan.mutant_failure.is_some();
                    tried_live.insert(k);
                    calls.push((vec![k], json!(status_name(status)), wall_ms));
                    self.set_witnesses(&mut row, &order, &live, &mut witness);
                    if search_order.is_none() {
                        search_order = live
                            .witness
                            .as_ref()
                            .map(|w| self.search_order(&order, w, &target));
                    }
                    executed.extend(executed_entries(
                        &live,
                        self.runner.end_reader(),
                        &self.slot_names(),
                        self.manifest.budget,
                        first_killer(&live),
                    ));
                    if status == MutantStatus::Killed {
                        source = preferred_source;
                        killer = Some(k);
                    }
                    let causes = entry_causes(
                        &live,
                        self.runner.end_reader(),
                        &self.slot_names(),
                        self.manifest.budget,
                    );
                    let open = entry_opens(&live);
                    opens.extend(open.clone());
                    differences.extend(live.differences);
                    runs.push((vec![k], live.mutant, causes, open));
                    if status == MutantStatus::Killed || mutant_failed {
                        break;
                    }
                }
            }
        }
        if killer.is_none()
            && runs
                .last()
                .is_none_or(|(_, run, ..)| run.plan.mutant_failure.is_none())
        {
            // The canonical call: every program of O with no valid record (and not already
            // executed live in Tier 2), cut before the first cached kill in C when C is known (a
            // saving only: the killer is the earlier in C of the call's first kill and that cached
            // kill).
            let first_cached = search_order
                .as_ref()
                .and_then(|c| c.iter().position(|p| cached_kills.contains(p)));
            let live_order = order
                .iter()
                .copied()
                .filter(|c| !known(*c) && !pruned_set.contains(c) && !tried_live.contains(c))
                .filter(|c| match (&search_order, first_cached) {
                    (Some(search), Some(cut)) => search[..cut].contains(c),
                    _ => true,
                })
                .collect::<Vec<_>>();
            if live_order.is_empty() {
                self.consume_lead_without_call();
                // Every non-pruned program before the first cached kill in C is cached: it is the
                // killer (if any).
                killer = search_order
                    .as_ref()
                    .zip(first_cached)
                    .map(|(search, cut)| search[cut]);
            } else {
                // The call runs in slices, each caching its outcomes once done
                // ([`Search::kill_slices`]); the slices fold into this one call.
                match self.kill_slices(
                    generation,
                    &live_order,
                    identity,
                    mutation,
                    &mut row,
                    &order,
                    &target,
                    &mut witness,
                    &mut sliced,
                ) {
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
                            search_order = live
                                .witness
                                .as_ref()
                                .map(|w| self.search_order(&order, w, &target));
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
                            &self.slot_names(),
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
                            &self.slot_names(),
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
        // Step 5: the status of the assembled plan. Since Tier 2's non-killing programs are
        // excluded from the canonical call's `live_order`, merge all live runs (when the last run
        // did not hit a mutant-scope failure) so every live test outcome (including Tier 2
        // timeouts, unknowns, or errors) enters the folded report.
        let last_failure = runs.last().and_then(|(_, run, ..)| run.plan.mutant_failure);
        let merged_live: Option<(Vec<usize>, MutantPlan)> = match runs.last() {
            None => None,
            Some((last_order, last, ..)) if last_failure.is_some() || runs.len() == 1 => {
                Some((last_order.clone(), last.plan.clone()))
            }
            Some((_, last, ..)) => {
                let mut plan = last.plan.clone();
                plan.tests = runs
                    .iter()
                    .flat_map(|(_, run, ..)| run.plan.tests.iter().cloned())
                    .collect();
                plan.inconsistent_pairs = runs
                    .iter()
                    .flat_map(|(_, run, ..)| run.plan.inconsistent_pairs.iter().cloned())
                    .collect();
                let combined_order = runs
                    .iter()
                    .flat_map(|(run_order, ..)| run_order.iter().copied())
                    .collect::<Vec<_>>();
                Some((combined_order, plan))
            }
        };
        let report = match self.assemble_with_pruned(
            &agree,
            &pruned_list,
            merged_live
                .as_ref()
                .map(|(live_order, plan)| (live_order.as_slice(), plan)),
        ) {
            Ok(report) => report,
            Err(failure) => {
                let live_order = merged_live.as_ref().map_or(&[][..], |(o, _)| o.as_slice());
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
                        self.ids(live_order),
                        self.spelling.command(Verb::Run)
                    ),
                };
                return Some(self.corpus_error(row, error, &calls, executed));
            }
        };
        // The waived phase, once no counting program killed a mutant that ran
        // ([`Search::waived_kill`]): the fold is the counting programs' plan then the waived
        // programs' tests whose difference the ruling refutes too.
        let counting_killed = report.status == MutantStatus::Killed;
        let waived = if self.waived_phase() && last_failure.is_none() && !counting_killed {
            match self.waived_kill(Some(generation), identity) {
                Ok(phase) => Some(phase),
                Err(error) => return Some(self.corpus_error(row, error, &calls, executed)),
            }
        } else {
            None
        };
        let report = match waived.as_ref().filter(|phase| phase.folds()) {
            Some(phase) => match merged_live.as_ref() {
                Some((live_order, live_plan)) => {
                    let mut plan = live_plan.clone();
                    plan.tests.extend(phase.plan.tests.iter().cloned());
                    let order = live_order
                        .iter()
                        .chain(&phase.kept)
                        .copied()
                        .collect::<Vec<_>>();
                    self.assemble_with_pruned(&agree, &pruned_list, Some((&order, &plan)))
                        .expect("a live plan and the waived phase's tests form one plan")
                }
                None => self
                    .assemble_with_pruned(&agree, &pruned_list, Some((&phase.kept, &phase.plan)))
                    .expect("pruned agreements and the waived phase's tests form one plan"),
            },
            None => report,
        };
        if killer.is_none() && report.status == MutantStatus::Killed {
            killer = report
                .killing_test_ids
                .first()
                .and_then(|id| self.position(id));
        }
        if let Some(phase) = &waived {
            self.waived_row(
                identity,
                mutation,
                &mut row,
                phase,
                killer,
                &mut calls,
                &mut executed,
                &mut opens,
            );
        }
        if last_failure == Some(MutantScopeFailure::Infrastructure) && !agree.is_empty() {
            // `assemble` left the cached records out of the plan (flow F-16): they leave the
            // row and the counts too, so the row is the cold call's.
            self.stats.programs_from_cache -= agree.len();
            executed.retain(|entry| entry["cached"] != true);
        }
        if last_failure.is_some() {
            executed.retain(|entry| entry["pruned"] != true);
        } else if !counting_killed && !pruned_list.is_empty() {
            let slots = self.slot_names();
            for &c in &pruned_list {
                let id = self.candidates[c].id;
                if !executed.iter().any(|entry| entry["program"] == id) {
                    executed.push(entries::pruned_entry(id, &slots));
                }
            }
        }
        if let Some((_, last, ..)) = runs.last() {
            if let Some(detail) = infrastructure_detail(last) {
                row.insert("detail".into(), json!(detail));
            }
            verdict_claims(&mut row, &last.plan.claims, |claims| {
                claims_value(self.spec.validator.baseline(), claims)
            });
        } else if let Some(claims) = &admitted_claims {
            verdict_claims(&mut row, claims, |claims| {
                claims_value(self.spec.validator.baseline(), claims)
            });
        }
        let reason = last_failure
            .map(|failure| kebab(&format!("{failure:?}")))
            .or_else(|| {
                exclusion_reason(
                    &report,
                    runs.iter()
                        .map(|(_, run, ..)| run)
                        .chain(waived.as_ref().and_then(super::waived::WaivedPhase::mutant)),
                )
            })
            .or_else(|| open_reason(&report, &opens));
        // Step 7: the records of the live calls. A program both calls ran has one record, the
        // second call's (the store keeps the last of equal program digests and counts each
        // program once). The canonical call's slices wrote theirs as each finished
        // ([`Search::kill_slices`]), so only the recorded killer's call's records of the
        // programs no slice ran are written here, as the one write over both calls leaves them.
        let records = runs
            .iter()
            .flat_map(|(_, run, causes, opens)| self.live_records(run, &differences, causes, opens))
            .filter(|(program, _)| !sliced.contains(program))
            .collect::<Vec<_>>();
        // A program both calls ran has one ends record, the second call's.
        let ends = runs
            .iter()
            .flat_map(|(_, run, ..)| self.live_ends(run))
            .filter(|(program, _)| !sliced.contains(program))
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
        // The programs the status read: the valid records and pruned agreements (unless the live
        // call's infrastructure failure left them out of the plan), then each call's tests, a
        // later call's replacing an earlier's.
        let mut judged = if last_failure == Some(MutantScopeFailure::Infrastructure) {
            Vec::new()
        } else {
            let mut items = agree
                .iter()
                .map(|(c, record)| (*c, Executed::of_record(record)))
                .collect::<Vec<_>>();
            if last_failure.is_none() {
                if !counting_killed {
                    items.extend(pruned_list.iter().map(|&c| (c, Executed::Pruned)));
                } else {
                    items.extend(pruned_preferred.iter().map(|&c| (c, Executed::Pruned)));
                }
            }
            items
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
                target: &target,
                identity,
                records: &[],
                executed: &judged,
                scope_failure: last_failure,
                waived: waived.as_ref(),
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
        target: &EditTarget,
    ) -> (Value, bool) {
        let uncached = order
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
        let mut admitted_claims: Option<Withdrawal> = None;
        let mut pruned_list = Vec::<usize>::new();
        let live_order = if self.prune
            && !uncached.is_empty()
            && self.starts.is_empty()
            && !self.in_grammar
            && let Some(generation) = generation
        {
            match self.admit_mutant(generation) {
                Err(error) => return self.corpus_error(row, error, &calls, entries(executed)),
                Ok(kink_campaign::AdmittedMutant::Refused(_)) => {
                    // Refused at admission: leave unpruned so the live call reports the
                    // canonical mutant-scope failure, diagnostics, calls, and projections.
                    uncached
                }
                Ok(kink_campaign::AdmittedMutant::Admitted {
                    claims,
                    ground_witness,
                    prune_plan,
                    ..
                }) => {
                    admitted_claims = Some(claims);
                    if let Ok(authors) = self.spec.validator.baseline_rule_authors() {
                        let w = EditWitness::of(&ground_witness, &authors);
                        self.insert_witnesses(&mut row, order, &w);
                        witness = Some(w);
                    }
                    if self.prune && prune_plan.is_eligible() {
                        let slots = self.slot_names();
                        let mut active = Vec::with_capacity(uncached.len());
                        for c in uncached {
                            if self.candidates[c].pruned_by(&prune_plan) {
                                pruned_list.push(c);
                                executed.push((c, entries::pruned_entry(self.candidates[c].id, &slots)));
                            } else {
                                active.push(c);
                            }
                        }
                        self.write_pruned(
                            facts.identity,
                            mutation,
                            &mut row,
                            &pruned_list,
                            witness.as_ref(),
                        );
                        active
                    } else {
                        uncached
                    }
                }
            }
        } else {
            uncached
        };
        let live = if live_order.is_empty() {
            if pruned_list.is_empty() {
                self.stats.mutations_from_cache += 1;
            } else {
                self.consume_lead_without_call();
            }
            None
        } else {
            // A memo's facts never reach here: tier 1 decides them ([`Search::search_facts`]).
            let generation = generation
                .expect("a memo's facts are searched only when tier 1 decides, with L empty");
            // L runs as consecutive slices ([`Search::full_slices`]), each one campaign call,
            // and each slice's records are written as soon as its call and drift check are done
            // (README 7.5.3 step 7, "When records are written"). A record is a function of its
            // key alone: the key names the program, its baseline run digest and every input of
            // the mutant's run of it, and wherever tier 1 is on a program's outcome does not
            // depend on which programs ran before it in the call (module documentation, step 2),
            // so a slice gives each of its cells the record the call over all of L gives it, as a
            // selection of programs does. A slice's record is final once written: its drift
            // check compared exactly the baseline run digest the key names, its call carried no
            // mutant-scope failure (`live_records` writes none under one), and under `--full`
            // no later call of the mutation runs that program again. What a later slice finds (a
            // drift, an observation capture it cannot re-derive, a mutant-scope failure) is a
            // fact of that slice's programs or of its own load and leaves those records true.
            // The slices fold into the row's one call ([`merge_slice`]), so the row, the
            // document and the lock do not depend on where L was cut.
            let mut merged: Option<LiveCall> = None;
            let mut folded = 0;
            let mut wall_total = 0;
            let slices = self.full_slices(&live_order);
            let count = slices.len();
            let mut done = 0;
            for (index, slice) in slices.into_iter().enumerate() {
                // A slice after the first: the mutant already ran unrefused in this row, so the
                // pool queues every program at once with no lead ([`Search::run_ahead`]).
                self.mutant_ran = index > 0;
                let beat = self
                    .progress
                    .slice_started(done, live_order.len(), slice.len());
                let (wall_ms, result) =
                    progress::with_heartbeat(beat, calls::programs_finished, || {
                        self.call(generation, &slice, target)
                    });
                self.mutant_ran = false;
                wall_total += wall_ms;
                let live = match result {
                    Ok(live) => live,
                    Err(error) => {
                        calls.push((live_order.clone(), json!("error"), wall_total));
                        return self.corpus_error(row, error, &calls, entries(executed));
                    }
                };
                self.set_witnesses(&mut row, order, &live, &mut witness);
                if live.mutant.plan.mutant_failure.is_some() {
                    // A mutant-scope failure dominates every test, as it does in one call over
                    // L: the row is this call's alone, over every program of L, and no further
                    // slice runs. Earlier slices' records stay: each was made by an unrefused
                    // load of the same mutant and is a function of its own key.
                    let mut live = live;
                    if live.mutant.plan.tests.is_empty() {
                        live.order.clone_from(&live_order);
                    }
                    merged = Some(live);
                    break;
                }
                verdict_claims(&mut row, &live.mutant.plan.claims, |claims| {
                    claims_value(self.spec.validator.baseline(), claims)
                });
                let causes = entry_causes(
                    &live,
                    self.runner.end_reader(),
                    &self.slot_names(),
                    self.manifest.budget,
                );
                let open = entry_opens(&live);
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
                #[cfg(test)]
                crate::results::FULL_SLICE_WRITES.with(|writes| {
                    writes.borrow_mut().push(records.len());
                    // A test's stop of the command mid-mutation, as a kill would stop it.
                    if crate::results::STOP_AFTER_SLICES.with(std::cell::Cell::get)
                        == Some(writes.borrow().len())
                    {
                        panic!("{}", crate::results::STOPPED);
                    }
                });
                done += slice.len();
                self.progress.chains(&live.recording);
                self.progress.slice_done(
                    index + 1,
                    count,
                    done,
                    live_order.len(),
                    slice.len(),
                    index + 1 == count,
                    false,
                );
                folded += 1;
                merged = Some(match merged {
                    None => live,
                    Some(earlier) => merge_slice(earlier, live),
                });
            }
            let mut live = merged.expect("L is not empty, so it has a slice");
            // The merged call's report is kink-campaign's fold over its plan, as one call's is.
            match (folded > 1)
                .then(|| self.assemble(&[], Some((&live.order, &live.mutant.plan))))
                .transpose()
            {
                Ok(report) => {
                    if let Some(report) = report {
                        live.mutant.report = report;
                    }
                }
                Err(failure) => {
                    calls.push((live_order.clone(), json!("error"), wall_total));
                    let error = CorpusError {
                        reason: "campaign-refused".into(),
                        detail: format!(
                            "the slices of the call over {:?} do not form one plan: {failure}",
                            self.ids(&live_order)
                        ),
                    };
                    return self.corpus_error(row, error, &calls, entries(executed));
                }
            }
            calls.push((
                live.order.clone(),
                json!(status_name(live.mutant.report.status)),
                wall_total,
            ));
            Some(live)
        };
        let report = match &live {
            // The empty O of a row the waived phase alone decides ([`Search::waived_alone`]):
            // the fold over no counting cell, which kills nothing; the phase's kills join below.
            None if order.is_empty() => no_test_report(),
            None => self
                .assemble_with_pruned(&cached, &pruned_list, None)
                .expect("cached and pruned outcomes form a valid plan"),
            Some(live) => match self.assemble_with_pruned(
                &cached,
                &pruned_list,
                Some((&live.order, &live.mutant.plan)),
            ) {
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
                        &self.slot_names(),
                        self.manifest.budget,
                        None,
                    )));
                    return self.corpus_error(row, error, &calls, entries(executed));
                }
            },
        };
        // The waived phase on every full row whose mutant ran (`search::waived`): its kills join
        // the fold after the counting programs' cells, so the status is first-kill's.
        let waived = if self.waived_phase()
            && live
                .as_ref()
                .is_none_or(|live| live.mutant.plan.mutant_failure.is_none())
        {
            match self.waived_kill(generation, facts.identity) {
                Ok(phase) => Some(phase),
                Err(error) => return self.corpus_error(row, error, &calls, entries(executed)),
            }
        } else {
            None
        };
        // With an empty O the waived phase's call is the mutant's only run, so its mutant-scope
        // failure (a refused or equivalent mutant, say) is the row's, as an O call's is: the
        // failure alone, over the call's programs, as a cold call folds it.
        let failed = waived
            .as_ref()
            .filter(|phase| order.is_empty() && phase.plan.mutant_failure.is_some());
        let report = match (failed, waived.as_ref().filter(|phase| phase.folds())) {
            (Some(phase), _) => {
                let (call, ..) = phase
                    .call
                    .as_ref()
                    .expect("only a live call fails in the mutant's scope");
                let plan = MutantPlan {
                    tests: Vec::new(),
                    ..phase.plan.clone()
                };
                self.assemble(&[], Some((call, &plan)))
                    .expect("a mutant-scope failure with no test is a valid plan")
            }
            (None, Some(phase)) => {
                let (order, plan) = match &live {
                    Some(live) => {
                        let mut plan = live.mutant.plan.clone();
                        plan.tests.extend(phase.plan.tests.iter().cloned());
                        (
                            live.order.iter().chain(&phase.kept).copied().collect(),
                            plan,
                        )
                    }
                    None => (phase.kept.clone(), phase.plan.clone()),
                };
                self.assemble_with_pruned(&cached, &pruned_list, Some((&order[..], &plan)))
                    .expect("a full row's plan and the waived phase's kills form one plan")
            }
            (None, None) => report,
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
            } else if live.mutant.plan.mutant_failure.is_some() {
                executed.retain(|(_, entry)| entry["pruned"] != true);
            }
            if let Some(detail) = infrastructure_detail(&live.mutant) {
                row.insert("detail".into(), json!(detail));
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
            // The records were written slice by slice, above.
        } else if let Some(claims) = &admitted_claims {
            verdict_claims(&mut row, claims, |claims| {
                claims_value(self.spec.validator.baseline(), claims)
            });
        }
        if let Some(phase) = failed {
            if let Some(detail) = phase.mutant().and_then(infrastructure_detail) {
                row.insert("detail".into(), json!(detail));
            }
            reason = phase
                .plan
                .mutant_failure
                .map(|failure| kebab(&format!("{failure:?}")));
            verdict_claims(&mut row, &phase.plan.claims, |claims| {
                claims_value(self.spec.validator.baseline(), claims)
            });
        }
        let killed_by = self.killed_by(&report);
        let witness = live
            .as_ref()
            .and_then(|live| live.witness.as_ref())
            .or(witness.as_ref())
            .or(stored);
        // The killer first-kill names: a counting program's by the full rule, else the first
        // waived program that kills, in `FLOW.toml`'s order.
        let killer = self
            .full_killer(
                killed_by.as_deref(),
                &mutation.id,
                witness
                    .map(|w| self.search_order(order, w, target))
                    .as_deref(),
                order,
            )
            .or_else(|| waived.as_ref().and_then(super::waived::WaivedPhase::killer))
            .filter(|_| report.status == MutantStatus::Killed);
        let mut waived_calls = Calls::new();
        if let Some(phase) = &waived {
            let mut listed = Vec::new();
            let mut opened = BTreeMap::new();
            self.waived_row(
                facts.identity,
                mutation,
                &mut row,
                phase,
                killer,
                &mut waived_calls,
                &mut listed,
                &mut opened,
            );
            executed.extend(self.indexed(listed));
            if reason.is_none() {
                reason = phase
                    .mutant()
                    .and_then(|mutant| exclusion_reason(&report, std::iter::once(mutant)));
            }
            // An empty O whose waived programs kill nothing: the selection holds no counting
            // program, and the waived ones it holds were judged (`waiver_fixes`,
            // `waiver_undecided`), so it is not that nothing could be judged
            // ([`NO_SELECTED_PROGRAM`]).
            if order.is_empty() && reason.is_none() && report.status == MutantStatus::Survived {
                reason = Some(NO_SELECTED_COUNTING_PROGRAM.to_owned());
                row.insert(
                    "detail".into(),
                    json!(
                        "no selected program counts towards a kill, and no selected waived \
                         program kills the mutant"
                    ),
                );
            }
        }
        calls.extend(waived_calls);
        let source = killer.map(|killer| {
            let waived_cached = waived
                .as_ref()
                .is_some_and(|phase| phase.cached.iter().any(|(c, _)| *c == killer));
            if waived_cached || cached.iter().any(|(c, _)| *c == killer) {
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
                &self.slot_names(),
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
            Some(live) if live.mutant.plan.mutant_failure.is_some() => cached
                .iter()
                .map(|(c, record)| (*c, Executed::of_record(record)))
                .collect::<Vec<_>>(),
            _ => cached
                .iter()
                .map(|(c, record)| (*c, Executed::of_record(record)))
                .chain(pruned_list.iter().map(|&c| (c, Executed::Pruned)))
                .collect::<Vec<_>>(),
        };
        if let Some(live) = &live {
            judged.extend(self.live_executed(&live.mutant));
        }
        let search = witness.map(|w| self.search_order(order, w, target));
        let error = self.project_row(
            &mut value,
            mutation,
            generation,
            &ProjectionInput {
                order,
                search,
                target,
                identity: facts.identity,
                records: &[],
                executed: &judged,
                // An empty O's waived call is the mutant's only run, so its failure is the row's
                // under every projection too.
                scope_failure: live
                    .as_ref()
                    .and_then(|live| live.mutant.plan.mutant_failure)
                    .or_else(|| failed.and_then(|phase| phase.plan.mutant_failure)),
                waived: waived.as_ref(),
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
    /// killed, the cold call over O), the waived phase where `run` runs it, with every waived
    /// program live (`search::waived`), a one-program call per valid record those calls did not
    /// execute, and the comparison of every valid record (O's and the waived programs') and of
    /// the cached path's status over O with the live ones. The row's status is the cold call's
    /// folded with the waived phase's kills, as `run`'s is. Where a run reads the mutant ends
    /// store (`identity` is the mutation's directory in it: every program in a flow that declares
    /// `[[projection]]`, a waived program in any flow), each valid record's ends record is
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
        target: &EditTarget,
    ) -> (Value, bool) {
        // The records re-proved: O's, then the waived programs' (`search::waived`), which `run`
        // reads too, though outside O.
        let mut audited = records.to_vec();
        if self.waived_phase() {
            let waived = self.waived_order();
            audited.extend(self.valid_records(identity, &waived, &mut Map::new()).0);
        }
        self.stop_override = audited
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
        let verified = self.verify_records(
            row, mutation, generation, order, records, &audited, stored, identity, target,
        );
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
        audited: &[(usize, OutcomeRecord)],
        stored: Option<&EditWitness>,
        identity: Option<Sha256Digest>,
        target: &EditTarget,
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
        // Admit the mutant once before the cold call(s) so `verify_prune_plan` is computed and
        // its prepared load is reused by the subsequent `self.call` without compiling twice.
        let verify_prune_plan = if self.prune && self.starts.is_empty() && !self.in_grammar {
            self.admit_mutant(generation).ok().and_then(|admitted| {
                match admitted {
                    kink_campaign::AdmittedMutant::Admitted { prune_plan, .. }
                        if prune_plan.is_eligible() =>
                    {
                        Some(prune_plan)
                    }
                    _ => None,
                }
            })
        } else {
            None
        };
        // Under first-kill the recorded killer runs alone first, as the search runs it; under
        // `Full` every program runs in the one call anyway.
        let recorded = self
            .recorded_candidate(&mutation.id)
            .filter(|_| self.schedule == ScheduleMode::FirstKill);
        let mut steps = recorded.map(|k| vec![k]).into_iter().collect::<Vec<_>>();
        steps.push(order.to_vec());
        for (step, programs) in steps.into_iter().enumerate() {
            let alone = recorded.is_some() && step == 0;
            let one = match self.call(generation, &programs, target) {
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
                &self.slot_names(),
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
                &self.slot_names(),
                self.manifest.budget,
            );
            let opens = entry_opens(&one);
            self.collect_live(&one.mutant, &causes, &opens, &mut live);
            self.collect_ends(&one.mutant, &mut live_ends);
            let killed = one.mutant.report.status == MutantStatus::Killed;
            cold = Some((one.mutant, opens, one.order));
            if alone && killed {
                source = SOURCE_RECORD;
                break;
            }
        }
        let (cold, mut cold_opens, cold_order) = cold.expect("the cold call ran");
        // The waived phase where `run` runs it (`search::waived`), once the counting programs
        // leave no kill (first-kill) or on every row (`--full`), of a mutant that ran: every
        // waived program live ([`Search::waived_cells`]), judged by the one decision
        // ([`Search::waived_verdict`]); its kills fold after the cold call's plan.
        let waived = if self.waived_phase()
            && cold.plan.mutant_failure.is_none()
            && (self.schedule == ScheduleMode::Full || cold.report.status != MutantStatus::Killed)
        {
            match self.waived_kill(Some(generation), identity) {
                Ok(phase) => Some(phase),
                Err(error) => return self.corpus_error(row, error, &calls, executed),
            }
        } else {
            None
        };
        let report = match waived.as_ref().filter(|phase| phase.folds()) {
            Some(phase) => {
                let mut plan = cold.plan.clone();
                plan.tests.extend(phase.plan.tests.iter().cloned());
                let order = cold_order
                    .iter()
                    .chain(&phase.kept)
                    .copied()
                    .collect::<Vec<_>>();
                self.assemble(&[], Some((&order, &plan)))
                    .expect("a live plan and the waived phase's tests form one plan")
            }
            None => cold.report.clone(),
        };
        // Under `Full` the cold call ran every program of O in corpus order, so its killers are
        // the row's `killed_by`, with the waived programs' kills; under first-kill the call ran
        // in C, so its first killer is the first in C, unless the recorded killer killed alone;
        // either way, with no counting program's kill, the first waived program that kills.
        let killed_by = self.killed_by(&report);
        let killer = match &killed_by {
            Some(killers) => self.full_killer(
                Some(killers),
                &mutation.id,
                witness
                    .as_ref()
                    .map(|w| self.search_order(order, w, target))
                    .as_deref(),
                order,
            ),
            None => report
                .killing_test_ids
                .first()
                .and_then(|id| self.position(id)),
        }
        .or_else(|| waived.as_ref().and_then(super::waived::WaivedPhase::killer))
        .filter(|_| report.status == MutantStatus::Killed);
        if let Some(phase) = &waived {
            if let Some((_, _, call)) = &phase.call {
                let causes = entry_causes(
                    call,
                    self.runner.end_reader(),
                    &self.slot_names(),
                    self.manifest.budget,
                );
                let opens = entry_opens(call);
                self.collect_live(&call.mutant, &causes, &opens, &mut live);
                self.collect_ends(&call.mutant, &mut live_ends);
            }
            // Its call, entries and `waiver_fixes`/`waiver_undecided`; no record is written.
            self.waived_row(
                identity,
                mutation,
                &mut row,
                phase,
                killer,
                &mut calls,
                &mut executed,
                &mut cold_opens,
            );
        }
        for (c, _) in audited {
            if live.contains_key(c) {
                continue;
            }
            match self.call(generation, &[*c], target) {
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
                        &self.slot_names(),
                        self.manifest.budget,
                        None,
                    ));
                    let causes = entry_causes(
                        &one,
                        self.runner.end_reader(),
                        &self.slot_names(),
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
        for (c, record) in audited {
            // A pruned record holds no mutant run and no report: its agreement is what a live
            // run re-proves. A program no live run compared is left unverified, not a mismatch.
            if record.pruned {
                match &live[c] {
                    Live::Ran(outcome, ..) => {
                        self.stats.verified_records += 1;
                        if outcome != CachedOutcome::Agree.as_str() {
                            mismatches.push(json!({
                                "mutation": mutation.id,
                                "program": self.candidates[*c].id,
                                "cached": {"outcome": "agree", "pruned": true},
                                "live": {"outcome": outcome},
                            }));
                        }
                    }
                    Live::NotRun(_) => self.stats.unverified += 1,
                }
                continue;
            }
            if matches!(live[c], Live::Ran(..)) {
                self.stats.verified_records += 1;
            }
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
        // Soundness check for agreement pruning under `--verify`: every program that agreement
        // pruning would have pruned (across the cold call, recorded-killer call, and audit calls)
        // must have agreed live.
        if cold.plan.mutant_failure.is_none()
            && let Some(prune_plan) = &verify_prune_plan
        {
            let mut checked = BTreeSet::new();
            let mut not_run = BTreeSet::new();
            for (&c, live_entry) in &live {
                if !self.candidates[c].pruned_by(prune_plan) {
                    continue;
                }
                // A program no live run compared (its call ended at a mutant-scope failure)
                // says nothing of the proof: it is not checked, and not a mismatch.
                let Live::Ran(outcome, ..) = live_entry else {
                    not_run.insert(c);
                    continue;
                };
                checked.insert(c);
                if outcome != "agree" {
                    mismatches.push(json!({
                        "mutation": mutation.id,
                        "program": self.candidates[c].id,
                        "cached": {"pruned": "agree"},
                        "live": {"outcome": outcome},
                    }));
                }
            }
            for test in &cold.plan.tests {
                if test.run == TestRun::SkippedAfterKill {
                    continue;
                }
                if let Some(c) = self.position(&test.test_id)
                    && !checked.contains(&c)
                    && self.candidates[c].pruned_by(prune_plan)
                {
                    checked.insert(c);
                    not_run.remove(&c);
                    let agreed = matches!(
                        &test.run,
                        TestRun::Compared(outcomes)
                            if outcomes.iter().all(|o| *o == OracleOutcome::Agree)
                    );
                    if !agreed {
                        mismatches.push(json!({
                            "mutation": mutation.id,
                            "program": test.test_id,
                            "cached": {"pruned": "agree"},
                            "live": {"run": format!("{:?}", test.run)},
                        }));
                    }
                }
            }
            self.stats.verified_pruned += checked.len();
            self.stats.unverified += not_run.len();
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
        // The cold call's reason, as `run` gives it for the same calls.
        if let Some(detail) = infrastructure_detail(&cold) {
            row.insert("detail".into(), json!(detail));
        }
        let reason = cold
            .plan
            .mutant_failure
            .map(|failure| kebab(&format!("{failure:?}")))
            .or_else(|| {
                exclusion_reason(
                    &report,
                    std::iter::once(&cold)
                        .chain(waived.as_ref().and_then(super::waived::WaivedPhase::mutant)),
                )
            })
            .or_else(|| open_reason(&report, &cold_opens));
        verdict_claims(&mut row, &cold.plan.claims, |claims| {
            claims_value(self.spec.validator.baseline(), claims)
        });
        let killer = killer.map(|k| self.candidates[k].id.to_owned());
        let source = killer.as_ref().map(|_| source);
        (
            verdict_row(
                row, &report, killed_by, killer, reason, source, calls, executed,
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
            if unknown && opens.get(&test.test_id) == Some(&Undecided::Ticket) {
                report["ticket"] = json!(true);
            }
            if let Some((outcome, _)) = outcome {
                let owed = calls::owed_of(outcome, notes);
                if !owed.is_null() {
                    report["owed"] = owed;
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
    /// the run gives none), by candidate: in a flow that declares `[[projection]]` every
    /// program's, else a waived program's, whose ruling reads them ([`Search::ends_mismatch`]).
    fn collect_ends(&self, run: &MutantRun, ends: &mut BTreeMap<usize, Option<MutantEnds>>) {
        for test in &run.plan.tests {
            if test.run == TestRun::SkippedAfterKill {
                continue;
            }
            let Some(c) = self.position(&test.test_id) else {
                continue;
            };
            if self.manifest.projections.is_empty() && c < self.waived_from {
                continue;
            }
            let record = run
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == test.test_id)
                .and_then(|evidence| MutantEnds::of_request(&test.test_id, &test.run, evidence));
            ends.insert(c, record);
        }
    }

    /// `run --verify`'s re-derivation of candidate `c`'s mutant ends record where a run reads
    /// the store: every program's in a flow that declares `[[projection]]`, else a waived
    /// program's (the ruling on its difference, `search::waived`): the record a run would read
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
        if self.manifest.projections.is_empty() && c < self.waived_from {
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

    pub(super) fn corpus_error(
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

impl Search<'_, '_> {
    /// The first-kill canonical call over `live` (the programs of O with no valid record, in O's
    /// order) in consecutive slices of its order C, each slice's outcome records and mutant ends
    /// records written as soon as its call and drift check are done (README 7.5.3 step 8, "When
    /// records are written"), so a stopped run keeps every slice that finished; the keys written
    /// go into `sliced`. A slice holds at most [`Search::full_slice`] programs, as a full row's
    /// does; L is one slice where tier 1 is off or for a grammar mutant ([`Search::full_slices`]).
    ///
    /// The first slice is the unsliced call itself (the same programs, so the same baseline
    /// requests, drift check, admission, lead and witness order C) with the mutant running only
    /// the first slice's tests of C (kink-campaign `BaselineSession::set_mutant_test_limit`), so
    /// C is known before any other slice runs. Each later slice is a call over the next places
    /// of C. They stop at the first slice that kills, or whose mutant is refused: the unsliced
    /// call stops at its first kill too.
    ///
    /// Why the slices fold into the unsliced call. A record is a function of its key, and
    /// wherever tier 1 is on a program's outcome does not depend on which programs ran before
    /// it in the call (module documentation, step 2), so each program a slice runs gets the
    /// outcome, evidence and record the unsliced call gives it. The slices run consecutive
    /// places of C, and [`rank_candidates_in_context`] computes C over full O before restricting
    /// to each slice, so a later slice's own search order is the order it is given. So the slices
    /// run exactly the
    /// places of C up to and including the first kill, as the unsliced call does: a slice runs
    /// only when every place before it ran with no kill. The merged call ([`merge_kill_slice`])
    /// lists every test of C in order, those past the kill skipped, with the first slice's
    /// baseline evidence and recording (it asked for every program's baseline run), so its
    /// plan, report, entries and records are the unsliced call's; the later slices' baseline
    /// requests, which re-ask what the first slice asked, leave the document's `baseline_runs`
    /// ([`crate::results::BaselineRunner::uncount_since`]).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn kill_slices(
        &mut self,
        generation: &CandidateGeneration<'_>,
        live: &[usize],
        identity: Option<Sha256Digest>,
        mutation: &Mutation,
        row: &mut Map<String, Value>,
        order: &[usize],
        target: &EditTarget,
        witness: &mut Option<EditWitness>,
        sliced: &mut BTreeSet<String>,
    ) -> (u64, Result<LiveCall, CorpusError>) {
        let size = if self.tier1.is_none() || !self.starts.is_empty() {
            usize::MAX
        } else {
            self.full_slice().max(1)
        };
        let total = live.len();
        let slices = total.div_ceil(size.min(total).max(1));
        let mut wall_total = 0;
        let mut merged: Option<LiveCall> = None;
        let mut done = 0;
        // The last slice's index. A first slice that ended the call (it killed within its
        // limit, or ran every place) made a plan the unsliced call makes, and its report.
        let mut index_last = 0;
        for index in 0.. {
            // The places of C this slice runs: the first `size` (the first slice, before C is
            // known), else the next `size` after those the slices before ran.
            let call: Vec<usize> = match &merged {
                None => live.to_vec(),
                Some(earlier) => earlier.order[done..].iter().copied().take(size).collect(),
            };
            let running = if merged.is_none() {
                size.min(total)
            } else {
                call.len()
            };
            let beat = self.progress.slice_started(done, total, running);
            let before = self.runner.baseline_counts();
            self.call_limit = (merged.is_none() && size < total).then_some(size);
            self.mutant_ran = merged.is_some();
            let (wall_ms, result) =
                progress::with_heartbeat(beat, calls::programs_finished, || {
                    self.call(generation, &call, target)
                });
            self.call_limit = None;
            self.mutant_ran = false;
            if merged.is_some() {
                self.runner.uncount_since(before);
            }
            wall_total += wall_ms;
            let slice = match result {
                Ok(slice) => slice,
                Err(error) => return (wall_total, Err(error)),
            };
            self.set_witnesses(row, order, &slice, witness);
            if slice.mutant.plan.mutant_failure.is_some() {
                // A mutant-scope failure dominates every test, as in one call: the row is this
                // call's alone, over every program of L; earlier slices' records stay, each made
                // by an unrefused load of the same mutant.
                let mut slice = slice;
                if slice.mutant.plan.tests.is_empty() {
                    slice.order = live.to_vec();
                }
                return (wall_total, Ok(slice));
            }
            verdict_claims(row, &slice.mutant.plan.claims, |claims| {
                claims_value(self.spec.validator.baseline(), claims)
            });
            let causes = entry_causes(
                &slice,
                self.runner.end_reader(),
                &self.slot_names(),
                self.manifest.budget,
            );
            let open = entry_opens(&slice);
            let records = self.live_records(&slice.mutant, &slice.differences, &causes, &open);
            let ends = self.live_ends(&slice.mutant);
            self.write_records(identity, mutation, row, &records, &ends, witness.as_ref());
            sliced.extend(records.iter().map(|(program, _)| program.clone()));
            sliced.extend(ends.iter().map(|(program, _)| program.clone()));
            #[cfg(test)]
            crate::results::FULL_SLICE_WRITES.with(|writes| {
                writes.borrow_mut().push(records.len());
                if crate::results::STOP_AFTER_SLICES.with(std::cell::Cell::get)
                    == Some(writes.borrow().len())
                {
                    panic!("{}", crate::results::STOPPED);
                }
            });
            let ran = slice
                .mutant
                .plan
                .tests
                .iter()
                .filter(|test| test.run != TestRun::SkippedAfterKill)
                .count();
            let killed = first_killer(&slice).is_some();
            done += ran;
            self.progress.chains(&slice.recording);
            self.progress.slice_done(
                index + 1,
                slices,
                done,
                total,
                ran,
                killed || done >= total,
                killed && self.has_secondary_projections(),
            );
            let merged_now = match merged {
                None => slice,
                Some(earlier) => merge_kill_slice(earlier, slice),
            };
            let finished = killed || done >= merged_now.order.len();
            merged = Some(merged_now);
            index_last = index;
            if finished {
                break;
            }
        }
        let mut live = merged.expect("L is not empty, so it has a slice");
        if index_last == 0 {
            // One slice is the unsliced call, its report the call's own.
            return (wall_total, Ok(live));
        }
        // The merged call's report is kink-campaign's fold over its plan, as one call's is (a
        // first slice cut by its limit reports only the tests it ran).
        match self.assemble(&[], Some((&live.order, &live.mutant.plan))) {
            Ok(report) => live.mutant.report = report,
            Err(failure) => {
                return (
                    wall_total,
                    Err(CorpusError {
                        reason: "campaign-refused".into(),
                        detail: format!(
                            "the slices of the call over {:?} do not form one plan: {failure}",
                            self.ids(&live.order)
                        ),
                    }),
                );
            }
        }
        (wall_total, Ok(live))
    }
}

/// The first-kill call `earlier` (the first slice, whose plan lists every test of the call's
/// order C, those past its limit skipped, or the slices merged so far) with its next slice
/// `later` (a call over the next places of C; [`Search::kill_slices`]) folded in: each test of
/// `later` takes its place in the plan, its evidence, recording and kill evidence follow, and the
/// order, the witness and the baseline evidence and recording stay the first slice's, which
/// asked for every program's baseline run. The report is folded again by the caller.
fn merge_kill_slice(mut earlier: LiveCall, later: LiveCall) -> LiveCall {
    let LiveCall {
        mutant,
        recording,
        differences,
        ..
    } = later;
    for test in mutant.plan.tests {
        if let Some(held) = earlier
            .mutant
            .plan
            .tests
            .iter_mut()
            .find(|held| held.test_id == test.test_id)
        {
            *held = test;
        }
    }
    earlier.mutant.evidence.extend(mutant.evidence);
    for (id, runs) in recording.mutants {
        match earlier
            .recording
            .mutants
            .iter_mut()
            .find(|(held, _)| *held == id)
        {
            Some((_, held)) => held.extend(runs),
            None => earlier.recording.mutants.push((id, runs)),
        }
    }
    earlier.differences.extend(differences);
    earlier
}

/// The live call over two consecutive slices of a full row's programs L (`earlier`, then
/// `later`; [`Search::full_slices`]): one call's tests, evidence, baseline evidence, recording
/// and kill evidence in run order, as the call over both slices gives them. Each slice is a
/// campaign call of the same mutant (one patch, so one compiled edit, one claim withdrawal and
/// one consistency verdict), so the later call's mutant-wide facts are the earlier one's; the
/// report is folded again over the merged plan by the caller.
fn merge_slice(mut earlier: LiveCall, later: LiveCall) -> LiveCall {
    let LiveCall {
        mutant,
        order,
        witness,
        baseline,
        recording,
        edited: _,
        differences,
    } = later;
    earlier.mutant.plan.tests.extend(mutant.plan.tests);
    earlier.mutant.evidence.extend(mutant.evidence);
    earlier.order.extend(order);
    if earlier.witness.is_none() {
        earlier.witness = witness;
    }
    earlier.baseline.extend(baseline);
    earlier.recording.baseline.extend(recording.baseline);
    for (id, runs) in recording.mutants {
        match earlier
            .recording
            .mutants
            .iter_mut()
            .find(|(held, _)| *held == id)
        {
            Some((_, held)) => held.extend(runs),
            None => earlier.recording.mutants.push((id, runs)),
        }
    }
    earlier.differences.extend(differences);
    earlier
}

/// Underlying error text when `run` failed at mutant scope with `Infrastructure`.
pub(super) fn infrastructure_detail(run: &MutantRun) -> Option<&str> {
    (run.plan.mutant_failure == Some(MutantScopeFailure::Infrastructure))
        .then(|| {
            run.infrastructure_detail
                .as_deref()
                .map(str::trim)
                .filter(|detail| !detail.is_empty())
        })
        .flatten()
}

/// Inserts `run`'s mutant-scope `Infrastructure` detail onto `row["detail"]` if absent.
pub(super) fn record_row_infrastructure_detail(row: &mut Map<String, Value>, run: &MutantRun) {
    if let Some(detail) = infrastructure_detail(run) {
        row.entry("detail").or_insert_with(|| json!(detail));
    }
}

/// The fold over no test: `survived`, with nothing read and nothing killed. `assemble` refuses an
/// empty manifest, so the row of an empty O the waived phase alone decides
/// ([`Search::waived_alone`]) starts from this report before the phase's kills join it.
fn no_test_report() -> MutantReport {
    MutantReport {
        mutant_id: MutantId(0),
        status: MutantStatus::Survived,
        executed_test_ids: Vec::new(),
        killing_test_ids: Vec::new(),
        skipped_test_ids: Vec::new(),
        claims: Withdrawal::default(),
        inconsistent_pairs: Vec::new(),
    }
}
