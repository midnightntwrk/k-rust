//! The search of a grammar mutation: its cases, alone runs and projected rows.

use super::*;

impl Search<'_, '_> {
    /// The search of a mutation that edits the grammar ([`crate::reparse`]), the one judgement of
    /// every mutant with its reparse made (a rule mutant's is skipped: every case of it parses
    /// alike, so its row is [`Search::search_facts`]'s, [`Search::search_one`]). Every case is
    /// assembled again under the mutant's grammar, built once for the mutation from the mutant's
    /// definition, and judged from both sides' outcomes before anything runs. A kill the cases
    /// decide, or a case they leave undecided, gives the row with no call, and so does a row
    /// every program of O of which both sides reject (`survived`). Otherwise every case agrees
    /// or is run: the mutant's runs of O are its runs of the baseline's test cases, each case
    /// parsed to another term run from that term on the mutant's side ([`Search::starts`]), each
    /// program both sides reject left out ([`Search::excluded`]), and the search of a rule
    /// mutant over them decides ([`Search::search_facts`] with the grammar generation,
    /// [`ResolvedMutation::grammar_generation`]), read for a grammar mutant
    /// ([`crate::reparse::read_call`]: a kill is `parses-differently` or `runs-differently`)
    /// whichever path, a call or tier 1, gave its status. The stated cases the mutant's grammar
    /// parses are run on the mutant alone where O kills nothing ([`Self::with_alone`]), and first
    /// where the lock records one of them as the killer.
    ///
    /// `run`'s search judges one in search mode and under `--verify` (whose calls take the same
    /// starts), under either schedule, in a flow with or without `[[projection]]` (R3), and so
    /// does a cell asked alone ([`Search::within_case`]: its cases are that one case's). Under
    /// `Full` the row's status, killer and reason are the first-kill row's, so both write one
    /// lock, and every case has its cell ([`Self::full_decided_grammar_row`],
    /// [`full_grammar_cells`]). In a flow that declares `[[projection]]`, nothing judged under a
    /// projection moves the row; each listed projection is judged over the cases its domain holds
    /// by the row's rule ([`GrammarJudge`], [`Self::judge_grammar_projections`]).
    pub(super) fn search_grammar(
        &mut self,
        mutation: &Mutation,
        row: Map<String, Value>,
        resolved: &ResolvedMutation,
    ) -> (Value, bool) {
        self.in_grammar = true;
        let (mut value, error) = self.search_grammar_judged(mutation, row, resolved);
        self.in_grammar = false;
        self.grammar = None;
        self.starts.clear();
        self.excluded.clear();
        ensure_directions(&mut value);
        (value, error)
    }

    /// [`Self::search_grammar`] with [`Search::grammar`] set once the cases are parsed again.
    fn search_grammar_judged(
        &mut self,
        mutation: &Mutation,
        mut row: Map<String, Value>,
        resolved: &ResolvedMutation,
    ) -> (Value, bool) {
        let digest = json!(resolved.digest.to_string());
        let judged = matches!(self.mode, RunMode::Search | RunMode::Verify);
        if !judged && let Some(refusal) = resolved.run_refusal() {
            return (invalid(row, refusal, digest), false);
        }
        let baseline = self.spec.validator.baseline();
        let syntax_module = self.spec.loaded.syntax_module().to_string();
        let generation = match resolved.grammar_generation(baseline, &syntax_module) {
            Ok(generation) => generation,
            Err(e) => return (invalid(row, e, digest), false),
        };
        // The mutant's input grammar, built once for the mutation, apart from the specification's.
        let built = kink_patch::apply(baseline, &resolved.patch)
            .map_err(|e| (InvalidReason::PatchRejected, e.to_string()))
            .and_then(|mutant| {
                let grammar = self
                    .inputs
                    .mutant_grammar(mutant.definition())
                    .map_err(|refusal| (InvalidReason::NoProgramParser, refusal.detail))?;
                Ok((mutant, grammar))
            });
        let (mutant, grammar) = match built {
            Ok(built) => built,
            Err((reason, detail)) => {
                let refusal = InvalidMutation {
                    edit: None,
                    reason,
                    detail,
                };
                return (invalid(row, refusal, digest), false);
            }
        };
        let order = self.program_order();
        let cases = match self.grammar_cases(mutant.definition(), &grammar, &order) {
            Ok(cases) => cases,
            Err(error) => return self.corpus_error(row, error, &Calls::default(), Vec::new()),
        };
        row.insert(
            "grammar".into(),
            json!(cases.iter().map(reparse::Case::value).collect::<Vec<_>>()),
        );
        row.insert("direction".into(), Value::Null);
        let facts = self.facts(resolved, &generation);
        let identity = facts.identity;
        // An empty O, and a baseline whose findings leave no end data, are the search's to report
        // (`no-comparable-program`, `baseline-findings`), as for a rule mutation. A cell of a
        // stated program has an empty O and is judged by its run alone, bounded as if its
        // baseline had counted the corpus's floor of polls ([`Search::floor`], which no cell
        // changes; kink-campaign `WorkBudget::alone_limit`). A `--program` selection holding only
        // stated parse-rejected cases (`stated_alone`) is likewise judged by those stated cases'
        // reparses and runs alone (mirroring `Search::waived_alone`), rather than failing with
        // `no-selected-comparable-program`. A cell names no recorded killer: its one case is the
        // only one it judges.
        let stated_alone =
            order.is_empty() && self.selection.is_some() && cases.iter().any(|case| case.stated);
        let open =
            (order.is_empty() && self.within_case.is_none() && !stated_alone) || self.gated();
        let mut preferred = Vec::with_capacity(2);
        if self.within_case.is_none() {
            if let Some(id) = self.try_killers.get(&mutation.id) {
                preferred.push(id.clone());
            }
            if let Some(id) = self.recorded.get(&mutation.id)
                && !preferred.contains(id)
            {
                preferred.push(id.clone());
            }
        }
        // The stated cases' runs alone: made once per mutation, read after O is decided.
        let mut alone = Alone {
            cases: cases.clone(),
            ..Alone::default()
        };
        // Each listed projection's O part its cases decide (R3).
        if self.projected.is_some() {
            let pre = self.grammar_pre(&cases, &mutation.id);
            self.grammar = Some(GrammarJudge {
                pre,
                ..GrammarJudge::default()
            });
        }
        // An application of a production the mutant does not declare where it is applied (a
        // deleted production a rule still applies) is refused by compilation; it is refused here,
        // before anything compiles the mutant (the decided row's validation, the call over O, the
        // runs alone), with the applications named.
        let dangling = mutant.dangling_applications();
        if !dangling.is_empty() {
            let value = self.dangling_grammar_row(row, facts, &dangling, &order, &cases);
            self.set_mutation_level();
            return self.with_alone(value, &generation, &mut alone, open);
        }
        // When the baseline has unassumed findings and at least one comparable or stated program
        // exists, report `baseline-findings` directly before `set_grammar_inputs` can exclude all
        // comparable programs and degrade an empty `order` to `no-comparable-program`.
        if self.gated() && (!order.is_empty() || stated_alone || self.within_case.is_some()) {
            with_grammar_facts(&mut row, facts);
            let ids = self.grammar_manifest_ids(&order, &cases);
            let mut value = self.baseline_findings_row_over(row, &ids);
            if let Some(row) = value.as_object_mut() {
                let rules = row["rules"].clone();
                reparse::read_call(row, &rules, &cases);
            }
            self.set_mutation_level();
            return self.with_alone(value, &generation, &mut alone, true);
        }
        // A preferred killer (`--try` hint, then lock's recorded killer) that is a stated case
        // the mutant parses is the killer while it kills, whatever O gives: it runs first.
        // Stop before a lower-priority stated case if an earlier preferred candidate already
        // killed at reparse or will run first in O (`Decision::Call`).
        if !open {
            let o_decides_at_reparse = cases.iter().any(|c| {
                matches!(
                    c.verdict,
                    reparse::Verdict::Killed(_) | reparse::Verdict::Unknown(_)
                )
            });
            for preferred_id in &preferred {
                if !cases
                    .iter()
                    .any(|case| reparse::pending(case) && case.program == *preferred_id)
                {
                    if cases.iter().any(|c| {
                        c.program == *preferred_id
                            && (matches!(c.verdict, reparse::Verdict::Killed(_))
                                || (!c.stated
                                    && c.verdict == reparse::Verdict::Run
                                    && !o_decides_at_reparse))
                    }) {
                        break;
                    }
                    continue;
                }
                alone.for_row = true;
                if !alone.ran
                    && let Err(error) = self.run_alone(&generation, &mut alone)
                {
                    return self.corpus_error(row, error, &Calls::default(), Vec::new());
                }
                if let Some(killer) = alone.cases.iter().find(|case| {
                    case.program == *preferred_id
                        && matches!(case.verdict, reparse::Verdict::Killed(_))
                }) {
                    let decision = reparse::Decision::Killed(killer);
                    // Under `Full`, every program of O both grammars parse is a cell, run though
                    // the preferred stated killer decides the status.
                    if self.schedule == ScheduleMode::Full
                        && cases
                            .iter()
                            .any(|case| !case.stated && case.verdict == reparse::Verdict::Run)
                    {
                        let mut stated = alone.clone();
                        return self.full_decided_grammar_row(
                            mutation,
                            row,
                            &decision,
                            facts,
                            resolved,
                            (&generation, &cases, &order),
                            &mut stated,
                        );
                    }
                    let mut value =
                        self.decided_grammar_row(row, &decision, facts, resolved, &order, &cases);
                    if self.project_decided(
                        &mut value,
                        mutation,
                        &generation,
                        &cases,
                        &order,
                        identity,
                        &resolved.rules,
                    ) {
                        return (value, true);
                    }
                    return self.with_alone(value, &generation, &mut alone, false);
                }
            }
        }
        let decision = if open {
            reparse::Decision::Call
        } else {
            let preferred_kill = preferred
                .iter()
                .find(|id| {
                    cases
                        .iter()
                        .any(|c| c.program == **id && matches!(c.verdict, reparse::Verdict::Killed(_)))
                })
                .map(String::as_str);
            reparse::decide(&cases, preferred_kill)
        };
        if decision == reparse::Decision::Call {
            let rules = row["rules"].clone();
            // Each program of O parsed to another term runs its mutant side from that term; the
            // baseline side, its record and the drift check stay the baseline's test case's. Each
            // program of O both sides reject agrees with no run: the mutant's pipeline never runs
            // it, so the call's O leaves it out.
            self.set_grammar_inputs(&cases, &order);
            let searched = self.search_facts(mutation, row, &facts, Some(&generation));
            self.starts.clear();
            self.excluded.clear();
            let (mut value, error) =
                searched.expect("a live resolution's search always gives a row");
            if let Some(row) = value.as_object_mut() {
                reparse::read_call(row, &rules, &cases);
            }
            if error {
                return (value, error);
            }
            return self.with_alone(value, &generation, &mut alone, open);
        }
        // Under `Full`, every program of O both grammars parse is a cell, run though the cases
        // decide the status.
        if self.schedule == ScheduleMode::Full
            && cases
                .iter()
                .any(|case| !case.stated && case.verdict == reparse::Verdict::Run)
        {
            return self.full_decided_grammar_row(
                mutation,
                row,
                &decision,
                facts,
                resolved,
                (&generation, &cases, &order),
                &mut alone,
            );
        }
        let mut value = self.decided_grammar_row(row, &decision, facts, resolved, &order, &cases);
        if self.project_decided(
            &mut value,
            mutation,
            &generation,
            &cases,
            &order,
            identity,
            &resolved.rules,
        ) {
            return (value, true);
        }
        self.with_alone(value, &generation, &mut alone, open)
    }

    /// Sets the starts and the programs left out of a grammar mutation's calls from its `cases`
    /// (O's, in `order`, then the stated ones): each program of O parsed to another configuration
    /// runs its mutant side from it ([`Search::starts`]); each program of O not left to a run is
    /// left out ([`Search::excluded`]): one both sides reject agrees with no run, since the
    /// mutant's pipeline never runs it, and one the reparse decides otherwise (the mutant rejects
    /// it, or its parse is undecided) has no configuration of the mutant to run.
    fn set_grammar_inputs(&mut self, cases: &[reparse::Case], order: &[usize]) {
        self.starts = cases
            .iter()
            .filter(|case| !case.stated)
            .filter_map(|case| Some((case.program.clone(), case.start.clone()?)))
            .collect();
        self.excluded = order
            .iter()
            .zip(cases)
            .filter(|(_, case)| reparse::not_run(case))
            .map(|(c, _)| *c)
            .collect();
    }

    /// Whether `projection`'s domain holds the program `program` (an id of the manifest): a
    /// membership of a behavioral domain that is not decided is not held (`crate::domain`).
    fn holds(&self, projection: &ProjectionSection, program: &str) -> bool {
        self.manifest
            .programs
            .iter()
            .find(|entry| entry.id == program)
            .is_some_and(|entry| projection.holds(entry))
    }

    /// The met stated rejections an `accepts` projection judges beside O: each program whose
    /// entry states it is rejected before it runs (`expect = { rejected = "parse" | "input" }`)
    /// and whose baseline admission rejected it there (class `rejected`), in this search's cell
    /// ([`Search::within_case`]). Both sides reject such a program at the same stage, an
    /// agreement under `accepts`, with no run, wherever the mutant's edit reads nothing that
    /// stage reads: a rule mutant's grammar and inputs are the specification's, so neither stage
    /// reads its edit; the input stage decodes a program's inputs before any parse and reads no
    /// grammar, so a grammar mutant (`grammar`) rejects an `input` rejection as the
    /// specification does. A grammar mutant may parse a `parse` rejection, which its reparse and
    /// its run alone judge instead ([`Self::judge_grammar_projections`]), so it holds none of
    /// those. An end projection compares ends, which such a program does not have, so it judges
    /// none of them.
    pub(super) fn stated_agreements(
        &self,
        projection: &ProjectionSection,
        grammar: bool,
    ) -> StatedAgreements {
        let mut stated = StatedAgreements::default();
        for (index, program) in self.manifest.programs.iter().enumerate() {
            if program.rejected.is_none()
                || (grammar && program.rejected != Some(RejectedStage::Input))
                || self.rows[index].row["class"] != ResultClass::Rejected.as_str()
                || self
                    .within_case
                    .as_ref()
                    .is_some_and(|within| *within != program.id)
                || !self.selects(&program.id)
            {
                continue;
            }
            match projection.membership(program) {
                membership if membership.is_undecided() => stated.undecided = true,
                _ if projection.holds(program) => stated.held = true,
                _ => {}
            }
        }
        stated
    }

    /// Whether `projection`'s behavioral domain leaves the membership of the program `program` (an
    /// id of the manifest) undecided (`crate::domain`): it is then not held ([`Self::holds`]).
    fn membership_undecided(&self, projection: &ProjectionSection, program: &str) -> bool {
        self.manifest
            .programs
            .iter()
            .find(|entry| entry.id == program)
            .is_some_and(|entry| projection.membership(entry).is_undecided())
    }

    /// Notes that the grammar row's status is one no program decides: every listed projection
    /// has the row's final status ([`Self::judge_grammar_projections`]).
    fn set_mutation_level(&mut self) {
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.mutation_level = true;
        }
    }

    /// Each listed projection's O part of the grammar mutation `id` where the reparse of the cases
    /// its domain holds (`cases`, the row's, before any run alone) decides it, by the row's rule
    /// ([`reparse::decide`] with the projection's recorded killer, decision U2): a reparse kill
    /// (`killed`, with its direction), an undecided case (`unknown`), every program of O of its
    /// domain rejected by both sides, or none in it (`survived`, its stated cases folded after: a
    /// verdict of acceptance holds under every projection whose domain holds the case), a domain
    /// holding no case (`error`, `no-comparable-program`, as a rule row has under it); `None`
    /// where the programs of its domain both grammars parse decide (the search under the
    /// projections) and for a projection not judged per program.
    fn grammar_pre(
        &self,
        cases: &[reparse::Case],
        id: &str,
    ) -> Vec<Option<(ProjectionStatus, Option<reparse::Direction>)>> {
        let Some(projected) = &self.projected else {
            return Vec::new();
        };
        projected
            .listed
            .iter()
            .map(|(projection, judge)| {
                if !per_program(projection, judge) {
                    return None;
                }
                let status =
                    |status: &str, killer: Option<&str>, reason: Option<&str>| ProjectionStatus {
                        name: projection.name.clone(),
                        status: status.to_owned(),
                        killer: killer.map(str::to_owned),
                        reason: reason.map(str::to_owned),
                    };
                let held = cases
                    .iter()
                    .filter(|case| self.holds(projection, &case.program))
                    .cloned()
                    .collect::<Vec<_>>();
                // A domain holding no case has nothing to judge, as a rule row's empty domain, but
                // for an `accepts` projection's met `input` rejections, agreements of the grammar
                // mutant (`Self::stated_agreements`); one holding stated cases alone is judged on
                // them (its O part kills nothing).
                if held.is_empty() {
                    let empty = status("error", None, Some("no-comparable-program"));
                    let stated = matches!(judge, Judge::Accepts)
                        .then(|| self.stated_agreements(projection, true))
                        .unwrap_or_default();
                    return Some((
                        undecided_domain(with_agreements(empty, stated.held), stated.undecided),
                        None,
                    ));
                }
                let preferred = self.projection_preferred_ids(projected, id, projection);
                let preferred_kill = preferred
                    .iter()
                    .find(|prog| {
                        held.iter().any(|c| {
                            c.program == **prog && matches!(c.verdict, reparse::Verdict::Killed(_))
                        })
                    })
                    .map(String::as_str);
                match reparse::decide(&held, preferred_kill) {
                    reparse::Decision::Killed(case) => match case.verdict {
                        reparse::Verdict::Killed(direction) => {
                            Some((status("killed", Some(&case.program), None), Some(direction)))
                        }
                        _ => unreachable!("a killing case has a killed verdict"),
                    },
                    reparse::Decision::Unknown(case) => match case.verdict {
                        reparse::Verdict::Unknown(reason) => Some((
                            status("unknown", None, Some(case_reason(judge, case, reason))),
                            None,
                        )),
                        _ => unreachable!("an undecided case has an unknown verdict"),
                    },
                    reparse::Decision::Agree => Some((status("survived", None, None), None)),
                    reparse::Decision::Call => None,
                }
            })
            .collect()
    }

    /// The judgement under the listed projections of a grammar row its cases decide with no
    /// program executed (`value`, R3): each projection whose O part its cases leave to runs is
    /// judged by the search under the projections over the programs of its domain both grammars
    /// parse, from the valid outcome records of the mutation's identity `identity` and calls of
    /// `generation` (each program parsed apart run from the mutant's configuration). A row whose
    /// status no program decides (`not-admitted`) has it under every projection. Returns whether a
    /// call of the projections' search met a corpus error, as [`Search::project_row`] does.
    #[allow(clippy::too_many_arguments)]
    fn project_decided(
        &mut self,
        value: &mut Value,
        mutation: &Mutation,
        generation: &CandidateGeneration<'_>,
        cases: &[reparse::Case],
        order: &[usize],
        identity: Option<Sha256Digest>,
        rules: &[EditedRule],
    ) -> bool {
        if self.projected.is_none() {
            return false;
        }
        if !matches!(
            value["status"].as_str(),
            Some("killed" | "survived" | "unknown")
        ) {
            self.set_mutation_level();
            return false;
        }
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.cases_decided = true;
        }
        self.set_grammar_inputs(cases, order);
        let runs = self.program_order();
        let (records, stored) = self.valid_records(identity, &runs, &mut Map::new());
        let target = EditTarget::of(&self.targets, rules);
        let search = stored.map(|witness| self.search_order(&runs, &witness, &target));
        let error = self.project_row(
            value,
            mutation,
            Some(generation),
            &ProjectionInput {
                order: &runs,
                search,
                target: &target,
                identity,
                records: &records,
                executed: &[],
                scope_failure: None,
                waived: None,
            },
        );
        self.starts.clear();
        self.excluded.clear();
        error
    }

    /// The full row (`run --full`) of a grammar mutation whose cases decide its status (R3): the
    /// status, killer and reason of the first-kill row ([`Self::decided_grammar_row`]), so both
    /// write one lock, with the cells of every program of O both grammars parse from the search
    /// under `Full` ([`Search::search_facts`], each program parsed apart run from the mutant's
    /// configuration): its `executed`, `calls`, witnesses and, in a flow that declares
    /// `[[projection]]`, the judgement under each listed projection. A mutant that does not
    /// compile has no cell. `inputs` is the grammar generation, the cases and O.
    #[allow(clippy::too_many_arguments)]
    fn full_decided_grammar_row(
        &mut self,
        mutation: &Mutation,
        row: Map<String, Value>,
        decision: &reparse::Decision<'_>,
        facts: Facts,
        resolved: &ResolvedMutation,
        (generation, cases, order): (&CandidateGeneration<'_>, &[reparse::Case], &[usize]),
        alone: &mut Alone,
    ) -> (Value, bool) {
        let mut value =
            self.decided_grammar_row(row.clone(), decision, facts.clone(), resolved, order, cases);
        if !matches!(
            value["status"].as_str(),
            Some("killed" | "survived" | "unknown")
        ) {
            self.set_mutation_level();
            return self.with_alone(value, generation, alone, false);
        }
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.cases_decided = true;
        }
        self.set_grammar_inputs(cases, order);
        let searched = self.search_facts(mutation, row, &facts, Some(generation));
        self.starts.clear();
        self.excluded.clear();
        let (cells, error) = searched.expect("a live resolution's search always gives a row");
        if error {
            return (cells, true);
        }
        for key in [
            "executed",
            "calls",
            "call_wall_ms",
            "witnesses",
            "witnesses_global",
            "projections",
            "projection_search",
        ] {
            if let Some(member) = cells.get(key) {
                value[key] = member.clone();
            }
        }
        self.with_alone(value, generation, alone, false)
    }

    /// `value`, a grammar row whose O is decided, with its stated cases' runs alone
    /// ([`reparse::fold_alone`]): they are run here (once per mutation, [`Self::run_alone`]) where
    /// some stated case is left to them and O kills nothing (a `survived`, `unknown` or `timeout`
    /// row), under `Full` (each is a cell), or where a listed projection needs them
    /// ([`Self::projections_need_alone`]), unless `open` (an empty O, or a baseline with unassumed
    /// findings, whose rows are the search's). A run alone made only for the projections is the
    /// row's `projection_search`'s, never the row's. A corpus error of a run alone the row needs
    /// makes the row `error` and is the row's corpus error (the second member, as
    /// [`Self::corpus_error`] gives it: the run stops after it); of one only the projections need,
    /// it is the row's `projection_search.error`, the row keeping its status. Then each listed
    /// projection is judged ([`Self::judge_grammar_projections`]) and a full row gets its
    /// `killed_by` ([`full_grammar_cells`]).
    fn with_alone(
        &mut self,
        mut value: Value,
        generation: &CandidateGeneration<'_>,
        alone: &mut Alone,
        open: bool,
    ) -> (Value, bool) {
        self.grammar_failures(&mut value, &alone.cases);
        let id = value["id"].as_str().unwrap_or_default().to_owned();
        let mut preferred = Vec::with_capacity(2);
        if self.within_case.is_none() {
            if let Some(p) = self.try_killers.get(&id) {
                preferred.push(p.clone());
            }
            if let Some(p) = self.recorded.get(&id)
                && !preferred.contains(p)
            {
                preferred.push(p.clone());
            }
        }
        let undecided = matches!(
            value["status"].as_str(),
            Some("survived" | "unknown" | "timeout")
        );
        // If an earlier preferred O-program (e.g. `--try`) did not kill and a non-preferred O
        // program won instead, a later preferred pending stated case (e.g. `kink.lock`'s killer)
        // still takes precedence over that non-preferred O kill.
        let preferred_stated_ahead = value["status"].as_str() == Some("killed") && {
            let current_killer = value["killer"].as_str();
            let mut ahead = false;
            for preferred_id in &preferred {
                if current_killer == Some(preferred_id.as_str()) {
                    break;
                }
                if alone
                    .cases
                    .iter()
                    .any(|case| reparse::pending(case) && case.program == *preferred_id)
                {
                    ahead = true;
                    break;
                }
            }
            ahead
        };
        let full = self.schedule == ScheduleMode::Full;
        let eligible_for_alone = matches!(
            value["status"].as_str(),
            Some("killed" | "survived" | "unknown" | "timeout")
        );
        let for_row = eligible_for_alone && (undecided || full || preferred_stated_ahead);
        if !open
            && !alone.ran
            && eligible_for_alone
            && (for_row || self.projections_need_alone(&value, &alone.cases))
            && alone.cases.iter().any(reparse::pending)
        {
            alone.for_row = for_row;
            if let Err(error) = self.run_alone(generation, alone) {
                if !for_row {
                    let search = value
                        .as_object_mut()
                        .expect("a row is an object")
                        .entry("projection_search")
                        .or_insert_with(
                            || json!({"calls": [], "call_wall_ms": [], "executed": []}),
                        );
                    search["error"] = json!({"reason": error.reason, "detail": error.detail});
                    return (value, true);
                }
                value["status"] = json!("error");
                value["reason"] = json!(error.reason);
                value["detail"] = json!(error.detail);
                value["action"] = json!(action("error", Some(&error.reason)));
                // Its projections were judged with the row's search: an `error` has that status
                // under every projection.
                projected::restate(&mut value);
                return (value, true);
            }
        }
        let (executed, calls) = if alone.for_row {
            (alone.executed.clone(), alone.calls.clone())
        } else {
            (Vec::new(), Vec::new())
        };
        if let Some(row) = value.as_object_mut() {
            let preferred_refs: Vec<&str> = preferred.iter().map(String::as_str).collect();
            reparse::fold_alone_with_preferred(
                row,
                &alone.cases,
                &executed,
                &calls,
                &preferred_refs,
            );
        }
        if !alone.for_row && !alone.executed.is_empty() {
            let search = value
                .as_object_mut()
                .expect("a row is an object")
                .entry("projection_search")
                .or_insert_with(|| json!({"calls": [], "call_wall_ms": [], "executed": []}));
            for (key, values) in [
                ("executed", alone.executed.clone()),
                (
                    "calls",
                    alone.calls.iter().map(|(call, _)| call.clone()).collect(),
                ),
                (
                    "call_wall_ms",
                    alone.calls.iter().map(|(_, wall)| wall.clone()).collect(),
                ),
            ] {
                if let Some(Value::Array(entries)) = search.get_mut(key) {
                    entries.extend(values);
                }
            }
        }
        self.judge_grammar_projections(&mut value, &alone.cases);
        if full && !open {
            full_grammar_cells(&mut value, &alone.cases);
        }
        (value, false)
    }

    /// Ordered preferred killers for one listed projection of grammar mutation `mutation_id`:
    /// smart-seeded `--try` hint (when in this projection's domain and the projection has no
    /// distinct projection-specific lock killer), followed by the projection's lock killer.
    fn projection_preferred_ids(
        &self,
        projected: &Projected<'_>,
        mutation_id: &str,
        projection: &ProjectionSection,
    ) -> Vec<String> {
        let proj_lock = projected
            .recorded
            .get(mutation_id)
            .and_then(|killers| killers.get(&projection.name))
            .map(String::as_str);
        let row_lock = self.recorded.get(mutation_id).map(String::as_str);
        let mut preferred = Vec::with_capacity(2);
        if self.within_case.is_none()
            && let Some(t) = self.try_killers.get(mutation_id)
            && self.holds(projection, t)
            && (proj_lock.is_none() || proj_lock == row_lock)
        {
            preferred.push(t.clone());
        }
        if let Some(k) = proj_lock
            && !preferred.iter().any(|p| p == k)
        {
            preferred.push(k.to_owned());
        }
        preferred
    }

    /// Whether some listed projection of the grammar row `value` needs the runs alone of its
    /// stated cases (R3): a projection judged per program whose O part kills nothing (`survived`,
    /// `unknown` or `timeout`) and whose domain holds a stated case left to its run alone, or whose
    /// preferred killer is such a case ahead of any O killer. A row whose status no program
    /// decides needs none.
    fn projections_need_alone(&self, value: &Value, cases: &[reparse::Case]) -> bool {
        let (Some(projected), Some(grammar)) = (&self.projected, &self.grammar) else {
            return false;
        };
        if grammar.mutation_level {
            return false;
        }
        let mutation_id = value["id"].as_str().unwrap_or_default();
        projected
            .listed
            .iter()
            .enumerate()
            .any(|(index, (projection, judge))| {
                if !per_program(projection, judge) {
                    return false;
                }
                let open = matches!(
                    value["projections"][index]["status"].as_str(),
                    Some("survived" | "unknown" | "timeout")
                );
                if open {
                    return cases
                        .iter()
                        .any(|case| reparse::pending(case) && self.holds(projection, &case.program));
                }
                if value["projections"][index]["status"].as_str() != Some("killed") {
                    return false;
                }
                let entry_killer = value["projections"][index]["killer"].as_str();
                let preferred = self.projection_preferred_ids(projected, mutation_id, projection);
                for preferred_id in &preferred {
                    if entry_killer == Some(preferred_id.as_str()) {
                        break;
                    }
                    if cases.iter().any(|case| {
                        reparse::pending(case)
                            && self.holds(projection, &case.program)
                            && case.program == *preferred_id
                    }) {
                        return true;
                    }
                }
                false
            })
    }

    /// The grammar row `value`'s projections whose search a mutant-scope failure stopped
    /// ([`GrammarJudge::failure`]; `undecided` and not decided by the reparse) with the status
    /// that failure gives the programs of its domain ([`Self::failure_status`]).
    fn grammar_failures(&self, value: &mut Value, cases: &[reparse::Case]) {
        let (Some(projected), Some(grammar)) = (&self.projected, &self.grammar) else {
            return;
        };
        let Some(failure) = grammar.failure else {
            return;
        };
        let Some(entries) = value.get_mut("projections").and_then(Value::as_array_mut) else {
            return;
        };
        for (index, (projection, judge)) in projected.listed.iter().enumerate() {
            if !per_program(projection, judge) || grammar.pre(index).is_some() {
                continue;
            }
            if let Some(entry) = entries
                .get_mut(index)
                .filter(|entry| entry["status"] == projected::UNDECIDED)
            {
                *entry = self.failure_status(projection, failure, cases).value();
            }
        }
    }

    /// The status of `projection` of a grammar mutant that a mutant-scope failure (`failure`)
    /// stops before any run: as a grammar row's call gives it ([`reparse::read_call`]), its
    /// compilation to the baseline's definition `survived` (`same-parse-equivalent-compilation`)
    /// where the programs of the projection's domain both grammars parse parse alike and `unknown`
    /// (`grammar-run-not-supported`) where one is parsed apart, any other failure the status the
    /// fold gives it, with its name as the reason.
    fn failure_status(
        &self,
        projection: &ProjectionSection,
        failure: MutantScopeFailure,
        cases: &[reparse::Case],
    ) -> ProjectionStatus {
        let status = |status: &str, reason: &str| ProjectionStatus {
            name: projection.name.clone(),
            status: status.to_owned(),
            killer: None,
            reason: Some(reason.to_owned()),
        };
        if failure == MutantScopeFailure::EquivalentCompilation {
            let apart = cases.iter().any(|case| {
                !case.stated
                    && case.start.is_some()
                    && (self.holds(projection, &case.program)
                        || self.membership_undecided(projection, &case.program))
            });
            return if apart {
                status("unknown", reparse::RUN_NOT_SUPPORTED)
            } else {
                status("survived", reparse::SAME_PARSE_EQUIVALENT)
            };
        }
        let ids = self.grammar_manifest_ids(&[], cases);
        let name = self
            .assemble_scope_failure(&ids, failure)
            .map_or("error", |report| status_name(report.status));
        status(name, &kebab(&format!("{failure:?}")))
    }

    /// Each listed projection's entry of the grammar row `value` once its O part and its stated
    /// cases (`cases`, after their runs alone) are judged (R3; README, "Grammar edits"), each with
    /// its `direction`:
    ///
    /// - a row whose status no program decides, and a projection judged as the run's own with no
    ///   `domain`, have the row's final status, killer, reason and direction;
    /// - a projection `run` does not judge keeps its `unknown`;
    /// - a projection judged per program has its O part (decided by its cases, or by the search
    ///   under the projections, a kill's direction then `parses-differently` or
    ///   `runs-differently` by the killer's parse), then its stated cases as the row's
    ///   ([`reparse::fold_alone`]): its recorded killer that is a stated case of its domain the
    ///   mutant's run alone accepts kills, whatever O gives; where its O part kills nothing, the
    ///   first stated case of its domain that kills does (`mutant-accepts`), and a survivor some
    ///   stated case of its domain leaves undecided is `unknown`.
    fn judge_grammar_projections(&self, value: &mut Value, cases: &[reparse::Case]) {
        let (Some(projected), Some(grammar)) = (&self.projected, &self.grammar) else {
            return;
        };
        let mutation_level = grammar.mutation_level
            || !matches!(
                value["status"].as_str(),
                Some("killed" | "survived" | "unknown" | "timeout")
            );
        let mutation_id = value["id"].as_str().unwrap_or_default();
        let own = |name: &str| {
            let mut entry = ProjectionStatus::of_row(name, value).value();
            entry["direction"] = value["direction"].clone();
            entry
        };
        let entries = projected
            .listed
            .iter()
            .enumerate()
            .map(|(index, (projection, judge))| {
                let mut entry = value["projections"][index].clone();
                if mutation_level
                    || (matches!(judge, Judge::Run) && projection.domain.is_none())
                    || !entry.is_object()
                {
                    return own(&projection.name);
                }
                if matches!(judge, Judge::Unobservable(_)) {
                    entry["direction"] = Value::Null;
                    return entry;
                }
                let direction = (entry["status"] == "killed")
                    .then(|| match grammar.pre(index) {
                        Some((_, direction)) => *direction,
                        None => killer_direction(cases, entry["killer"].as_str()),
                    })
                    .flatten();
                entry["direction"] = json!(direction.map(reparse::Direction::as_str));
                let stated = cases
                    .iter()
                    .filter(|case| case.stated && self.holds(projection, &case.program))
                    .collect::<Vec<_>>();
                let kills =
                    |case: &&&reparse::Case| matches!(case.verdict, reparse::Verdict::Killed(_));
                let preferred = self.projection_preferred_ids(projected, mutation_id, projection);
                let open = matches!(
                    entry["status"].as_str(),
                    Some("survived" | "unknown" | "timeout")
                );
                let mut first = None;
                for preferred_id in &preferred {
                    if entry["status"] == "killed"
                        && entry["killer"].as_str() == Some(preferred_id.as_str())
                    {
                        break;
                    }
                    if let Some(case) = stated
                        .iter()
                        .find(|case| case.program == *preferred_id && kills(case))
                    {
                        first = Some(case);
                        break;
                    }
                }
                if first.is_none() && open {
                    first = stated.iter().find(kills);
                }
                if let Some(case) = first {
                    entry["status"] = json!("killed");
                    entry["killer"] = json!(case.program);
                    entry["reason"] = Value::Null;
                    entry["direction"] = json!(reparse::Direction::MutantAccepts.as_str());
                } else if entry["status"] == "survived"
                    && let Some(case) = stated.iter().find(|case| {
                        matches!(
                            case.verdict,
                            reparse::Verdict::Unknown(_) | reparse::Verdict::Run
                        )
                    })
                {
                    let reason = match case.verdict {
                        reparse::Verdict::Unknown(reason) => case_reason(judge, case, reason),
                        _ => reparse::MUTANT_ACCEPTANCE_NOT_DECIDED,
                    };
                    entry["status"] = json!("unknown");
                    entry["reason"] = json!(reason);
                }
                // A case the projection may hold, whose membership of its behavioral domain is
                // not decided, judges nothing under it, as for a rule row (`undecided_domain`).
                if cases
                    .iter()
                    .any(|case| self.membership_undecided(projection, &case.program))
                {
                    let status = undecided_domain(
                        ProjectionStatus {
                            name: projection.name.clone(),
                            status: entry["status"].as_str().unwrap_or_default().to_owned(),
                            killer: entry["killer"].as_str().map(str::to_owned),
                            reason: entry["reason"].as_str().map(str::to_owned),
                        },
                        true,
                    );
                    entry["status"] = json!(status.status);
                    entry["reason"] = json!(status.reason);
                }
                entry
            })
            .collect::<Vec<_>>();
        value["projections"] = Value::Array(entries);
    }

    /// The mutant of `generation` run alone on every stated case of `alone` its grammar parses
    /// (kink-campaign `run_mutant_alone`), each case judged by its run's acceptance
    /// ([`reparse::alone`], [`Self::alone_acceptance`]), with an executed entry per run and the
    /// call among `alone.calls`.
    ///
    /// # Errors
    ///
    /// The campaign's refusal of the call (`campaign-refused`).
    fn run_alone(
        &mut self,
        generation: &CandidateGeneration<'_>,
        alone: &mut Alone,
    ) -> Result<(), CorpusError> {
        alone.ran = true;
        let oracles = self.spec.result.oracles();
        let tests = alone
            .cases
            .iter()
            .filter(|case| reparse::pending(case))
            .filter_map(|case| {
                Some(TestCase {
                    start_readings: Vec::new(),
                    id: case.program.clone(),
                    initial_state: case.start.clone()?,
                    oracles: oracles.clone(),
                })
            })
            .collect::<Vec<_>>();
        if tests.is_empty() {
            return Ok(());
        }
        let started = Instant::now();
        let mut options = self.call_options();
        if self.floor == 0
            && (self.selection.is_some() || self.within_case.is_some())
            && !self.floor_given
        {
            // A `--program` selection (or single cell) of stated parse-rejected cases alone ran no
            // comparable baseline to calibrate `P_max` (`self.floor == 0`); a `0`-poll work bound
            // would cut every run alone before its first step. Run unbounded in polls (still
            // bounded by `budget.time_ms` / `max_steps`) and record `alone_unbounded` /
            // `row_alone_unbounded` so the document and row metadata report that honestly.
            options.run.work = kink_campaign::WorkBudget::Unbounded;
            self.alone_unbounded = true;
            if alone.for_row && self.program_order().is_empty() {
                self.row_alone_unbounded = true;
            }
        }
        let run = self
            .runner
            .call_alone(&tests, std::slice::from_ref(generation), &options)
            .map_err(|failure| CorpusError {
                reason: "campaign-refused".into(),
                detail: format!(
                    "the campaign runner refused the mutant's run alone of {:?}: {failure}",
                    tests.iter().map(|test| &test.id).collect::<Vec<_>>()
                ),
            })?;
        let wall_ms = millis(started.elapsed());
        let mut killed = false;
        let mut undecided = false;
        for case in alone.cases.iter_mut().filter(|case| reparse::pending(case)) {
            if let Some(failure) = run.failure {
                let detail = run
                    .infrastructure_detail
                    .as_deref()
                    .filter(|_| failure == MutantScopeFailure::Infrastructure);
                reparse::not_alone(case, &kebab(&format!("{failure:?}")), detail);
                undecided = true;
                continue;
            }
            let Some(evidence) = run
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == case.program)
            else {
                // Fail closed: a case the run alone gave no evidence of is not decided.
                reparse::no_evidence(case);
                undecided = true;
                continue;
            };
            let acceptance = self.alone_acceptance(&case.program, evidence);
            let label = match &acceptance {
                Ok(crate::compare::Acceptance::Accepted) => Some("accepted"),
                Ok(crate::compare::Acceptance::Rejected) => Some("rejected"),
                _ => None,
            };
            reparse::alone(case, acceptance);
            let entry = alone_entry(case, evidence, label);
            killed |= entry["outcome"] == "distinguish";
            undecided |= entry["outcome"] != "distinguish" && entry["outcome"] != "agree";
            alone.executed.push(entry);
        }
        let status = if killed {
            "killed"
        } else if undecided {
            "unknown"
        } else {
            "survived"
        };
        alone.calls.push((
            json!({
                "programs": tests.iter().map(|test| &test.id).collect::<Vec<_>>(),
                "status": status,
                "alone": true,
            }),
            json!(wall_ms),
        ));
        Ok(())
    }

    /// The mutant's acceptance of `program` from its run alone (`evidence`): by the rule of the
    /// baseline's side ([`projected::mutant_acceptance`], in the baseline definition's observer),
    /// or why the run gives no side (it failed, a side timed out, a judgement was refused, ...:
    /// [`MutantEnds::alone`]).
    fn alone_acceptance(
        &self,
        program: &str,
        evidence: &TestEvidence,
    ) -> Result<crate::compare::Acceptance, String> {
        if let kink_campaign::SideRun::Failed(kind) = &evidence.run {
            let cause = crate::report::failure_cause_with_detail(
                *kind,
                self.manifest.budget,
                evidence.notes.infrastructure_detail.as_deref(),
            );
            let cause = if *kind == kink_campaign::ExecutionFailureKind::TimeLimit {
                crate::report::append_timeout_phase(cause, evidence.notes.timeout_phase.as_deref())
            } else {
                cause
            };
            return Err(format!("the mutant's run alone failed: {cause}"));
        }
        let ends = MutantEnds::alone(program, evidence).ok_or_else(|| {
            "the mutant's run alone is no side: a side timed out or failed, a judgement kink \
             makes of it was refused, a claim was contradicted, a short-circuit reading counted, \
             or it counted no polls"
                .to_owned()
        })?;
        projected::mutant_acceptance(
            &ends,
            &self.spec.result,
            self.manifest.stop.is_some(),
            self.finished.get(),
            |ends| {
                self.spec.declared_ends(
                    &self.manifest.end_renderer,
                    ends,
                    &self.spec.result.not_compared,
                )
            },
        )
    }

    /// The row of a grammar mutation its reparse decides (`decision`, killed or unknown) with no
    /// call, with the members the search's rows carry (`facts`). It is the row of a mutant that
    /// compiles: one that does not is `not-admitted` (`rejected`), as the call reports it,
    /// whatever its cases parse to.
    fn decided_grammar_row(
        &self,
        mut row: Map<String, Value>,
        decision: &reparse::Decision<'_>,
        facts: Facts,
        resolved: &ResolvedMutation,
        order: &[usize],
        cases: &[reparse::Case],
    ) -> Value {
        with_grammar_facts(&mut row, facts);
        if let Err(rejection) = self.spec.validator.validate(&resolved.patch) {
            return self.not_admitted_grammar_row(
                row,
                MutantScopeFailure::from(&rejection),
                order,
                cases,
            );
        }
        let (status, killer, reason, case) = match decision {
            reparse::Decision::Killed(case) => {
                let reparse::Verdict::Killed(direction) = case.verdict else {
                    unreachable!("a killing case has a killed verdict");
                };
                row.insert("direction".into(), json!(direction.as_str()));
                row.insert("rules".into(), Value::Null);
                ("killed", Some(case.program.clone()), None, case)
            }
            reparse::Decision::Unknown(case) => {
                let reparse::Verdict::Unknown(reason) = case.verdict else {
                    unreachable!("an undecided case has an unknown verdict");
                };
                ("unknown", None, Some(reason), case)
            }
            reparse::Decision::Agree => {
                // Every program of O agrees with no run (or no comparable program was selected and
                // only stated rejections remain): a survivor of O (its stated cases are read
                // after, [`Self::with_alone`]).
                row.insert("status".into(), json!("survived"));
                row.insert("reason".into(), Value::Null);
                let detail = if order.is_empty() {
                    if self.within_case.is_some() {
                        "the stated rejection's run alone decides the cell"
                    } else {
                        "no comparable program was selected; the selected stated rejections decide \
                         the row"
                    }
                } else {
                    "both the baseline and the mutant reject every program of O, the mutant at \
                     parse: each agrees, with no run"
                };
                row.insert("detail".into(), json!(detail));
                return finish(row, None, None, RowCalls::default(), Vec::new());
            }
            reparse::Decision::Call => unreachable!("a call's row is the search's"),
        };
        row.insert("status".into(), json!(status));
        row.insert("reason".into(), json!(reason));
        row.insert("detail".into(), json!(case.detail));
        let source = match &case.verdict {
            reparse::Verdict::Killed(reparse::Direction::MutantAccepts) => {
                Some(reparse::SOURCE_ALONE)
            }
            _ => killer.as_ref().map(|_| reparse::SOURCE_REPARSE),
        };
        finish(row, killer, source, RowCalls::default(), Vec::new())
    }

    /// The row of a grammar mutation whose mutant applies a production it does not declare where
    /// it is applied (`dangling`, kink-patch `Mutant::dangling_applications`): `not-admitted`,
    /// reason `rejected` (compilation's refusal of such a mutant), the detail naming them.
    fn dangling_grammar_row(
        &self,
        mut row: Map<String, Value>,
        facts: Facts,
        dangling: &[String],
        order: &[usize],
        cases: &[reparse::Case],
    ) -> Value {
        with_grammar_facts(&mut row, facts);
        row.insert(
            "detail".into(),
            json!(format!(
                "the mutant applies a production it does not declare where it is applied ({}): its \
                 compilation refuses it",
                dangling.join(", ")
            )),
        );
        self.not_admitted_grammar_row(row, MutantScopeFailure::Rejected, order, cases)
    }

    /// Non-empty manifest ids for folding a mutant-scope failure on a grammar row: `order`'s
    /// candidate ids when comparable programs exist, else `cases`'s program ids (stated-only
    /// selections / cells), else a single synthetic id so `derive_mutant_report` never rejects an
    /// empty manifest.
    fn grammar_manifest_ids(&self, order: &[usize], cases: &[reparse::Case]) -> Vec<String> {
        if !order.is_empty() {
            return order
                .iter()
                .map(|&c| self.candidates[c].id.to_owned())
                .collect();
        }
        if !cases.is_empty() {
            return cases.iter().map(|case| case.program.clone()).collect();
        }
        vec!["_".to_owned()]
    }

    /// The row of a grammar mutation whose mutant is refused before it runs (`failure`, a
    /// mutant-scope failure): `not-admitted`, as the call reports such a mutant, with no call.
    fn not_admitted_grammar_row(
        &self,
        row: Map<String, Value>,
        failure: MutantScopeFailure,
        order: &[usize],
        cases: &[reparse::Case],
    ) -> Value {
        let ids = self.grammar_manifest_ids(order, cases);
        let report = self
            .assemble_scope_failure(&ids, failure)
            .expect("a mutant-scope failure with no test is a valid plan");
        let reason = Some(kebab(&format!("{failure:?}")));
        verdict_row(
            row,
            &report,
            None,
            None,
            reason,
            None,
            RowCalls::default(),
            Vec::new(),
        )
    }

    /// Every case of a grammar mutation parsed again under the mutant's grammar `grammar` (of
    /// `definition`), one assembler serving every case ([`crate::reparse`]): the programs of
    /// `order` with their baseline test cases, then every program whose met statement says it is
    /// rejected at parse, its inputs read again as admission read them.
    ///
    /// # Errors
    ///
    /// The corpus error of a program of `order` whose test case cannot be assembled.
    fn grammar_cases(
        &mut self,
        definition: &k_rust::definition::Definition,
        grammar: &kink_corpus::InputGrammar,
        order: &[usize],
    ) -> Result<Vec<reparse::Case>, CorpusError> {
        let (manifest, rows) = (self.manifest, self.rows);
        let mut assembler = InputAssembler::new(grammar);
        let mut parse_again = |session: &mut InputSession<'_>, program: &Program, read| {
            let read = match read {
                Some(read) => Ok(read),
                None => session.admitted_inputs(program),
            };
            match read {
                Ok(read) => reassemble(&mut assembler, definition, program, &read),
                Err(refusal) => Reassembly::Refused(format!(
                    "{}/{}: {}",
                    refusal.stage, refusal.reason, refusal.detail
                )),
            }
        };
        let mut cases = Vec::new();
        for &candidate in order {
            let test = self.test(candidate)?;
            let index = self.candidates[candidate].index;
            let program = &manifest.programs[index];
            let outcome = parse_again(self.inputs, program, rows[index].inputs.clone());
            cases.push(reparse::listed(
                &program.id,
                &test.initial_state,
                &rows[index].row,
                self.finished.get(),
                outcome,
            ));
        }
        for (index, program) in manifest.programs.iter().enumerate() {
            if program.rejected == Some(RejectedStage::Parse)
                && rows[index].row["class"] == ResultClass::Rejected.as_str()
                && self
                    .within_case
                    .as_ref()
                    .is_none_or(|within| *within == program.id)
                && self.selects(&program.id)
            {
                let outcome = parse_again(self.inputs, program, None);
                cases.push(reparse::stated(&program.id, outcome));
            }
        }
        Ok(cases)
    }

    /// Whether the baseline has a finding no `[spec] assume_joined` name assumes, so that no end
    /// of it is data (kink-native `data::data_ends`) and no mutation can be killed (fz26
    /// KINK-BASELINE-FINDINGS).
    pub(super) fn gated(&self) -> bool {
        data_ends(&self.spec.data) == DataEnds::None
    }

    /// The row of a mutation of a baseline with findings left ([`Search::gated`]): `unknown`
    /// with reason `baseline-findings` (kink-campaign's fold of a mutant-scope failure that
    /// precedes execution, over the programs of O), the findings named with their verdicts, and
    /// no call.
    pub(super) fn baseline_findings_row(&self, row: Map<String, Value>, order: &[usize]) -> Value {
        let ids = order
            .iter()
            .map(|&c| self.candidates[c].id.to_owned())
            .collect::<Vec<_>>();
        self.baseline_findings_row_over(row, &ids)
    }

    fn baseline_findings_row_over(&self, mut row: Map<String, Value>, ids: &[String]) -> Value {
        let report = self
            .assemble_scope_failure(ids, MutantScopeFailure::BaselineFindings)
            .expect("a mutant-scope failure with no test is a valid plan");
        row.insert(
            "findings".into(),
            json!(
                self.spec
                    .data
                    .unnamed()
                    .iter()
                    .map(NamedFinding::value)
                    .collect::<Vec<_>>()
            ),
        );
        let killed_by = self.killed_by(&report);
        verdict_row(
            row,
            &report,
            killed_by,
            None,
            Some(kebab(&format!(
                "{:?}",
                MutantScopeFailure::BaselineFindings
            ))),
            None,
            RowCalls::default(),
            Vec::new(),
        )
    }
}
