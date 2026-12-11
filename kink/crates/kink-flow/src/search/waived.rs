//! A waived program's kill: the waived phase of a row.
//!
//! A program whose expectation does not hold counts towards no kill: a mutant whose ends differ
//! from a baseline the ruling refutes may be the one that is right there, so the difference is
//! ambiguous between a fault and a fix. Where the flow waives the expectation and the baseline
//! reaches what the waiver states (`crate::expect::waived_at_reaches`, outcome `waived`), the
//! waiver says what the baseline is, which removes that ambiguity on one side; a mutant whose
//! ends differ from the baseline's by the comparison every kill uses, and whose ends do not meet
//! the ruling either (`crate::expect::ruling_verdict`, `does-not-hold`), is told apart from the
//! specification by the corpus, and is killed. A mutant whose ends meet the ruling is a candidate
//! fix: never a kill, and reported (`waiver_fixes`), so that its author can lift the waiver with
//! that edit. A mutant whose ends the ruling's check cannot judge (`inconclusive`: its run gave no
//! complete set of ends, say) is neither, and is reported too (`waiver_undecided`).
//! [`Search::waived_verdict`] is that one decision; every path that folds a waived program's
//! outcome into a status asks it.
//!
//! **Tickets** (a8's ruling, 2026-12-01: a ticket answer is never a kill). An end the flow
//! declares `incomplete` (`[[end]] incomplete = true`) is the definition saying it gives the
//! program no value yet, so a difference against it pins a placeholder, never a meaning.  A
//! baseline at a ticket is no reference, and a mutant at one gives no value: kink-campaign's ticket
//! rule makes every pair of a program of O with a side at a ticket unknown (`TicketJudge`,
//! `crate::results::BaselineRunner`), and leaves the waived programs to this phase
//! ([`Search::waived_ids`]). The one way such a program kills is this phase, where the program's case states
//! a value and the flow's waiver says the baseline reaches the ticket instead: the ruling, not the
//! baseline, is then the reference, so a mutant whose value contradicts it is killed by value, and
//! one whose value meets it answers where the definition does not, a candidate fix. A mutant whose
//! own ends are at a ticket (`mutant_at_ticket`, read by the baseline definition's declared-end
//! functions, as a baseline's are) is incomplete there, not wrong: its difference is `Undecided`,
//! whatever the ruling says, and the program is unknown for it (`waiver_undecided`).
//!
//! Such programs are candidates after the counting ones ([`Search::waived_from`]) and outside
//! O, so tier 1's decision, the recorded killer's call and the canonical call judge without them.
//! The waived phase ([`Search::waived_kill`]) runs once those leave no kill (first-kill), or on
//! every row (`--full`): every waived program under [`ScheduleMode::Full`], so that a candidate
//! fix does not hide a later program's kill; each difference is judged by
//! [`Search::waived_verdict`], and the tests the fold reads are the differences it calls kills,
//! alone: an agreement, an undecided run or a fix of a waived program moves no status. The fold
//! is kink-campaign's own (`derive_mutant_report`) over the counting programs' plan then those
//! tests, so a waived program's kill is the row's only where no counting program killed, and its
//! killer is the first in `FLOW.toml`'s order.
//!
//! **Programs judged by their ruling** (`[ruled]`, `crate::manifest::RuledSection`). A program the
//! flow's `[ruled]` list names, whose baseline meets its ruling (`crate::results::rules`), is a
//! candidate of this phase too, beside the waived ones and in `FLOW.toml`'s order, and is judged by
//! the same decision with one difference of naming and one of tickets: a difference whose mutant
//! ends meet the ruling is no candidate fix (the baseline meets the ruling too, so there is
//! nothing to fix) but two acceptable answers, reported as `ruled_beside` and never a kill; and a
//! mutant at a ticket is judged by the ruling like any answer, since the ruling of such a program
//! states which tickets it accepts: one it accepts is beside, one it refutes is a wrong answer by
//! the document and kills. Every cell of such a program is one of three: killed where the
//! document refutes the mutant's answer, beside where it accepts it, and undecided otherwise
//! (`ruled_undecided`): a cell whose run gave no answer (an unknown, a timeout, an error or a
//! failed run, no slot distinguishing), or a difference whose answer the document neither accepts
//! nor refutes (the mutant's ends incomplete, say, or a view that reads no cell the document's
//! patterns check). The fold reads an undecided cell as it reads one of a program of O
//! (`ruled_fold`), so it keeps the row `unknown` (or `timeout`, `error`) where nothing kills and
//! never folds to `survived`. Such a program counts (`crate::results::counts`), so its baseline
//! polls are in the floor of polls, and `coverage` keeps it in its own O.
//!
//! **Caching.** A waived program's outcome is a function of tier 1's key (the mutant, the
//! program, the build), not of its expectation, so it is read from and written to the outcome
//! store and the mutant ends store as any program's is; the judgement of conditions (1) and (3)
//! is made on read, from the current expectation and waiver, so editing either re-judges with no
//! run. A valid record that is no difference decides no kill whatever the expectation says; a
//! valid `killed` record decides only with the mutant's ends record beside it (the ends the
//! ruling reads), else the program runs live. The ruling reads the mutant's ends in one form
//! whichever way they came: the [`MutantEnds`] record of the request (`MutantEnds::of_request`,
//! the record the ends store holds), projected by the flow's second slot as a baseline's
//! whole-term side is (`crate::projected::project`), so a warm run judges exactly as the cold one.
//!
//! **`--verify`.** The waived phase runs where `run`'s does, with tier 1 off: every waived
//! program live ([`Search::waived_cells`]), judged by the same decision, its kills folded after
//! the cold call's plan; each waived program's valid outcome record and ends record are
//! re-proved against that run (`Search::verify_records`), as O's are, and none is written.

use super::*;
use crate::expect::{Baseline, ExpectationVerdict};

/// What a waived program's outcome says of a mutant ([`Search::waived_verdict`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WaivedVerdict {
    /// No proved difference: no kill, whatever the expectation says.
    NoDifference,
    /// A difference whose mutant ends do not meet the ruling (on a program judged by its
    /// ruling, a ticket the ruling refutes too): a kill.
    Kills,
    /// A difference whose mutant ends meet the ruling: a candidate fix, never a kill.
    Fix,
    /// A difference the ruling's check cannot judge, or, on a waived program, one whose mutant
    /// ends in a ticket (an end the flow declares incomplete): no kill. On a program judged by
    /// its ruling, an undecided cell of the row's fold ([`ruled_fold`]).
    Undecided,
    /// A difference on a program judged by its ruling (`[ruled]`) whose mutant ends meet the
    /// ruling: two answers the ruling accepts alike, never a kill.
    Beside,
}

/// Whether the determinacy slot of `run` (`crate::report::DETERMINACY_SLOT`, by its place in
/// `slots`, every slot's name) distinguishes; false where the flow has no such slot.
fn determinacy_distinguishes(slots: &[&str], run: &TestRun) -> bool {
    let TestRun::Compared(outcomes) = run else {
        return false;
    };
    slots
        .iter()
        .position(|slot| *slot == crate::report::DETERMINACY_SLOT)
        .is_some_and(|at| outcomes.get(at) == Some(&OracleOutcome::Distinguish))
}

/// What the waived phase of a row gave ([`Search::waived_kill`]).
pub(super) struct WaivedPhase {
    /// The waived programs' valid records the phase decided from, with no run.
    pub(super) cached: Vec<(usize, OutcomeRecord)>,
    /// The live call over the rest (candidate indices, wall time and the call), if any.
    pub(super) call: Option<(Vec<usize>, u64, LiveCall)>,
    /// The candidates of the tests the fold reads, in `FLOW.toml`'s order: the waived programs'
    /// kills, and the undecided cells of the programs judged by their ruling ([`ruled_fold`]),
    /// which keep the row undecided where nothing kills.
    pub(super) kept: Vec<usize>,
    /// A plan with only those tests (the live call's mutant-scope failure, if any).
    pub(super) plan: MutantPlan,
    /// The programs whose mutant ends differ and meet the ruling: candidate fixes.
    pub(super) fixes: Vec<String>,
    /// The programs whose mutant ends differ and the ruling's check cannot judge.
    pub(super) undecided: Vec<String>,
    /// The programs judged by their ruling (`[ruled]`) whose mutant ends differ and meet it.
    pub(super) beside: Vec<String>,
    /// The programs judged by their ruling whose cell the phase leaves undecided: the mutant's
    /// run gave no answer there (an unknown, a timeout, an error or a failed run, with no slot
    /// distinguishing), or its ends differ and the document neither accepts nor refutes them.
    pub(super) ruled_undecided: Vec<String>,
    /// The tier-1 and mutant ends records of the live call, for [`Search::write_records`].
    pub(super) records: Vec<(String, OutcomeRecord)>,
    pub(super) ends: Vec<(String, MutantEnds)>,
}

/// The test the fold reads for a cell of a program judged by its ruling that the waived phase
/// leaves undecided, or `None` for one it decides (a kill, a beside, no difference). A ruled
/// program's document judges an answer: it kills an answer it refutes and sets beside one it
/// accepts. Anything else is undecided, and the fold reads it as it reads an undecided cell of a
/// counting program, so it keeps the row undecided where nothing kills and never folds to
/// `survived`: a cell whose run gave no answer (a slot unknown, timed out or in error with no
/// slot distinguishing, or a failed run) as it is, and a difference whose answer the document
/// neither accepts nor refutes ([`WaivedVerdict::Undecided`]) with each slot that distinguished
/// read as unknown, since the difference from the baseline is no kill on such a program.
fn ruled_fold(test: &TestPlan, verdict: WaivedVerdict) -> Option<TestPlan> {
    let answered = match &test.run {
        TestRun::Compared(outcomes) => outcomes
            .iter()
            .all(|outcome| matches!(outcome, OracleOutcome::Agree | OracleOutcome::Distinguish)),
        TestRun::SkippedAfterKill => true,
        TestRun::Failed(_) => false,
    };
    match verdict {
        WaivedVerdict::NoDifference if !answered => Some(test.clone()),
        WaivedVerdict::Undecided => Some(TestPlan {
            test_id: test.test_id.clone(),
            run: match &test.run {
                TestRun::Compared(outcomes) => TestRun::Compared(
                    outcomes
                        .iter()
                        .map(|outcome| match outcome {
                            OracleOutcome::Distinguish => OracleOutcome::Unknown,
                            other => *other,
                        })
                        .collect(),
                ),
                other => other.clone(),
            },
        }),
        _ => None,
    }
}

impl WaivedPhase {
    /// The live call's mutant run, if the phase made one.
    pub(super) fn mutant(&self) -> Option<&MutantRun> {
        self.call.as_ref().map(|(_, _, live)| &live.mutant)
    }

    /// The first program of the phase that kills, in `FLOW.toml`'s order: the first of
    /// [`Self::kept`] whose test kills (the others are undecided cells of programs judged by their
    /// ruling).
    pub(super) fn killer(&self) -> Option<usize> {
        self.kept
            .iter()
            .zip(&self.plan.tests)
            .find(|(_, test)| test.run.kills())
            .map(|(c, _)| *c)
    }

    /// Whether the phase gives the fold a test: its call failed in no mutant scope, and some
    /// waived program kills or some program judged by its ruling is undecided.
    pub(super) fn folds(&self) -> bool {
        self.plan.mutant_failure.is_none() && !self.kept.is_empty()
    }
}

impl Search<'_, '_> {
    /// Whether this search runs the waived phase: the flow has a waived program whose waiver's
    /// deviation holds (a selected one, under a selection), and this is a search of the programs,
    /// first-kill or `--full`, or its `--verify` (no cell or grammar mutation).
    pub(super) fn waived_phase(&self) -> bool {
        !self.waived_order().is_empty()
            && matches!(self.mode, RunMode::Search | RunMode::Verify)
            && self.within.is_none()
            && self.within_case.is_none()
            && !self.in_grammar
            && self.starts.is_empty()
            && self.excluded.is_empty()
    }

    /// The ids of every waived program (candidates from [`Search::waived_from`]), whose sides
    /// kink-campaign's ticket rule leaves to this phase (`BaselineRunner::call_ordered`): their
    /// reference is the case's stated value, not the baseline's slot, and a mutant's ticket on
    /// them is judged here (`mutant_at_ticket`).
    pub(super) fn waived_ids(&self) -> BTreeSet<String> {
        self.candidates[self.waived_from..]
            .iter()
            .map(|candidate| candidate.id.to_owned())
            .collect()
    }

    /// The waived programs the waived phase judges, in `FLOW.toml`'s order: every one, or, under
    /// a selection of programs (`run --full --program`), the selected ones, as O holds the
    /// selected counting programs alone.
    pub(super) fn waived_order(&self) -> Vec<usize> {
        (self.waived_from..self.candidates.len())
            .filter(|&c| self.selected_candidate(c))
            .collect()
    }

    /// Whether the row of an empty O `order` is the waived phase's alone: a selection of
    /// programs (`run --full --program`, which `--verify` refuses) that holds no counting program
    /// but some waived program the phase judges ([`Self::waived_phase`]). No counting program
    /// can kill there, so the fold is the waived programs' kills alone, as it is after an O that
    /// kills nothing. Every other empty O is the corpus error `no-comparable-program`, a
    /// selection's restated as [`NO_SELECTED_PROGRAM`] (`session::on_selection`).
    pub(super) fn waived_alone(&self, order: &[usize]) -> bool {
        order.is_empty() && self.selection.is_some() && self.waived_phase()
    }

    /// Whether tier 1's `decision` leaves the waived phase to run live: it decides no kill (or
    /// the empty O of a row the phase alone decides, [`Self::waived_alone`]), the search runs the
    /// phase ([`Self::waived_phase`]), and some waived program's verdict is not decided by its
    /// valid records ([`Self::waived_cells`]).
    pub(super) fn needs_waived(&self, decision: &Tier1, identity: Option<Sha256Digest>) -> bool {
        // A first-kill row runs the phase only where no counting program kills; a full row on
        // every row, since it holds every cell.
        let runs = match decision {
            Tier1::Decided { killer: None, .. } => true,
            Tier1::Decided {
                killer: Some(_), ..
            } => self.schedule == ScheduleMode::Full,
            Tier1::Empty => self.waived_alone(&[]),
            Tier1::Call { .. } => false,
        };
        self.waived_phase() && runs && !self.waived_cells(identity).1.is_empty()
    }

    /// The one decision of a waived program's kill (module documentation): candidate `c`, a
    /// waived program at its waiver's reaches (condition 1, [`Search::waived_from`]), whose test
    /// ran as `run` by the comparison every kill uses (condition 2: a proved `Distinguish`), and
    /// the mutant's ends record of the request `ends` (condition 3, the ruling against them).
    pub(super) fn waived_verdict(
        &self,
        c: usize,
        run: &TestRun,
        ends: Option<&MutantEnds>,
    ) -> WaivedVerdict {
        let differs = matches!(run, TestRun::Compared(outcomes)
            if outcomes.contains(&OracleOutcome::Distinguish));
        // A determinacy kill on a program judged by its ruling (a8's ruling on DEEPREVIEW Q3,
        // 2026-12-11): a mutant whose run reads a host-chosen open value where the baseline
        // reads none makes the answer depend on the host, not on the input, a defect of the run
        // whatever the document says of answers, so it kills as on any other program.
        if self.ruled(c) && determinacy_distinguishes(&self.slot_names(), run) {
            return WaivedVerdict::Kills;
        }
        self.waived_verdict_under(c, differs, ends, Some(&self.spec.result))
    }

    /// [`Self::waived_verdict`] under a view of the run: `differs`, whether the mutant's answer
    /// differs from the baseline's under it (condition 2, its proved kill), and `view`, the
    /// cells it reads of an end, against which the ruling is checked (condition 3: each mutant
    /// end projected by `view`, each cell it leaves out `\top`, matched as a left-out cell is,
    /// `crate::expect::ends`). The run's own view is the second slot (`self.spec.result`); a
    /// listed projection's is its own cells ([`Search::project_row`]), and `None` where it reads
    /// no cell of the end the ruling's patterns could be checked against (a `trace` projection,
    /// an acceptance, a count, a front end's view), which leaves the ruling undecided there.
    pub(super) fn waived_verdict_under(
        &self,
        c: usize,
        differs: bool,
        ends: Option<&MutantEnds>,
        view: Option<&crate::observed::ResultProjection>,
    ) -> WaivedVerdict {
        debug_assert!(c >= self.waived_from, "a waived program's candidate");
        if !differs {
            return WaivedVerdict::NoDifference;
        }
        // A program judged by its ruling (module documentation): the ruling states which answers
        // it accepts, tickets included, so an answer it refutes is wrong, a ticket too, one it
        // accepts is beside, and one it neither accepts nor refutes is undecided.
        if self.ruled(c) {
            let ruling = view.map_or(ExpectationVerdict::Inconclusive, |view| {
                self.mutant_ruling(c, ends, view)
            });
            return match ruling {
                ExpectationVerdict::Met => WaivedVerdict::Beside,
                ExpectationVerdict::Unmet => WaivedVerdict::Kills,
                ExpectationVerdict::Inconclusive => WaivedVerdict::Undecided,
            };
        }
        // A ticket answer is never a kill (module documentation): a mutant whose run ends where
        // the flow declares the definition gives no value yet is incomplete there, not wrong,
        // whatever the ruling says of a ticket.
        if self.mutant_at_ticket(ends) {
            return WaivedVerdict::Undecided;
        }
        let ruling = view.map_or(ExpectationVerdict::Inconclusive, |view| {
            self.mutant_ruling(c, ends, view)
        });
        match ruling {
            ExpectationVerdict::Unmet => WaivedVerdict::Kills,
            ExpectationVerdict::Met => WaivedVerdict::Fix,
            ExpectationVerdict::Inconclusive => WaivedVerdict::Undecided,
        }
    }

    /// The waived programs' cells as the stores hold them: each waived program whose valid
    /// record decides its verdict with no run ([`Self::waived_verdict`]), with the record and,
    /// for a difference, the mutant's ends record that serves its bound of polls; then the
    /// waived programs that must run live (no valid record, or a difference with no ends
    /// record), both in `FLOW.toml`'s order. Under `--verify`, which decides nothing from the
    /// stores, every waived program runs live, and its records are re-proved against that run
    /// (`Search::verify_records`).
    #[allow(clippy::type_complexity)]
    pub(super) fn waived_cells(
        &self,
        identity: Option<Sha256Digest>,
    ) -> (Vec<(usize, OutcomeRecord, Option<MutantEnds>)>, Vec<usize>) {
        let order = self.waived_order();
        if self.mode == RunMode::Verify {
            return (Vec::new(), order);
        }
        let (records, _) = self.valid_records(identity, &order, &mut Map::new());
        let (mut cached, mut live) = (Vec::new(), Vec::new());
        for c in order {
            let Some((_, record)) = records.iter().find(|(r, _)| *r == c) else {
                live.push(c);
                continue;
            };
            let differs = matches!(record.test_run(), TestRun::Compared(outcomes)
                if outcomes.contains(&OracleOutcome::Distinguish));
            if !differs {
                cached.push((c, record.clone(), None));
                continue;
            }
            let candidate = &self.candidates[c];
            let ends = self
                .ends
                .as_ref()
                .zip(identity)
                .and_then(|(store, identity)| store.read(identity, &candidate.digest.to_string()))
                .filter(|ends| ends.polls.serves(self.poll_bound(candidate)));
            match ends {
                Some(ends) => cached.push((c, record.clone(), Some(ends))),
                None => live.push(c),
            }
        }
        (cached, live)
    }

    /// The waived phase (module documentation): every waived program's verdict, from its valid
    /// records where they decide it and otherwise from one call over the rest under
    /// [`ScheduleMode::Full`] (`generation`, which a row that needs that call has).
    pub(super) fn waived_kill(
        &mut self,
        generation: Option<&CandidateGeneration<'_>>,
        identity: Option<Sha256Digest>,
    ) -> Result<WaivedPhase, CorpusError> {
        let (stored, order) = self.waived_cells(identity);
        let mut judged = stored
            .iter()
            .map(|(c, record, ends)| {
                let run = record.test_run();
                let verdict = self.waived_verdict(*c, &run, ends.as_ref());
                (
                    *c,
                    TestPlan {
                        test_id: self.candidates[*c].id.to_owned(),
                        run,
                    },
                    verdict,
                )
            })
            .collect::<Vec<_>>();
        let cached = stored
            .into_iter()
            .map(|(c, record, _)| (c, record))
            .collect::<Vec<_>>();
        let (mut call, mut records, mut ends) = (None, Vec::new(), Vec::new());
        let mut plan = MutantPlan {
            selection: None,
            mutant_id: MutantId(0),
            tests: Vec::new(),
            mutant_failure: None,
            claims: Withdrawal::default(),
            inconsistent_pairs: Vec::new(),
        };
        if !order.is_empty() {
            let generation = generation
                .expect("a row whose waived programs need a run resolves live (`needs_waived`)");
            let schedule = std::mem::replace(&mut self.schedule, ScheduleMode::Full);
            let ran = std::mem::replace(&mut self.mutant_ran, false);
            let (wall_ms, result) = self.call(generation, &order, &EditTarget::default());
            self.schedule = schedule;
            self.mutant_ran = ran;
            let live = result?;
            for test in &live.mutant.plan.tests {
                let Some(c) = self.position(&test.test_id) else {
                    continue;
                };
                let request = live
                    .mutant
                    .evidence
                    .iter()
                    .find(|evidence| evidence.test_id == test.test_id)
                    .and_then(|evidence| {
                        MutantEnds::of_request(self.candidates[c].id, &test.run, evidence)
                    });
                let verdict = self.waived_verdict(c, &test.run, request.as_ref());
                judged.push((c, test.clone(), verdict));
            }
            let causes = entry_causes(
                &live,
                self.runner.end_reader(),
                &self.slot_names(),
                self.manifest.budget,
            );
            let opens = entry_opens(&live);
            records = self.live_records(&live.mutant, &live.differences, &causes, &opens);
            ends = self.live_ends(&live.mutant);
            plan = MutantPlan {
                tests: Vec::new(),
                ..live.mutant.plan.clone()
            };
            call = Some((order, wall_ms, live));
        }
        judged.sort_by_key(|(c, ..)| *c);
        let (mut fixes, mut undecided, mut kept) = (Vec::new(), Vec::new(), Vec::new());
        let (mut beside, mut ruled_undecided) = (Vec::new(), Vec::new());
        for (c, test, verdict) in judged {
            // A cell of a program judged by its ruling that the document neither kills nor sets
            // beside stays undecided, and the fold reads it as such ([`ruled_fold`]).
            if self.ruled(c)
                && let Some(undecided) = ruled_fold(&test, verdict)
            {
                kept.push(c);
                plan.tests.push(undecided);
                ruled_undecided.push(test.test_id);
                continue;
            }
            match verdict {
                WaivedVerdict::Kills => {
                    kept.push(c);
                    plan.tests.push(test);
                }
                WaivedVerdict::Fix => fixes.push(test.test_id),
                WaivedVerdict::Undecided if self.ruled(c) => ruled_undecided.push(test.test_id),
                WaivedVerdict::Undecided => undecided.push(test.test_id),
                WaivedVerdict::Beside => beside.push(test.test_id),
                WaivedVerdict::NoDifference => {}
            }
        }
        Ok(WaivedPhase {
            cached,
            call,
            kept,
            plan,
            fixes,
            undecided,
            beside,
            ruled_undecided,
            records,
            ends,
        })
    }

    /// Whether the mutant's ends record `ends` has an end of an end the flow declares incomplete
    /// (`crate::admit::InputSession::ends_at_ticket`): each end projected to its observable cells
    /// (`projected::project_observable`), as a baseline's end is read for its row's `incomplete`,
    /// and, under a `[stop]`, only the ends no path reached at its last stop, the ends at which no
    /// rule applies. False with no record or no end, where the ruling is inconclusive anyway.
    fn mutant_at_ticket(&self, ends: Option<&MutantEnds>) -> bool {
        let Some(ends) = ends else {
            return false;
        };
        let Ok(patterns) = ends.patterns() else {
            return false;
        };
        let stop = self.manifest.stop.is_some();
        let own = patterns
            .iter()
            .enumerate()
            .filter(|(index, _)| !stop || !ends.stop_ends.contains(index))
            .map(|(_, end)| crate::projected::project_observable(&self.spec.result, end))
            .collect::<Vec<_>>();
        !own.is_empty() && self.inputs.ends_at_ticket(&own)
    }

    /// The ruling's verdict on candidate `c`'s mutant ends `ends` (the record of its request,
    /// live or stored): its expectations, with no waiver, checked against every end of the run,
    /// each projected by `view` (`crate::projected::project`: the counter erased, the cells it
    /// leaves out as `\top`); under the flow's second slot, the side a baseline's expectation is
    /// checked against (`crate::results::record_final_configuration`), as KORE text; under a
    /// projection's cells, some of the record's, the end as that projection sees it, whose
    /// left-out cells the matcher reads as stating nothing. Inconclusive where the
    /// mutant has no such ends (no record: a run the clock or its bounds cut, a failed one; ends
    /// that are not every end of the run; ends that are not data under the baseline's
    /// definition), as the check is for a baseline with no ends.
    fn mutant_ruling(
        &self,
        c: usize,
        ends: Option<&MutantEnds>,
        view: &crate::observed::ResultProjection,
    ) -> ExpectationVerdict {
        let Some(ends) = ends.filter(|ends| ends.complete && ends.across.mutant.is_none()) else {
            return ExpectationVerdict::Inconclusive;
        };
        let Ok(patterns) = ends.patterns() else {
            return ExpectationVerdict::Inconclusive;
        };
        let texts = patterns
            .iter()
            .map(|end| crate::projected::project(view, end).to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let observable_texts = patterns
            .iter()
            .map(|end| crate::projected::project_observable(view, end).to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let ends = Baseline {
            class: ResultClass::Comparable.as_str(),
            cause: None,
            ends: Some(texts.iter().map(String::as_str).collect()),
            observable_ends: Some(observable_texts.iter().map(String::as_str).collect()),
        };
        let program = &self.manifest.programs[self.candidates[c].index];
        self.inputs
            .ruling(program, ends, self.manifest.stop.as_ref())
            .unwrap_or(ExpectationVerdict::Inconclusive)
    }

    /// What the waived phase adds to its row besides its fold: its call (`calls`), its programs'
    /// executed entries (`killer` the row's killer, named on its entry when the phase ran it),
    /// cached and live, their open applications, its records (written under `identity`), and the
    /// row's `waiver_fixes` and `waiver_undecided` members. A row a counting program kills (a
    /// `--full` row, whose waived phase runs on every row) has no `waiver_fixes`: a candidate fix
    /// is an edit only the ruling tells apart from the specification, and there a counting
    /// program's answer differs too, so the edit is no correction to apply; first-kill, which runs
    /// no waived program there, says the same. Its `waiver_undecided` cells stay, as every cell
    /// of a full row does.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn waived_row(
        &mut self,
        identity: Option<Sha256Digest>,
        mutation: &Mutation,
        row: &mut Map<String, Value>,
        phase: &WaivedPhase,
        killer: Option<usize>,
        calls: &mut Calls,
        executed: &mut Vec<Value>,
        opens: &mut BTreeMap<String, Undecided>,
    ) {
        let counted = killer.is_some_and(|k| k < self.waived_from);
        let killer = killer
            .filter(|k| *k >= self.waived_from)
            .map(|k| self.candidates[k].id);
        executed.extend(
            phase
                .cached
                .iter()
                .map(|(c, record)| self.cached_entry(*c, record)),
        );
        opens.extend(cached_opens(&phase.cached, |c| self.candidates[c].id));
        self.stats.programs_from_cache += phase.cached.len();
        if let Some((order, wall_ms, live)) = &phase.call {
            super::kill::record_row_infrastructure_detail(row, &live.mutant);
            calls.push((
                order.clone(),
                json!(status_name(live.mutant.report.status)),
                *wall_ms,
            ));
            executed.extend(executed_entries(
                live,
                self.runner.end_reader(),
                &self.slot_names(),
                self.manifest.budget,
                killer,
            ));
            opens.extend(entry_opens(live));
        }
        // `--verify` writes no record: it compares them (`Search::verify_records`).
        if self.mode != RunMode::Verify {
            self.write_records(identity, mutation, row, &phase.records, &phase.ends, None);
        }
        if !phase.fixes.is_empty() && !counted {
            row.insert("waiver_fixes".into(), json!(phase.fixes));
        }
        if !phase.undecided.is_empty() {
            row.insert("waiver_undecided".into(), json!(phase.undecided));
        }
        // Absent where no program judged by its ruling differs, so a flow without `[ruled]` has
        // the rows it had.
        if !phase.beside.is_empty() {
            row.insert("ruled_beside".into(), json!(phase.beside));
        }
        if !phase.ruled_undecided.is_empty() {
            row.insert("ruled_undecided".into(), json!(phase.ruled_undecided));
        }
    }

    /// Whether candidate `c` is a program judged by its ruling (`[ruled]`): a candidate of the
    /// waived phase whose program counts, which a waived one never does
    /// (`crate::results::counts`).
    pub(super) fn ruled(&self, c: usize) -> bool {
        c >= self.waived_from && crate::results::counts(&self.rows[self.candidates[c].index].row)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plan(run: TestRun) -> TestPlan {
        TestPlan {
            test_id: "cases/ruled.toml".to_owned(),
            run,
        }
    }

    /// The fold of a ruled program's cell by [`ruled_fold`]: an agreement, a pruned cell's
    /// among them (agreement pruning gives `agree` in every slot, complete), is decided and adds
    /// nothing to the fold, never an undecided cell; a cell with no answer (an unknown or timed
    /// out slot, a run refused at an undecided sentence or a short-circuited reading) is folded
    /// as it is;
    /// a difference the document cannot judge is folded with its distinguishing slots unknown;
    /// a kill and a beside are decided by the phase itself.
    #[test]
    fn a_ruled_cell_folds_undecided_only_where_the_document_does_not_decide_it() {
        use OracleOutcome::{Agree, Distinguish, Timeout, Unknown};
        use kink_campaign::ExecutionFailureKind;
        let agree = plan(TestRun::Compared(vec![Agree, Agree]));
        assert_eq!(ruled_fold(&agree, WaivedVerdict::NoDifference), None);
        let open = plan(TestRun::Compared(vec![Agree, Unknown]));
        assert_eq!(
            ruled_fold(&open, WaivedVerdict::NoDifference),
            Some(open.clone())
        );
        let timed = plan(TestRun::Compared(vec![Timeout, Timeout]));
        assert_eq!(
            ruled_fold(&timed, WaivedVerdict::NoDifference),
            Some(timed.clone())
        );
        // A run its watch refused (an undecided sentence of the text, a short-circuited reading)
        // gave no answer: folded as it is, an unknown cell of the fold.
        for kind in [
            ExecutionFailureKind::UndecidedText { ticket: "KK-T" },
            ExecutionFailureKind::ShortCircuitReading,
        ] {
            let refused = plan(TestRun::Failed(kind));
            assert_eq!(
                ruled_fold(&refused, WaivedVerdict::NoDifference),
                Some(refused.clone())
            );
        }
        let differs = plan(TestRun::Compared(vec![Distinguish, Unknown]));
        assert_eq!(
            ruled_fold(&differs, WaivedVerdict::Undecided),
            Some(plan(TestRun::Compared(vec![Unknown, Unknown])))
        );
        for decided in [WaivedVerdict::Kills, WaivedVerdict::Beside] {
            assert_eq!(ruled_fold(&differs, decided), None);
        }
    }

    /// DEEPREVIEW Q3: the determinacy slot is read by its name. It distinguishes only where the
    /// flow has the slot and its outcome is `distinguish`; an end slot's difference is not one,
    /// and a run with no comparison has none. A ruled cell it distinguishes is a kill, which the
    /// fold reads as it is (no undecided cell).
    #[test]
    fn a_ruled_cell_reads_the_determinacy_slot_by_name() {
        use OracleOutcome::{Agree, Distinguish, Unknown};
        let slots = ["end", crate::report::DETERMINACY_SLOT];
        let open = TestRun::Compared(vec![Unknown, Distinguish]);
        assert!(determinacy_distinguishes(&slots, &open));
        assert!(!determinacy_distinguishes(
            &slots,
            &TestRun::Compared(vec![Distinguish, Agree])
        ));
        assert!(!determinacy_distinguishes(&["end", "observations"], &open));
        assert!(!determinacy_distinguishes(&slots, &TestRun::SkippedAfterKill));
        assert_eq!(ruled_fold(&plan(open), WaivedVerdict::Kills), None);
    }
}
