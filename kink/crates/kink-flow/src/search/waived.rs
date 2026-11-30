//! A waived program's kill: the first-kill search's waived phase.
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
//! complete whole-term side, say) is neither, and is reported too (`waiver_undecided`).
//!
//! Such programs are candidates after the counting ones ([`Search::waived_from`]) and outside
//! O, so tier 1, `--full`, `--verify`, the recorded killer's call alone, the projections, the
//! kill matrix's cells and grammar mutations judge without them, as before the rule. Only the
//! first-kill search of a rule mutation runs them, once no counting program kills: one call over
//! every waived program under [`ScheduleMode::Full`], so that a candidate fix does not hide a
//! later program's kill; each difference is judged by the ruling against the mutant's ends, and
//! the tests the fold reads are the differences the ruling refutes, the kills, alone: an
//! agreement, an undecided run or a fix of a waived program moves no status. The fold is
//! kink-campaign's own (`derive_mutant_report`) over the counting programs' plan then those tests,
//! so a waived program's kill is the row's only where no counting program killed, and its killer
//! is the first in `FLOW.toml`'s order. No tier-1 record or mutant ends record is read or written
//! for a waived program: whether a difference kills rests on the case's expectation, which is in
//! no key, so a stored outcome could not say it.

use super::*;
use crate::expect::{Baseline, ExpectationVerdict};

/// What the waived phase of a first-kill row gave ([`Search::waived_kill`]).
pub(super) struct WaivedPhase {
    /// The call's programs (candidate indices) and its wall time.
    pub(super) order: Vec<usize>,
    pub(super) wall_ms: u64,
    pub(super) live: LiveCall,
    /// The candidates of the tests the fold reads, in the call's plan order: the differences
    /// whose mutant ends the ruling refutes, the waived programs' kills.
    pub(super) kept: Vec<usize>,
    /// The call's plan with only those tests (empty where the phase kills nothing).
    pub(super) plan: MutantPlan,
    /// The programs whose mutant ends differ and meet the ruling: candidate fixes.
    pub(super) fixes: Vec<String>,
    /// The programs whose mutant ends differ and the ruling's check cannot judge.
    pub(super) undecided: Vec<String>,
}

impl Search<'_, '_> {
    /// Whether this search runs the waived phase: the flow has a waived program whose waiver's
    /// deviation holds, and this is the first-kill search of every program (no `--full`,
    /// `--verify`, selection, cell or grammar mutation).
    pub(super) fn waived_phase(&self) -> bool {
        self.waived_from < self.candidates.len()
            && self.mode == RunMode::Search
            && self.schedule == ScheduleMode::FirstKill
            && self.within.is_none()
            && self.within_case.is_none()
            && self.selection.is_none()
            && self.starts.is_empty()
            && self.excluded.is_empty()
    }

    /// Whether tier 1's `decision` leaves the waived phase to run: it decides no kill, and the
    /// search runs the phase ([`Self::waived_phase`]).
    pub(super) fn needs_waived(&self, decision: &Tier1) -> bool {
        self.waived_phase() && matches!(decision, Tier1::Decided { killer: None, .. })
    }

    /// The waived phase (module documentation): one call over every waived program under
    /// [`ScheduleMode::Full`], each difference judged by the ruling against the mutant's ends.
    pub(super) fn waived_kill(
        &mut self,
        generation: &CandidateGeneration<'_>,
    ) -> Result<WaivedPhase, CorpusError> {
        let order = (self.waived_from..self.candidates.len()).collect::<Vec<_>>();
        let schedule = std::mem::replace(&mut self.schedule, ScheduleMode::Full);
        let ran = std::mem::replace(&mut self.mutant_ran, false);
        let (wall_ms, result) = self.call(generation, &order);
        self.schedule = schedule;
        self.mutant_ran = ran;
        let live = result?;
        let mut plan = live.mutant.plan.clone();
        let (mut fixes, mut undecided, mut kept) = (Vec::new(), Vec::new(), Vec::new());
        plan.tests.retain(|test| {
            let Some(c) = self.position(&test.test_id) else {
                return false;
            };
            let differs = matches!(&test.run, TestRun::Compared(outcomes)
                if outcomes.contains(&OracleOutcome::Distinguish));
            // Only a kill is folded: an agreement, an undecided or failed run, a candidate fix
            // and a difference the ruling cannot judge leave the row as the counting programs
            // give it, since the rule says only when such a program kills.
            let keep = differs
                && match self.mutant_ruling(&live, c) {
                    ExpectationVerdict::Unmet => true,
                    ExpectationVerdict::Met => {
                        fixes.push(test.test_id.clone());
                        false
                    }
                    ExpectationVerdict::Inconclusive => {
                        undecided.push(test.test_id.clone());
                        false
                    }
                };
            if keep {
                kept.push(c);
            }
            keep
        });
        Ok(WaivedPhase {
            order,
            wall_ms,
            live,
            kept,
            plan,
            fixes,
            undecided,
        })
    }

    /// The ruling's verdict on candidate `c`'s mutant ends in `live`: its expectations, with no
    /// waiver, checked against the first complete whole-term (or cells) side of the mutant's
    /// evidence, the side of the slot projection a baseline's expectation is checked against
    /// (`crate::results::record_final_configuration`), as KORE text in the form the campaign
    /// report gives a baseline's. Inconclusive where the mutant has no such side (a run the
    /// clock or its bounds cut, a failed one, a one-sided kill), as the check is for a baseline
    /// with no ends.
    fn mutant_ruling(&self, live: &LiveCall, c: usize) -> ExpectationVerdict {
        use kink_campaign::{FinalResult, OracleSide, OracleValue, SideRun};
        let candidate = &self.candidates[c];
        let program = &self.manifest.programs[candidate.index];
        let ends = live
            .mutant
            .evidence
            .iter()
            .find(|evidence| evidence.test_id == candidate.id)
            .and_then(|evidence| match &evidence.run {
                SideRun::Sides { sides } => sides.iter().find_map(|side| match side {
                    OracleSide::Normal(OracleValue::FinalResult(FinalResult::WholeTerm(ends))) => {
                        Some(ends)
                    }
                    _ => None,
                }),
                SideRun::Failed(_) => None,
            });
        let Some(ends) = ends else {
            return ExpectationVerdict::Inconclusive;
        };
        let texts = ends.iter().map(ToString::to_string).collect::<Vec<_>>();
        let ends = Baseline {
            class: ResultClass::Comparable.as_str(),
            cause: None,
            ends: Some(texts.iter().map(String::as_str).collect()),
        };
        self.inputs
            .ruling(program, ends, self.manifest.stop.as_ref())
            .unwrap_or(ExpectationVerdict::Inconclusive)
    }

    /// What the waived phase adds to its row besides its fold: its call (`calls`), its tests'
    /// executed entries (`killer` the row's killer, named on its entry when the phase ran it),
    /// their open applications, and the row's `waiver_fixes` and `waiver_undecided` members.
    pub(super) fn waived_row(
        &self,
        row: &mut Map<String, Value>,
        phase: &WaivedPhase,
        killer: Option<usize>,
        calls: &mut Calls,
        executed: &mut Vec<Value>,
        opens: &mut BTreeMap<String, Undecided>,
    ) {
        calls.push((
            phase.order.clone(),
            json!(status_name(phase.live.mutant.report.status)),
            phase.wall_ms,
        ));
        let killer = killer
            .filter(|k| *k >= self.waived_from)
            .map(|k| self.candidates[k].id);
        executed.extend(executed_entries(
            &phase.live,
            self.runner.end_reader(),
            &self.slot_names(),
            self.manifest.budget,
            killer,
        ));
        opens.extend(entry_opens(&phase.live));
        Self::waived_members(row, phase);
    }

    /// The row's `waiver_fixes` and `waiver_undecided` members from the waived phase, each present
    /// only where it names a program.
    fn waived_members(row: &mut Map<String, Value>, phase: &WaivedPhase) {
        if !phase.fixes.is_empty() {
            row.insert("waiver_fixes".into(), json!(phase.fixes));
        }
        if !phase.undecided.is_empty() {
            row.insert("waiver_undecided".into(), json!(phase.undecided));
        }
    }
}
