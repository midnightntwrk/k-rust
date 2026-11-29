//! `run --jobs`: the lead of each mutation to come, made ahead on worker threads while the
//! calling thread runs the mutations before it ([`Leads`]).

use super::*;
use crate::jobs::{Admission, Drawn, LeadRuns};
use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex, PoisonError};

/// What a worker's campaign call gave, as the jobs' queueing reads it.
///
/// A call under a test limit (kink-campaign `BaselineSession::with_mutant_test_limit`) plans the
/// tests past its limit as `TestRun::SkippedAfterKill`, the variant a first-kill call plans the
/// tests after its kill with: the plan tells them apart by place alone. Either way the test did
/// not run, and once one test of a plan is skipped every later one is (the limit and a kill both
/// hold from then on), so the tests that ran are the plan's prefix before its first skip, and
/// whether one of them killed is all that is read of their outcomes.
#[derive(Clone, Debug)]
pub(super) struct CallRead {
    /// The call's order: its plan's program ids.
    pub(super) order: Vec<String>,
    /// Whether the mutant was refused before any test ran.
    pub(super) refused: bool,
    /// Whether some test the call ran killed.
    pub(super) killed: bool,
    /// How many tests of `order` the call ran, from its start.
    pub(super) ran: usize,
}

/// What every worker's campaign call is made with besides its own inputs: the command's
/// specification, manifest and depth, the baseline's rule authors, the schedule and the
/// search's call options ([`Search::call_options`]).
pub(super) struct WorkerParts<'a> {
    pub(super) spec: &'a AdmittedSpec,
    pub(super) manifest: &'a FlowManifest,
    pub(super) depth: std::num::NonZeroU64,
    pub(super) authors: &'a RuleAuthors,
    pub(super) schedule: ScheduleMode,
    pub(super) options: CampaignOptions,
}

/// One job's campaign call of the mutant of `generation` over `tests` (of the programs
/// `candidates`, in that order), under the stop sets `stops`, on a fresh runner whose session is
/// `session` (a fork of the command's, kink-campaign `BaselineSession::fork`), each mutant
/// running at most `limit` tests of the call's own order (the witness order under first-kill,
/// the given order under `--full`) and, under a limit, keeping its load; what the call gave ([`CallRead`], `None` when the call was
/// refused) and the session, or `None` when no runner was made.
pub(super) fn worker_call<'a>(
    parts: &WorkerParts<'a>,
    generation: &CandidateGeneration<'_>,
    candidates: &[&Candidate<'_>],
    tests: Vec<TestCase>,
    stops: &BTreeMap<String, BTreeSet<String>>,
    session: kink_campaign::BaselineSession<'a>,
    limit: Option<usize>,
) -> Option<(Option<CallRead>, kink_campaign::BaselineSession<'a>)> {
    // A lead keeps the mutant's load and check, which the call it leads takes in place of
    // loading again where it is shareable (kink-campaign `BaselineSession::with_mutant_load_kept`).
    let session = match limit {
        Some(limit) => session
            .with_mutant_test_limit(limit)
            .with_mutant_load_kept(),
        None => session,
    };
    let worker = BaselineRunner::with_depth(parts.spec, parts.manifest, parts.depth)
        .ok()?
        .with_session(session);
    let mut first = |compiled: &CompiledEdit| {
        let read = EditWitness::of(compiled, parts.authors);
        match parts.schedule {
            ScheduleMode::FirstKill => candidates
                .iter()
                .filter(|candidate| witnesses(candidate, &read))
                .map(|candidate| candidate.id.to_owned())
                .collect(),
            ScheduleMode::Full => BTreeSet::new(),
        }
    };
    let run = worker
        .call_ordered(
            &tests,
            std::slice::from_ref(generation),
            &parts.options,
            &mut first,
            &kink_campaign::MutantStarts::new(),
            stops,
        )
        .ok();
    let read = run.and_then(|run| {
        let mutant = run.mutants.first()?;
        let plan = &mutant.plan;
        let ran = plan
            .tests
            .iter()
            .take_while(|test| test.run != kink_campaign::TestRun::SkippedAfterKill)
            .collect::<Vec<_>>();
        Some(CallRead {
            order: plan.tests.iter().map(|test| test.test_id.clone()).collect(),
            refused: plan.mutant_failure.is_some(),
            killed: ran.iter().any(|test| test.run.kills()),
            ran: ran.len(),
        })
    });
    Some((read, worker.into_session()))
}

/// A lead made ahead for one mutation ([`Leads`]): the call (its programs, candidate indices in
/// corpus order) it was made for, what that worker's call gave, and the worker's session, which
/// keeps the mutant runs it made.
pub(super) struct Lead<'a> {
    pub(super) order: Vec<usize>,
    pub(super) read: Option<CallRead>,
    pub(super) session: kink_campaign::BaselineSession<'a>,
    /// The admission's count of the mutant's load the session holds, while it is held unadopted.
    pub(super) held: Option<crate::jobs::Held>,
    /// The runs the session keeps, drawn from the leads' budget until the call that takes them
    /// ends ([`LeadRuns`]).
    pub(super) drawn: Option<Drawn>,
}

/// A lead waiting for a worker: the mutation's turn (its place among the selected mutations),
/// its resolution, the call's programs and their candidates, tests and stop sets, and the fork
/// of the command's session it runs on.
pub(super) struct LeadJob<'a, 'r> {
    turn: usize,
    resolved: &'r ResolvedMutation,
    order: Vec<usize>,
    candidates: Vec<Candidate<'a>>,
    tests: Vec<TestCase>,
    stops: BTreeMap<String, BTreeSet<String>>,
    session: kink_campaign::BaselineSession<'a>,
}

/// The leads queued, in flight and made.
struct State<'a, 'r> {
    waiting: VecDeque<LeadJob<'a, 'r>>,
    running: BTreeSet<usize>,
    made: BTreeMap<usize, Lead<'a>>,
    /// Every turn a lead was queued for, so that none is queued twice.
    queued: BTreeSet<usize>,
    closed: bool,
}

/// The leads of the mutations to come (`run --jobs`): for each of the next `window` selected
/// mutations that would make a live call given the stores now, the first tests of its first
/// call (the lock's killer alone, when it names one with no valid record, else the call's own
/// order) are run on a worker thread ([`worker_call`] with a limit of the runs the lead drew, at
/// most [`LeadRuns::cap`]), on a fork of the command's session. At the mutation's turn the
/// calling thread takes its lead ([`Self::take`]): a lead still waiting is dropped and one in
/// flight is waited for. The call whose programs are the lead's then adopts the runs it kept
/// where they are inside k-rust's promise (kink-campaign `BaselineSession::adopt_mutant_runs`),
/// as it adopts the runs its own jobs make, and fans out whatever of its order the lead did not
/// run ([`Search::run_ahead`]); a lead of a guess the search does not follow is dropped unread.
///
/// Every lead is admitted by the command's [`Admission`], beside the jobs of the calls' own
/// pools and after them ([`Admission::enter_ahead`]), so the command never has more than its
/// ceiling of jobs in flight, and a lead never takes a slot a call's job waits for.
///
/// The runs the leads hold. A lead's session keeps every mutant run it made until its turn takes
/// them, and the command's session then holds them until the call that took them ends. Nothing
/// else bounds them: a run's evidence and its stepped cache are as large as the run made them,
/// which no declared peak names (RUNMEM, the `--full` parent that held every program's run of a
/// row, was this growth). So they are bounded by their count, over every lead in flight, made and
/// taken: before it starts, a lead draws at most `cap` runs of the one `budget`
/// ([`LeadRuns`]), and none while the budget is spent; it runs at most what it drew (its test
/// limit); once made it gives back what its session does not keep ([`Drawn::settle`]: a
/// first-kill lead that killed early, a refused mutant, a run not kept); and what it keeps is
/// given back once its turn has taken it and that call has ended, or once it is dropped. The
/// leads' runs held are then at most `budget` at every moment, whatever the window, the cap, the
/// corpus's size or the mutations' outcomes. The memory is still read when a lead is admitted,
/// beside every job in flight and every load held.
pub(super) struct Leads<'a, 'r> {
    admission: Arc<Admission>,
    window: usize,
    runs: LeadRuns,
    state: Mutex<State<'a, 'r>>,
    changed: Condvar,
}

/// Closes its leads once dropped ([`Leads::closing`]), so that no worker waits for ever after the
/// calling thread has left its loop, however it left it.
pub(super) struct Closing<'q, 'a, 'r>(&'q Leads<'a, 'r>);

impl Drop for Closing<'_, '_, '_> {
    fn drop(&mut self) {
        self.0.close();
    }
}

/// A lead's turn in flight on a worker: dropped (the lead made, or its worker unwound), the turn
/// is in flight no more, so that a calling thread waiting for it never waits for ever.
struct Running<'q, 'a, 'r> {
    leads: &'q Leads<'a, 'r>,
    turn: usize,
    lead: Option<Lead<'a>>,
}

impl Drop for Running<'_, '_, '_> {
    fn drop(&mut self) {
        let mut state = self.leads.lock();
        state.running.remove(&self.turn);
        if let Some(lead) = self.lead.take()
            && !state.closed
        {
            state.made.insert(self.turn, lead);
        }
        self.leads.changed.notify_all();
    }
}

impl<'a, 'r> Leads<'a, 'r> {
    /// The leads of a command whose jobs `admission` admits, made at most `window` mutations
    /// ahead, holding at most `runs` ([`LeadRuns`]).
    pub(super) fn new(admission: Arc<Admission>, window: usize, runs: LeadRuns) -> Self {
        Self {
            admission,
            window,
            runs,
            state: Mutex::new(State {
                waiting: VecDeque::new(),
                running: BTreeSet::new(),
                made: BTreeMap::new(),
                queued: BTreeSet::new(),
                closed: false,
            }),
            changed: Condvar::new(),
        }
    }

    /// How many mutations ahead leads are made.
    pub(super) const fn window(&self) -> usize {
        self.window
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, State<'a, 'r>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether a lead was queued for `turn`.
    pub(super) fn queued(&self, turn: usize) -> bool {
        self.lock().queued.contains(&turn)
    }

    /// Queues `job` for a worker.
    pub(super) fn push(&self, job: LeadJob<'a, 'r>) {
        let mut state = self.lock();
        if state.closed || !state.queued.insert(job.turn) {
            return;
        }
        state.waiting.push_back(job);
        self.changed.notify_all();
    }

    /// The lead made for `turn`, the calling thread's mutation now: a lead still waiting is
    /// dropped, one in flight is waited for. Every lead of an earlier turn is dropped too.
    pub(super) fn take(&self, turn: usize) -> Option<Lead<'a>> {
        let mut state = self.lock();
        state.waiting.retain(|job| job.turn > turn);
        while state.running.contains(&turn) {
            state = self
                .changed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
        let lead = state.made.remove(&turn);
        state.made.retain(|&made, _| made > turn);
        lead
    }

    /// Ends the workers: no lead waiting is made, and each worker returns once its lead in
    /// flight is made (it is dropped unread).
    pub(super) fn close(&self) {
        let mut state = self.lock();
        state.closed = true;
        state.waiting.clear();
        state.made.clear();
        self.changed.notify_all();
    }

    /// A guard that closes the leads once dropped ([`Self::close`]).
    pub(super) const fn closing(&self) -> Closing<'_, 'a, 'r> {
        Closing(self)
    }

    /// One worker: makes the leads queued, one at a time, each once admitted, until
    /// [`Self::close`].
    pub(super) fn work(&self, parts: &WorkerParts<'a>) {
        loop {
            {
                let mut state = self.lock();
                while state.waiting.is_empty() && !state.closed {
                    state = self
                        .changed
                        .wait(state)
                        .unwrap_or_else(PoisonError::into_inner);
                }
                if state.closed {
                    return;
                }
            }
            // A lead is work ahead: it starts only where the memory holds it beside every job
            // in flight and every load held, never on the empty-pool rule alone, never while a
            // call's job waits, and with the runs it may make drawn from the leads' budget. It
            // waits for them before it takes its job, so a turn waiting for a lead in flight
            // never waits for a lead that waits for runs only a later turn gives back.
            let (entered, mut drawn) = self.admission.enter_ahead(self.runs);
            let job = {
                let mut state = self.lock();
                if state.closed {
                    return;
                }
                // The calling thread may have dropped it meanwhile, or another worker taken it.
                let Some(job) = state.waiting.pop_front() else {
                    continue;
                };
                state.running.insert(job.turn);
                job
            };
            let mut running = Running {
                leads: self,
                turn: job.turn,
                lead: None,
            };
            running.lead = make_lead(parts, job, drawn.runs()).map(|mut lead| {
                // The load it keeps counts against admission until the lead is dropped or taken.
                lead.held = lead
                    .session
                    .holds_mutant_load()
                    .then(|| self.admission.hold());
                // So do the runs it keeps, against the leads' budget.
                drawn.settle(lead.session.mutant_runs().len());
                lead.drawn = Some(drawn);
                lead
            });
            drop(entered);
            drop(running);
        }
    }
}

/// The lead of `job`, made on this thread ([`Leads`]), running at most `limit` tests; `None`
/// when its generation, its runner or its call could not be made.
fn make_lead<'a>(parts: &WorkerParts<'a>, job: LeadJob<'a, '_>, limit: usize) -> Option<Lead<'a>> {
    let generation = job
        .resolved
        .generation(parts.spec.validator.baseline())
        .ok()?;
    let candidates = job.candidates.iter().collect::<Vec<_>>();
    let (read, session) = worker_call(
        parts,
        &generation,
        &candidates,
        job.tests,
        &job.stops,
        job.session,
        Some(limit),
    )?;
    Some(Lead {
        order: job.order,
        read,
        session,
        held: None,
        drawn: None,
    })
}

impl<'a> Search<'a, '_> {
    /// What every worker's call is made with ([`WorkerParts`]).
    pub(super) fn worker_parts(&self) -> WorkerParts<'a> {
        let (spec, manifest, depth) = self.runner.parts();
        WorkerParts {
            spec,
            manifest,
            depth,
            authors: self.runner.authors(),
            schedule: self.schedule,
            options: self.call_options(),
        }
    }

    /// The lead of the mutation at `turn` ([`Leads`]), given the stores now: `None` unless the
    /// search would make a live call for it that a worker may make ahead, as
    /// [`Search::live_compiles`] guesses one (`run` with tier 1 on, a resolved rule mutation that
    /// is not unkillable, a non-empty O not gated, tier 1 not deciding it), every program of the
    /// call has its live baseline run stored, and every test of the call is built. The call is
    /// the lock's killer alone under first-kill when it has no valid record (README 5.6, tier
    /// 2), else every program of O with no valid record. A guess the search then does not follow
    /// costs a worker's run, never a row: a call adopts only a lead made for its own programs,
    /// and only runs of its own key.
    ///
    /// A test the call needs and no call has built yet is built here, on the calling thread
    /// ([`Search::test`]), so no worker builds one. Building a test writes nothing a row,
    /// record, lock or count reads: it only fills the search's store of built tests, which only
    /// [`Search::test`] and this function read. The test is a function of the program's row and
    /// inputs and of the specification, its value check a depth-0 run of the baseline that k-rust
    /// promises is the same on a used backend (a run the clock stopped is outside that promise, in
    /// the serial run as here); so the call at its turn takes the test the serial call builds
    /// then. A refusal (a corpus error of the call that asks) is not kept: the lead is not made,
    /// and the call builds the test again at its turn and meets the refusal there, as the serial
    /// call does, whatever was built before it. A guess the search does not follow costs only
    /// the build.
    pub(super) fn lead_job<'r>(
        &mut self,
        turn: usize,
        mutation: &Mutation,
        resolved: &'r ResolvedMutation,
    ) -> Option<LeadJob<'a, 'r>> {
        if self.tier1.is_none() || self.mode != RunMode::Search || resolved.reparses() {
            return None;
        }
        let baseline = self.spec.validator.baseline();
        if self.support.weakening(baseline, &resolved.patch).is_some() {
            return None;
        }
        resolved.generation(baseline).ok()?;
        let order = self.program_order();
        if order.is_empty() || self.gated() {
            return None;
        }
        let identity = crate::digest::resolved_identity(&self.spec.loaded.baseline, resolved);
        let (records, stored) = self.valid_records(identity, &order, &mut Map::new());
        let decision = self.tier1(&mutation.id, &order, &records, stored.as_ref());
        let known = match decision {
            Tier1::Call { records: true } => records.iter().map(|(c, _)| *c).collect(),
            Tier1::Call { records: false } => BTreeSet::new(),
            _ => return None,
        };
        let call = match self.schedule {
            ScheduleMode::FirstKill => self
                .recorded_candidate(&mutation.id)
                .filter(|k| !known.contains(k))
                .map(|k| vec![k]),
            ScheduleMode::Full => None,
        }
        .unwrap_or_else(|| {
            let live = order
                .iter()
                .copied()
                .filter(|c| !known.contains(c))
                .collect::<Vec<_>>();
            // Under `--full` the first call is the first slice of L ([`Search::full_slices`]).
            match self.schedule {
                ScheduleMode::FirstKill => live,
                ScheduleMode::Full => self.full_slices(&live).swap_remove(0),
            }
        });
        if call.is_empty() {
            return None;
        }
        // The worker runs no baseline, so that taking its lead never waits for one: every program
        // of the call has its live baseline run stored already (by `run`'s records, or by a call
        // before), which the fork holds.
        if !call
            .iter()
            .all(|&c| self.runner.holds_baseline_run_of(self.candidates[c].id))
        {
            return None;
        }
        // Each test not built yet is built here, on the calling thread, in the call's order, as
        // the call builds them ([`Search::test`]); a refusal is not kept, so the call meets it
        // again at its turn.
        let mut tests = Vec::with_capacity(call.len());
        for &c in &call {
            tests.push(self.test(c).ok()?);
        }
        let stops = call
            .iter()
            .filter_map(|&c| {
                self.stops_of(c)
                    .map(|set| (self.candidates[c].id.to_owned(), set.clone()))
            })
            .collect();
        let session = self.runner.fork_session(&self.ids(&call));
        Some(LeadJob {
            turn,
            resolved,
            candidates: call.iter().map(|&c| self.candidates[c].clone()).collect(),
            order: call,
            tests,
            stops,
            session,
        })
    }
}
