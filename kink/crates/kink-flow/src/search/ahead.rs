//! `run --jobs`: the lead of each mutation to come, made ahead on worker threads while the
//! calling thread runs the mutations before it ([`Leads`]).

use super::*;
use crate::jobs::{Admission, AheadPlace, Drawn, LeadRuns};
use kink_native::execution::CancelHandle;
use std::sync::mpsc::{Receiver, Sender, channel};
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

/// What of a call's rest was made ahead ([`Leads`]), for the turn's [`Search::run_ahead`]: the
/// programs whose runs the call took, those in flight at the turn (given to the call once made),
/// and, under first-kill, the earliest place of the lead's order a rest job made ahead killed at.
#[derive(Default)]
pub(super) struct Made {
    pub(super) made: BTreeSet<String>,
    pub(super) late: BTreeSet<String>,
    pub(super) kill: Option<usize>,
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
    /// The waived programs' ids, whose sides the ticket rule leaves to the waived phase
    /// (`BaselineRunner::call_ordered`).
    pub(super) waived: BTreeSet<String>,
    /// Full counting-program candidates of O (`Search::program_order`), so worker calls compute
    /// the exact same canonical order over O (including polarity interleaving on `requires` edits)
    /// before restricting to a job's subset.
    pub(super) full_candidates: Vec<Candidate<'a>>,
    /// Whether worker leads may filter out agreement-pruned candidates (false under `--verify`).
    pub(super) prune: bool,
    /// A test's holds of rest jobs made ahead ([`crate::results::AHEAD_HOOKS`]), read on the
    /// calling thread.
    #[cfg(test)]
    pub(super) hooks: Vec<crate::results::AheadHook>,
    /// A test's rest jobs read as killing ([`crate::results::FALSE_AHEAD_KILLS`]).
    #[cfg(test)]
    pub(super) false_kills: Vec<(usize, String)>,
}

/// One job's campaign call of the mutant of `generation` over `tests` (of the programs
/// `candidates`, in that order), under the stop sets `stops`, on a fresh runner whose session is
/// `session` (a fork of the command's, kink-campaign `BaselineSession::fork`), each mutant
/// running at most `limit` tests of the call's own order (the witness order under first-kill,
/// the given order under `--full`) and, under a limit, keeping its load; what the call gave ([`CallRead`], `None` when the call was
/// refused) and the session, or `None` when no runner was made.
///
/// Under `cancel` the call's mutant runs are stopped from outside once it is cancelled
/// (kink-campaign `BaselineSession::with_cancel`: a job placed after a kill its call found,
/// [`Search::run_ahead`]); a call the handle was cancelled during gives `None`, its session
/// dropped here unread, so nothing it made is read, kept or adopted.
#[allow(clippy::too_many_arguments)]
pub(super) fn worker_call<'a>(
    parts: &WorkerParts<'a>,
    generation: &CandidateGeneration<'_>,
    candidates: &[&Candidate<'_>],
    tests: Vec<TestCase>,
    stops: &BTreeMap<String, BTreeSet<String>>,
    target: &EditTarget,
    session: kink_campaign::BaselineSession<'a>,
    limit: Option<usize>,
    cancel: Option<&CancelHandle>,
) -> Option<(Option<CallRead>, kink_campaign::BaselineSession<'a>)> {
    // A lead keeps the mutant's load and check, which the call it leads takes in place of
    // loading again where it is shareable (kink-campaign `BaselineSession::with_mutant_load_kept`).
    let session = match limit {
        Some(limit) => session
            .with_mutant_test_limit(limit)
            .with_mutant_load_kept(),
        None => session,
    };
    // A job stopped before it began makes nothing, not even its mutant's load.
    if cancel.is_some_and(CancelHandle::is_cancelled) {
        return None;
    }
    let session = match cancel {
        Some(cancel) => session.with_cancel(cancel.clone()),
        None => session,
    };
    let worker = BaselineRunner::with_depth(parts.spec, parts.manifest, parts.depth)
        .ok()?
        .with_session(session);
    // For a lead (`limit.is_some()`), admit the mutant first and filter out agreement-pruned
    // candidates so the lead never wastes runs on programs that will be pruned (disabled under
    // `--verify` so every program runs cold).
    let (filtered_candidates, filtered_tests): (Vec<&Candidate<'_>>, Vec<TestCase>) =
        if limit.is_some() && parts.prune {
            match worker.admit_mutant(generation, &parts.options) {
                Ok(kink_campaign::AdmittedMutant::Admitted { prune_plan, .. })
                    if prune_plan.is_eligible() =>
                {
                    let mut fc = Vec::with_capacity(candidates.len());
                    let mut ft = Vec::with_capacity(tests.len());
                    for (&cand, test) in candidates.iter().zip(tests) {
                        if !cand.pruned_by(&prune_plan) {
                            fc.push(cand);
                            ft.push(test);
                        }
                    }
                    if ft.is_empty() {
                        return Some((
                            Some(CallRead {
                                order: Vec::new(),
                                refused: false,
                                killed: false,
                                ran: 0,
                            }),
                            worker.into_session(),
                        ));
                    }
                    (fc, ft)
                }
                Ok(kink_campaign::AdmittedMutant::Refused(_)) => {
                    return Some((
                        Some(CallRead {
                            order: Vec::new(),
                            refused: true,
                            killed: false,
                            ran: 0,
                        }),
                        worker.into_session(),
                    ));
                }
                _ => (candidates.to_vec(), tests),
            }
        } else {
            (candidates.to_vec(), tests)
        };
    let empty_starts = kink_campaign::MutantStarts::new();
    let mut first = |compiled: &CompiledEdit| {
        let read = EditWitness::of(compiled, parts.authors);
        match parts.schedule {
            ScheduleMode::FirstKill => rank_candidate_refs_in_context(
                &filtered_candidates,
                &parts.full_candidates,
                &read,
                target,
                &empty_starts,
            ),
            ScheduleMode::Full => Vec::new(),
        }
    };
    let run = worker
        .call_ordered(
            &filtered_tests,
            std::slice::from_ref(generation),
            &parts.options,
            &mut first,
            &kink_campaign::MutantStarts::new(),
            stops,
            &parts.waived,
        )
        .ok();
    if cancel.is_some_and(CancelHandle::is_cancelled) {
        return None;
    }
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

/// The call a lead was made for, which its rest jobs share ([`Leads`]): the mutation's
/// resolution, the call's programs (candidate indices in corpus order), their candidates, tests
/// and stop sets.
struct Call<'a, 'r> {
    resolved: &'r ResolvedMutation,
    target: EditTarget,
    order: Vec<usize>,
    candidates: Vec<Candidate<'a>>,
    tests: Vec<TestCase>,
    stops: BTreeMap<String, BTreeSet<String>>,
}

/// A lead made ahead for one mutation ([`Leads`]): the call (its programs, candidate indices in
/// corpus order) it was made for, what that worker's call gave, and the worker's session, which
/// keeps the mutant runs it made; and the rest of the call made ahead after it.
pub(super) struct Lead<'a> {
    pub(super) order: Vec<usize>,
    pub(super) read: Option<CallRead>,
    pub(super) session: kink_campaign::BaselineSession<'a>,
    /// The admission's count of the mutant's load the session holds, while it is held unadopted.
    pub(super) held: Option<crate::jobs::Held>,
    /// The runs the session keeps, drawn from the leads' budget until the call that takes them
    /// ends ([`LeadRuns`]).
    pub(super) drawn: Option<Drawn>,
    /// The rest jobs of the call made by its turn ([`Rest`]).
    pub(super) rests: Vec<Rest<'a>>,
    /// The rest jobs in flight when the turn took the lead ([`Late`]).
    pub(super) late: Vec<Late<'a>>,
    /// Under first-kill, the earliest place of the call's order (`read`'s) at which a rest job
    /// made ahead killed.
    pub(super) kill: Option<usize>,
}

/// A rest job in flight when its turn took the lead ([`Leads::take`]): its program, its place in
/// the call's order, the handle that stops its runs from outside ([`Search::run_ahead`] cancels it
/// once the call's pool finds a kill before it), and where its worker gives it once made; a job
/// that was not made, or was cancelled, gives nothing.
pub(super) struct Late<'a> {
    pub(super) id: String,
    pub(super) place: usize,
    pub(super) cancel: CancelHandle,
    pub(super) given: Receiver<Rest<'a>>,
}

/// One program of the rest of a lead's call, made ahead ([`Leads`]): its place in the call's
/// order and its id, the worker's session, which keeps the run it made, and the one run it drew from the leads' budget, held until the call that takes it
/// ends or it is dropped.
pub(super) struct Rest<'a> {
    pub(super) place: usize,
    pub(super) id: String,
    pub(super) session: kink_campaign::BaselineSession<'a>,
    pub(super) drawn: Drawn,
}

/// A lead waiting for a worker: the mutation's turn (its place among the selected mutations),
/// its call, and the fork of the command's session it runs on.
pub(super) struct LeadJob<'a, 'r> {
    turn: usize,
    call: Call<'a, 'r>,
    session: kink_campaign::BaselineSession<'a>,
}

/// A rest job waiting for a worker: the program at `place` of its lead's order (`position` in
/// the call's programs), on its own fork of the command's session.
struct RestJob<'a, 'r> {
    place: usize,
    position: usize,
    call: Arc<Call<'a, 'r>>,
    session: kink_campaign::BaselineSession<'a>,
}

/// Work ahead waiting for a worker.
enum Job<'a, 'r> {
    Lead(LeadJob<'a, 'r>),
    Rest(RestJob<'a, 'r>),
}

/// The jobs ahead queued, in flight and made.
struct State<'a, 'r> {
    /// By turn, then by place ([`AheadPlace`]): a worker takes the least.
    waiting: BTreeMap<AheadPlace, Job<'a, 'r>>,
    running: BTreeSet<AheadPlace>,
    /// The handle of each rest job in flight that stops its runs from outside: cancelled once a
    /// rest job of its turn made ahead, or the turn's call's pool, kills at an earlier place.
    cancels: BTreeMap<AheadPlace, CancelHandle>,
    made: BTreeMap<usize, Lead<'a>>,
    rests: BTreeMap<AheadPlace, Rest<'a>>,
    /// The rest jobs in flight when their turn took its lead, and where each is given once made.
    late: BTreeMap<AheadPlace, Sender<Rest<'a>>>,
    /// Under first-kill, per turn, the earliest place a rest job made ahead killed at.
    kills: BTreeMap<usize, usize>,
    /// Every turn a lead was queued for, so that none is queued twice.
    queued: BTreeSet<usize>,
    /// The last turn taken ([`Leads::take`]).
    taken: Option<usize>,
    closed: bool,
    /// Every rest job made ahead, in the order made: its turn, its program and whether it killed
    /// (first-kill only).
    #[cfg(test)]
    finished: Vec<(usize, String, bool)>,
    /// How many rest jobs were not started for a kill made ahead before them.
    #[cfg(test)]
    not_started: usize,
    /// Every rest job that reached its run ([`crate::results::Wait::Run`]): its turn and program.
    #[cfg(test)]
    started: Vec<(usize, String)>,
}

impl State<'_, '_> {
    /// Whether `turn` is still to come: not taken, and the leads not closed.
    fn to_come(&self, turn: usize) -> bool {
        !self.closed && self.taken.is_none_or(|taken| turn > taken)
    }

    /// Whether a rest job at `place` of `turn`'s order comes after a kill made ahead there.
    fn past_kill(&self, turn: usize, place: usize) -> bool {
        self.kills.get(&turn).is_some_and(|&kill| place > kill)
    }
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
/// The rest, made ahead too. A lead made before its turn that was not refused and, under
/// first-kill, did not kill, queues the rest of its call: each program of its order after the
/// tests it ran, one per job, the call over that program alone with no limit, as the turn's
/// [`Search::run_ahead`] makes it, on its own fork of the command's session. Under `--full` the
/// rest is the rest of the row's first slice ([`Search::full_slices`]), the call a lead is made
/// for; a later slice has no lead. Every job ahead, lead or rest, is queued by turn and then by
/// place ([`AheadPlace`]), and a worker takes the least, so a nearer turn's work goes first.
/// Under first-kill, once a rest job made ahead killed, no job of that turn placed after it is
/// started, none made is kept, and each in flight is stopped from outside, giving nothing
/// ([`Search::run_ahead`], "Cancelling past a kill"): the call stops at its first kill, which is
/// at that place or before it. At the turn ([`Self::take`]) the rest jobs still waiting are dropped (the call
/// runs those programs in its own pool), the made ones are taken with the lead, and those in
/// flight are given to the call once made, which the call waits for only once its own pool has
/// run the programs not made ahead: so a slow program begun ahead overlaps the rest of its own
/// call, as it overlapped the mutations before it. A rest job runs every test of its program, so
/// what it made is the run the call would make, under the same key (kink-campaign
/// `MutantRunKey`); a run whose key the call does not ask is never taken, so a wrong guess costs
/// a worker's work, never a row.
///
/// Every job ahead is admitted by the command's [`Admission`], beside the jobs of the calls' own
/// pools and after them ([`Admission::enter_ahead`]), so the command never has more than its
/// ceiling of jobs in flight, and a job ahead never takes a slot a call's job waits for. A lead's
/// load held unadopted counts against that ceiling for work ahead; a rest job keeps no load.
///
/// The runs the leads hold. A job's session keeps every mutant run it made until its turn takes
/// them, and the command's session then holds them until the call that took them ends. Nothing
/// else bounds them: a run's evidence and its stepped cache are as large as the run made them,
/// which no declared peak names (RUNMEM, the `--full` parent that held every program's run of a
/// row, was this growth). So they are bounded by their count, over every job ahead in flight,
/// made and taken: before it starts, a lead draws at most `cap` runs of the one `budget`, and a
/// rest job one ([`LeadRuns`]), none while the budget is spent; it runs at most what it drew (a
/// lead's test limit, a rest job's one program); once made it gives back what its session does
/// not keep ([`Drawn::settle`]: a first-kill lead that killed early, a refused mutant, a run not
/// kept); and what it keeps is given back once its turn has taken it and that call has ended, or
/// once it is dropped. The runs held ahead are then at most `budget` at every moment, whatever
/// the window, the cap, the corpus's size or the mutations' outcomes. The memory is still read
/// when a job ahead is admitted, beside every job in flight and every load held.
///
/// No deadlock. A worker draws its runs and its slot before it takes a job from the queue, so a
/// job in flight needs nothing more to end; a turn waits only for its lead in flight (whose
/// reading names the rest) and, once its own pool has run, for its rest jobs in flight, never
/// for a job waiting, which it drops. A call's own jobs keep their idle escape
/// ([`Admission::enter`]): the leads held count against the memory only, for them.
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

/// What a worker made of a job ahead.
enum Landed<'a, 'r> {
    Nothing,
    /// A lead, and the rest jobs of its call it queues.
    Lead(Lead<'a>, Vec<RestJob<'a, 'r>>),
    /// A rest job, and whether it killed under first-kill.
    Rest(Rest<'a>, bool),
}

/// A job ahead in flight on a worker: dropped (the job made, or its worker unwound), it is in
/// flight no more, so that a calling thread waiting for it never waits for ever.
struct Running<'q, 'a, 'r> {
    leads: &'q Leads<'a, 'r>,
    at: AheadPlace,
    landed: Landed<'a, 'r>,
}

impl Drop for Running<'_, '_, '_> {
    fn drop(&mut self) {
        let mut state = self.leads.lock();
        let turn = self.at.turn;
        state.running.remove(&self.at);
        state.cancels.remove(&self.at);
        let late = state.late.remove(&self.at);
        match std::mem::replace(&mut self.landed, Landed::Nothing) {
            Landed::Lead(lead, rests) if state.to_come(turn) => {
                for job in rests {
                    state
                        .waiting
                        .insert(AheadPlace::rest(turn, job.place), Job::Rest(job));
                }
                state.made.insert(turn, lead);
            }
            Landed::Rest(rest, killed) => {
                #[cfg(test)]
                state.finished.push((turn, rest.id.clone(), killed));
                if killed {
                    let kill = state.kills.entry(turn).or_insert(usize::MAX);
                    *kill = (*kill).min(rest.place);
                    let kill = *kill;
                    let past = |at: &AheadPlace| {
                        at.turn == turn && at.place().is_some_and(|place| place > kill)
                    };
                    #[cfg(test)]
                    {
                        state.not_started += state.waiting.keys().filter(|at| past(at)).count();
                    }
                    state.waiting.retain(|at, _| !past(at));
                    state.rests.retain(|at, _| !past(at));
                    // Those in flight are stopped: the call never reads past its first kill, so
                    // their runs are waste ([`Search::run_ahead`], "Cancelling past a kill").
                    for (_, cancel) in state.cancels.iter().filter(|(at, _)| past(at)) {
                        cancel.cancel();
                    }
                }
                if !state.past_kill(turn, rest.place) {
                    match late {
                        // A turn that took its lead while this job ran waits for it.
                        Some(late) => drop(late.send(rest)),
                        None if state.to_come(turn) => {
                            state.rests.insert(self.at, rest);
                        }
                        None => {}
                    }
                }
            }
            _ => {}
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
                waiting: BTreeMap::new(),
                running: BTreeSet::new(),
                cancels: BTreeMap::new(),
                made: BTreeMap::new(),
                rests: BTreeMap::new(),
                late: BTreeMap::new(),
                kills: BTreeMap::new(),
                queued: BTreeSet::new(),
                taken: None,
                closed: false,
                #[cfg(test)]
                finished: Vec::new(),
                #[cfg(test)]
                not_started: 0,
                #[cfg(test)]
                started: Vec::new(),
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
        if !state.to_come(job.turn) || !state.queued.insert(job.turn) {
            return;
        }
        state
            .waiting
            .insert(AheadPlace::lead(job.turn), Job::Lead(job));
        self.changed.notify_all();
    }

    /// The lead made for `turn`, the calling thread's mutation now, with the rest of its call
    /// made ahead: every job of the turn still waiting is dropped, the lead in flight is waited
    /// for, and each rest job in flight is given to the call once made ([`Lead::late`]). Every
    /// job of an earlier turn is dropped too.
    ///
    /// The lead in flight is waited for because its reading names the order the rest is of
    /// (the witness order) and what it ran; a rest job in flight is not, because the call knows
    /// its program already: the call's own pool runs the programs not made ahead meanwhile, and
    /// only then waits for it ([`Search::run_ahead`]). It began before the turn, so it ends no
    /// later than the same run begun again, and its slot is counted in flight either way.
    pub(super) fn take(&self, turn: usize) -> Option<Lead<'a>> {
        let mut state = self.lock();
        #[cfg(test)]
        let mut dropped = 0;
        #[cfg(test)]
        {
            dropped += state
                .waiting
                .keys()
                .filter(|at| at.turn == turn && at.place().is_some())
                .count();
        }
        state.waiting.retain(|at, _| at.turn > turn);
        while state.running.contains(&AheadPlace::lead(turn)) {
            state = self
                .changed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
        // The lead just made queued its rest, which the call runs in its own pool.
        #[cfg(test)]
        {
            dropped += state.waiting.keys().filter(|at| at.turn == turn).count();
        }
        state.waiting.retain(|at, _| at.turn > turn);
        state.taken = Some(turn);
        let kill = state.kills.remove(&turn);
        state.kills.retain(|&at, _| at > turn);
        let mut lead = state.made.remove(&turn);
        state.made.retain(|&made, _| made > turn);
        let later = state.rests.split_off(&AheadPlace::lead(turn + 1));
        let rests = std::mem::replace(&mut state.rests, later);
        if let Some(lead) = &mut lead {
            lead.kill = kill;
            lead.rests = rests
                .into_iter()
                .filter(|(at, _)| at.turn == turn)
                .map(|(_, rest)| rest)
                .collect();
            let in_flight = state
                .running
                .iter()
                .filter(|at| at.turn == turn)
                .filter_map(|at| Some((*at, at.place()?)))
                .collect::<Vec<_>>();
            for (at, place) in in_flight {
                // A job placed after a kill made ahead is never read: the call stops there.
                if kill.is_some_and(|kill| place > kill) {
                    continue;
                }
                let Some(id) = lead.read.as_ref().and_then(|read| read.order.get(place)) else {
                    continue;
                };
                let Some(cancel) = state.cancels.get(&at).cloned() else {
                    continue;
                };
                let (sent, given) = channel();
                state.late.insert(at, sent);
                lead.late.push(Late {
                    id: id.clone(),
                    place,
                    cancel,
                    given,
                });
            }
        }
        #[cfg(test)]
        {
            use crate::results::{AHEAD_KILLS, DROPPED_REST_JOBS, NOT_STARTED_AFTER_KILL};
            DROPPED_REST_JOBS.with(|jobs| jobs.set(jobs.get() + dropped));
            let not_started = std::mem::take(&mut state.not_started);
            NOT_STARTED_AFTER_KILL.with(|jobs| jobs.set(jobs.get() + not_started));
            if let Some(kill) = kill {
                AHEAD_KILLS.with(|kills| kills.borrow_mut().push((turn, kill)));
            }
            let finished = std::mem::take(&mut state.finished);
            crate::results::REST_FINISHES.with(|all| all.borrow_mut().extend(finished));
        }
        self.changed.notify_all();
        lead
    }

    /// A test's wait before the calling thread takes `turn` ([`Self::take`]), so that what is
    /// made ahead by then does not depend on the threads' timing: under [`Settle::Done`] until no
    /// job of the turn waits or runs, under [`Settle::Started`] until its lead is made and, if a
    /// rest job of it waits, one runs; at most a minute.
    #[cfg(test)]
    pub(super) fn settle(&self, turn: usize, settle: crate::results::Settle) {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        let mut state = self.lock();
        loop {
            let waits = state.waiting.keys().any(|at| at.turn == turn);
            let runs = state.running.iter().any(|at| at.turn == turn);
            let lead = state.waiting.contains_key(&AheadPlace::lead(turn))
                || state.running.contains(&AheadPlace::lead(turn));
            let settled = match settle {
                crate::results::Settle::Done => !waits && !runs,
                crate::results::Settle::Started => !lead && (!waits || runs),
            };
            let left = deadline.saturating_duration_since(std::time::Instant::now());
            if settled || state.closed || left.is_zero() {
                return;
            }
            state = self
                .changed
                .wait_timeout(state, left)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    /// A test's hold of the rest job at `at` of `id` before it starts or lands
    /// ([`crate::results::AheadHook`]): until the rest job of each program its hooks name has
    /// been made, or its turn taken; at most a minute.
    #[cfg(test)]
    fn hold(&self, parts: &WorkerParts<'_>, at: AheadPlace, id: &str, wait: crate::results::Wait) {
        use crate::results::After;
        if wait == crate::results::Wait::Run {
            self.lock().started.push((at.turn, id.to_owned()));
            self.changed.notify_all();
        }
        let hooks = parts
            .hooks
            .iter()
            .filter(|hook| hook.turn == at.turn && hook.program == id && hook.wait == wait)
            .collect::<Vec<_>>();
        if hooks.is_empty() {
            return;
        }
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        let mut state = self.lock();
        loop {
            let held = hooks.iter().any(|hook| match &hook.after {
                After::Taken => state.taken.is_none_or(|taken| taken < at.turn),
                After::Made(turn, program) => !state
                    .finished
                    .iter()
                    .any(|(made, made_id, _)| made == turn && made_id == program),
                After::Started(turn, program) => !state
                    .started
                    .iter()
                    .any(|(at, started)| at == turn && started == program),
            });
            let left = deadline.saturating_duration_since(std::time::Instant::now());
            if !held || state.closed || left.is_zero() {
                return;
            }
            state = self
                .changed
                .wait_timeout(state, left)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    /// Ends the workers: no job waiting is made, and each worker returns once its job in flight
    /// is made (it is dropped unread).
    pub(super) fn close(&self) {
        let mut state = self.lock();
        state.closed = true;
        state.waiting.clear();
        state.made.clear();
        state.rests.clear();
        state.late.clear();
        self.changed.notify_all();
    }

    /// A guard that closes the leads once dropped ([`Self::close`]).
    pub(super) const fn closing(&self) -> Closing<'_, 'a, 'r> {
        Closing(self)
    }

    /// One worker: makes the jobs ahead queued, one at a time, the least first ([`AheadPlace`]),
    /// each once admitted, until [`Self::close`].
    pub(super) fn work(&self, parts: &WorkerParts<'a>) {
        loop {
            let cap = {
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
                // A rest job runs one program; a lead runs at most the cap.
                match state.waiting.first_key_value() {
                    Some((at, _)) if at.place().is_some() => 1,
                    _ => self.runs.cap,
                }
            };
            // A job ahead is work ahead: it starts only where the memory holds it beside every
            // job in flight and every load held, never on the empty-pool rule alone, never while
            // a call's job waits, and with the runs it may make drawn from the leads' budget. It
            // waits for them before it takes its job, so a turn waiting for a job in flight
            // never waits for a job that waits for runs only a later turn gives back.
            let (entered, mut drawn) = self.admission.enter_ahead(LeadRuns {
                cap,
                budget: self.runs.budget,
            });
            let (at, job, cancel) = {
                let mut state = self.lock();
                if state.closed {
                    return;
                }
                // The calling thread may have dropped it meanwhile, or another worker taken it.
                let Some((at, job)) = state.waiting.pop_first() else {
                    continue;
                };
                state.running.insert(at);
                // A rest job's runs can be stopped from outside once a kill before it is found.
                let cancel = CancelHandle::new();
                if matches!(job, Job::Rest(_)) {
                    state.cancels.insert(at, cancel.clone());
                }
                (at, job, cancel)
            };
            let mut running = Running {
                leads: self,
                at,
                landed: Landed::Nothing,
            };
            match job {
                Job::Lead(job) => {
                    running.landed = self.make_lead(parts, job, drawn);
                }
                Job::Rest(job) => {
                    // The draw was the queue's front's when this worker asked: one run is kept.
                    drawn.trim(1);
                    #[cfg(test)]
                    let id = job.call.candidates[job.position].id;
                    #[cfg(test)]
                    self.hold(parts, at, id, crate::results::Wait::Start);
                    // A kill made ahead before it while it waited for a slot (or a test's hold).
                    if self.lock().past_kill(at.turn, job.place) {
                        #[cfg(test)]
                        {
                            self.lock().not_started += 1;
                        }
                        continue;
                    }
                    #[cfg(test)]
                    self.hold(parts, at, id, crate::results::Wait::Run);
                    let made = make_rest(parts, job, drawn, &cancel);
                    drop(entered);
                    // Stopped in flight past a kill: it gives nothing, and its slot is free.
                    if cancel.is_cancelled() {
                        self.admission.note_cancelled();
                        continue;
                    }
                    #[cfg(test)]
                    let made = match made {
                        Landed::Rest(rest, killed) => {
                            let false_kill = parts
                                .false_kills
                                .iter()
                                .any(|(turn, program)| *turn == at.turn && *program == rest.id);
                            Landed::Rest(rest, killed || false_kill)
                        }
                        made => made,
                    };
                    #[cfg(test)]
                    if let Landed::Rest(..) = &made {
                        self.hold(parts, at, id, crate::results::Wait::Land);
                    }
                    running.landed = made;
                    continue;
                }
            }
            drop(entered);
            drop(running);
        }
    }

    /// The lead of `job`, made on this thread ([`Leads`]), running at most the runs `drawn`
    /// holds, and the rest jobs of its call it queues: `Nothing` when its generation, its runner
    /// or its call could not be made.
    fn make_lead(
        &self,
        parts: &WorkerParts<'a>,
        job: LeadJob<'a, 'r>,
        mut drawn: Drawn,
    ) -> Landed<'a, 'r> {
        let Ok(generation) = job
            .call
            .resolved
            .generation(parts.spec.validator.baseline())
        else {
            return Landed::Nothing;
        };
        // The rest jobs' forks are of the lead's fork before it runs: the same stored baseline
        // runs, assumptions, data, bindings and depth as the command's session gave it, with no
        // mutant run (kink-campaign `BaselineSession::fork`).
        let ids = job
            .call
            .candidates
            .iter()
            .map(|candidate| candidate.id)
            .collect::<Vec<_>>();
        let template = job.session.fork(&ids);
        let candidates = job.call.candidates.iter().collect::<Vec<_>>();
        let Some((read, session)) = worker_call(
            parts,
            &generation,
            &candidates,
            job.call.tests.clone(),
            &job.call.stops,
            &job.call.target,
            job.session,
            Some(drawn.runs()),
            None,
        ) else {
            return Landed::Nothing;
        };
        // The load it keeps counts against admission until the lead is dropped or taken.
        let held = session.holds_mutant_load().then(|| self.admission.hold());
        // So do the runs it keeps, against the leads' budget.
        drawn.settle(session.mutant_runs().len());
        let order = job.call.order.clone();
        let shared_loads = session.shared_mutant_loads();
        let rests = match &read {
            Some(read)
                if !read.refused && !(read.killed && parts.schedule == ScheduleMode::FirstKill) =>
            {
                let call = Arc::new(job.call);
                read.order
                    .iter()
                    .enumerate()
                    .skip(read.ran)
                    .filter_map(|(place, id)| {
                        let position = ids.iter().position(|known| known == id)?;
                        Some(RestJob {
                            place,
                            position,
                            call: Arc::clone(&call),
                            session: template
                                .fork(&[ids[position]])
                                .with_shared_mutant_loads(shared_loads.clone()),
                        })
                    })
                    .collect()
            }
            _ => Vec::new(),
        };
        Landed::Lead(
            Lead {
                order,
                read,
                session,
                held,
                drawn: Some(drawn),
                rests: Vec::new(),
                late: Vec::new(),
                kill: None,
            },
            rests,
        )
    }
}

/// The rest job `job`, made on this thread ([`Leads`]): the call of the mutant over its one
/// program with no limit, as [`Search::run_ahead`] makes it; `Nothing` when its generation or its
/// runner could not be made.
fn make_rest<'a, 'r>(
    parts: &WorkerParts<'a>,
    job: RestJob<'a, 'r>,
    mut drawn: Drawn,
    cancel: &CancelHandle,
) -> Landed<'a, 'r> {
    let Ok(generation) = job
        .call
        .resolved
        .generation(parts.spec.validator.baseline())
    else {
        return Landed::Nothing;
    };
    let candidate = &job.call.candidates[job.position];
    let Some((read, session)) = worker_call(
        parts,
        &generation,
        &[candidate],
        vec![job.call.tests[job.position].clone()],
        &job.call.stops,
        &job.call.target,
        job.session,
        None,
        Some(cancel),
    ) else {
        return Landed::Nothing;
    };
    drawn.trim(session.mutant_runs().len());
    let killed =
        parts.schedule == ScheduleMode::FirstKill && read.as_ref().is_some_and(|read| read.killed);
    Landed::Rest(
        Rest {
            place: job.place,
            id: candidate.id.to_owned(),
            session,
            drawn,
        },
        killed,
    )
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
            waived: self.waived_ids(),
            full_candidates: self
                .program_order()
                .into_iter()
                .map(|c| self.candidates[c].clone())
                .collect(),
            prune: self.prune && self.mode != RunMode::Verify && !self.in_grammar,
            #[cfg(test)]
            hooks: crate::results::AHEAD_HOOKS.with(|hooks| hooks.borrow().clone()),
            #[cfg(test)]
            false_kills: crate::results::FALSE_AHEAD_KILLS.with(|kills| kills.borrow().clone()),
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
        // The guess is for `mutation`'s row, so its O is that row's (`--candidates`).
        let previous = self.row.replace(Some(mutation.id.clone()));
        let job = self.lead_job_at_row(turn, mutation, resolved);
        self.row.replace(previous);
        job
    }

    /// [`Search::lead_job`], with [`Search::row`] naming `mutation`.
    fn lead_job_at_row<'r>(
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
        let target = EditTarget::of(&self.targets, &resolved.rules);
        let decision = self.tier1(&mutation.id, &order, &records, stored.as_ref(), &target);
        let known = match decision {
            Tier1::Call { records: true } => records.iter().map(|(c, _)| *c).collect(),
            Tier1::Call { records: false } => BTreeSet::new(),
            _ => return None,
        };
        let call = match self.schedule {
            ScheduleMode::FirstKill => self
                .preferred_candidates(&mutation.id)
                .into_iter()
                .map(|(k, _)| k)
                .find(|k| !known.contains(k))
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
            call: Call {
                resolved,
                target,
                candidates: call.iter().map(|&c| self.candidates[c].clone()).collect(),
                order: call,
                tests,
                stops,
            },
            session,
        })
    }
}
