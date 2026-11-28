//! `run --jobs N`: up to N jobs of one command in flight at once, each on a worker thread of its
//! own, admitted as `compare --jobs` admits a run ([`crate::compare::jobs::admits`]).
//!
//! A job is a function of what it is given and of nothing the command holds while it runs: it
//! takes its inputs by value or by shared reference and gives its answer back, and the caller
//! reads every answer on the calling thread once every job has ended ([`run_all`]), in the order
//! of the inputs, whatever order the jobs ended in. So which thread ran a job, and when, changes
//! no answer wherever k-rust promises that the job's loads and runs are functions of their
//! requests (k-rust `docs/compatibility.md`, "Determinism and concurrency"); a caller reads an
//! answer outside that promise (a stack stop, a refused stack segment) as no answer, and makes
//! that job again on the calling thread after the pool has drained, as one job after another
//! makes it.
//!
//! N is a ceiling, not a count the host is promised: a job waiting for a slot starts only when
//! [`admits`] says the host's memory holds it beside the jobs in flight, each counted at the
//! declared peak (`[budget] memory_mb`, 0 where undeclared), with a reserve kept free; with no job
//! in flight the next starts whatever the memory, so every job is made. Admission is asked again
//! only when a job ends, never on a timer. The memory is read as `compare` reads it
//! ([`crate::compare::jobs::memory_reader`]: the kernel's `MemAvailable`, or a test's).
//!
//! Every worker thread gets [`DEFINITION_STACK_BYTES`] of stack: the stack `kink-flow`'s command
//! line gives the calling thread (`crate::cli::on_stack`), so a job's thread has at least the
//! calling thread's stack there. A stack stop depends on the thread's stack and on the stack the
//! other threads hold (the simplifier's process-wide budget), which is why its answer is outside
//! the promise and why the caller makes such a job again alone.

use crate::compare::jobs::{Memory, MemoryReader, admits, memory_reader, peak_kib, reserve_of};
use kink_corpus::cli::DEFINITION_STACK_BYTES;
use std::collections::VecDeque;
use std::num::NonZeroUsize;
use std::sync::{Condvar, Mutex, PoisonError};

/// How a command runs its jobs: up to `ceiling` at once, keeping `reserve_kib` free (`None`: a
/// tenth of the host's total memory), each declared at `memory_mb` (`None`: 0, admitted on the
/// reserve alone).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Jobs {
    pub ceiling: NonZeroUsize,
    pub reserve_kib: Option<u64>,
    pub memory_mb: Option<u64>,
}

impl Jobs {
    /// The jobs of `run --jobs` with `jobs` and `--memory-reserve` (`reserve_kib`) under the
    /// declared peak `memory_mb`; `None` where at most one job runs at a time, so the command
    /// takes its serial path, exactly as without `--jobs`.
    #[must_use]
    pub fn of(
        jobs: Option<NonZeroUsize>,
        reserve_kib: Option<u64>,
        memory_mb: Option<u64>,
    ) -> Option<Self> {
        jobs.filter(|jobs| jobs.get() > 1).map(|ceiling| Self {
            ceiling,
            reserve_kib,
            memory_mb,
        })
    }

    /// Whether every job is admitted on the reserve alone: no peak is declared.
    #[must_use]
    pub const fn on_reserve(&self) -> bool {
        self.memory_mb.is_none()
    }
}

/// How many jobs of one command are in flight, and the sum of their declared peaks, wherever
/// they were queued ([`Admission`]).
#[derive(Default)]
struct InFlight {
    count: usize,
    kib: u64,
    /// The loads held unadopted ([`Held`]) and the sum of their declared peaks.
    held: usize,
    held_kib: u64,
}

/// The admission of every job of one command (`run --jobs`): the per-call pool
/// ([`run_admitted`]) and the leads made ahead across mutations (`crate::search`) ask the same
/// one, so that at most `ceiling` jobs of the command are in flight at once, and the memory holds
/// the declared peak of each beside the reserve, whichever pool queued them. A job asks again
/// only when another ends ([`Entered`] dropped), never on a timer; with no job in flight the next
/// starts whatever the memory, so every job is made.
pub struct Admission {
    jobs: Jobs,
    memory: MemoryReader,
    in_flight: Mutex<InFlight>,
    changed: Condvar,
}

/// A job in flight: once dropped (its job ended, or panicked) it is in flight no more, and every
/// job waiting for admission asks again.
pub struct Entered<'q> {
    admission: &'q Admission,
    peak_kib: u64,
}

impl Drop for Entered<'_> {
    fn drop(&mut self) {
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.count = in_flight.count.saturating_sub(1);
        in_flight.kib = in_flight.kib.saturating_sub(self.peak_kib);
        self.admission.changed.notify_all();
    }
}

/// A load held unadopted ([`Admission::hold`]): once dropped it is held no more, and every job
/// waiting for admission asks again.
pub struct Held {
    admission: std::sync::Arc<Admission>,
    peak_kib: u64,
}

impl Drop for Held {
    fn drop(&mut self) {
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.held = in_flight.held.saturating_sub(1);
        in_flight.held_kib = in_flight.held_kib.saturating_sub(self.peak_kib);
        self.admission.changed.notify_all();
    }
}

impl Admission {
    /// The admission of `jobs`, reading the memory as the calling thread reads it (a test sets
    /// its memory there).
    #[must_use]
    pub fn new(jobs: Jobs) -> Self {
        Self {
            jobs,
            memory: memory_reader(),
            in_flight: Mutex::new(InFlight::default()),
            changed: Condvar::new(),
        }
    }

    /// The jobs this admission admits.
    #[must_use]
    pub const fn jobs(&self) -> &Jobs {
        &self.jobs
    }

    /// Waits until the next job is admitted, and counts it in flight from then until the answer
    /// is dropped. Every load held ([`Self::hold`]) counts against the memory, not the ceiling,
    /// and the job starts whatever the memory when no job is running, so a job never waits for
    /// a held load to be given back.
    pub fn enter(&self) -> Entered<'_> {
        self.enter_when(false)
    }

    /// [`Self::enter`] for work ahead (a lead made for a mutation to come): it starts only where
    /// the memory holds it beside every job in flight and every load held, each load held also
    /// counted against the ceiling, unless nothing at all is running or held.
    pub fn enter_ahead(&self) -> Entered<'_> {
        self.enter_when(true)
    }

    /// A load held unadopted (a lead's, kink-flow `search::ahead`), counted at the declared peak
    /// until the answer is dropped.
    #[must_use]
    pub fn hold(self: &std::sync::Arc<Self>) -> Held {
        let peak_kib = peak_kib(self.jobs.memory_mb);
        let mut in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.held += 1;
        in_flight.held_kib = in_flight.held_kib.saturating_add(peak_kib);
        Held {
            admission: std::sync::Arc::clone(self),
            peak_kib,
        }
    }

    fn enter_when(&self, ahead: bool) -> Entered<'_> {
        let peak_kib = peak_kib(self.jobs.memory_mb);
        let mut in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        loop {
            // With nothing in flight the memory is not read: the job starts.
            let idle = in_flight.count == 0 && (!ahead || in_flight.held == 0);
            let admitted = idle || {
                let read: Option<Memory> = (self.memory)();
                admits(
                    read.map(|memory| memory.available_kib),
                    read.map_or(0, |memory| reserve_of(self.jobs.reserve_kib, memory)),
                    peak_kib,
                    in_flight.kib.saturating_add(in_flight.held_kib),
                    // A held load counts against the memory, and against the ceiling only for
                    // work ahead, so that held leads never narrow a call's own pool.
                    if ahead {
                        in_flight.count + in_flight.held
                    } else {
                        in_flight.count
                    },
                    self.jobs.ceiling.get(),
                )
            };
            if admitted {
                in_flight.count += 1;
                in_flight.kib = in_flight.kib.saturating_add(peak_kib);
                return Entered {
                    admission: self,
                    peak_kib,
                };
            }
            // Woken when a job ends, the one event that changes the answer.
            in_flight = self
                .changed
                .wait(in_flight)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }
}

/// `work` of every input, up to `jobs.ceiling` at once on worker threads as memory admits them,
/// each answer at its input's place: the answers are read once every job has ended. A job that
/// panics panics the command, as it would on the calling thread. Where no worker thread can be
/// started, the calling thread makes the jobs, one after another.
pub fn run_all<T: Send, R: Send>(
    jobs: &Jobs,
    inputs: Vec<T>,
    work: &(dyn Fn(T) -> R + Sync),
) -> Vec<R> {
    run_admitted(&Admission::new(*jobs), inputs, work)
}

/// [`run_all`], every job admitted by `admission`, which other pools of the command may share:
/// a job is in flight here or there, never counted twice. Jobs start in the order given.
pub fn run_admitted<T: Send, R: Send>(
    admission: &Admission,
    inputs: Vec<T>,
    work: &(dyn Fn(T) -> R + Sync),
) -> Vec<R> {
    let count = inputs.len();
    let queue = Mutex::new(inputs.into_iter().enumerate().collect::<VecDeque<_>>());
    let answers = Mutex::new((0..count).map(|_| None).collect::<Vec<Option<R>>>());
    let take = || {
        queue
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop_front()
    };
    let waits = || {
        !queue
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .is_empty()
    };
    let slot = || {
        while waits() {
            let entered = admission.enter();
            // Another slot may have taken the last job meanwhile: the entry is given back.
            let Some((index, input)) = take() else {
                break;
            };
            let answer = work(input);
            drop(entered);
            answers.lock().unwrap_or_else(PoisonError::into_inner)[index] = Some(answer);
        }
    };
    std::thread::scope(|scope| {
        let workers = (0..admission.jobs.ceiling.get().min(count))
            .filter_map(|position| {
                std::thread::Builder::new()
                    .name(format!("kink-flow-job-{position}"))
                    .stack_size(DEFINITION_STACK_BYTES)
                    .spawn_scoped(scope, slot)
                    .ok()
            })
            .collect::<Vec<_>>();
        for worker in workers {
            if let Err(panic) = worker.join() {
                std::panic::resume_unwind(panic);
            }
        }
    });
    // Jobs no worker took (none could be started) are made here, one after another.
    slot();
    answers
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner)
        .into_iter()
        .map(|answer| answer.expect("every job was made"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every answer is at its input's place, whatever order the jobs end in; at most the ceiling
    /// run at once.
    #[test]
    fn answers_keep_the_order_of_the_inputs() {
        let jobs = Jobs::of(NonZeroUsize::new(3), None, None).unwrap();
        let in_flight = std::sync::atomic::AtomicUsize::new(0);
        let most = std::sync::atomic::AtomicUsize::new(0);
        let answers = run_all(&jobs, (0..12u64).collect(), &|n| {
            let now = in_flight.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
            most.fetch_max(now, std::sync::atomic::Ordering::SeqCst);
            std::thread::sleep(std::time::Duration::from_millis(12 - n));
            in_flight.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
            n * n
        });
        assert_eq!(answers, (0..12u64).map(|n| n * n).collect::<Vec<_>>());
        assert!(most.load(std::sync::atomic::Ordering::SeqCst) <= 3);
        assert_eq!(Jobs::of(NonZeroUsize::new(1), None, None), None);
        assert_eq!(Jobs::of(None, None, None), None);
    }
}
