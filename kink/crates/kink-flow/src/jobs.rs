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

/// The jobs waiting, how many are in flight and the sum of their declared peaks.
struct Waiting<T> {
    jobs: VecDeque<(usize, T)>,
    in_flight: usize,
    in_flight_kib: u64,
}

/// A job in flight: once dropped (its job ended, or panicked) it is in flight no more, and every
/// waiting slot asks again.
struct Ended<'q, T> {
    queue: &'q (Mutex<Waiting<T>>, Condvar),
    peak_kib: u64,
}

impl<T> Drop for Ended<'_, T> {
    fn drop(&mut self) {
        let (lock, ready) = self.queue;
        let mut waiting = lock.lock().unwrap_or_else(PoisonError::into_inner);
        waiting.in_flight = waiting.in_flight.saturating_sub(1);
        waiting.in_flight_kib = waiting.in_flight_kib.saturating_sub(self.peak_kib);
        ready.notify_all();
    }
}

/// The next job a slot makes, once admitted, counted in flight from then; jobs start in the
/// order given. `None` once none waits.
fn next<'q, T>(
    queue: &'q (Mutex<Waiting<T>>, Condvar),
    jobs: &Jobs,
    memory: MemoryReader,
) -> Option<((usize, T), Ended<'q, T>)> {
    let peak_kib = peak_kib(jobs.memory_mb);
    let (lock, ready) = queue;
    let mut waiting = lock.lock().unwrap_or_else(PoisonError::into_inner);
    loop {
        if waiting.jobs.is_empty() {
            return None;
        }
        // With nothing in flight the memory is not read: the job starts.
        let admitted = waiting.in_flight == 0 || {
            let read: Option<Memory> = memory();
            admits(
                read.map(|memory| memory.available_kib),
                read.map_or(0, |memory| reserve_of(jobs.reserve_kib, memory)),
                peak_kib,
                waiting.in_flight_kib,
                waiting.in_flight,
                jobs.ceiling.get(),
            )
        };
        if admitted {
            let job = waiting.jobs.pop_front().expect("a job waits");
            waiting.in_flight += 1;
            waiting.in_flight_kib = waiting.in_flight_kib.saturating_add(peak_kib);
            return Some((job, Ended { queue, peak_kib }));
        }
        // Woken when a job ends, the one event that changes the answer.
        waiting = ready.wait(waiting).unwrap_or_else(PoisonError::into_inner);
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
    let count = inputs.len();
    // The reader is the calling thread's: a test sets its memory there.
    let memory = memory_reader();
    let queue = (
        Mutex::new(Waiting {
            jobs: inputs.into_iter().enumerate().collect(),
            in_flight: 0,
            in_flight_kib: 0,
        }),
        Condvar::new(),
    );
    let answers = Mutex::new((0..count).map(|_| None).collect::<Vec<Option<R>>>());
    let slot = || {
        while let Some(((index, input), ended)) = next(&queue, jobs, memory) {
            let answer = work(input);
            drop(ended);
            answers.lock().unwrap_or_else(PoisonError::into_inner)[index] = Some(answer);
        }
    };
    std::thread::scope(|scope| {
        let workers = (0..jobs.ceiling.get().min(count))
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
