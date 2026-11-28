//! `--jobs N`: up to N runs of the implementations in flight at once.
//!
//! A run of an implementation is a function of its command, its directory, its request and its
//! clock (`time_ms`), and of nothing compare holds: [`run_process`] takes those four and returns
//! what the process printed. So a run made earlier than the row that reads it gives that row what
//! a run made at the row would, and the row may be judged later, in its turn. `compare` with N
//! above one makes two passes over the corpus ([`super::command`]): a first one that builds each
//! request and queues the run of each that no record or cache answers ([`Runs::queue`]), N of
//! them running at a time in the order queued, and then the pass every N makes, which judges each
//! row in manifest order and writes what it writes (the answer cache, the committed records, the
//! lock) in that order, as one run after another does, taking a queued run's answer where its
//! request is the one it builds ([`Runs::run`]). Nothing but the processes runs concurrently.
//!
//! A queued run's clock starts when the run starts, inside [`run_process`], not when it was
//! queued: no answer is charged for the wait. A request a record or the cache answers is never
//! queued. Of several requests with one answer key (two programs whose requests are equal, say),
//! only the first is queued: one run after another would answer the later ones from the cache the
//! first one's answer was written to, so they are left to the judging pass, which reads that cache
//! as it reads it with N one, and runs any of them it does not answer, as N one does.
//!
//! N is a ceiling, not a count the host is promised: a run waiting for a slot starts only when
//! [`admits`] says the host's memory holds it beside the runs in flight, each counted at its
//! implementation's declared peak (`memory_mb`, 0 where undeclared), with a reserve kept free.
//! A run in flight is counted at its whole peak even when it has allocated nothing yet, so a
//! burst of starts cannot overshoot; that may admit fewer runs than fit, never more. With no
//! run of the pool in flight the next run starts whatever the memory, so every queued run is
//! made. Admission is asked again only when a run is queued or one ends, never on a timer. The
//! memory is the kernel's `MemAvailable` (`/proc/meminfo`); where it cannot be read (not Linux)
//! the ceiling alone admits. Waiting for memory changes when a run starts, never what it
//! answers, so the rows, the records and the lock are those of any N.

use super::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{Condvar, Mutex};
use std::thread::JoinHandle;

/// What a run gives: the process's output, or why it gave none.
type RunAnswer = Result<Ran, Failure>;

/// KiB in a MiB: `/proc/meminfo`'s `kB` is the kernel's KiB.
pub(crate) const KIB_PER_MIB: u64 = 1024;

/// The host's memory as admission reads it, in KiB: `MemAvailable` and `MemTotal`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Memory {
    pub(crate) available_kib: u64,
    pub(crate) total_kib: u64,
}

/// Where admission reads the host's memory: `None` where it cannot be read.
pub(crate) type MemoryReader = fn() -> Option<Memory>;

/// The host's memory, from `/proc/meminfo` (a kernel text file of `Name: value kB` lines);
/// `None` where the file or either field is missing, as on a host that is not Linux.
pub(crate) fn host_memory() -> Option<Memory> {
    meminfo(&std::fs::read_to_string("/proc/meminfo").ok()?)
}

/// `MemAvailable` and `MemTotal` of a `/proc/meminfo` text.
pub(super) fn meminfo(text: &str) -> Option<Memory> {
    let field = |name: &str| {
        text.lines().find_map(|line| {
            let value = line.strip_prefix(name)?.strip_prefix(':')?.trim();
            value.strip_suffix("kB")?.trim().parse::<u64>().ok()
        })
    };
    Some(Memory {
        available_kib: field("MemAvailable")?,
        total_kib: field("MemTotal")?,
    })
}

#[cfg(test)]
thread_local! {
    /// A test's memory, read in place of the host's by the pools built on its thread.
    pub(crate) static TEST_MEMORY: std::cell::Cell<Option<MemoryReader>> =
        const { std::cell::Cell::new(None) };
}

/// The reader a pool built now uses: the host's, or under a test the one it set.
pub(crate) fn memory_reader() -> MemoryReader {
    #[cfg(test)]
    if let Some(reader) = TEST_MEMORY.with(std::cell::Cell::get) {
        return reader;
    }
    host_memory
}

/// Whether the next run, of declared peak `next_kib`, may start now: always where no run of the
/// pool is in flight (`in_flight` 0), so every run is made; never where `ceiling` are; else
/// where the memory is unknown (`available_kib` `None`: the ceiling alone admits), or where
/// what is available holds the next run's peak, the whole peak of every run in flight
/// (`in_flight_kib`, their sum) and the reserve. All in KiB. `run --jobs` admits its jobs by it
/// too ([`crate::jobs`]).
#[must_use]
pub(crate) fn admits(
    available_kib: Option<u64>,
    reserve_kib: u64,
    next_kib: u64,
    in_flight_kib: u64,
    in_flight: usize,
    ceiling: usize,
) -> bool {
    if in_flight == 0 {
        return true;
    }
    if in_flight >= ceiling {
        return false;
    }
    available_kib.is_none_or(|available| {
        available
            >= next_kib
                .saturating_add(in_flight_kib)
                .saturating_add(reserve_kib)
    })
}

/// The reserve admission keeps free, in KiB: `reserve_kib` where given, else a tenth of the
/// host's total memory.
#[must_use]
pub(crate) const fn reserve_of(reserve_kib: Option<u64>, memory: Memory) -> u64 {
    match reserve_kib {
        Some(reserve) => reserve,
        None => memory.total_kib / 10,
    }
}

/// One run of an implementation: what [`run_process`] takes, its declared peak, and where its
/// answer goes.
struct Job {
    command: Vec<String>,
    directory: PathBuf,
    request: Vec<u8>,
    limit: Duration,
    peak_kib: u64,
    answer: mpsc::Sender<RunAnswer>,
}

/// The runs waiting for a slot, whether more may come, and the runs in flight.
#[derive(Default)]
struct Waiting {
    jobs: VecDeque<Job>,
    closed: bool,
    /// How many runs are in flight, and the sum of their declared peaks.
    in_flight: usize,
    in_flight_kib: u64,
}

/// What admits a run: the most in flight, the reserve (`None`: a tenth of the total) and where
/// the memory is read.
#[derive(Clone, Copy)]
struct Admission {
    ceiling: usize,
    reserve_kib: Option<u64>,
    memory: MemoryReader,
}

impl Admission {
    /// Whether `waiting`'s next run may start ([`admits`]).
    fn admits(&self, waiting: &Waiting, next_kib: u64) -> bool {
        // With nothing in flight the memory is not read: the run starts.
        if waiting.in_flight == 0 {
            return true;
        }
        let memory = (self.memory)();
        admits(
            memory.map(|memory| memory.available_kib),
            memory.map_or(0, |memory| reserve_of(self.reserve_kib, memory)),
            next_kib,
            waiting.in_flight_kib,
            waiting.in_flight,
            self.ceiling,
        )
    }
}

/// The waiting runs and the condition a slot waits on, shared by the slots.
type Shared = Arc<(Mutex<Waiting>, Condvar)>;

/// Up to N threads (the ceiling), each making one run at a time once admitted: the slots.
struct Pool {
    waiting: Shared,
    workers: Vec<JoinHandle<()>>,
}

impl Pool {
    fn new(admission: Admission) -> Self {
        let waiting: Shared = Arc::new((Mutex::new(Waiting::default()), Condvar::new()));
        let workers = (0..admission.ceiling)
            .map(|_| {
                let waiting = Arc::clone(&waiting);
                std::thread::spawn(move || {
                    while let Some(job) = next(&waiting, &admission) {
                        // Out of flight once the run ends, even where it panics.
                        let _ended = Ended {
                            waiting: &waiting,
                            peak_kib: job.peak_kib,
                        };
                        // A receiver gone (the command ended before it read the answer) needs
                        // nothing of the run.
                        let _ = job.answer.send(run_process(
                            &job.command,
                            &job.directory,
                            job.request,
                            job.limit,
                        ));
                    }
                })
            })
            .collect();
        Self { waiting, workers }
    }

    /// Queue `job` behind every run waiting (`first`: before them).
    fn push(&self, job: Job, first: bool) {
        let (lock, ready) = &*self.waiting;
        let mut waiting = lock
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if first {
            waiting.jobs.push_front(job);
        } else {
            waiting.jobs.push_back(job);
        }
        // Every slot asks again: the run first in line may be another.
        ready.notify_all();
    }
}

/// The next run a slot makes, once one waits and is admitted, counted in flight from then; runs
/// start in the order they wait, so a later run never passes one the memory holds back. `None`
/// once none waits and none will come.
fn next(waiting: &(Mutex<Waiting>, Condvar), admission: &Admission) -> Option<Job> {
    let (lock, ready) = waiting;
    let mut waiting = lock
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    loop {
        if let Some(peak_kib) = waiting.jobs.front().map(|job| job.peak_kib)
            && admission.admits(&waiting, peak_kib)
        {
            let job = waiting.jobs.pop_front().expect("a run waits");
            waiting.in_flight += 1;
            waiting.in_flight_kib = waiting.in_flight_kib.saturating_add(peak_kib);
            return Some(job);
        }
        if waiting.closed && waiting.jobs.is_empty() {
            return None;
        }
        // Woken when a run is queued or one ends, the two events that change the answer.
        waiting = ready
            .wait(waiting)
            .unwrap_or_else(std::sync::PoisonError::into_inner);
    }
}

/// A run in flight, of peak `peak_kib`: once dropped it is in flight no more, and every slot
/// asks again.
struct Ended<'a> {
    waiting: &'a (Mutex<Waiting>, Condvar),
    peak_kib: u64,
}

impl Drop for Ended<'_> {
    fn drop(&mut self) {
        let (lock, ready) = self.waiting;
        let mut waiting = lock
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        waiting.in_flight = waiting.in_flight.saturating_sub(1);
        waiting.in_flight_kib = waiting.in_flight_kib.saturating_sub(self.peak_kib);
        ready.notify_all();
    }
}

impl Drop for Pool {
    /// A run not started is dropped; the runs in flight end (their clock bounds them) and are
    /// waited for, so no process outlives the command.
    fn drop(&mut self) {
        {
            let (lock, ready) = &*self.waiting;
            let mut waiting = lock
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            waiting.jobs.clear();
            waiting.closed = true;
            ready.notify_all();
        }
        for worker in self.workers.drain(..) {
            let _ = worker.join();
        }
    }
}

/// Where a row is in a run of compare: its program's index in the manifest and its
/// implementation's among the selected ones.
pub(super) type Slot = (usize, usize);

/// The runs of the implementations of one run of compare: with N one, each made when its row
/// asks for it; with more, up to N at a time as memory admits, queued ahead of the rows (module
/// documentation).
pub(super) struct Runs {
    pool: Option<Pool>,
    /// Per row queued: the digest of the request queued, and where its answer comes.
    queued: HashMap<Slot, (String, mpsc::Receiver<RunAnswer>)>,
    /// The answer keys of the requests queued ([`AnswerKey::name`]).
    keys: HashSet<String>,
}

impl Runs {
    /// The runs of a compare with `jobs` in flight at most (one where `None`), keeping
    /// `reserve_kib` of memory free (`None`: a tenth of the host's total).
    pub(super) fn new(jobs: Option<std::num::NonZeroUsize>, reserve_kib: Option<u64>) -> Self {
        let ceiling = jobs.map_or(1, std::num::NonZeroUsize::get);
        Self {
            pool: (ceiling > 1).then(|| {
                Pool::new(Admission {
                    ceiling,
                    reserve_kib,
                    memory: memory_reader(),
                })
            }),
            queued: HashMap::new(),
            keys: HashSet::new(),
        }
    }

    /// Whether runs are queued ahead of their rows: N above one.
    pub(super) const fn ahead(&self) -> bool {
        self.pool.is_some()
    }

    /// Queue the run of the row at `slot`, whose request is `request` (its digest
    /// `request_sha256`) under the answer key named `key` where it has one; a request whose key a
    /// request queued before has is not queued (module documentation). `memory_mb` is the
    /// implementation's declared peak, which admits the run. With N one nothing is queued.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn queue(
        &mut self,
        slot: Slot,
        request_sha256: &str,
        key: Option<&str>,
        command: &[String],
        directory: &Path,
        request: Vec<u8>,
        limit: Duration,
        memory_mb: Option<u64>,
    ) {
        let Some(pool) = &self.pool else {
            return;
        };
        if key.is_some_and(|key| !self.keys.insert(key.to_owned())) {
            return;
        }
        let (answer, receiver) = mpsc::channel();
        pool.push(
            Job {
                command: command.to_vec(),
                directory: directory.to_path_buf(),
                request,
                limit,
                peak_kib: peak_kib(memory_mb),
                answer,
            },
            false,
        );
        self.queued
            .insert(slot, (request_sha256.to_owned(), receiver));
    }

    /// The run of the row at `slot`, whose request is `request` (its digest `request_sha256`):
    /// the answer of the run queued for it where that run's request is this one, else a run made
    /// now (with N above one, before every run waiting, once admitted).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn run(
        &mut self,
        slot: Slot,
        request_sha256: &str,
        command: &[String],
        directory: &Path,
        request: Vec<u8>,
        limit: Duration,
        memory_mb: Option<u64>,
    ) -> RunAnswer {
        if let Some((queued, receiver)) = self.queued.remove(&slot)
            && queued == request_sha256
            && let Ok(answer) = receiver.recv()
        {
            return answer;
        }
        let Some(pool) = &self.pool else {
            return run_process(command, directory, request, limit);
        };
        let (answer, receiver) = mpsc::channel();
        pool.push(
            Job {
                command: command.to_vec(),
                directory: directory.to_path_buf(),
                request: request.clone(),
                limit,
                peak_kib: peak_kib(memory_mb),
                answer,
            },
            true,
        );
        receiver
            .recv()
            .unwrap_or_else(|_| run_process(command, directory, request, limit))
    }
}

/// A declared peak in KiB: 0 where undeclared.
pub(crate) const fn peak_kib(memory_mb: Option<u64>) -> u64 {
    match memory_mb {
        Some(memory_mb) => memory_mb.saturating_mul(KIB_PER_MIB),
        None => 0,
    }
}

/// A pass of compare over the corpus ([`super::command`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Pass {
    /// With N above one, first: build each request and queue its run, judging nothing.
    Queue,
    /// Judge each row in manifest order, writing what a row writes.
    Judge,
}
