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

use super::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{Condvar, Mutex};
use std::thread::JoinHandle;

/// What a run gives: the process's output, or why it gave none.
type RunAnswer = Result<Ran, Failure>;

/// One run of an implementation: what [`run_process`] takes, and where its answer goes.
struct Job {
    command: Vec<String>,
    directory: PathBuf,
    request: Vec<u8>,
    limit: Duration,
    answer: mpsc::Sender<RunAnswer>,
}

/// The runs waiting for a slot, and whether more may come.
#[derive(Default)]
struct Waiting {
    jobs: VecDeque<Job>,
    closed: bool,
}

/// N threads, each making one run at a time: the slots.
struct Pool {
    waiting: Arc<(Mutex<Waiting>, Condvar)>,
    workers: Vec<JoinHandle<()>>,
}

impl Pool {
    fn new(slots: usize) -> Self {
        let waiting = Arc::new((Mutex::new(Waiting::default()), Condvar::new()));
        let workers = (0..slots)
            .map(|_| {
                let waiting = Arc::clone(&waiting);
                std::thread::spawn(move || {
                    while let Some(job) = next(&waiting) {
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
        ready.notify_one();
    }
}

/// The next run a slot makes, once one waits; `None` once none waits and none will come.
fn next(waiting: &(Mutex<Waiting>, Condvar)) -> Option<Job> {
    let (lock, ready) = waiting;
    let mut waiting = lock
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    loop {
        if let Some(job) = waiting.jobs.pop_front() {
            return Some(job);
        }
        if waiting.closed {
            return None;
        }
        waiting = ready
            .wait(waiting)
            .unwrap_or_else(std::sync::PoisonError::into_inner);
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
/// asks for it; with more, up to N at a time, queued ahead of the rows (module documentation).
pub(super) struct Runs {
    pool: Option<Pool>,
    /// Per row queued: the digest of the request queued, and where its answer comes.
    queued: HashMap<Slot, (String, mpsc::Receiver<RunAnswer>)>,
    /// The answer keys of the requests queued ([`AnswerKey::name`]).
    keys: HashSet<String>,
}

impl Runs {
    /// The runs of a compare with `jobs` in flight at most (one where `None`).
    pub(super) fn new(jobs: Option<std::num::NonZeroUsize>) -> Self {
        let slots = jobs.map_or(1, std::num::NonZeroUsize::get);
        Self {
            pool: (slots > 1).then(|| Pool::new(slots)),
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
    /// request queued before has is not queued (module documentation). With N one nothing is
    /// queued.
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
                answer,
            },
            false,
        );
        self.queued
            .insert(slot, (request_sha256.to_owned(), receiver));
    }

    /// The run of the row at `slot`, whose request is `request` (its digest `request_sha256`):
    /// the answer of the run queued for it where that run's request is this one, else a run made
    /// now (with N above one, in the next slot free, before every run waiting).
    pub(super) fn run(
        &mut self,
        slot: Slot,
        request_sha256: &str,
        command: &[String],
        directory: &Path,
        request: Vec<u8>,
        limit: Duration,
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
                answer,
            },
            true,
        );
        receiver
            .recv()
            .unwrap_or_else(|_| run_process(command, directory, request, limit))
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
