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
//! request is the one it builds ([`Runs::run`]). Nothing but the processes runs concurrently,
//! and a fill's record conversations, below.
//! A leg whose backend calls are memoized has no run to queue: its row's adapter converses with
//! the command; the first pass queues its *walk* instead ([`Runs::queue_walk`]: its conversation
//! under misses `stop`, which makes no backend call and writes nothing; `super::staged`, "The
//! schedule"), and the judging pass takes it in the row's turn ([`Runs::walked`]). Under
//! `--fill`, a walk with a call that had no record is followed, on the pool, by the row's record
//! conversation, queued by the walk's slot behind every run waiting and admitted at the leg's
//! `calls.memory_mb` (or one at a time, *sole*, where it declares none); it writes call records,
//! by `super::staged`'s rules, and the judging pass takes it in the row's turn as it takes a walk.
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
//! implementation's declared peak (`memory_mb`, 0 where undeclared; a record conversation's,
//! `calls.memory_mb`), with a reserve kept free, and a sole job never beside another sole job.
//! A run in flight is counted at its whole peak even when it has allocated nothing yet, so a
//! burst of starts cannot overshoot; that may admit fewer runs than fit, never more. With no
//! run of the pool in flight the next run starts whatever the memory, so every queued run is
//! made. Admission is asked again only when a run is queued or one ends, never on a timer. The
//! memory is the kernel's `MemAvailable` (`/proc/meminfo` on Linux) or Mach `host_statistics64`
//! (`(free - speculative) + external + purgeable` pages beside `hw.memsize`) on macOS; where it
//! cannot be read (other hosts) the ceiling alone admits. Waiting for memory changes when a run
//! starts, never what it
//! answers, so the rows, the records and the lock are those of any N.

use super::serve::{Servers, ask};
use super::staged::{Calls, Walk, Walked};
use super::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{Condvar, Mutex};
use std::thread::JoinHandle;

/// What a run gives: the process's output, or why it gave none.
type RunAnswer = Result<Ran, Failure>;

/// KiB in a MiB: `/proc/meminfo`'s `kB` is the kernel's KiB.
pub(crate) const KIB_PER_MIB: u64 = 1024;

/// The host's memory as admission reads it, in KiB: available and total physical memory.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Memory {
    pub(crate) available_kib: u64,
    pub(crate) total_kib: u64,
}

/// Where admission reads the host's memory: `None` where it cannot be read.
pub(crate) type MemoryReader = fn() -> Option<Memory>;

/// The host's memory: `/proc/meminfo` (`MemAvailable` and `MemTotal`) on Linux, or `sysctl`
/// (`hw.memsize`) and Mach `host_statistics64(HOST_VM_INFO64)` on macOS; `None` where the host
/// does not expose either.
#[cfg(not(target_os = "macos"))]
pub(crate) fn host_memory() -> Option<Memory> {
    meminfo(&std::fs::read_to_string("/proc/meminfo").ok()?)
}

/// The host's memory on macOS: `sysctlbyname("hw.memsize")` for total RAM and Mach
/// `host_statistics64(HOST_VM_INFO64)` (scaled by `host_page_size`) for reclaimable + free RAM.
#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
pub(crate) fn host_memory() -> Option<Memory> {
    use std::ffi::{c_char, c_int, c_void};

    const KERN_SUCCESS: c_int = 0;
    const HOST_VM_INFO64: c_int = 4;
    /// MIG's `host_info64_t` upper bound (`256` `integer_t` words = 1024 bytes): passing the full
    /// capacity keeps `host_statistics64` immune to `MIG_ARRAY_TOO_LARGE` when future macOS
    /// releases append fields to `struct vm_statistics64`.
    const HOST_INFO64_MAX_WORDS: usize = 256;
    /// Stable REV1 prefix of `struct vm_statistics64` (through
    /// `total_uncompressed_pages_in_compressor`): 152 bytes = 38 `integer_t` words.
    const VM_STATISTICS64_REV1_WORDS: usize = 38;

    #[repr(C)]
    #[allow(dead_code)]
    struct VmStatistics64Buffer {
        free_count: u32,
        active_count: u32,
        inactive_count: u32,
        wire_count: u32,
        zero_fill_count: u64,
        reactivations: u64,
        pageins: u64,
        pageouts: u64,
        faults: u64,
        cow_faults: u64,
        lookups: u64,
        hits: u64,
        purges: u64,
        purgeable_count: u32,
        speculative_count: u32,
        decompressions: u64,
        compressions: u64,
        swapins: u64,
        swapouts: u64,
        compressor_page_count: u32,
        throttled_count: u32,
        external_page_count: u32,
        internal_page_count: u32,
        total_uncompressed_pages_in_compressor: u64,
        _tail: [i32; HOST_INFO64_MAX_WORDS - VM_STATISTICS64_REV1_WORDS],
    }

    const {
        assert!(
            std::mem::size_of::<VmStatistics64Buffer>()
                == HOST_INFO64_MAX_WORDS * std::mem::size_of::<i32>()
        );
        assert!(std::mem::offset_of!(VmStatistics64Buffer, free_count) == 0);
        assert!(std::mem::offset_of!(VmStatistics64Buffer, purgeable_count) == 88);
        assert!(std::mem::offset_of!(VmStatistics64Buffer, speculative_count) == 92);
        assert!(std::mem::offset_of!(VmStatistics64Buffer, external_page_count) == 136);
        assert!(std::mem::offset_of!(VmStatistics64Buffer, internal_page_count) == 140);
    }

    unsafe extern "C" {
        static mach_task_self_: u32;
        fn sysctlbyname(
            name: *const c_char,
            oldp: *mut c_void,
            oldlenp: *mut usize,
            newp: *const c_void,
            newlen: usize,
        ) -> c_int;
        fn mach_host_self() -> u32;
        fn mach_port_deallocate(task: u32, name: u32) -> c_int;
        fn host_page_size(host: u32, out_page_size: *mut usize) -> c_int;
        fn host_statistics64(
            host_priv: u32,
            flavor: c_int,
            host_info_out: *mut i32,
            host_info_out_cnt: *mut u32,
        ) -> c_int;
    }

    struct HostPort(u32);
    impl Drop for HostPort {
        fn drop(&mut self) {
            if self.0 != 0 {
                // SAFETY: `self.0` is a send right returned by `mach_host_self()` and owned solely
                // by this guard; `mach_task_self_` is libSystem's read-only task port global.
                unsafe {
                    mach_port_deallocate(mach_task_self_, self.0);
                }
            }
        }
    }

    let mut total_bytes: u64 = 0;
    let mut total_len = std::mem::size_of::<u64>();
    // SAFETY: `oldp` points to `total_len` writable bytes of `total_bytes`, `name` is a static
    // NUL-terminated C string, and `newp` is null with `newlen == 0` (read-only query).
    let sysctl_ok = unsafe {
        sysctlbyname(
            c"hw.memsize".as_ptr(),
            (&raw mut total_bytes).cast::<c_void>(),
            &raw mut total_len,
            std::ptr::null(),
            0,
        )
    };
    if sysctl_ok != 0 || total_len != std::mem::size_of::<u64>() {
        return None;
    }

    // SAFETY: `mach_host_self()` takes no arguments and returns a Mach port send right (or 0 on
    // failure), released unconditionally by `HostPort::drop`.
    let host = HostPort(unsafe { mach_host_self() });
    if host.0 == 0 {
        return None;
    }

    let mut page_size_bytes: usize = 0;
    // SAFETY: `host.0` is a valid host port and `page_size_bytes` is a valid writable `usize`.
    // Using `host_page_size` instead of `sysconf(_SC_PAGESIZE)` returns the kernel VM page size
    // that `host_statistics64` counts in (16 KiB on Apple Silicon even under Rosetta 2).
    if unsafe { host_page_size(host.0, &raw mut page_size_bytes) } != KERN_SUCCESS {
        return None;
    }

    let mut stats = std::mem::MaybeUninit::<VmStatistics64Buffer>::zeroed();
    let mut count = u32::try_from(HOST_INFO64_MAX_WORDS).ok()?;
    // SAFETY: `stats` is a zeroed, properly aligned buffer of `HOST_INFO64_MAX_WORDS` `i32` words
    // and `count` names its exact word capacity.
    let kr = unsafe {
        host_statistics64(
            host.0,
            HOST_VM_INFO64,
            stats.as_mut_ptr().cast::<i32>(),
            &raw mut count,
        )
    };
    if kr != KERN_SUCCESS || usize::try_from(count).ok()? < VM_STATISTICS64_REV1_WORDS {
        return None;
    }
    // SAFETY: `stats` was zero-initialized and the kernel wrote at least the REV1 prefix.
    let stats = unsafe { stats.assume_init() };
    macos_memory_from_counts(
        total_bytes,
        u64::try_from(page_size_bytes).ok()?,
        stats.free_count,
        stats.speculative_count,
        stats.external_page_count,
        stats.purgeable_count,
    )
}

/// Converts macOS `hw.memsize`, `host_page_size`, and `vm_statistics64` page counters into
/// [`Memory`].
///
/// In XNU, `free_count` and `external_page_count` both include `speculative_count`, while
/// `purgeable_count` is a disjoint subset of `internal_page_count`. `inactive_count` is
/// deliberately excluded because it includes inactive anonymous heap (such as held definitions in
/// `search::ahead`), which is not reclaimable without swap.
#[cfg(any(target_os = "macos", test))]
pub(super) fn macos_memory_from_counts(
    total_bytes: u64,
    page_size_bytes: u64,
    free_pages: u32,
    speculative_pages: u32,
    external_pages: u32,
    purgeable_pages: u32,
) -> Option<Memory> {
    if page_size_bytes == 0 || total_bytes < 1024 {
        return None;
    }
    let total_kib = total_bytes / 1024;
    let available_pages = u64::from(free_pages.saturating_sub(speculative_pages))
        .saturating_add(u64::from(external_pages))
        .saturating_add(u64::from(purgeable_pages));
    let available_kib = u64::try_from(
        u128::from(available_pages)
            .saturating_mul(u128::from(page_size_bytes))
            / 1024,
    )
    .unwrap_or(u64::MAX)
    .min(total_kib);
    Some(Memory {
        available_kib,
        total_kib,
    })
}

/// `MemAvailable` and `MemTotal` of a `/proc/meminfo` text.
#[cfg(any(not(target_os = "macos"), test))]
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

/// One job of a slot: a run of an implementation ([`run_process`]), or a memoized leg's walk or
/// record conversation ([`super::staged::Walked`]), each sending what it gives where its row
/// reads it; its declared peak; and whether it is *sole*: a record conversation of a leg that
/// declares no peak for it (`calls.memory_mb`), which starts only where no other sole job is in
/// flight.
struct Job {
    peak_kib: u64,
    sole: bool,
    work: Box<dyn FnOnce() + Send>,
}

impl Job {
    /// The run of `command` in `directory` on `request` under `limit` (a row of a server of
    /// `serve` where given, [`ask`]), its answer sent to `answer`; a receiver gone (the command
    /// ended before it read the answer) needs nothing of it.
    #[allow(clippy::too_many_arguments)]
    fn run(
        servers: &Arc<Servers>,
        command: &[String],
        serve: Option<&[String]>,
        directory: &Path,
        request: Vec<u8>,
        limit: Duration,
        peak_kib: u64,
        answer: mpsc::Sender<RunAnswer>,
    ) -> Self {
        let (command, directory) = (command.to_vec(), directory.to_path_buf());
        let (servers, serve) = (Arc::clone(servers), serve.map(<[String]>::to_vec));
        Self {
            peak_kib,
            sole: false,
            work: Box::new(move || {
                let answer_now = ask(
                    &servers,
                    &command,
                    serve.as_deref(),
                    &directory,
                    request,
                    limit,
                );
                let _ = answer.send(answer_now);
            }),
        }
    }
}

/// The runs waiting for a slot, whether more may come, and the runs in flight.
#[derive(Default)]
struct Waiting {
    jobs: VecDeque<Job>,
    closed: bool,
    /// How many runs are in flight, and the sum of their declared peaks.
    in_flight: usize,
    in_flight_kib: u64,
    /// How many [`Permit`]s are asked for and not yet admitted: first in line, so no waiting run
    /// starts before them.
    permits: usize,
    /// Whether a sole job ([`Job`]) is in flight.
    sole: bool,
    /// How many pool jobs have ended (read by `--progress` heartbeats).
    finished: usize,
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
    /// Whether `waiting`'s next run, of peak `next_kib`, may start ([`admits`]); a sole one
    /// never beside another sole one.
    fn admits(&self, waiting: &Waiting, next_kib: u64, sole: bool) -> bool {
        if sole && waiting.sole {
            return false;
        }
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
    admission: Admission,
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
                            sole: job.sole,
                        };
                        (job.work)();
                    }
                })
            })
            .collect();
        Self {
            waiting,
            workers,
            admission,
        }
    }

    /// Queue `job` behind every run waiting (`first`: before them).
    fn push(&self, job: Job, first: bool) {
        push(&self.waiting, job, first);
    }
}

/// Queue `job` on the pool `waiting` behind every run waiting (`first`: before them); where the
/// pool is closed (the command is ending) the job is dropped, and with it the sender its row
/// would read.
fn push(waiting: &Shared, job: Job, first: bool) {
    let (lock, ready) = &**waiting;
    let mut waiting = lock
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if waiting.closed {
        return;
    }
    if first {
        waiting.jobs.push_front(job);
    } else {
        waiting.jobs.push_back(job);
    }
    // Every slot asks again: the run first in line may be another.
    ready.notify_all();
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
        if waiting.permits == 0
            && let Some((peak_kib, sole)) = waiting.jobs.front().map(|job| (job.peak_kib, job.sole))
            && admission.admits(&waiting, peak_kib, sole)
        {
            let job = waiting.jobs.pop_front().expect("a run waits");
            waiting.in_flight += 1;
            waiting.in_flight_kib = waiting.in_flight_kib.saturating_add(peak_kib);
            waiting.sole |= sole;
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

/// A run in flight, of peak `peak_kib` (and sole, [`Job`]): once dropped it is in flight no
/// more, and every slot asks again.
struct Ended<'a> {
    waiting: &'a (Mutex<Waiting>, Condvar),
    peak_kib: u64,
    sole: bool,
}

impl Drop for Ended<'_> {
    fn drop(&mut self) {
        let (lock, ready) = self.waiting;
        let mut waiting = lock
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        waiting.in_flight = waiting.in_flight.saturating_sub(1);
        waiting.in_flight_kib = waiting.in_flight_kib.saturating_sub(self.peak_kib);
        waiting.finished = waiting.finished.saturating_add(1);
        if self.sole {
            waiting.sole = false;
        }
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

/// A run made on the command's own thread, admitted as a run of the pool is (an implementation
/// whose backend calls are memoized, `super::staged`, whose adapter converses with that thread):
/// counted in flight at its declared peak while it is held, and out of flight once dropped.
pub(super) struct Permit {
    waiting: Shared,
    peak_kib: u64,
    sole: bool,
}

impl Drop for Permit {
    fn drop(&mut self) {
        drop(Ended {
            waiting: &self.waiting,
            peak_kib: self.peak_kib,
            sole: self.sole,
        });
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
    /// Per row of a memoized leg queued: the digest of its request, and where its walk (or its
    /// record conversation) comes.
    walks: HashMap<Slot, (String, mpsc::Receiver<Walked>)>,
    /// The calls of the memoized legs' record conversations in flight, and the records they
    /// wrote (`super::staged`, "The schedule").
    calls: Arc<Calls>,
    /// The servers of the legs that declare `serve` (`super::serve`), killed once the last
    /// holder (this, the pool's jobs, the walks) is dropped, after the pool's slots ended.
    servers: Arc<Servers>,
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
            walks: HashMap::new(),
            calls: Arc::default(),
            servers: Arc::default(),
        }
    }

    /// The servers of this compare (`super::serve`).
    pub(super) fn servers(&self) -> Arc<Servers> {
        Arc::clone(&self.servers)
    }

    /// The calls of the record conversations of this compare (`super::staged`, "The schedule").
    pub(super) fn calls(&self) -> &Calls {
        &self.calls
    }

    /// A [`Permit`] for a run of declared peak `memory_mb` made on this thread, once [`admits`]
    /// says it may start beside the runs in flight: first in line, as a run [`Runs::run`] makes
    /// now is. `None` with N one, where nothing else is in flight.
    pub(super) fn permit(&self, memory_mb: Option<u64>) -> Option<Permit> {
        self.permit_of(peak_kib(memory_mb), false)
    }

    /// A [`Permit`] for a run of peak `peak_kib` made on this thread, sole where `sole` ([`Job`]),
    /// as [`Self::permit`] gives one.
    pub(super) fn permit_of(&self, peak_kib: u64, sole: bool) -> Option<Permit> {
        let pool = self.pool.as_ref()?;
        let (lock, ready) = &*pool.waiting;
        let mut waiting = lock
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        waiting.permits += 1;
        while !pool.admission.admits(&waiting, peak_kib, sole) {
            waiting = ready
                .wait(waiting)
                .unwrap_or_else(std::sync::PoisonError::into_inner);
        }
        waiting.permits -= 1;
        waiting.in_flight += 1;
        waiting.in_flight_kib = waiting.in_flight_kib.saturating_add(peak_kib);
        waiting.sole |= sole;
        // The runs waiting behind it ask again.
        ready.notify_all();
        Some(Permit {
            waiting: Arc::clone(&pool.waiting),
            peak_kib,
            sole,
        })
    }

    /// Whether runs are queued ahead of their rows: N above one.
    pub(super) const fn ahead(&self) -> bool {
        self.pool.is_some()
    }

    /// The maximum runs in flight (1 without a pool).
    pub(super) fn ceiling(&self) -> usize {
        self.pool
            .as_ref()
            .map_or(1, |pool| pool.admission.ceiling)
    }

    /// How many runs and walks are currently queued on the pool.
    pub(super) fn queued_count(&self) -> usize {
        self.queued.len() + self.walks.len()
    }

    /// A handle for `--progress` heartbeats to read `(in_flight, finished)` counts without
    /// borrowing `self`.
    pub(super) fn progress_counter(&self) -> Option<ProgressCounter> {
        self.pool.as_ref().map(|pool| ProgressCounter {
            waiting: Arc::clone(&pool.waiting),
        })
    }

    /// Queue the run of the row at `slot`, whose request is `request` (its digest
    /// `request_sha256`) under the answer key named `key` where it has one; a request whose key a
    /// request queued before has is not queued (module documentation). `memory_mb` is the
    /// implementation's declared peak, which admits the run. With N one nothing is queued. The
    /// run is a row of a server of `serve` where given ([`ask`]).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn queue(
        &mut self,
        slot: Slot,
        request_sha256: &str,
        key: Option<&str>,
        command: &[String],
        serve: Option<&[String]>,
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
            Job::run(
                &self.servers,
                command,
                serve,
                directory,
                request,
                limit,
                peak_kib(memory_mb),
                answer,
            ),
            false,
        );
        self.queued
            .insert(slot, (request_sha256.to_owned(), receiver));
    }

    /// Queue the walk of the memoized leg's row at `slot` ([`super::staged::Walked`]), admitted
    /// at its leg's declared peak `memory_mb`, which bounds its adapter's. Under `record`
    /// ([`Walk::records`]) a walk with a call that had no record is not sent: the slot queues the
    /// row's record conversation in its place ([`Walk::record`]), behind every run waiting,
    /// admitted at its own peak ([`Walk::record_peak`]), and that is sent. With N one nothing is
    /// queued.
    pub(super) fn queue_walk(&mut self, slot: Slot, memory_mb: Option<u64>, walk: Walk) {
        let Some(pool) = &self.pool else {
            return;
        };
        let (send, receiver) = mpsc::channel();
        let request_sha256 = walk.request_sha256().to_owned();
        let waiting = Arc::clone(&pool.waiting);
        let calls = Arc::clone(&self.calls);
        pool.push(
            Job {
                peak_kib: peak_kib(memory_mb),
                sole: false,
                work: Box::new(move || {
                    let walked = walk.walk();
                    if !walk.records() || walked.stands(super::staged::Miss::Record) {
                        let _ = send.send(walked);
                        return;
                    }
                    let (peak_kib, sole) = walk.record_peak();
                    push(
                        &waiting,
                        Job {
                            peak_kib,
                            sole,
                            work: Box::new(move || {
                                let _ = send.send(walk.record(&calls));
                            }),
                        },
                        false,
                    );
                }),
            },
            false,
        );
        self.walks.insert(slot, (request_sha256, receiver));
    }

    /// The walk queued for the row at `slot`, once made, where its request is `request_sha256`;
    /// `None` where none was queued, the row's request is another, or the walk gave nothing (its
    /// slot panicked): the row then makes its conversation itself.
    pub(super) fn walked(&mut self, slot: Slot, request_sha256: &str) -> Option<Walked> {
        let (queued, receiver) = self.walks.remove(&slot)?;
        if queued != request_sha256 {
            return None;
        }
        receiver.recv().ok()
    }

    /// The run of the row at `slot`, whose request is `request` (its digest `request_sha256`):
    /// the answer of the run queued for it where that run's request is this one, else a run made
    /// now (with N above one, before every run waiting, once admitted); a row of a server of
    /// `serve` where given ([`ask`]).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn run(
        &mut self,
        slot: Slot,
        request_sha256: &str,
        command: &[String],
        serve: Option<&[String]>,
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
            return ask(&self.servers, command, serve, directory, request, limit);
        };
        let (answer, receiver) = mpsc::channel();
        pool.push(
            Job::run(
                &self.servers,
                command,
                serve,
                directory,
                request.clone(),
                limit,
                peak_kib(memory_mb),
                answer,
            ),
            true,
        );
        receiver
            .recv()
            .unwrap_or_else(|_| ask(&self.servers, command, serve, directory, request, limit))
    }
}

/// Shared handle for `compare --jobs --progress` heartbeats to read `(in_flight, finished)`.
pub(super) struct ProgressCounter {
    waiting: Shared,
}

impl ProgressCounter {
    pub(super) fn counts(&self) -> (usize, usize) {
        let waiting = self
            .waiting
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        (waiting.in_flight, waiting.finished)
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

#[cfg(test)]
mod tests {
    use super::*;

    /// 1 GiB available of 2.
    #[allow(clippy::unnecessary_wraps)]
    fn one_gib() -> Option<Memory> {
        Some(Memory {
            available_kib: 1024 * 1024,
            total_kib: 2 * 1024 * 1024,
        })
    }

    /// A pool of two slots over [`one_gib`] with no reserve, and a run of declared peak
    /// `memory_mb` in flight in it for `seconds` (once this returns, it has started).
    fn in_flight(name: &str, memory_mb: u64, seconds: &str) -> (Runs, PathBuf) {
        TEST_MEMORY.with(|memory| memory.set(Some(one_gib)));
        let mut runs = Runs::new(std::num::NonZeroUsize::new(2), Some(0));
        TEST_MEMORY.with(|memory| memory.set(None));
        let dir =
            std::env::temp_dir().join(format!("kink-flow-permit-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let script = format!("touch started; sleep {seconds}");
        runs.queue(
            (0, 0),
            "request",
            None,
            &["sh".to_owned(), "-c".to_owned(), script],
            None,
            &dir,
            Vec::new(),
            Duration::from_secs(30),
            Some(memory_mb),
        );
        let asked = Instant::now();
        while !dir.join("started").exists() {
            assert!(asked.elapsed() < Duration::from_secs(10), "the run starts");
            std::thread::sleep(Duration::from_millis(10));
        }
        (runs, dir)
    }

    /// A conversation's permit is admitted by memory as the pool's runs are: beside a run in
    /// flight whose peak and its own exceed what is available it waits for that run to end, and
    /// beside one they fit with it starts at once.
    #[test]
    fn a_permit_is_admitted_by_memory_beside_the_runs_in_flight() {
        let (runs, dir) = in_flight("full", 600, "1");
        let asked = Instant::now();
        let permit = runs.permit(Some(600));
        assert!(permit.is_some());
        assert!(
            asked.elapsed() >= Duration::from_millis(500),
            "600 MiB beside 600 MiB in flight is more than 1 GiB: it waited for the run"
        );
        drop(permit);
        let _ = std::fs::remove_dir_all(&dir);

        let (runs, dir) = in_flight("fits", 100, "2");
        let asked = Instant::now();
        let permit = runs.permit(Some(100));
        assert!(permit.is_some());
        assert!(
            asked.elapsed() < Duration::from_millis(1500),
            "200 MiB fits: it did not wait for the run"
        );
        drop(permit);
        let _ = std::fs::remove_dir_all(&dir);
        // With N one there is no pool, and nothing else in flight: no permit is needed.
        assert!(Runs::new(None, None).permit(Some(600)).is_none());
    }

    #[test]
    fn macos_memory_from_counts_handles_page_sizes_speculative_overlap_and_bounds() {
        // 16 GiB total, Apple Silicon 16 KiB pages:
        // free = 200_000 (includes 20_000 speculative), external = 300_000 (also includes 20_000
        // speculative), purgeable = 50_000 => (200_000 - 20_000) + 300_000 + 50_000 = 530_000 pages
        // = 8_480_000 KiB.
        let total_bytes = 16 * 1024 * 1024 * 1024_u64;
        let mem = macos_memory_from_counts(total_bytes, 16_384, 200_000, 20_000, 300_000, 50_000)
            .unwrap();
        assert_eq!(mem.total_kib, 16 * 1024 * 1024);
        assert_eq!(mem.available_kib, 530_000 * 16);

        // 8 GiB total, Intel x86_64 4 KiB pages.
        let mem_4k = macos_memory_from_counts(
            8 * 1024 * 1024 * 1024,
            4_096,
            100_000,
            10_000,
            200_000,
            25_000,
        )
        .unwrap();
        assert_eq!(mem_4k.total_kib, 8 * 1024 * 1024);
        assert_eq!(mem_4k.available_kib, 315_000 * 4);

        // Speculative exceeding free saturates without underflow; result is clamped to total_kib.
        let clamped = macos_memory_from_counts(
            1024 * 1024,
            16_384,
            10,
            50,
            1_000_000,
            1_000_000,
        )
        .unwrap();
        assert_eq!(clamped.total_kib, 1024);
        assert_eq!(clamped.available_kib, 1024);

        // Huge page counts with a large page size stay overflow-free and clamp to total_kib.
        let huge = macos_memory_from_counts(
            total_bytes,
            65_536,
            u32::MAX,
            0,
            u32::MAX,
            u32::MAX,
        )
        .unwrap();
        assert_eq!(huge.total_kib, 16 * 1024 * 1024);
        assert_eq!(huge.available_kib, huge.total_kib);

        // Invalid page size or sub-KiB total returns None.
        assert_eq!(macos_memory_from_counts(total_bytes, 0, 10, 0, 10, 0), None);
        assert_eq!(macos_memory_from_counts(512, 4_096, 10, 0, 10, 0), None);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn host_memory_reads_positive_bounded_memory_and_admits_respects_reserve() {
        let memory = host_memory().expect("host memory should be readable on Linux and macOS");
        assert!(memory.total_kib > 0, "{memory:?}");
        assert!(memory.available_kib > 0, "{memory:?}");
        assert!(memory.available_kib <= memory.total_kib, "{memory:?}");
        // Idle pool always admits; busy pool admits when reserve fits and rejects when reserve
        // exceeds available memory.
        assert!(admits(
            Some(memory.available_kib),
            memory.total_kib.saturating_add(1),
            1024,
            0,
            0,
            4,
        ));
        assert!(admits(Some(memory.available_kib), 0, 0, 0, 1, 4));
        assert!(!admits(
            Some(memory.available_kib),
            memory.total_kib.saturating_add(1),
            1024,
            1024,
            1,
            4,
        ));
    }
}
