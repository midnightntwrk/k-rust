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
//! [`admits`] says the host's memory holds it beside the jobs in flight, each counted at its
//! charge, with a reserve kept free; with no job in flight the next starts whatever the memory, so
//! every job is made. A job's charge is the declared peak (`[budget] memory_mb`, 0 where
//! undeclared) until [`MEASURED_AFTER`] jobs of the pool have ended; from then on it is what the
//! pool measured a job to hold ([`Measured`]), with a margin, at least [`MEASURED_FLOOR_KIB`] and
//! at most the declared peak. The jobs of one process share the loaded specification, so a job
//! adds far less than a run of its own measures (KPERF-1). Admission is asked again
//! only when a job ends or what it counts is given back (a load held, a lead's runs, a job
//! waiting), never on a timer. The memory is read as `compare` reads it
//! ([`crate::compare::jobs::memory_reader`]: Linux `/proc/meminfo`, macOS `host_statistics64`, or
//! a test's).
//!
//! Every worker thread gets [`DEFINITION_STACK_BYTES`] of stack: the stack `kink-flow`'s command
//! line gives the calling thread (`crate::cli::on_stack`), so a job's thread has at least the
//! calling thread's stack there. A stack stop depends on the thread's stack and on the stack the
//! other threads hold (the simplifier's process-wide budget), which is why its answer is outside
//! the promise and why the caller makes such a job again alone.
//!
//! When a pool of two or more worker threads has ended, the heap they freed is given back to the
//! kernel ([`crate::heap::release_freed`]), so the memory later pools are admitted against is not
//! narrowed by memory no object holds. That changes no answer.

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
    /// Whether a job is charged what the pool measured once [`MEASURED_AFTER`] jobs ended
    /// ([`Measured`]), at most `memory_mb`: the runs of `run --jobs`. A resolution's charge
    /// ([`Self::for_resolutions`]) is its declared peak alone.
    pub measured: bool,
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
            measured: true,
        })
    }

    /// Whether every job is admitted on the reserve alone: no peak is declared.
    #[must_use]
    pub const fn on_reserve(&self) -> bool {
        self.memory_mb.is_none()
    }

    /// These jobs as the resolutions of a mutation list run on them: each charged
    /// `resolve_memory_mb` (`[budget] resolve_memory_mb`) where the flow declares it, else this
    /// command's `memory_mb`, under the same ceiling and reserve. A resolution only loads the
    /// edited definition, which holds far less than a run, so a declared smaller peak lets more of
    /// them start beside one another; it changes when each starts, never what it gives.
    #[must_use]
    pub const fn for_resolutions(self, resolve_memory_mb: Option<u64>) -> Self {
        Self {
            memory_mb: match resolve_memory_mb {
                Some(peak) => Some(peak),
                None => self.memory_mb,
            },
            measured: false,
            ..self
        }
    }

    /// These jobs for lightweight input preparation (reading files, decoding typed inputs,
    /// computing digests, and checking stored result records): admitted on the ceiling and
    /// reserve alone without per-execution `[budget] memory_mb` or measured memory charges.
    #[must_use]
    pub const fn for_preparation(self) -> Self {
        Self {
            memory_mb: None,
            measured: false,
            ..self
        }
    }
}

/// How many jobs of a pool end before a job is charged what the pool measured ([`Measured`]):
/// enough that the measurement has seen jobs run to their end, not only start.
pub const MEASURED_AFTER: usize = 4;

/// The least a job is charged from a measurement ([`Measured::charge_kib`]): 512 MiB.
pub const MEASURED_FLOOR_KIB: u64 = 512 * 1024;

/// What a pool measured one job to hold: the process's resident memory above what it held when
/// the pool's admission was made (the loaded specification and everything before the pool),
/// divided by the jobs in flight, read as each job ends, before its slot is given back; the most
/// of those readings. The reading is taken after the ending job's work has returned, its backend
/// already freed, so it can stand below what the jobs held at their peak in flight; it is no
/// bound. The margin and the reserve hold the difference: on the 30 heaviest programs of krs's
/// kore.k flow (KPERF-2, 2026-12-05) the most a job in flight grew, sampled every 2 s, was 0.95
/// of the charge then in force (1.43 times the reading). A job heavier than every job seen so far
/// is held by the margin and the reserve as well, and raises the reading when it ends.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Measured {
    /// The process's resident memory when the pool's admission was made, in KiB.
    base_kib: Option<u64>,
    /// The most resident memory above `base_kib` one job in flight held, in KiB.
    per_job_kib: u64,
    /// The jobs that ended.
    ended: usize,
}

impl Measured {
    /// A job's end, with `in_flight` jobs in flight (it among them) and the process holding
    /// `resident_kib` now (`None`: unread, which measures nothing).
    fn job_ended(&mut self, in_flight: usize, resident_kib: Option<u64>) {
        self.ended += 1;
        if let (Some(base), Some(resident)) = (self.base_kib, resident_kib) {
            let per_job = resident.saturating_sub(base) / (in_flight.max(1) as u64);
            self.per_job_kib = self.per_job_kib.max(per_job);
        }
    }

    /// The charge of the next job, declared at `declared_kib`: the declared peak before
    /// [`MEASURED_AFTER`] jobs ended or where nothing was read; after, one and a half times the
    /// measurement, at least [`MEASURED_FLOOR_KIB`] and at most the declared peak. A declared
    /// peak of 0 (undeclared, admitted on the reserve alone) stays 0.
    #[must_use]
    pub const fn charge_kib(&self, declared_kib: u64) -> u64 {
        if self.base_kib.is_none() || self.ended < MEASURED_AFTER {
            return declared_kib;
        }
        let measured = self.per_job_kib.saturating_add(self.per_job_kib / 2);
        let floored = if measured < MEASURED_FLOOR_KIB {
            MEASURED_FLOOR_KIB
        } else {
            measured
        };
        if floored < declared_kib {
            floored
        } else {
            declared_kib
        }
    }
}

/// Where a pool reads the process's resident memory, in KiB: `None` where it cannot be read.
pub(crate) type ResidentReader = fn() -> Option<u64>;

/// The process's resident memory in KiB: `VmRSS` from `/proc/self/status` on Linux, or
/// `ri_phys_footprint` from `proc_pid_rusage(RUSAGE_INFO_V2)` on macOS; `None` on other hosts.
#[cfg(all(
    not(target_os = "macos"),
    any(not(test), target_os = "linux")
))]
fn process_resident_kib() -> Option<u64> {
    status_vm_rss_kib(&std::fs::read_to_string("/proc/self/status").ok()?)
}

/// Parses `VmRSS` in KiB from Linux `/proc/self/status` text.
#[cfg(any(not(target_os = "macos"), test))]
fn status_vm_rss_kib(status: &str) -> Option<u64> {
    status.lines().find_map(|line| {
        let value = line.strip_prefix("VmRSS:")?.trim();
        value.strip_suffix("kB")?.trim().parse::<u64>().ok()
    })
}

/// The process's physical footprint in KiB on macOS via `proc_pid_rusage(RUSAGE_INFO_V2)`.
///
/// `ri_phys_footprint` counts dirty anonymous and compressed pages (matching Jetsam and Activity
/// Monitor) and drops immediately when freed pages are returned via `release_freed`, unlike
/// `getrusage`'s monotonic `ru_maxrss`.
#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
fn process_resident_kib() -> Option<u64> {
    use std::ffi::{c_int, c_void};

    const RUSAGE_INFO_V2: c_int = 2;

    #[repr(C)]
    #[allow(dead_code)]
    struct RusageInfoV2 {
        ri_uuid: [u8; 16],
        ri_user_time: u64,
        ri_system_time: u64,
        ri_pkg_idle_wkups: u64,
        ri_interrupt_wkups: u64,
        ri_pageins: u64,
        ri_wired_size: u64,
        ri_resident_size: u64,
        ri_phys_footprint: u64,
        ri_proc_start_abstime: u64,
        ri_proc_exit_abstime: u64,
        ri_child_user_time: u64,
        ri_child_system_time: u64,
        ri_child_pkg_idle_wkups: u64,
        ri_child_interrupt_wkups: u64,
        ri_child_pageins: u64,
        ri_child_elapsed_abstime: u64,
        ri_diskio_bytesread: u64,
        ri_diskio_byteswritten: u64,
    }

    const {
        assert!(std::mem::size_of::<RusageInfoV2>() == 160);
        assert!(std::mem::offset_of!(RusageInfoV2, ri_resident_size) == 64);
        assert!(std::mem::offset_of!(RusageInfoV2, ri_phys_footprint) == 72);
    }

    unsafe extern "C" {
        /// `<libproc.h>`: `int proc_pid_rusage(int pid, int flavor, rusage_info_t *buffer)`.
        fn proc_pid_rusage(pid: c_int, flavor: c_int, buffer: *mut c_void) -> c_int;
    }

    let pid = c_int::try_from(std::process::id()).ok()?;
    let mut info = std::mem::MaybeUninit::<RusageInfoV2>::zeroed();
    // SAFETY: `info` is a zeroed, properly aligned `RusageInfoV2` buffer matching `RUSAGE_INFO_V2`.
    let rc = unsafe { proc_pid_rusage(pid, RUSAGE_INFO_V2, info.as_mut_ptr().cast::<c_void>()) };
    if rc != 0 {
        return None;
    }
    // SAFETY: `proc_pid_rusage` returned 0, so `info` is initialized for `RUSAGE_INFO_V2`.
    let info = unsafe { info.assume_init() };
    (info.ri_phys_footprint >= 1024).then_some(info.ri_phys_footprint / 1024)
}

#[cfg(test)]
thread_local! {
    /// A test's resident memory, read in place of the process's by the admissions made on its
    /// thread; unset, a test's admission measures nothing.
    pub(crate) static TEST_RESIDENT: std::cell::Cell<Option<ResidentReader>> =
        const { std::cell::Cell::new(None) };
}

/// The reader an admission made now uses: the process's, or under a test the one it set (none
/// where it set none).
fn resident_reader() -> ResidentReader {
    #[cfg(test)]
    {
        TEST_RESIDENT.with(std::cell::Cell::get).unwrap_or(|| None)
    }
    #[cfg(not(test))]
    {
        process_resident_kib
    }
}

/// How many jobs of one command are in flight, and the sum of their declared peaks, wherever
/// they were queued ([`Admission`]).
#[derive(Default)]
struct InFlight {
    count: usize,
    kib: u64,
    /// The loads held unadopted ([`Held`]). A held load is made: its memory is the host's
    /// already, in the `MemAvailable` admission reads, so it is counted against neither the
    /// memory nor the ceiling, which bounds the work running; the window of leads bounds how many
    /// are held (kink-flow `search::ahead`). Only the idle rule reads it.
    held: usize,
    /// What work ahead was admitted and refused ([`AheadStats`]).
    stats: AheadStats,
    /// Work ahead in flight now.
    ahead_now: usize,
    /// The jobs of a call's own pool ([`Admission::enter`]) waiting for admission, before which
    /// no work ahead is admitted.
    waiting: usize,
    /// The mutant runs drawn by leads ([`Drawn`]), and the most drawn at once.
    runs: usize,
    runs_most: usize,
    /// The most runs one lead kept ([`Drawn::settle`]).
    lead_most: usize,
    /// What the jobs that ended measured ([`Measured`]).
    measured: Measured,
}

/// The admission of every job of one command (`run --jobs`): the per-call pool
/// ([`run_admitted`]) and the leads made ahead across mutations (`crate::search`) ask the same
/// one, so that at most `ceiling` jobs of the command are in flight at once, and the memory holds
/// the declared peak of each beside the reserve, whichever pool queued them. A job asks again
/// only when another ends ([`Entered`] dropped) or what it counts is given back ([`Held`],
/// [`Drawn`], a call's job waiting admitted), never on a timer; with no job in flight a call's
/// next job starts whatever the memory, so every job of a call is made. A call's own jobs come
/// before the leads ([`Admission::enter_ahead`]).
pub struct Admission {
    jobs: Jobs,
    memory: MemoryReader,
    resident: ResidentReader,
    in_flight: Mutex<InFlight>,
    changed: Condvar,
}

/// A job in flight: once dropped (its job ended, or panicked) it is in flight no more, and every
/// job waiting for admission asks again.
pub struct Entered<'q> {
    admission: &'q Admission,
    peak_kib: u64,
    /// Whether it is work ahead ([`Admission::enter_ahead`]).
    ahead: bool,
}

impl Drop for Entered<'_> {
    fn drop(&mut self) {
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let resident = (self.admission.resident)();
        let count = in_flight.count;
        in_flight.measured.job_ended(count, resident);
        in_flight.count = in_flight.count.saturating_sub(1);
        in_flight.kib = in_flight.kib.saturating_sub(self.peak_kib);
        if self.ahead {
            in_flight.ahead_now = in_flight.ahead_now.saturating_sub(1);
        }
        self.admission.changed.notify_all();
    }
}

/// A load held unadopted ([`Admission::hold`]): once dropped it is held no more, and every job
/// waiting for admission asks again.
pub struct Held {
    admission: std::sync::Arc<Admission>,
}

impl Drop for Held {
    fn drop(&mut self) {
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.held = in_flight.held.saturating_sub(1);
        self.admission.changed.notify_all();
    }
}

/// What a command's work ahead (`run --jobs`: the leads and the rests made ahead, kink-flow
/// `search::ahead`) was admitted and refused, for the run's progress lines. A refusal counts a
/// job ahead held back once for each reason it was held back by, the first condition that held
/// it: a call's own job waiting (`call_first`), the leads' runs budget (`budget`), the ceiling of
/// jobs running (`ceiling`), or the memory (`memory`). A job asked again after a wake-up and held
/// for the same reason is not counted again; held for another, it counts once under that one.
/// So `call_first` counts the jobs ahead that gave way to a call's job, which itself waits for
/// the memory or the ceiling. No row, record, document or lock reads it: it depends on the
/// schedule.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct AheadStats {
    /// Jobs ahead admitted.
    pub admitted: u64,
    /// The most jobs ahead in flight at once.
    pub most: usize,
    /// Mutant runs made ahead that calls adopted (leads' and rests').
    pub adopted: u64,
    /// Jobs stopped in flight because a kill was found at an earlier place of their call's
    /// order under first-kill (a call's own pool's and the rests' made ahead,
    /// [`Admission::note_cancelled`]): their runs are never taken, and their slots free up.
    pub cancelled: u64,
    pub call_first: u64,
    pub budget: u64,
    pub ceiling: u64,
    pub memory: u64,
}

/// The first condition that held a job ahead back ([`AheadStats`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum HeldBack {
    CallFirst,
    Budget,
    Ceiling,
    Memory,
}

/// The mutant runs the leads made ahead may hold (`run --jobs`, kink-flow `search::ahead`): each
/// lead draws at most `cap` of the `budget` shared by every lead, in flight or made, and by the
/// lead a call took until that call ends ([`Admission::enter_ahead`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LeadRuns {
    pub cap: usize,
    pub budget: usize,
}

/// Mutant runs a lead drew from its command's [`LeadRuns`] budget: first the most it may run
/// (its test limit), then, once it was made, the runs its session keeps ([`Self::settle`]). Once
/// dropped they are drawn no more, and every job waiting for admission asks again.
pub struct Drawn {
    admission: std::sync::Arc<Admission>,
    runs: usize,
}

impl Drawn {
    /// How many runs are drawn: before the lead runs, the most it may run.
    #[must_use]
    pub const fn runs(&self) -> usize {
        self.runs
    }

    /// Gives back every run drawn past `kept`, the runs the lead's session keeps (a lead that
    /// killed first, was refused, or kept no run gives back what it did not keep).
    pub fn settle(&mut self, kept: usize) {
        let kept = self.trim(kept);
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.lead_most = in_flight.lead_most.max(kept);
    }

    /// Gives back every run drawn past `most`, before the job runs: a job ahead that runs one
    /// program (a rest job, [`AheadPlace::rest`]) admitted with the draw of the lead that was
    /// first in the queue when it asked. Returns the runs still drawn.
    pub fn trim(&mut self, most: usize) -> usize {
        let most = most.min(self.runs);
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.runs = in_flight.runs.saturating_sub(self.runs - most);
        self.runs = most;
        self.admission.changed.notify_all();
        most
    }
}

/// Where a job ahead (`run --jobs`, kink-flow `search::ahead`) stands in its queue: by its
/// mutation's turn, then by its slot in that turn's call, the lead first and each rest job at
/// its place in the call's order after it. A worker admitted takes the least, so a nearer turn's
/// work goes first: the turn the calling thread reaches next is the one whose waiting jobs it
/// drops, and the one whose made jobs it takes first.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct AheadPlace {
    pub turn: usize,
    pub slot: usize,
}

impl AheadPlace {
    /// The lead of `turn`'s call.
    #[must_use]
    pub const fn lead(turn: usize) -> Self {
        Self { turn, slot: 0 }
    }

    /// The rest job of `turn`'s call at `place` of the call's order.
    #[must_use]
    pub const fn rest(turn: usize, place: usize) -> Self {
        Self {
            turn,
            slot: place + 1,
        }
    }

    /// The place in the call's order of a rest job; `None` for the lead.
    #[must_use]
    pub const fn place(self) -> Option<usize> {
        self.slot.checked_sub(1)
    }
}

impl Drop for Drawn {
    fn drop(&mut self) {
        let mut in_flight = self
            .admission
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.runs = in_flight.runs.saturating_sub(self.runs);
        self.admission.changed.notify_all();
    }
}

impl Admission {
    /// The admission of `jobs`, reading the memory as the calling thread reads it (a test sets
    /// its memory there).
    #[must_use]
    pub fn new(jobs: Jobs) -> Self {
        let resident = resident_reader();
        let measured = Measured {
            base_kib: if jobs.measured { resident() } else { None },
            ..Measured::default()
        };
        Self {
            jobs,
            memory: memory_reader(),
            resident,
            in_flight: Mutex::new(InFlight {
                measured,
                ..InFlight::default()
            }),
            changed: Condvar::new(),
        }
    }

    /// What this admission's jobs measured so far ([`Measured`]).
    #[cfg(test)]
    #[must_use]
    pub fn measured(&self) -> Measured {
        self.in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .measured
    }

    /// The jobs this admission admits.
    #[must_use]
    pub const fn jobs(&self) -> &Jobs {
        &self.jobs
    }

    /// Waits until the next job is admitted, and counts it in flight from then until the answer
    /// is dropped. Every load held ([`Self::hold`]) counts against the memory, not the ceiling,
    /// and the job starts whatever the memory when no job is running, so a job never waits for
    /// a held load to be given back. While it waits, no work ahead is admitted
    /// ([`Self::enter_ahead`]).
    pub fn enter(&self) -> Entered<'_> {
        self.enter_when(None).0
    }

    /// [`Self::enter`] for work ahead (a lead made for a mutation to come): it starts only where
    /// the memory holds it beside every job in flight and twice the reserve ([`ahead_reserve`]:
    /// the second is kept for the jobs of the call running now), every load held being in the
    /// memory read already, each load held also
    /// counted against the ceiling, unless nothing at all is running or held; never while a job
    /// of a call's own pool waits for admission; and only where the leads' runs drawn are fewer
    /// than `runs.budget`. It draws the most runs the lead may make: `runs.cap`, or what is left
    /// of the budget where that is less, at least one.
    ///
    /// A call's own jobs come first because the call is the command's critical path: nothing of
    /// its row is written until it ends, and a lead is work for a later turn that the turn drops
    /// when it is not made by then. Without it a lead woken by the same job's end as a waiting
    /// call job could take the slot first, and keep it for every run it drew.
    pub fn enter_ahead(self: &std::sync::Arc<Self>, runs: LeadRuns) -> (Entered<'_>, Drawn) {
        let (entered, drawn) = self.enter_when(Some(runs));
        (
            entered,
            Drawn {
                admission: std::sync::Arc::clone(self),
                runs: drawn,
            },
        )
    }

    /// The most mutant runs the leads drew at once ([`Self::enter_ahead`]), and the most one lead
    /// kept ([`Drawn::settle`]).
    #[cfg(test)]
    #[must_use]
    pub fn lead_runs_most(&self) -> (usize, usize) {
        let in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        (in_flight.runs_most, in_flight.lead_most)
    }

    /// A load held unadopted (a lead's, kink-flow `search::ahead`), counted held until the answer
    /// is dropped. It is made, so its memory is in the `MemAvailable` admission reads; it is not
    /// counted again ([`InFlight::held`]).
    #[must_use]
    pub fn hold(self: &std::sync::Arc<Self>) -> Held {
        let mut in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.held += 1;
        Held {
            admission: std::sync::Arc::clone(self),
        }
    }

    /// What the command's work ahead was admitted and refused so far ([`AheadStats`]).
    #[must_use]
    pub fn ahead_stats(&self) -> AheadStats {
        self.in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .stats
    }

    /// Counts `runs` mutant runs made ahead that a call adopted ([`AheadStats::adopted`]).
    pub fn note_adopted(&self, runs: usize) {
        let mut in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.stats.adopted = in_flight.stats.adopted.saturating_add(runs as u64);
    }

    /// Counts a job stopped in flight past a kill its call found ([`AheadStats::cancelled`]).
    pub fn note_cancelled(&self) {
        let mut in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        in_flight.stats.cancelled = in_flight.stats.cancelled.saturating_add(1);
    }

    /// Admits a job of a call's own pool (`ahead` `None`) or a lead, and the runs the lead drew.
    fn enter_when(&self, ahead: Option<LeadRuns>) -> (Entered<'_>, usize) {
        let declared_kib = peak_kib(self.jobs.memory_mb);
        let mut in_flight = self
            .in_flight
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        // Whether this job of a call's own pool is counted waiting.
        let mut waits = false;
        // The reason this job ahead was last counted held back, if any ([`AheadStats`]).
        let mut held_by = None;
        loop {
            // The job's charge, read again on every wake-up: a job that ended meanwhile may
            // have measured more ([`Measured`]).
            let peak_kib = in_flight.measured.charge_kib(declared_kib);
            // A lead starts only once no call job waits and the budget has a run left; neither
            // has an idle escape, since a lead not made is only dropped at its turn.
            // A budget of at least one run, so that every lead waiting is admitted once the
            // leads drawn before it are given back.
            let ahead_free = ahead
                .is_none_or(|runs| in_flight.waiting == 0 && in_flight.runs < runs.budget.max(1));
            // With nothing in flight the memory is not read: the job starts. Work ahead has that
            // escape only where no load is held either.
            let idle = in_flight.count == 0 && (ahead.is_none() || in_flight.held == 0);
            // The ceiling bounds the jobs running, the memory their declared peaks beside the
            // reserve. A held load is neither running nor still to grow: it is in the memory read
            // already, so it is counted in neither ([`InFlight::held`]). A job running is counted
            // at its declared peak, since what it has yet to allocate is not in the read.
            let ceiling_full = in_flight.count >= self.jobs.ceiling.get();
            // Work ahead keeps the reserve free twice over (LEADMEM): the second reserve is the
            // room left for the call the calling thread runs now, whose jobs are admitted down to
            // the reserve alone. A lead's load is held until its turn, so leads admitted down to
            // the reserve would leave a call's jobs only the idle escape, one at a time.
            let memory_holds = || {
                let read: Option<Memory> = (self.memory)();
                read.is_none_or(|memory| {
                    memory.available_kib
                        >= peak_kib
                            .saturating_add(in_flight.kib)
                            .saturating_add(ahead_reserve(reserve_of(
                                self.jobs.reserve_kib,
                                memory,
                            )))
                })
            };
            let admitted = ahead_free
                && (idle
                    || match ahead {
                        // Work ahead with a load held and nothing running still reads the memory.
                        Some(_) => !ceiling_full && memory_holds(),
                        None => {
                            let read: Option<Memory> = (self.memory)();
                            admits(
                                read.map(|memory| memory.available_kib),
                                read.map_or(0, |memory| reserve_of(self.jobs.reserve_kib, memory)),
                                peak_kib,
                                in_flight.kib,
                                in_flight.count,
                                self.jobs.ceiling.get(),
                            )
                        }
                    });
            if !admitted && ahead.is_some() {
                let call_first = in_flight.waiting > 0;
                let reason = if !ahead_free {
                    if call_first {
                        HeldBack::CallFirst
                    } else {
                        HeldBack::Budget
                    }
                } else if ceiling_full {
                    HeldBack::Ceiling
                } else {
                    HeldBack::Memory
                };
                // Counted once per job and reason: a job woken by an unrelated event and held
                // back again for the same reason is still the one hold (record32 counted 8888
                // wake-ups "for a call's job" over 13 jobs admitted).
                if held_by != Some(reason) {
                    held_by = Some(reason);
                    let stats = &mut in_flight.stats;
                    *match reason {
                        HeldBack::CallFirst => &mut stats.call_first,
                        HeldBack::Budget => &mut stats.budget,
                        HeldBack::Ceiling => &mut stats.ceiling,
                        HeldBack::Memory => &mut stats.memory,
                    } += 1;
                }
            }
            if admitted {
                if waits {
                    // Work ahead held back for this job asks again.
                    in_flight.waiting -= 1;
                    self.changed.notify_all();
                }
                in_flight.count += 1;
                in_flight.kib = in_flight.kib.saturating_add(peak_kib);
                let drawn = ahead.map_or(0, |runs| {
                    let drawn = runs.cap.max(1).min(runs.budget.max(1) - in_flight.runs);
                    in_flight.runs += drawn;
                    in_flight.runs_most = in_flight.runs_most.max(in_flight.runs);
                    drawn
                });
                if ahead.is_some() {
                    in_flight.ahead_now += 1;
                    in_flight.stats.admitted += 1;
                    in_flight.stats.most = in_flight.stats.most.max(in_flight.ahead_now);
                }
                return (
                    Entered {
                        admission: self,
                        peak_kib,
                        ahead: ahead.is_some(),
                    },
                    drawn,
                );
            }
            if ahead.is_none() && !waits {
                waits = true;
                in_flight.waiting += 1;
            }
            // Woken when a job ends, a load or a lead's runs are given back, or a call job
            // waiting is admitted: the events that change the answer.
            in_flight = self
                .changed
                .wait(in_flight)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }
}

/// The memory work ahead keeps free beside the jobs in flight ([`Admission::enter_ahead`]): the
/// reserve, and as much again for the jobs of the call the calling thread runs now, which are
/// admitted down to the reserve alone (LEADMEM, record31: leads admitted down to the reserve held
/// their loads until their turns, and the turn's own jobs ran one at a time).
const fn ahead_reserve(reserve_kib: u64) -> u64 {
    reserve_kib.saturating_mul(2)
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
        let parallel = workers.len() > 1;
        for worker in workers {
            if let Err(panic) = worker.join() {
                std::panic::resume_unwind(panic);
            }
        }
        if parallel {
            crate::heap::release_freed();
        }
    });
    // Jobs no worker took (none could be started) are made here, one after another.
    if waits() {
        slot();
    }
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

    /// A job stopped past a kill is counted on its own ([`AheadStats::cancelled`]), beside and
    /// apart from what work ahead was admitted, adopted and held back.
    #[test]
    fn jobs_cancelled_past_a_kill_are_counted_apart() {
        let admission = Admission::new(Jobs::of(NonZeroUsize::new(2), None, None).unwrap());
        assert_eq!(admission.ahead_stats(), AheadStats::default());
        admission.note_cancelled();
        admission.note_cancelled();
        admission.note_adopted(3);
        assert_eq!(
            admission.ahead_stats(),
            AheadStats {
                cancelled: 2,
                adopted: 3,
                ..AheadStats::default()
            }
        );
    }

    /// A mutation list's resolutions are charged `[budget] resolve_memory_mb` where the flow
    /// declares it, else the command's `memory_mb`; the ceiling and the reserve are the
    /// command's.
    #[test]
    fn resolutions_are_charged_their_own_declared_peak() {
        let jobs = Jobs::of(NonZeroUsize::new(6), Some(8 << 20), Some(2048)).unwrap();
        assert!(jobs.measured);
        assert_eq!(
            jobs.for_resolutions(Some(512)),
            Jobs {
                memory_mb: Some(512),
                measured: false,
                ..jobs
            }
        );
        assert_eq!(
            jobs.for_resolutions(None),
            Jobs {
                measured: false,
                ..jobs
            }
        );
        let undeclared = Jobs::of(NonZeroUsize::new(6), None, None).unwrap();
        assert_eq!(
            undeclared.for_resolutions(None),
            Jobs {
                measured: false,
                ..undeclared
            }
        );
        assert_eq!(undeclared.for_resolutions(Some(512)).memory_mb, Some(512));
        assert_eq!(
            jobs.for_preparation(),
            Jobs {
                memory_mb: None,
                measured: false,
                ..jobs
            }
        );
    }

    /// KPERF-1: a job is charged its declared peak until `MEASURED_AFTER` jobs ended, then one
    /// and a half times the most resident memory above the pool's start one job in flight held,
    /// at least the floor and at most the declared peak; an undeclared peak stays 0, and a
    /// resolution's admission (unmeasured) keeps its declared peak.
    #[test]
    fn a_job_is_charged_what_the_pool_measured_once_jobs_ended() {
        const GIB: u64 = 1 << 20;
        let declared = 2 * GIB;
        let mut measured = Measured {
            base_kib: Some(3 * GIB),
            ..Measured::default()
        };
        // Three jobs ended, the most per job read 0.5 GiB: still the declared peak.
        measured.job_ended(4, Some(5 * GIB));
        measured.job_ended(2, Some(3 * GIB + GIB / 4));
        measured.job_ended(1, None);
        assert_eq!(measured.charge_kib(declared), declared);
        // The fourth: 1.5 times 0.5 GiB.
        measured.job_ended(8, Some(4 * GIB));
        assert_eq!(measured.per_job_kib, GIB / 2);
        assert_eq!(measured.charge_kib(declared), 3 * GIB / 4);
        assert_eq!(measured.charge_kib(0), 0);
        // Never above the declared peak, never below the floor.
        measured.job_ended(1, Some(6 * GIB));
        assert_eq!(measured.charge_kib(declared), declared);
        let small = Measured {
            base_kib: Some(GIB),
            per_job_kib: 1024,
            ended: MEASURED_AFTER,
        };
        assert_eq!(small.charge_kib(declared), MEASURED_FLOOR_KIB);
        // Nothing read at the pool's start: the declared peak.
        let unread = Measured {
            base_kib: None,
            per_job_kib: GIB / 8,
            ended: 10,
        };
        assert_eq!(unread.charge_kib(declared), declared);
        // An admission measures its jobs from the resident memory its reader gives.
        TEST_RESIDENT.with(|resident| resident.set(Some(|| Some(3 << 20))));
        let jobs = Jobs::of(NonZeroUsize::new(4), Some(0), Some(2048)).unwrap();
        let run = Admission::new(jobs);
        let resolutions = Admission::new(jobs.for_resolutions(Some(512)));
        TEST_RESIDENT.with(|resident| resident.set(None));
        assert_eq!(run.measured().base_kib, Some(3 << 20));
        assert_eq!(resolutions.measured().base_kib, None);
        for _ in 0..MEASURED_AFTER {
            drop(run.enter());
            drop(resolutions.enter());
        }
        assert_eq!(run.measured().ended, MEASURED_AFTER);
        assert_eq!(run.measured().charge_kib(declared), MEASURED_FLOOR_KIB);
        assert_eq!(resolutions.measured().charge_kib(512 * 1024), 512 * 1024);
    }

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

    /// A call's job waiting for admission is admitted before work ahead that a slot freed by the
    /// same job's end would admit, and leads draw their runs from one budget: each at most its
    /// cap, none while the budget is spent, and what a lead does not keep given back at once.
    #[test]
    fn a_calls_job_comes_before_work_ahead_and_leads_draw_from_one_budget() {
        use std::sync::Arc;
        use std::sync::mpsc::channel;
        // A host whose memory holds every job, so that only the ceiling and the budget admit.
        crate::compare::jobs::TEST_MEMORY.with(|memory| {
            memory.set(Some(|| {
                Some(Memory {
                    available_kib: u64::MAX / 4,
                    total_kib: 1 << 30,
                })
            }));
        });
        let admission = Arc::new(Admission::new(
            Jobs::of(NonZeroUsize::new(2), None, None).unwrap(),
        ));
        let runs = LeadRuns { cap: 3, budget: 4 };
        let waiting = |admission: &Admission| {
            admission
                .in_flight
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .waiting
        };
        let (sent, order) = channel();
        let (first, second) = (admission.enter(), admission.enter());
        std::thread::scope(|scope| {
            let (release, released) = channel::<()>();
            let call = sent.clone();
            let admitted = &admission;
            scope.spawn(move || {
                let admission = admitted;
                let entered = admission.enter();
                call.send("call").unwrap();
                released.recv().unwrap();
                drop(entered);
            });
            while waiting(&admission) == 0 {
                std::thread::yield_now();
            }
            let ahead = sent.clone();
            let lead = scope.spawn(move || {
                let (entered, drawn) = admitted.enter_ahead(runs);
                ahead.send("ahead").unwrap();
                drop(entered);
                drawn
            });
            // One slot frees: the call's job takes it, whichever thread wakes first.
            drop(first);
            assert_eq!(order.recv().unwrap(), "call");
            drop(second);
            assert_eq!(order.recv().unwrap(), "ahead");
            release.send(()).unwrap();
            let mut drawn = lead.join().unwrap();
            assert_eq!(drawn.runs(), 3);
            // One run is left: the next lead draws it, and a third waits for runs given back.
            let (entered, mut next) = admission.enter_ahead(runs);
            drop(entered);
            assert_eq!(next.runs(), 1);
            let third = scope.spawn(|| {
                let (entered, drawn) = admission.enter_ahead(runs);
                drop(entered);
                drawn.runs()
            });
            drawn.settle(1);
            assert_eq!(third.join().unwrap(), 2);
            next.settle(0);
            assert_eq!(admission.lead_runs_most(), (4, 1));
            // A rest job admitted with a lead's draw keeps one run of it, and gives back the
            // rest at once; that is no lead's keep.
            let (entered, mut rest) = admission.enter_ahead(runs);
            drop(entered);
            assert_eq!((rest.runs(), rest.trim(1)), (3, 1));
            let (entered, more) = admission.enter_ahead(runs);
            drop(entered);
            assert_eq!(more.runs(), 2);
            assert_eq!(admission.lead_runs_most(), (4, 1));
        });
    }

    /// A held load is made: it narrows neither the ceiling nor the memory work ahead is admitted
    /// by, since the memory read holds it already; with loads held and nothing running, work
    /// ahead still reads the memory. Each refusal is counted by what held it back.
    #[test]
    fn held_loads_narrow_neither_the_ceiling_nor_the_memory_of_work_ahead() {
        use std::sync::Arc;
        let runs = LeadRuns {
            cap: 1,
            budget: 100,
        };
        // Two declared peaks of 1 MiB fit, beside no reserve.
        crate::compare::jobs::TEST_MEMORY.with(|memory| {
            memory.set(Some(|| {
                Some(Memory {
                    available_kib: 2048,
                    total_kib: 1 << 20,
                })
            }));
        });
        let admission = Arc::new(Admission::new(
            Jobs::of(NonZeroUsize::new(2), Some(0), Some(1)).unwrap(),
        ));
        let held = (0..3).map(|_| admission.hold()).collect::<Vec<_>>();
        // Three loads held, more than the ceiling and than the memory at their peaks: both jobs
        // ahead start.
        let (first, _a) = admission.enter_ahead(runs);
        let (second, _b) = admission.enter_ahead(runs);
        std::thread::scope(|scope| {
            let third = scope.spawn(|| {
                let (entered, _) = admission.enter_ahead(runs);
                drop(entered);
            });
            while admission.ahead_stats().ceiling == 0 {
                std::thread::yield_now();
            }
            drop(first);
            third.join().unwrap();
        });
        drop(second);
        let stats = admission.ahead_stats();
        assert_eq!((stats.admitted, stats.most, stats.memory), (3, 2, 0));
        drop(held);
        // One peak and a half: with a load held and nothing running, the first job ahead reads
        // the memory and starts; the second does not fit beside it.
        crate::compare::jobs::TEST_MEMORY.with(|memory| {
            memory.set(Some(|| {
                Some(Memory {
                    available_kib: 1536,
                    total_kib: 1 << 20,
                })
            }));
        });
        let admission = Arc::new(Admission::new(
            Jobs::of(NonZeroUsize::new(4), Some(0), Some(1)).unwrap(),
        ));
        let _held = admission.hold();
        let (first, _a) = admission.enter_ahead(runs);
        std::thread::scope(|scope| {
            let second = scope.spawn(|| {
                let (entered, _) = admission.enter_ahead(runs);
                drop(entered);
            });
            while admission.ahead_stats().memory == 0 {
                std::thread::yield_now();
            }
            drop(first);
            second.join().unwrap();
        });
        let stats = admission.ahead_stats();
        assert_eq!((stats.admitted, stats.ceiling), (2, 0));
        assert!(stats.memory >= 1, "{stats:?}");
        crate::compare::jobs::TEST_MEMORY.with(|memory| memory.set(None));
    }

    /// Work ahead keeps twice the reserve free, a call's own job the reserve once (LEADMEM): with
    /// the memory between the two, a call's job starts beside a job running and a lead does not,
    /// and the lead's refusal is counted as the memory's.
    #[test]
    fn work_ahead_leaves_a_reserve_for_the_calls_own_jobs() {
        use std::sync::Arc;
        let runs = LeadRuns {
            cap: 1,
            budget: 100,
        };
        // 3 MiB available, a reserve of 2 MiB and no declared peak: a call's job fits the
        // reserve once, work ahead does not fit it twice.
        crate::compare::jobs::TEST_MEMORY.with(|memory| {
            memory.set(Some(|| {
                Some(Memory {
                    available_kib: 3072,
                    total_kib: 1 << 20,
                })
            }));
        });
        let admission = Arc::new(Admission::new(
            Jobs::of(NonZeroUsize::new(4), Some(2048), None).unwrap(),
        ));
        let running = admission.enter();
        // Not idle (a job runs), so both read the memory: the call's job is admitted.
        let call = admission.enter();
        std::thread::scope(|scope| {
            let lead = scope.spawn(|| {
                let (entered, _) = admission.enter_ahead(runs);
                drop(entered);
            });
            while admission.ahead_stats().memory == 0 {
                std::thread::yield_now();
            }
            assert_eq!(admission.ahead_stats().admitted, 0);
            // Ending the call's job wakes the lead, which a job running still holds back by the
            // memory: the same hold, not counted again. Nothing running and nothing held: the
            // lead's idle escape lets it start.
            drop(call);
            drop(running);
            lead.join().unwrap();
        });
        let stats = admission.ahead_stats();
        assert_eq!(
            (stats.admitted, stats.ceiling, stats.memory),
            (1, 0, 1),
            "{stats:?}"
        );
        // 5 MiB: twice the reserve and more, so work ahead starts beside a running job.
        crate::compare::jobs::TEST_MEMORY.with(|memory| {
            memory.set(Some(|| {
                Some(Memory {
                    available_kib: 5120,
                    total_kib: 1 << 20,
                })
            }));
        });
        let admission = Arc::new(Admission::new(
            Jobs::of(NonZeroUsize::new(4), Some(2048), None).unwrap(),
        ));
        let _running = admission.enter();
        let (entered, _) = admission.enter_ahead(runs);
        drop(entered);
        assert_eq!(admission.ahead_stats().admitted, 1);
        crate::compare::jobs::TEST_MEMORY.with(|memory| memory.set(None));
    }

    /// Jobs ahead are taken by turn, then by slot: a nearer turn's rest jobs before a farther
    /// turn's lead, and within a turn the lead before its rest, the rest in its call's order.
    #[test]
    fn work_ahead_is_taken_by_turn_then_by_place() {
        let mut queue = std::collections::BTreeSet::new();
        queue.insert(AheadPlace::lead(3));
        queue.insert(AheadPlace::rest(2, 3));
        queue.insert(AheadPlace::rest(2, 1));
        queue.insert(AheadPlace::lead(2));
        queue.insert(AheadPlace::rest(4, 0));
        let taken = std::iter::from_fn(|| queue.pop_first())
            .map(|at| (at.turn, at.place()))
            .collect::<Vec<_>>();
        assert_eq!(
            taken,
            [
                (2, None),
                (2, Some(1)),
                (2, Some(3)),
                (3, None),
                (4, Some(0))
            ]
        );
    }

    #[test]
    fn status_vm_rss_kib_parses_proc_status() {
        assert_eq!(
            status_vm_rss_kib("Name:\tkink-flow\nVmPeak:\t  10240 kB\nVmRSS:\t   4096 kB\n"),
            Some(4096)
        );
        assert_eq!(status_vm_rss_kib("Name:\tkink-flow\n"), None);
        assert_eq!(status_vm_rss_kib("VmRSS:\tnot-a-number kB\n"), None);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn process_resident_kib_reads_nonzero_memory() {
        let resident = process_resident_kib()
            .expect("process resident memory should be readable on Linux and macOS");
        assert!(resident > 0, "resident KiB should be positive: {resident}");
    }
}
