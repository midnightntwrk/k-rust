//! Giving the heap a pool of jobs freed back to the kernel (RUNMEM).
//!
//! glibc's allocator keeps the memory a thread freed inside that thread's arena after the thread
//! has ended, and the process's resident memory counts it. Measured on krs's native flow (2026-11-29,
//! 8 jobs): the baseline pool's workers left about 4 GB resident that no live object held, and
//! a trim after the pool gave it back (5.87 GB to 1.81 GB at 37 programs, 6.68 GB to 3.27 GB at 77).
//! Capping the number of arenas did not, so the memory is retained inside arenas, not spread
//! over more of them. Retained memory counts against `MemAvailable`, which the jobs admission
//! reads ([`crate::jobs`]), so it narrowed every later pool of the command: on record30, every
//! refusal at mutation 1 was the memory's, with at most 3 jobs in flight.
//!
//! [`release_freed`] is called when a pool of more than one worker thread has ended, and again
//! when the baseline results' rows have adopted the workers' runs (`crate::results`): each worker's
//! runner is freed there, after the pool's trim, apart from the runs its row adopts. That second
//! trim measured 3.62 GB to 3.36 GB at 77 programs with 8 jobs, in the same run. It changes no
//! object, so no answer, key, record, row or verdict depends on whether it ran: only how much
//! memory the process holds afterwards.
//!
//! What a trim cannot give back: the worker arenas' pages that hold a live object. At 77
//! programs and 8 jobs, glibc's `malloc_stats` at the resolution of the list gave the calling
//! thread's arena 1.14 GB in use of 1.14 GB, and each of the 8 worker arenas about 18 MB in use
//! (what the workers made that outlives the pool) inside about 730 MB taken from the system:
//! 1.30 GB in use against 3.36 GB resident, about 2 GB of it in the worker arenas' pages.
//! One job had 1.31 GB in use at the same point, so that residue is fragmentation, not live
//! state the jobs path keeps. jemalloc, preloaded in place of glibc's allocator, held 1.82 GB
//! resident at the same point.

/// Return the heap's free pages to the kernel: glibc's `malloc_trim(0)` on GNU Linux, or
/// `malloc_zone_pressure_relief(NULL, 0)` on macOS. Nothing on other targets.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[allow(unsafe_code)]
pub(crate) fn release_freed() {
    unsafe extern "C" {
        /// glibc `malloc.h`: `int malloc_trim(size_t pad)`.
        fn malloc_trim(pad: usize) -> std::ffi::c_int;
    }
    // SAFETY: `malloc_trim` takes a plain integer and returns one; it reads and writes only the
    // allocator's own state, under the allocator's locks, so it is sound beside threads that
    // allocate. Its result (whether memory was released) is not read.
    unsafe {
        malloc_trim(0);
    }
}

/// Return the heap's free pages to the kernel on macOS via `malloc_zone_pressure_relief(NULL, 0)`,
/// which relieves all default and custom malloc zones without a byte cap.
#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
pub(crate) fn release_freed() {
    unsafe extern "C" {
        /// macOS `<malloc/malloc.h>`: `size_t malloc_zone_pressure_relief(malloc_zone_t *zone, size_t goal)`.
        fn malloc_zone_pressure_relief(zone: *mut std::ffi::c_void, goal: usize) -> usize;
    }
    // SAFETY: Passing a null zone instructs libmalloc to relieve pressure across all zones under
    // its internal zone locks, which is sound alongside concurrent allocations; `goal == 0`
    // requests releasing as many free pages as possible.
    unsafe {
        malloc_zone_pressure_relief(std::ptr::null_mut(), 0);
    }
}

/// See the glibc and macOS versions: nothing to do on other targets.
#[cfg(not(any(all(target_os = "linux", target_env = "gnu"), target_os = "macos")))]
pub(crate) fn release_freed() {}

#[cfg(test)]
mod tests {
    /// The call is harmless with live allocations and threads that allocate beside it.
    #[test]
    fn releasing_the_freed_heap_keeps_every_live_object() {
        let kept = (0..1000).map(|n| vec![n; 1000]).collect::<Vec<_>>();
        std::thread::scope(|scope| {
            let worker = scope.spawn(|| (0..1000).map(|n| vec![n; 100]).collect::<Vec<_>>());
            super::release_freed();
            assert_eq!(worker.join().unwrap().len(), 1000);
        });
        super::release_freed();
        assert!(
            kept.iter()
                .enumerate()
                .all(|(n, v)| v.len() == 1000 && v[999] == n)
        );
    }
}
