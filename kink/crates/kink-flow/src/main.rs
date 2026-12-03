// The binary's allocator on glibc Linux: jemalloc (PARENTRSS; the measurement is in Cargo.toml).
// glibc's allocator keeps the memory a long pool of jobs freed as fragmentation between live
// chunks, which `malloc_trim` cannot return (`kink_flow`'s RUNMEM trims return only whole free
// pages), so a run's parent held about twice its live heap. It changes no object, so no answer,
// key, record, row or verdict depends on it: only how much memory the process holds. A program
// embedding the library (krs-cli's `krs kink`) keeps its own allocator, and the trims still serve it.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

// jemalloc's background threads (RUNMEM4). The pages a thread frees stay resident in its arena as
// dirty pages, which jemalloc returns to the kernel as they decay, but without background threads
// only when that arena allocates again. A pool's worker threads allocate from arenas of their own,
// and a worker that waits for admission between jobs allocates nothing, so the pages its last job
// freed stayed resident for as long as it waited: on krs's native flow (`run --baselines-only`,
// 1135 programs, `--jobs auto` with 32 workers), the parent held 19.0 GB with one job running,
// and fell to 4.7 GB the moment the waiting workers ended: freed pages, no live object. That
// memory also counts against `MemAvailable`, which admits the jobs (`kink_flow::jobs`), so it held
// the pool at one to six jobs. With the background threads, a waiting worker's pages decay as
// any arena's do: on a 46-program slice with 8 jobs, the dirty pages at a job's end fell from a
// median of 1.9 GB (at most 3.3 GB) to 1.0 GB (at most 1.6 GB). That slice has no worker waiting
// for admission, so its peak (8 jobs at once) did not move; the corpus run's parent is the case
// this is for. It changes no object, so no answer, key, record, row or verdict depends on it.
// `_RJEM_MALLOC_CONF` in the environment still overrides it.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
// SAFETY: jemalloc defines `malloc_conf` as a weak symbol for a program to override, and reads it
// once, as a NUL-terminated C string, when it initializes; this is its one definition here.
#[allow(unsafe_code)]
#[unsafe(export_name = "_rjem_malloc_conf")]
static MALLOC_CONF: &[u8; 23] = b"background_thread:true\0";

fn main() -> std::process::ExitCode {
    // Every front-end hook of this binary is kink-flow's own, so its records are functions of the
    // code the evaluation identity describes (kink_flow::evaluation, "Front ends").
    kink_flow::evaluation::declare_own_front_end();
    std::process::ExitCode::from(kink_flow::cli::execute(
        std::env::args_os().skip(1).collect(),
    ))
}
