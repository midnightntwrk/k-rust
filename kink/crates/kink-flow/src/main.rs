// The binary's allocator on glibc Linux: jemalloc (PARENTRSS; the measurement is in Cargo.toml).
// glibc's allocator keeps the memory a long pool of jobs freed as fragmentation between live
// chunks, which `malloc_trim` cannot return (`kink_flow`'s RUNMEM trims return only whole free
// pages), so a run's parent held about twice its live heap. It changes no object, so no answer,
// key, record, row or verdict depends on it: only how much memory the process holds. A program
// embedding the library (krs-cli's `krs kink`) keeps its own allocator, and the trims still serve it.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(kink_flow::cli::execute(
        std::env::args_os().skip(1).collect(),
    ))
}
