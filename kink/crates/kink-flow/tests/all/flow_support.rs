//! Fixture helpers shared by kink-flow's integration tests (test-gate TG-F), a module of the one
//! test binary `all` (tests/all.rs) that each test file imports with `use crate::flow_support;`.
//!
//! [`after_cold`] shares the cold run of a fixture list between the tests of the test binary in
//! one test run, whichever file they are in (the run is a function of the fixture, manifest and
//! list it is keyed by): under nextest every test is its own process, so the run is made once, by the
//! first test that needs it, in a directory of the binary and the run, under a file lock, and
//! every test gets a private copy of the fixture with that run's cache, and its document. A test
//! that checks a cold run against another fresh run (determinism, timings) makes its own.

use kink_flow::{
    FlowManifest, MutationList,
    results::CACHE_DIRECTORY,
    search::{RunOptions, run},
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

/// The text of a baseline's stop at kk:t407's point `overload-uncovered-arguments` (KMAINRED),
/// as a row's cause (`stopped at a step depending on ...`) and a query's (`a step depending on
/// ...`) both hold it.
///
/// Moved (cause: the narrowing of k-rust's overload clean check that landed on main between
/// bdcc86565b and 13f45dfbbe: OVLTOP-3 f072222e1a, OVLTOP-4 d92c0fb42b, OVLTOP-4c b835a15699,
/// OVLTOP-4d 914ea28dae, with FUNCALONE 6cea6826c7 beside them; not bisected further). Where a
/// step separates an overloaded list application (`_,_` of an `[overload(..)]` list family)
/// from another root, or decomposes two of them, k-rust now withholds at that point in the
/// default mode too, taking no reading of it, where before it took `overload-equal`. OV's and
/// OVF's families are clean by meaning: their user modules hold one rewrite rule, whose next
/// state is built of constructors, an injection and variables (a relation of states, which
/// equates no terms), and OVF's `opaque(0) => 0`, which gives a function a value and equates no
/// list member's term with another; the rest is the prelude, of the builtin sorts. SIMPLE's
/// families were separated at the green gate, and its sentences relate states or give a
/// function or an `[anywhere]` head a value; e1's own d02058b700 records the clean check's new
/// reading of a complete no-junk sentence as a precision loss. So this is k-rust concluding
/// less, not a wrong value kink concluded before: kink now answers `unknown` where it compared,
/// never more. The pins move to the stop under k-rust-a8's ruling for KMAINRED; e1's
/// recovery lane for the clean check wins the precision back, and these pins then move back to
/// their comparable ends by meaning.
pub const OVERLOAD_UNCOVERED_STOP: &str =
    "depending on overload-uncovered-arguments, taking no reading of it";

/// The testdata/flow fixture `name`.
pub fn flow(name: &str) -> PathBuf {
    kink_patch::repo::kink_root()
        .join("testdata/flow")
        .join(name)
}

/// Copy `from` into `to` without its cache directory.
pub fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == CACHE_DIRECTORY {
            continue;
        }
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &to.join(&name));
        } else {
            fs::copy(entry.path(), to.join(&name)).unwrap();
        }
    }
}

/// Copy every file of `from` into `to`, the cache directory included.
pub fn copy_all(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_dir() {
            copy_all(&entry.path(), &to.join(entry.file_name()));
        } else {
            fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
        }
    }
}

/// Mark `add-swaps-operands` of the calc list in `dir` (a private copy of `testdata/flow/calc`)
/// a control, `expect = "survive"`: swapping the operands of `+Int` changes no result, so no
/// program of any corpus kills it, yet its mutant is another definition and its edit is no
/// weakening, so kink cannot show it `equivalent` or `unkillable`. Without the mark it is an
/// unaccounted survivor and `run` exits 1 on it; a test whose point is another than the account
/// of survivors marks it so that its run's status is that point's. `expect` enters no lock.
pub fn calc_control(dir: &Path) {
    let list = dir.join("MUTATIONS.toml");
    let text = fs::read_to_string(&list).unwrap();
    let id = "id = \"add-swaps-operands\"\n";
    assert_eq!(text.matches(id).count(), 1, "{}", list.display());
    fs::write(
        &list,
        text.replacen(id, &format!("{id}expect = \"survive\"\n"), 1),
    )
    .unwrap();
}

/// Rewrite the manifest at `manifest` with its `[[program]]` entries in reverse order: a corpus
/// with the same programs, whose search order lists them the other way round. A program's
/// digest does not name its place, so every result record stays in use.
pub fn reverse_programs(manifest: &Path) {
    let mut value: toml::Table = fs::read_to_string(manifest).unwrap().parse().unwrap();
    if let Some(toml::Value::Array(programs)) = value.get_mut("program") {
        programs.reverse();
    }
    fs::write(manifest, toml::to_string(&value).unwrap()).unwrap();
}

/// `kink-flow run` of every mutation of `mutations` through the library, as the binary runs it,
/// with the default compile workers and the memos.
pub fn corpus_run(manifest: &Path, mutations: &Path) -> (Value, bool) {
    let manifest = FlowManifest::read(manifest).unwrap();
    let list = MutationList::read(mutations).unwrap();
    run(
        &manifest,
        &list,
        &RunOptions {
            programs: Vec::new(),
            programs_from: None,
            try_killers: Vec::new(),
            poll_floor: None,
            candidates: None,
            jobs: None,
            memory_reserve_kib: None,
            only: Vec::new(),
            cache: None,
            compile_workers: None,
            memo: kink_flow::memo::MemoUse::On,
            prune: None,
            schedule: kink_campaign::ScheduleMode::FirstKill,
            lock: None,
            locked: false,
            from: Vec::new(),
        },
    )
}

/// Where this test binary keeps the cold runs of this test run: one directory per nextest run
/// (`NEXTEST_RUN_ID`) or, under `cargo test`, per process, and per test binary. A process is
/// named by its id and the time it first asked, so a later process that reuses the id never
/// finds an earlier build's cold run.
fn cold_root() -> PathBuf {
    static PROCESS: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let run = std::env::var("NEXTEST_RUN_ID")
        .ok()
        .filter(|id| !id.is_empty() && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-'))
        .unwrap_or_else(|| {
            PROCESS
                .get_or_init(|| {
                    let started = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .unwrap()
                        .as_nanos();
                    format!("process-{}-{started}", std::process::id())
                })
                .clone()
        });
    let binary = std::env::current_exe().unwrap();
    Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("kink-flow-cold")
        .join(run)
        .join(binary.file_name().unwrap())
}

/// A private copy, at `into`, of the testdata/flow fixture `name` whose cache holds the cold
/// [`corpus_run`] of `mutations` under `manifest` (file names in the fixture), and that run's
/// document. The cold run is made once per test binary and test run (its admission dominates a
/// test's time) and copied for each test.
pub fn after_cold(name: &str, manifest: &str, mutations: &str, into: &Path) -> Value {
    let key = format!("{}-{manifest}-{mutations}", name.replace('/', "_"));
    let root = cold_root().join(&key);
    fs::create_dir_all(root.parent().unwrap()).unwrap();
    let lock = fs::File::create(root.with_extension("lock")).unwrap();
    lock.lock().unwrap();
    let done = root.join("cold.json");
    if !done.is_file() {
        let _ = fs::remove_dir_all(&root);
        let dir = root.join("fixture");
        copy_dir(&flow(name), &dir);
        let (cold, ok) = corpus_run(&dir.join(manifest), &dir.join(mutations));
        assert!(ok, "{cold:#}");
        // Written last, and renamed into place: a run that failed or was cut short leaves no
        // document to share, and no half-written one.
        let partial = root.join("cold.json.partial");
        fs::write(&partial, serde_json::to_vec(&cold).unwrap()).unwrap();
        fs::rename(&partial, &done).unwrap();
    }
    let cold: Value = serde_json::from_slice(&fs::read(&done).unwrap()).unwrap();
    let _ = fs::remove_dir_all(into);
    copy_all(&root.join("fixture"), into);
    drop(lock);
    cold
}

/// The `z3` member every kink-flow document of this build has: under the Z3 profile the Z3 build,
/// `{version, library_sha256}`, read from k-rust's `z3_build` rather than from kink-flow; `None`
/// under the portable profile, whose documents have no such member.
pub fn z3_member() -> Option<Value> {
    cfg!(feature = "z3").then(|| {
        let build = k_rust::backend::z3_build().expect("a Z3 build links Z3");
        serde_json::json!({"version": build.version, "library_sha256": build.library_sha256})
    })
}

/// The lines a verdicts rendering of a `document` (`run` or `coverage`) opens with: the record's
/// header (its comment and `schema`), then the command's section's `[run]` or `[coverage]` line,
/// the comment naming the command whose verdicts it holds, and `version`, before
/// [`solver_lines`].
pub fn heading(document: &str) -> String {
    let comment = match document {
        "run" => {
            "# The verdicts of kink's `run` command (`krs kink run`, `kink-flow run`): the next run tries\n\
             # each `killer` first, a run without --locked rewrites this section, and `run --locked` checks\n\
             # that it is current.\n"
        }
        "coverage" => {
            "# The verdicts of kink's `coverage` command (`krs kink coverage`, `kink-flow coverage`): the\n\
             # next run tries each flip's `killer` first, a run without --locked rewrites this section, and\n\
             # `coverage --locked` checks that it is current.\n"
        }
        other => panic!("no rendering of a {other} document"),
    };
    format!(
        "# kink's verdicts of a corpus, one section per command: [run] (`run` on a mutation list),\n\
         # [coverage] (`coverage`), [compare] (`compare`) and [query] (`query` on a pattern list). As a\n\
         # lock (`--lock FILE`; krs keeps <corpus>/kink.lock), each command reads, checks (--locked) and\n\
         # rewrites only its own section, and keeps the others as they are.\n\
         schema = \"kink-flow-verdicts\"\n\n[{document}]\n{comment}"
    )
}

/// The lines a verdicts rendering of this build writes for its solver, after `document`:
/// `profile`, and under the Z3 profile the Z3 build, `z3_version` and, when the build names its
/// library, `z3_library_sha256`, read from k-rust's `z3_build` rather than from kink-flow.
/// [`solver_lines`] of an admitted run's section, then its work budget (FB45-KINK: `work_factor`,
/// 5 unless the manifest sets one), which a run section names after the solver.
pub fn run_lines() -> String {
    format!("{}work_factor = 5\n", solver_lines())
}

pub fn solver_lines() -> String {
    let profile = if cfg!(feature = "z3") { "z3" } else { "no-z3" };
    let mut lines = format!("profile = \"{profile}\"\n");
    if cfg!(feature = "z3") {
        let build = k_rust::backend::z3_build().expect("a Z3 build links Z3");
        lines.push_str(&format!("z3_version = \"{}\"\n", build.version));
        if let Some(digest) = &build.library_sha256 {
            lines.push_str(&format!("z3_library_sha256 = \"{digest}\"\n"));
        }
    }
    lines
}
