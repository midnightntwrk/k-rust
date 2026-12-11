//! `kink-flow run --baselines-only` (search.rs, `RunMode::BaselinesOnly`): the run's baseline
//! phase alone. Every program's baseline is run, or read from the result cache, and judged
//! against its stated expectation as a run of a list judges it, under the same keys; no mutation
//! list is read or judged, so the flow's mutation waivers and the lock's mutation rows are not
//! checked, and the document says so. The lock is never written; `--locked` compares only its
//! `[[run.program]]` expectation rows.
//!
//! The command-line tests read no definition. The runs (module `kink_tier`) are on private
//! copies of `testdata/flow/calc`, with two programs that state they are rejected at parse: `bad`,
//! which the definition does not parse (the expectation holds), and `said-bad`, calc's `sub`
//! program, which it parses (it does not hold).

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_flow::{
    cli::{CommandFiles, EXIT_UNASKED, FlowCommand},
    search::{RunMode, RunOptions, baselines_only_conflict},
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn parse(files: CommandFiles, args: &[&str]) -> Result<FlowCommand, String> {
    FlowCommand::parse(
        "run",
        files,
        &args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>(),
    )
}

/// `--baselines-only` needs no list, and one given is kept unread (a front end's layout gives
/// its own, which may not exist); every option that chooses or judges mutations, `--verify` and
/// the verdicts rendering (the lock section a run of a list writes) are refused with it, and
/// `--lock` is accepted, with or without `--locked`. A selection of programs (`--program`) is
/// accepted, the baselines of the selection alone, but not with `--locked`, which compares the
/// lock with a run of the whole corpus.
#[test]
fn baselines_only_takes_no_list_and_refuses_what_judges_mutations() {
    let command = parse(CommandFiles::default(), &["--baselines-only"]).unwrap();
    let FlowCommand::Run {
        mutations, mode, ..
    } = &command
    else {
        panic!("{command:?}");
    };
    assert_eq!(*mode, RunMode::BaselinesOnly);
    assert_eq!(mutations, &PathBuf::new());

    let absent = PathBuf::from("no/such/MUTATIONS.toml");
    let given = CommandFiles {
        mutations: Some(absent.clone()),
        ..CommandFiles::default()
    };
    let command = parse(given, &["--baselines-only", "--only", "m"]);
    assert!(
        command.as_ref().is_err_and(|e| e.starts_with("--only")),
        "{command:?}"
    );
    let given = CommandFiles {
        mutations: Some(absent.clone()),
        ..CommandFiles::default()
    };
    let FlowCommand::Run { mutations, .. } = parse(
        given,
        &["--baselines-only", "--lock", "kink.lock", "--locked"],
    )
    .unwrap() else {
        panic!("not a run");
    };
    assert_eq!(mutations, absent);

    // Without the flag a run still needs its list.
    assert_eq!(
        parse(CommandFiles::default(), &[]).unwrap_err(),
        "run needs a mutation list"
    );
    for args in [
        &["--baselines-only", "--full"][..],
        &[
            "--baselines-only",
            "--program",
            "add",
            "--lock",
            "kink.lock",
            "--locked",
        ],
        &["--baselines-only", "--verify"],
        &["--verify", "--baselines-only"],
        &["--baselines-only", "--output", "verdicts"],
        &["--baselines-only", "--locked"],
    ] {
        let refused = parse(CommandFiles::default(), args);
        assert!(refused.is_err(), "{args:?}: {refused:?}");
    }
    assert!(baselines_only_conflict(&RunOptions::default()).is_none());
    let selected = parse(
        CommandFiles::default(),
        &["--baselines-only", "--program", "add"],
    );
    assert!(
        matches!(
            &selected,
            Ok(FlowCommand::Run {
                mode: RunMode::BaselinesOnly,
                ..
            })
        ),
        "{selected:?}"
    );
}

/// The binary takes `run FLOW.toml --baselines-only` with no list operand: an option where the
/// list would be begins the options. A refused option is a usage error (exit 2) before anything
/// is read or run.
#[test]
fn the_binary_reads_an_option_in_the_lists_place_as_an_option() {
    let manifest = flow("calc").join("FLOW.toml");
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .args(["run"])
        .arg(&manifest)
        .args(["--baselines-only", "--full"])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(i32::from(EXIT_UNASKED)),
        "{stderr}"
    );
    assert!(
        stderr.starts_with("kink-flow: --full runs every program on every mutation"),
        "{stderr}"
    );
    assert!(output.stdout.is_empty());
}

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-baselines-only-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// A private copy of calc listing `add`, `nested`, `bad` and `said-bad` (each with a time bound
/// far above any run's time) and `extra` after them; its `FLOW.toml`. `bad` reads `bad_file`.
fn calc(test: &str, bad_file: &str, extra: &str) -> PathBuf {
    let dir = scratch(test).join("calc");
    copy_dir(&flow("calc"), &dir);
    let manifest = dir.join("FLOW.toml");
    write_manifest(&manifest, bad_file, extra);
    fs::write(
        dir.join("MUTATIONS-one.toml"),
        "[[mutation]]\nid = \"add-becomes-sub\"\nnote = \"addition evaluates as \
         subtraction\"\n\n  [[mutation.edit]]\n  rule = \"add\"\n  \
         find = \"I1 +Int I2\"\n  replace = \"I1 -Int I2\"\n",
    )
    .unwrap();
    manifest
}

fn write_manifest(manifest: &Path, bad_file: &str, extra: &str) {
    fs::write(
        manifest,
        format!(
            "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\nsyntax_module = \
             \"CALC-SYNTAX\"\n\n[budget]\ntime_ms = 600000\n\n\
             [[program]]\nid = \"add\"\nfile = \"programs/add.calc\"\n\n\
             [[program]]\nid = \"nested\"\nfile = \"programs/nested.calc\"\n\n\
             [[program]]\nid = \"bad\"\nfile = \"programs/{bad_file}.calc\"\n\
             expect = {{ rejected = \"parse\" }}\n\n\
             [[program]]\nid = \"said-bad\"\nfile = \"programs/sub.calc\"\n\
             expect = {{ rejected = \"parse\" }}\n{extra}"
        ),
    )
    .unwrap();
}

mod kink_tier {
    use super::*;
    use kink_flow::{
        cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_YES, run_mode},
        lock::Lock,
        results::CACHE_DIRECTORY,
        search::{BASELINES_ONLY, REPORT_FILE, baselines_only_lines},
    };
    use serde_json::{Value, json};

    fn options(lock: &Path, locked: bool) -> RunOptions {
        RunOptions {
            compile_workers: Some(1),
            lock: Some(lock.to_path_buf()),
            locked,
            ..RunOptions::default()
        }
    }

    /// A baselines-only run of `manifest`, handed a list path that does not exist (it is never
    /// read).
    fn baselines(manifest: &Path, lock: &Path, locked: bool) -> (Value, u8) {
        run_mode(
            manifest,
            &manifest.with_file_name("no-such-MUTATIONS.toml"),
            &options(lock, locked),
            RunMode::BaselinesOnly,
        )
    }

    fn program<'d>(document: &'d Value, id: &str) -> &'d Value {
        document["programs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap_or_else(|| panic!("no program {id}: {document:#}"))
    }

    const IDS: [&str; 4] = ["add", "nested", "bad", "said-bad"];

    /// (a) The expectation verdicts of a baselines-only run are the ones a run of a list gives
    /// the same programs; (d) that run reuses every baseline the baselines-only run made, under
    /// the same keys (each row `cached`, its digest the same); (c) a baselines-only run writes no
    /// lock and no report, and under `--locked` compares the lock's expectation rows alone: a
    /// mutation row that moved is no difference to it (while a run of the list finds it stale),
    /// and an expectation that moved is (exit 1, the file untouched).
    #[test]
    #[ignore = "kink"]
    fn baselines_only_gives_a_runs_expectation_verdicts_and_its_baselines_serve_that_run() {
        let manifest = calc("verdicts", "bad", "");
        let lock = manifest.with_file_name("kink.lock");
        let (only, status) = baselines(&manifest, &lock, false);
        // `said-bad` has an unwaived `does-not-hold` expectation, which `run --baselines-only`
        // asserts (exit 1).
        assert_eq!(status, EXIT_NO, "{only:#}");
        assert_eq!(only["scope"], BASELINES_ONLY, "{only:#}");
        for member in [
            "mutations",
            "counts",
            "survivors",
            "expectations",
            "untargeted_rules",
            "outcome_cache",
            "matrix",
            "schedule",
        ] {
            assert_eq!(only[member], Value::Null, "{member}: {only:#}");
        }
        assert_eq!(
            only["not_checked"]["mutation_waivers"]["waivers"],
            json!([]),
            "{only:#}"
        );
        assert!(only["not_checked"]["lock_mutation_rows"].is_string());
        assert_eq!(
            (&only["lock"]["status"], &only["lock"]["reason"]),
            (&json!("not-written"), &json!(BASELINES_ONLY)),
            "{only:#}"
        );
        assert!(!lock.exists());
        let cache = manifest.with_file_name(CACHE_DIRECTORY);
        assert!(!cache.join(REPORT_FILE).exists());
        assert_eq!(program(&only, "bad")["expectation"]["verdict"], "holds");
        assert_eq!(
            program(&only, "said-bad")["expectation"]["verdict"],
            "does-not-hold"
        );
        let lines = baselines_only_lines(&only);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(
            lines[0].starts_with("baselines only: 4 baselines judged"),
            "{lines:?}"
        );

        // The run of a list after it: the same verdicts, and every comparable baseline from the
        // result cache the baselines-only run wrote.
        let list = manifest.with_file_name("MUTATIONS-one.toml");
        let (full, status) = run_mode(&manifest, &list, &options(&lock, false), RunMode::Search);
        assert_eq!(status, EXIT_YES, "{full:#}");
        assert_eq!(full.get("scope"), None, "{full:#}");
        assert_eq!(full["lock"]["status"], "created", "{full:#}");
        let mut comparable = 0;
        for id in IDS {
            let (before, after) = (program(&only, id), program(&full, id));
            for member in ["expectation", "class", "digest"] {
                assert_eq!(before[member], after[member], "{id} {member}");
            }
            if before["class"] == "comparable" {
                comparable += 1;
                assert_eq!(before["cached"], false, "{id}: {only:#}");
                assert_eq!(after["cached"], true, "{id}: {full:#}");
            }
        }
        assert!(comparable >= 2, "{only:#}");

        // `--locked` on the lock that run wrote: the lock itself is unchanged, while `said-bad`'s
        // unwaived `does-not-hold` expectation still exits 1 under `baselines-only`.
        let recorded = fs::read_to_string(&lock).unwrap();
        let (locked, status) = baselines(&manifest, &lock, true);
        assert_eq!(status, EXIT_NO, "{locked:#}");
        assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");
        assert_eq!(locked["lock"]["reason"], BASELINES_ONLY, "{locked:#}");

        // A mutation row that names another killer, one that kills nothing (its run refutes its
        // own expectation): the run of the list finds the lock stale, and the baselines-only
        // run, which compares no mutation row, does not.
        let killer = Lock::read(&lock).unwrap().killers()["add-becomes-sub"].clone();
        assert_ne!(killer, "said-bad");
        let moved = recorded.replacen(
            &format!("killer = \"{killer}\""),
            "killer = \"said-bad\"",
            1,
        );
        assert_ne!(moved, recorded);
        fs::write(&lock, &moved).unwrap();
        let (stale, status) = run_mode(&manifest, &list, &options(&lock, true), RunMode::Search);
        assert_eq!(stale["lock"]["status"], "stale", "{stale:#}");
        assert_eq!(status, EXIT_NO, "{stale:#}");
        let (locked, status) = baselines(&manifest, &lock, true);
        assert_eq!(status, EXIT_NO, "{locked:#}");
        assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");
        assert_eq!(fs::read_to_string(&lock).unwrap(), moved);

        // An expectation verdict that moved (`bad` now names a program calc parses): stale,
        // naming the program, and the file is left as it was.
        write_manifest(&manifest, "add", "");
        let (stale, status) = baselines(&manifest, &lock, true);
        assert_eq!(status, EXIT_NO, "{stale:#}");
        assert_eq!(stale["lock"]["status"], "stale", "{stale:#}");
        assert_eq!(
            stale["lock"]["program_changes"],
            json!([{"program": "bad",
                    "recorded": {"expectation": "holds", "waiver": null},
                    "now": {"expectation": "does-not-hold", "waiver": null}}]),
            "{stale:#}"
        );
        assert_eq!(
            kink_flow::lock::stale_lines(&stale),
            [format!(
                "{}: program bad: expectation holds -> does-not-hold",
                lock.display()
            )]
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), moved);
    }

    /// (b) A flow whose mutation waiver names a mutation no list holds: a run of a list is
    /// refused ("would accept nothing"), and a baselines-only run is not, and names the waiver
    /// as not checked.
    #[test]
    #[ignore = "kink"]
    fn a_mutation_waiver_no_list_holds_is_not_checked() {
        let manifest = calc(
            "waiver",
            "bad",
            "\n[[waiver]]\ncheck = \"mutation\"\nmutation = \"no-such-mutation\"\ncites = \
             \"c\"\nreason = \"r\"\n",
        );
        let lock = manifest.with_file_name("kink.lock");
        let list = manifest.with_file_name("MUTATIONS-one.toml");
        let (refused, status) = run_mode(&manifest, &list, &options(&lock, false), RunMode::Search);
        assert_eq!(status, EXIT_UNASKED, "{refused:#}");
        assert_eq!(
            refused["mutation_list"]["outcome"], "refused",
            "{refused:#}"
        );
        assert!(
            refused["mutation_list"]["detail"]
                .as_str()
                .is_some_and(|detail| detail.contains("would accept nothing")),
            "{refused:#}"
        );

        let (only, status) = baselines(&manifest, &lock, false);
        assert_eq!(status, EXIT_NO, "{only:#}");
        assert_eq!(only["spec"]["outcome"], "admitted", "{only:#}");
        assert_eq!(
            only["not_checked"]["mutation_waivers"]["waivers"],
            json!(["no-such-mutation"]),
            "{only:#}"
        );
        assert_eq!(only["expectations"], Value::Null, "{only:#}");
        assert_eq!(program(&only, "bad")["expectation"]["verdict"], "holds");
        assert!(!lock.exists());
        assert!(
            baselines_only_lines(&only)[0].contains("no mutation waiver (1 in the flow)"),
            "{only:#}"
        );
    }

    /// `--baselines-only --program`: the baselines of the selected programs alone. The document
    /// holds their rows only, each the row the whole corpus's baselines-only run gives it (its
    /// expectation verdict, class and digest), and names the selection; no other program's
    /// baseline is run or stored, so a later run of the whole corpus reads the selected ones from
    /// the result cache and runs the others live.
    #[test]
    #[ignore = "kink"]
    fn a_selection_runs_the_baselines_of_its_programs_alone() {
        let manifest = calc("selection", "bad", "");
        let lock = manifest.with_file_name("kink.lock");
        let (selected, status) = run_mode(
            &manifest,
            &manifest.with_file_name("no-such-MUTATIONS.toml"),
            &RunOptions {
                compile_workers: Some(1),
                programs: vec!["said-bad".to_owned(), "add".to_owned()],
                ..RunOptions::default()
            },
            RunMode::BaselinesOnly,
        );
        assert_eq!(status, EXIT_NO, "{selected:#}");
        // said-bad's expectation does not hold, as in the whole corpus's run.
        assert_eq!(
            program(&selected, "said-bad")["expectation"]["verdict"],
            "does-not-hold"
        );
        // Selecting only programs whose expectations hold exits 0.
        let (passing, status) = run_mode(
            &manifest,
            &manifest.with_file_name("no-such-MUTATIONS.toml"),
            &RunOptions {
                compile_workers: Some(1),
                programs: vec!["add".to_owned(), "bad".to_owned()],
                ..RunOptions::default()
            },
            RunMode::BaselinesOnly,
        );
        assert_eq!(status, EXIT_YES, "{passing:#}");
        assert_eq!(selected["scope"], BASELINES_ONLY, "{selected:#}");
        assert_eq!(
            selected[kink_flow::search::PROGRAMS_SELECTED],
            json!({"programs": ["add", "said-bad"], "from": null}),
            "{selected:#}"
        );
        let ids = selected["programs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["id"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(ids, ["add", "said-bad"], "{selected:#}");
        assert!(!lock.exists());

        // The whole corpus after it: the selected rows read from the cache, unchanged; the others
        // run live.
        let (whole, _) = baselines(&manifest, &lock, false);
        for id in ["add", "said-bad"] {
            let (before, after) = (program(&selected, id), program(&whole, id));
            for member in ["expectation", "class", "digest"] {
                assert_eq!(before[member], after[member], "{id} {member}");
            }
            if before["class"] == "comparable" {
                assert_eq!(before["cached"], false, "{id}: {selected:#}");
                assert_eq!(after["cached"], true, "{id}: {whole:#}");
            }
        }
        assert_eq!(program(&whole, "nested")["cached"], false, "{whole:#}");
    }

    /// Under the `baselines-only` stake (`reference/checks.toml`), when a flow declares two end
    /// classes (`finished` reading `<out>` and `refused` reading `<out>` and `<reason>`) and
    /// `<reason>` is `unobservable=""` (with projection `compare = ["out"]`), KINK cannot rule out
    /// `refused` and marks `expectation.verdict = "inconclusive"` and
    /// `declared_end.finding = "end-undecided"`.
    /// `run --baselines-only` MUST exit 3 (`EXIT_UNANSWERED`), both unlocked and under `--locked`
    /// even when `kink.lock` recorded `expectation = "inconclusive"`.
    #[test]
    #[ignore = "kink"]
    fn baselines_only_exits_three_on_inconclusive_expectations_and_locked_inconclusive() {
        let dir = scratch("inconclusive-end");
        fs::write(
            dir.join("endcheck.k"),
            r#"module ENDCHECK-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= "ok" [symbol(ok)]
endmodule

module ENDCHECK
  imports ENDCHECK-SYNTAX
  imports INT
  imports BOOL
  configuration <T> <k> $PGM:Prog </k> <out> 0 </out> <reason unobservable=""> 0 </reason> </T>

  rule [done]: <k> ok => .K </k> <out> _ => 1 </out>

  syntax Bool ::= isFinished(TCell) [function, total, symbol(isFinished)]
  rule isFinished(<T> <k> .K </k> <out> 1 </out> _:ReasonCell </T>) => true
  rule isFinished(_) => false [owise]

  syntax Bool ::= isRefused(TCell) [function, total, symbol(isRefused)]
  rule isRefused(<T> <k> .K </k> <out> _ </out> <reason> R </reason> </T>) => R >Int 0
  rule isRefused(_) => false [owise]
endmodule
"#,
        )
        .unwrap();
        let manifest = dir.join("FLOW.toml");
        fs::write(
            &manifest,
            r#"[spec]
entry = "endcheck.k"
main_module = "ENDCHECK"
syntax_module = "ENDCHECK-SYNTAX"

[[projection]]
name = "out-only"
compare = ["out"]

[[end]]
class = "finished"
function = "isFinished"

[[end]]
class = "refused"
function = "isRefused"

[[program]]
cases = "cases/*.toml"
"#,
        )
        .unwrap();
        fs::create_dir_all(dir.join("cases")).unwrap();
        fs::write(
            dir.join("cases/ok.toml"),
            "[inputs]\nPGM = \"ok\"\n\n[expect]\nends = [{ cells = { out = \"1\", reason = \"0\" } }]\n",
        )
        .unwrap();
        let mutations = dir.join("MUTATIONS.toml");
        fs::write(
            &mutations,
            r#"[[mutation]]
id = "wrong-out"
note = "writes 2 instead of 1"

  [[mutation.edit]]
  rule = "done"
  find = "_ => 1"
  replace = "_ => 2"
"#,
        )
        .unwrap();
        let lock = dir.join("kink.lock");

        // Unlocked `run --baselines-only`: inconclusive expectation + end-undecided -> exit 3.
        let (only, status) = baselines(&manifest, &lock, false);
        assert_eq!(status, EXIT_UNANSWERED, "{only:#}");
        assert_eq!(
            program(&only, "cases/ok.toml")["expectation"]["verdict"],
            "inconclusive"
        );
        assert_eq!(
            program(&only, "cases/ok.toml")["declared_end"]["finding"],
            "end-undecided"
        );

        // Write `kink.lock` with a normal `run` (recording `expectation = "inconclusive"`).
        let (full, _) = run_mode(&manifest, &mutations, &options(&lock, false), RunMode::Search);
        assert_eq!(full["lock"]["status"], "created", "{full:#}");
        assert!(
            fs::read_to_string(&lock)
                .unwrap()
                .contains("expectation = \"inconclusive\"")
        );

        // Locked `run --baselines-only --locked`: lock is unchanged, yet exit is STILL 3!
        let (locked, status) = baselines(&manifest, &lock, true);
        assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");
        assert_eq!(status, EXIT_UNANSWERED, "{locked:#}");
    }

    /// `end-classes-overlap` is a `not_run` author error (exit 2) under every stake: both
    /// `run --baselines-only` and normal `run` exit 2 on overlapping `[[end]]` declarations.
    #[test]
    #[ignore = "kink"]
    fn run_and_baselines_only_exit_two_on_end_classes_overlap() {
        let dir = scratch("overlap-ends");
        fs::write(
            dir.join("overlap_ends.k"),
            r#"module OVERLAP-ENDS-SYNTAX
  syntax Prog ::= "ok" [symbol(ok)]
endmodule

module OVERLAP-ENDS
  imports OVERLAP-ENDS-SYNTAX
  imports BOOL
  configuration <T> <k> $PGM:Prog </k> </T>

  rule [done]: <k> ok => .K </k>

  syntax Bool ::= isFin(TCell) [function, total, symbol(isFin)]
  rule isFin(_) => true

  syntax Bool ::= isRef(TCell) [function, total, symbol(isRef)]
  rule isRef(_) => true
endmodule
"#,
        )
        .unwrap();
        let manifest = dir.join("FLOW.toml");
        fs::write(
            &manifest,
            r#"[spec]
entry = "overlap_ends.k"
main_module = "OVERLAP-ENDS"
syntax_module = "OVERLAP-ENDS-SYNTAX"

[[end]]
class = "finished"
function = "isFin"

[[end]]
class = "refused"
function = "isRef"

[[program]]
id = "ok"
text = "ok"
"#,
        )
        .unwrap();
        let mutations = dir.join("MUTATIONS.toml");
        fs::write(
            &mutations,
            r#"[[mutation]]
id = "noop"
note = "changes done"

  [[mutation.edit]]
  rule = "done"
  find = "ok => .K"
  replace = "ok => ok"
"#,
        )
        .unwrap();
        let lock = dir.join("kink.lock");

        let (only, status) = baselines(&manifest, &lock, false);
        assert_eq!(status, EXIT_UNASKED, "{only:#}");
        assert_eq!(
            program(&only, "ok")["declared_end"]["finding"],
            "end-classes-overlap"
        );

        let (full, status) = run_mode(&manifest, &mutations, &options(&lock, false), RunMode::Search);
        assert_eq!(status, EXIT_UNASKED, "{full:#}");
        assert_eq!(
            program(&full, "ok")["declared_end"]["finding"],
            "end-classes-overlap"
        );
    }
}
