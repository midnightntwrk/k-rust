//! `[[program]] scope = "compare"`: scoping differential-parity program entries out of
//! specification verification (`run`, `coverage`, `query`, `P_max`, `prune`, `check --mutations`)
//! while keeping them in `compare`, `accept`, `kink.lock`'s `[compare]` section, and explicit
//! `run --full --program` / `--programs-from`.

use crate::flow_support::{copy_dir, flow};
use kink_flow::{
    FlowManifest, FrontEnd, ProgramScope,
    cli::{CommandFiles, FlowCommand, dispatch},
    digest::program_digest,
    pattern::PatternList,
    prune,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

const SPEC: &str = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n";
const IMPL: &str = "\n[[implementation]]\nname = \"ref\"\ncommand = [\"true\"]\ngiven = \"inputs\"\n\
                    views = [{ name = \"out\", compare = [\"out\"], required = true }]\n";

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-program-scope-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, text).unwrap();
}

fn run_cmd(dir: &Path, verb: &str, files: CommandFiles, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse(verb, files, &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("command thread does not panic")
}

/// All three `[[program]]` forms (`id`, `files`, `cases`) decode `scope = "compare"`,
/// `scope = "all"`, and omitted (`ProgramScope::All`); invalid values, missing comparison
/// targets, `[owed]`/`[ruled]` references, `run`-judged projection domains matching only
/// `scope = "compare"` programs, and `[[pattern]] programs` claims are refused.
#[test]
fn scope_decodes_and_validates() {
    let dir = scratch("decode");
    write(&dir.join("p/a.calc"), "1");
    write(&dir.join("p/b.calc"), "2");
    write(&dir.join("c/one.toml"), "[inputs]\nPGM = \"1\"\n");
    write(&dir.join("c/two.toml"), "[inputs]\nPGM = \"2\"\n");

    let toml = format!(
        r#"{SPEC}{IMPL}
[[program]]
id = "core-inline"
text = "1"

[[program]]
id = "explicit-all"
text = "2"
scope = "all"

[[program]]
id = "parity-inline"
text = "3"
scope = "compare"

[[program]]
files = "p/*.calc"
scope = "compare"

[[program]]
cases = "c/*.toml"
scope = "compare"

[[projection]]
name = "out"
compare = ["out"]

[[projection]]
name = "parity-only"
compare = ["out"]
domain = ["parity-inline"]
run = false

[[waiver]]
check = "view"
implementation = "ref"
program = "parity-inline"
view = "out"
cites = "x"
reason = "expected parity difference"
"#
    );
    let manifest = FlowManifest::decode(&toml, &dir).unwrap();
    assert!(manifest.has_compare_only_programs());
    assert_eq!(
        manifest
            .programs
            .iter()
            .map(|p| (p.id.as_str(), p.scope))
            .collect::<Vec<_>>(),
        vec![
            ("core-inline", ProgramScope::All),
            ("explicit-all", ProgramScope::All),
            ("parity-inline", ProgramScope::Compare),
            ("p/a.calc", ProgramScope::Compare),
            ("p/b.calc", ProgramScope::Compare),
            ("c/one.toml", ProgramScope::Compare),
            ("c/two.toml", ProgramScope::Compare),
        ]
    );
    let verification = manifest.verification_manifest();
    assert_eq!(
        verification
            .programs
            .iter()
            .map(|p| p.id.as_str())
            .collect::<Vec<_>>(),
        vec!["core-inline", "explicit-all"]
    );
    assert_eq!(
        manifest.verification_program_indices(),
        vec![Some(0), Some(1), None, None, None, None, None]
    );

    // `scope` does not change `program_digest` (baseline cache stays shared).
    let mut as_compare = manifest.programs[0].clone();
    as_compare.scope = ProgramScope::Compare;
    assert_eq!(
        program_digest(&manifest.programs[0], &"1".into()),
        program_digest(&as_compare, &"1".into())
    );

    // A definition-sourced metric projection satisfies `scope = "compare"` without
    // `[[implementation]]` (`accept` and `check` read it), whereas a bare snapshot projection
    // without `[[implementation]]` is refused (no producer can run it).
    let def_metric_flow = format!(
        r#"{SPEC}
[observe]
[[observe.point]]
name = "step"
after = ["print"]
stutter = "count"
cells = ["out"]

[[projection]]
name = "steps"
kind = "metric"
source = "definition"
count = {{ channel = "step" }}
direction = "lower"

[[program]]
id = "p"
text = "1"
scope = "compare"
"#
    );
    FlowManifest::decode(&def_metric_flow, &dir).unwrap();
    let bare_snapshot_flow = format!(
        r#"{SPEC}
[[projection]]
name = "snap"
kind = "accepts"
relation = "snapshot"

[[program]]
id = "p"
text = "1"
scope = "compare"
"#
    );
    let err = FlowManifest::decode(&bare_snapshot_flow, &dir).unwrap_err();
    assert_eq!(err.key, "program \"p\".scope");
    assert!(
        err.message.contains("definition-sourced metric"),
        "{err}"
    );

    // Invalid scope strings / types are refused.
    for (bad, expected_msg) in [
        ("scope = \"run\"", "is no program scope"),
        ("scope = 1", "expected a string"),
    ] {
        let err = FlowManifest::decode(
            &format!("{SPEC}{IMPL}\n[[program]]\nid = \"p\"\ntext = \"1\"\n{bad}\n"),
            &dir,
        )
        .unwrap_err();
        assert_eq!(err.key, "program \"p\".scope");
        assert!(err.message.contains(expected_msg), "{err}");
    }

    // `scope = "compare"` without any implementation or snapshot/metric projection is refused.
    let err = FlowManifest::decode(
        &format!("{SPEC}\n[[program]]\nid = \"p\"\ntext = \"1\"\nscope = \"compare\"\n"),
        &dir,
    )
    .unwrap_err();
    assert_eq!(err.key, "program \"p\".scope");
    assert!(err.message.contains("requires an [[implementation]]"), "{err}");

    // A `run`-judged projection whose static domain matches ONLY `scope = "compare"` programs
    // is refused when the flow has verification-scoped programs.
    let bad_proj = format!(
        r#"{SPEC}{IMPL}
[[program]]
id = "core"
text = "1"

[[program]]
id = "parity"
text = "2"
scope = "compare"

[[projection]]
name = "only-parity"
compare = ["out"]
domain = ["parity"]
"#
    );
    let err = FlowManifest::decode(&bad_proj, &dir).unwrap_err();
    assert_eq!(err.key, "projection[0].domain");
    assert!(err.message.contains("add `run = false`"), "{err}");

    // When `[run] projections` explicitly names the projection, the hint tells the author to
    // remove it from `[run] projections` (rather than adding `run = false`, which conflicts).
    let bad_explicit_proj = format!("{bad_proj}\n[run]\nprojections = [\"only-parity\"]\n");
    let err = FlowManifest::decode(&bad_explicit_proj, &dir).unwrap_err();
    assert_eq!(err.key, "projection[0].domain");
    assert!(
        err.message
            .contains("remove `only-parity` from `[run] projections`"),
        "{err}"
    );

    // `[owed]` and `[ruled]` refuse `scope = "compare"` programs, written as an id or as a
    // `{ program, why }` entry.
    for list in [
        "source = \"test\"\nprograms = [\"parity\"]\n",
        "source = \"test\"\nprograms = [{ program = \"parity\", why = \"ticket-value\" }]\n",
    ] {
        write(&dir.join("LIST.toml"), list);
        for section in ["owed", "ruled"] {
            let err = FlowManifest::decode(
                &format!(
                    "{SPEC}{IMPL}\n[[program]]\nid = \"core\"\ntext = \"1\"\n\
                     [[program]]\nid = \"parity\"\ntext = \"2\"\nscope = \"compare\"\n\
                     [{section}]\nprograms = \"LIST.toml\"\n"
                ),
                &dir,
            )
            .unwrap_err();
            assert_eq!(err.key, format!("{section}.programs"));
            assert!(err.message.contains("scope = \"compare\""), "{err}");
        }
    }

    // `[[pattern]] programs` refuses `scope = "compare"` programs.
    let patterns = PatternList::decode(
        "[[pattern]]\nid = \"hit-one\"\nprograms = [\"parity-inline\"]\n\
         pattern = \"<T> <k> .K </k> <out> _ </out> </T>\"\n",
    )
    .unwrap();
    let err = patterns.check_programs(&manifest).unwrap_err();
    assert_eq!(err.key, "pattern \"hit-one\".programs[0]");
    assert!(err.message.contains("scope = \"compare\""), "{err}");
}

/// End-to-end verification of `compare`, `run`, `coverage`, `query`, `kink.lock`, `P_max`,
/// `prune` (lazy and `--full`), `--try`, `--program`, `compare --explain`, `check --mutations`,
/// and behavioral `domain = { hits = [...] }` resolution.
#[test]
fn compare_only_end_to_end_isolation_lock_pmax_prune_and_explain() {
    let dir = scratch("e2e");
    copy_dir(&flow("compare-explain"), &dir);

    // Extend `explain.k` with a multi-step `count N ;` statement so we can give a
    // `scope = "compare"` program strictly more baseline polls than any core program and verify
    // `P_max` isolation in `run` and `compare --explain`.
    write(
        &dir.join("explain.k"),
        r#"module COMPARE-EXPLAIN-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "count" Int ";" [symbol(count)]
endmodule

module COMPARE-EXPLAIN
  imports COMPARE-EXPLAIN-SYNTAX
  imports BASIC-K
  imports INT
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [print]: <k> print I ; => .K ... </k> <out> _ => I </out>
  rule [step]: <k> count I ; => count (I -Int 1) ; ... </k> requires I >Int 0
  rule [done]: <k> count 0 ; => .K ... </k> <out> _ => 0 </out>
endmodule
"#,
    );

    // Put the `scope = "compare"` program FIRST in FLOW.toml to also exercise positional index
    // remapping (e.g. `prune` lazy pattern `Askers::query_indices` and `search/calls.rs`).
    let base_flow = r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[[program]]
id = "parity-slow"
text = "count 3 ;"
scope = "compare"

[[program]]
id = "three"
text = "print 3 ;"

[[program]]
id = "seven"
text = "print 7 ;"

[[program]]
id = "parity-five"
text = "print 5 ;"
scope = "compare"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", compare = ["out"], required = true }]
"#;
    write(&dir.join("FLOW.toml"), base_flow);
    write(
        &dir.join("PATTERNS.toml"),
        "[[pattern]]\nid = \"out-three\"\npattern = \"<T> <k> .K </k> <out> 3 </out> </T>\"\n",
    );

    let mutations = dir.join("MUTATIONS.toml");
    let patterns = dir.join("PATTERNS.toml");
    let lock = dir.join("kink.lock");
    let lock_str = lock.to_str().unwrap();
    let mut_str = mutations.to_str().unwrap();

    // 1. `run` on a cold cache executes ONLY core programs (`three`, `seven`), excluding
    //    `parity-slow` and `parity-five`, and keeps `P_max` at the core max.
    let (run_doc, run_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--lock", lock_str],
    );
    assert_eq!(run_exit, 0, "{run_doc:#}");
    let run_program_ids: Vec<&str> = run_doc["programs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["id"].as_str().unwrap())
        .collect();
    assert_eq!(run_program_ids, vec!["three", "seven"], "{run_doc:#}");
    let core_p_max = run_doc["poll_floor"].as_u64().unwrap();
    assert!(core_p_max > 0, "{run_doc:#}");

    // 2. `check --mutations` right after `run` (before `compare` has ever run `parity-*`) must
    //    NOT report `parity-slow` or `parity-five` in `coverage.without_record`.
    let (check_doc, check_exit) = run_cmd(
        &dir,
        "check",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(check_exit, 0, "{check_doc:#}");
    assert_eq!(
        check_doc["coverage"]["without_record"]
            .as_array()
            .unwrap()
            .len(),
        0,
        "{check_doc:#}"
    );

    // 3. `coverage --lock kink.lock` executes ONLY core programs (`step` and `done` remain open
    //    because only `parity-slow` reaches them!).
    let (cov_doc, cov_exit) = run_cmd(
        &dir,
        "coverage",
        CommandFiles::default(),
        &["--lock", lock_str],
    );
    assert_eq!(cov_exit, 0, "{cov_doc:#}");
    let cov_program_ids: Vec<&str> = cov_doc["programs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["id"].as_str().unwrap())
        .collect();
    assert_eq!(cov_program_ids, vec!["three", "seven"], "{cov_doc:#}");
    let step_item = cov_doc["families"]["rules"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["id"].as_str().is_some_and(|id| id.ends_with("step")))
        .unwrap();
    assert_ne!(step_item["status"], "fired", "{cov_doc:#}");

    // 4. `query --lock kink.lock` executes ONLY core programs.
    let (query_doc, query_exit) = run_cmd(
        &dir,
        "query",
        CommandFiles {
            patterns: Some(patterns.clone()),
            ..CommandFiles::default()
        },
        &["--lock", lock_str],
    );
    assert_eq!(query_exit, 0, "{query_doc:#}");
    let query_program_ids: Vec<&str> = query_doc["programs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["id"].as_str().unwrap())
        .collect();
    assert_eq!(query_program_ids, vec!["three", "seven"], "{query_doc:#}");

    // 5. `prune` (lazy AND `--full`) keeps `parity-slow` and `parity-five` as `"compare-only"`
    //    without marking them redundant/removable or running their baselines, while correctly
    //    evaluating core redundancy (here `seven` is redundant beside `three`).
    for full_args in [&[][..], &["--full"][..]] {
        let (prune_doc, prune_exit) = run_cmd(
            &dir,
            "prune",
            CommandFiles {
                mutations: Some(mutations.clone()),
                patterns: Some(patterns.clone()),
                ..CommandFiles::default()
            },
            full_args,
        );
        assert_eq!(prune_exit, 0, "{prune_doc:#}");
        let removable: Vec<&str> = prune_doc["removable"]["cases"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c.as_str().unwrap())
            .collect();
        assert!(!removable.contains(&"parity-slow"), "{prune_doc:#}");
        assert!(!removable.contains(&"parity-five"), "{prune_doc:#}");
        assert!(removable.contains(&"seven"), "{prune_doc:#}");
        assert_eq!(
            prune_doc["unanswered"]["undecided_cases"]
                .as_array()
                .unwrap()
                .len(),
            0,
            "{prune_doc:#}"
        );
        for id in ["parity-slow", "parity-five"] {
            let kept = prune_doc["kept"]
                .as_array()
                .unwrap()
                .iter()
                .find(|entry| entry["case"] == id)
                .unwrap_or_else(|| panic!("{id} missing from kept: {prune_doc:#}"));
            assert_eq!(kept["class"], "compare-only", "{kept:#}");
            assert_eq!(kept["reasons"][0]["reason"], "compare-only", "{kept:#}");
        }
        let rendered = prune::text_rendering(&prune_doc).unwrap();
        assert!(rendered.contains("scope = \"compare\""), "{rendered}");
    }

    // 6. `compare --lock kink.lock` runs ALL programs (core + `scope = "compare"`), and records
    //    `parity-slow` and `parity-five` in `[compare]`.
    let (cmp_doc, cmp_exit) = run_cmd(
        &dir,
        "compare",
        CommandFiles::default(),
        &["--lock", lock_str],
    );
    // `seven` differs on `three`, `parity-slow`, `parity-five`, so exit 1 (difference finding).
    assert_eq!(cmp_exit, 1, "{cmp_doc:#}");
    let cmp_program_ids: Vec<&str> = cmp_doc["programs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["id"].as_str().unwrap())
        .collect();
    assert_eq!(
        cmp_program_ids,
        vec!["parity-slow", "three", "seven", "parity-five"],
        "{cmp_doc:#}"
    );
    let lock_text = fs::read_to_string(&lock).unwrap();
    assert!(lock_text.contains("parity-slow"), "{lock_text}");
    assert!(lock_text.contains("parity-five"), "{lock_text}");

    // Verify `parity-slow` really had strictly more baseline polls than `core_p_max`, confirming
    // `P_max` in `run` excluded `parity-slow`.
    let results_dir = dir.join(".kink-flow/results");
    let max_cached_polls = fs::read_dir(&results_dir)
        .unwrap()
        .flatten()
        .flat_map(|entry| fs::read_dir(entry.path()).ok().into_iter().flatten())
        .flatten()
        .filter_map(|entry| {
            let text = fs::read_to_string(entry.path()).ok()?;
            let val: Value = serde_json::from_str(&text).ok()?;
            val["polls"].as_u64()
        })
        .max()
        .unwrap();
    assert!(
        max_cached_polls > core_p_max,
        "expected parity-slow polls ({max_cached_polls}) > core P_max ({core_p_max})"
    );

    // 7. Adding another `scope = "compare"` program keeps `[run]`, `[coverage]`, and `[query]`
    //    locks valid under `--locked`, while `compare --locked` reports the drift.
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{base_flow}\n[[program]]\nid = \"parity-extra\"\ntext = \"print 9 ;\"\nscope = \
             \"compare\"\n"
        ),
    );
    for (verb, files) in [
        (
            "run",
            CommandFiles {
                mutations: Some(mutations.clone()),
                ..CommandFiles::default()
            },
        ),
        ("coverage", CommandFiles::default()),
        (
            "query",
            CommandFiles {
                patterns: Some(patterns.clone()),
                ..CommandFiles::default()
            },
        ),
    ] {
        let (doc, exit) = run_cmd(&dir, verb, files, &["--lock", lock_str, "--locked"]);
        assert_eq!(exit, 0, "{verb} --locked failed after adding compare-only program: {doc:#}");
    }
    let (cmp_locked, cmp_locked_exit) = run_cmd(
        &dir,
        "compare",
        CommandFiles::default(),
        &["--lock", lock_str, "--locked"],
    );
    assert_eq!(cmp_locked_exit, 1, "{cmp_locked:#}");
    assert_eq!(cmp_locked["lock"]["status"], "stale", "{cmp_locked:#}");
    assert_eq!(
        cmp_locked["lock"]["changes"][0]["program"], "parity-extra",
        "{cmp_locked:#}"
    );

    // 8. `--try` refuses a `scope = "compare"` program; `run --full --program` opts it in and
    //    feeds `compare --explain`.
    let (try_doc, try_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--only", "adds-four", "--try", "parity-five"],
    );
    assert_eq!(try_exit, 2, "{try_doc:#}");
    assert!(
        try_doc["options"]["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("scope = \"compare\""),
        "{try_doc:#}"
    );

    // `run --full` populates mutant ends for core (`three`), and `run --full --program parity-five`
    // opts in `parity-five`; `compare --explain` reads both cleanly under core `P_max`.
    let (full_core, full_core_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--full"],
    );
    assert_eq!(full_core_exit, 0, "{full_core:#}");
    let (full_parity, full_parity_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--full", "--program", "parity-five"],
    );
    assert_eq!(full_parity_exit, 0, "{full_parity:#}");
    let (explain_doc, _) = run_cmd(
        &dir,
        "compare",
        CommandFiles::default(),
        &["--explain", "--mutations", mut_str],
    );
    assert!(explain_doc["refusal"].is_null(), "{explain_doc:#}");
    let explain_of = |id: &str| {
        explain_doc["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["program"] == id)
            .unwrap()["views"][0]["explain"]["outcome"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    assert_eq!(explain_of("three"), "explained", "{explain_doc:#}");
    assert_eq!(explain_of("parity-five"), "unexplained", "{explain_doc:#}");

    // 9. Moving a recorded killer from core to `scope = "compare"` cleanly replaces it in `run`
    //    without panicking (`killer_change == "not-in-corpus"`).
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[[program]]
id = "three"
text = "print 3 ;"
scope = "compare"

[[program]]
id = "seven"
text = "print 7 ;"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", compare = ["out"], required = true }]
"#,
    );
    let (migrated_doc, migrated_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--lock", lock_str],
    );
    assert_eq!(migrated_exit, 0, "{migrated_doc:#}");
    let adds_four = migrated_doc["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["id"] == "adds-four")
        .unwrap();
    assert_eq!(adds_four["killer"], "seven", "{adds_four:#}");
    assert_eq!(adds_four["killer_change"], "not-in-corpus", "{adds_four:#}");
}

/// A behavioral projection domain (`domain = { hits = [...] }`) must NOT trigger baseline runs
/// for `scope = "compare"` programs during `run` or `prune`, while `compare` DOES resolve
/// behavioral membership for `scope = "compare"` programs.
#[test]
fn behavioral_domain_does_not_run_compare_only_baselines_during_run_or_prune() {
    let dir = scratch("behavioral-domain");
    copy_dir(&flow("compare-explain"), &dir);
    write(
        &dir.join("PATTERNS.toml"),
        "[[pattern]]\nid = \"out-any\"\npattern = \"<T> <k> .K </k> <out> _:Int </out> </T>\"\n",
    );
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[[patterns]]
files = "PATTERNS.toml"

[[projection]]
name = "out"
compare = ["out"]
domain = { hits = ["out-any"] }

[[program]]
id = "three"
text = "print 3 ;"

[[program]]
id = "parity-five"
text = "print 5 ;"
scope = "compare"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", required = true }]
"#,
    );

    let mutations = dir.join("MUTATIONS.toml");
    let count_cached_results = |dir: &Path| -> usize {
        let results = dir.join(".kink-flow/results");
        if !results.exists() {
            return 0;
        }
        fs::read_dir(&results)
            .unwrap()
            .flatten()
            .flat_map(|entry| fs::read_dir(entry.path()).ok().into_iter().flatten())
            .flatten()
            .count()
    };

    // Cold `run`: only `three`'s baseline should be written (1 result file, not 2).
    let (run_doc, run_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(run_exit, 0, "{run_doc:#}");
    assert_eq!(count_cached_results(&dir), 1, "{run_doc:#}");

    // `prune` on the same cache still leaves only 1 cached result (never runs `parity-five`).
    let (prune_doc, prune_exit) = run_cmd(
        &dir,
        "prune",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(prune_exit, 0, "{prune_doc:#}");
    assert_eq!(count_cached_results(&dir), 1, "{prune_doc:#}");

    // `run --full --program three` (selecting only a core program) ALSO never runs `parity-five`.
    let (sel_doc, sel_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--full", "--program", "three"],
    );
    assert_eq!(sel_exit, 0, "{sel_doc:#}");
    assert_eq!(count_cached_results(&dir), 1, "{sel_doc:#}");

    // Direct library `search::run` on an unresolved manifest with behavioral domain also never
    // runs `parity-five`.
    let direct_manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let direct_list = kink_flow::MutationList::read(&mutations).unwrap();
    let (direct_doc, direct_ok) = kink_flow::search::run(
        &direct_manifest,
        &direct_list,
        &kink_flow::search::RunOptions::default(),
    );
    assert!(direct_ok, "{direct_doc:#}");
    assert_eq!(count_cached_results(&dir), 1, "{direct_doc:#}");

    // `compare` resolves behavioral domain for `parity-five` too (now 2 cached results) and
    // compares it under `out`.
    let (cmp_doc, cmp_exit) = run_cmd(&dir, "compare", CommandFiles::default(), &[]);
    assert_eq!(cmp_exit, 1, "{cmp_doc:#}");
    assert_eq!(count_cached_results(&dir), 2, "{cmp_doc:#}");
    let parity_row = cmp_doc["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["program"] == "parity-five")
        .unwrap();
    assert_eq!(parity_row["views"][0]["verdict"], "different", "{parity_row:#}");
}

/// The chain runs that resolve a behavioral domain under a selection take the floor of polls the
/// mutants take: the selection's own by default, the corpus's under `--poll-floor corpus` (read
/// from the left-out programs' stored records, and refused, naming them, where one is absent),
/// or the number `--poll-floor N` gives. The run document names it (`domain_poll_floor`) beside
/// the mutants' (`poll_floor`, `poll_floor_over`).
#[test]
fn a_selections_domain_floor_is_the_mutants_floor() {
    let dir = scratch("domain-floor");
    copy_dir(&flow("compare-explain"), &dir);
    write(
        &dir.join("PATTERNS.toml"),
        "[[pattern]]\nid = \"out-any\"\npattern = \"<T> <k> .K </k> <out> _:Int </out> </T>\"\n",
    );
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[[patterns]]
files = "PATTERNS.toml"

[[projection]]
name = "out"
compare = ["out"]
domain = { hits = ["out-any"] }

[[program]]
id = "three"
text = "print 3 ;"

[[program]]
id = "seven"
text = "print 7 ;"

[[program]]
id = "parity-five"
text = "print 5 ;"
scope = "compare"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", required = true }]
"#,
    );
    let files = || CommandFiles {
        mutations: Some(dir.join("MUTATIONS.toml")),
        ..CommandFiles::default()
    };
    let floors = |document: &Value| {
        (
            document["domain_poll_floor"]["poll_floor"].clone(),
            document["domain_poll_floor"]["poll_floor_over"].clone(),
            document["poll_floor"].clone(),
            document["poll_floor_over"].clone(),
        )
    };
    // Cold: `seven` has no stored record, so the corpus's floor is refused before anything runs.
    let (refused, exit) = run_cmd(
        &dir,
        "run",
        files(),
        &["--full", "--program", "three", "--poll-floor", "corpus"],
    );
    assert_eq!(exit, 2, "{refused:#}");
    let detail = refused.to_string();
    assert!(detail.contains("--poll-floor corpus") && detail.contains("seven"), "{refused:#}");
    assert!(!detail.contains("parity-five"), "a compare-scoped program is no floor's: {refused:#}");
    assert!(!dir.join(".kink-flow/results").exists(), "{refused:#}");
    // The corpus's run: both floors are the corpus's.
    let (full, exit) = run_cmd(&dir, "run", files(), &[]);
    assert_eq!(exit, 0, "{full:#}");
    let (domain, domain_over, mutants, mutants_over) = floors(&full);
    assert_eq!((&domain_over, &mutants_over), (&"corpus".into(), &"corpus".into()), "{full:#}");
    assert_eq!(domain, mutants, "{full:#}");
    let corpus_floor = mutants;
    // A selection: its own, the corpus's, or a given floor, the same for both bounds.
    for (option, over) in [
        (None, "selection"),
        (Some("corpus"), "corpus"),
        (Some("7"), "given"),
    ] {
        let mut args = vec!["--full", "--program", "three"];
        args.extend(option.map(|value| ["--poll-floor", value]).into_iter().flatten());
        let (document, exit) = run_cmd(&dir, "run", files(), &args);
        assert_eq!(exit, 0, "{document:#}");
        let (domain, domain_over, mutants, mutants_over) = floors(&document);
        assert_eq!(domain_over, over, "{document:#}");
        assert_eq!(mutants_over, over, "{document:#}");
        assert_eq!(domain, mutants, "{document:#}");
        match option {
            Some("7") => assert_eq!(mutants, 7, "{document:#}"),
            Some(_) => assert_eq!(mutants, corpus_floor, "{document:#}"),
            None => assert!(mutants.as_u64() <= corpus_floor.as_u64(), "{document:#}"),
        }
    }
}

/// When `[stop]` has per-program `stop_count` overrides (including on a `scope = "compare"`
/// program), `check --mutations` must not emit false `stop-hides-edit` warnings from compare-only
/// `stop_count = 1`, `compare --explain` must still find mutant ends written by
/// `run --full --program <cmp>`, and `prune --mutations` on an all-`scope = "compare"` flow must
/// succeed cleanly keeping all cases as `"compare-only"`.
#[test]
fn stop_counts_explain_and_all_compare_only_prune() {
    let dir = scratch("stop-explain-all-cmp");
    copy_dir(&flow("compare-explain"), &dir);
    write(
        &dir.join("explain.k"),
        r#"module COMPARE-EXPLAIN-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
endmodule

module COMPARE-EXPLAIN
  imports COMPARE-EXPLAIN-SYNTAX
  imports BASIC-K
  imports INT
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [print]: <k> print I ; => .K ... </k> <out> _ => I </out>
endmodule
"#,
    );
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[stop]
before = ["COMPARE-EXPLAIN.print"]
count = 2

[[program]]
id = "three"
text = "print 3 ;"

[[program]]
id = "parity-five"
text = "print 5 ;"
stop_count = 1
scope = "compare"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", compare = ["out"], required = true }]
"#,
    );

    let mutations = dir.join("MUTATIONS.toml");
    let mut_str = mutations.to_str().unwrap();

    // `check --mutations` must not emit `stop-hides-edit` because only `parity-five` has
    // `stop_count = 1` (verification program `three` has `count = 2`).
    let (check_doc, check_exit) = run_cmd(
        &dir,
        "check",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(check_exit, 0, "{check_doc:#}");
    let has_stop_hides = check_doc["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|row| row["warnings"].as_array().into_iter().flatten())
        .any(|w| w["kind"] == "stop-hides-edit");
    assert!(!has_stop_hides, "{check_doc:#}");

    // Now test `compare --explain` reading `mutant-ends` from multi-program
    // `run --full --program parity-five --program parity-three` when every program has a
    // distinct `stop_count` override (so the multi-program selection context differs from BOTH
    // the verification context AND each individual compare-only program's context).
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[stop]
after = ["COMPARE-EXPLAIN.print"]
count = 2

[[program]]
id = "three"
text = "print 3 ;"
stop_count = 3

[[program]]
id = "parity-five"
text = "print 5 ;"
stop_count = 4
scope = "compare"

[[program]]
id = "parity-three"
text = "print 3 ;"
stop_count = 5
scope = "compare"

[[program]]
id = "parity-three-dup"
text = "print 3 ;"
stop_count = 6
scope = "compare"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", compare = ["out"], required = true }]
"#,
    );
    let (_, core_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &["--full"],
    );
    assert_eq!(core_exit, 0);
    let (_, cmp_run_exit) = run_cmd(
        &dir,
        "run",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &[
            "--full",
            "--program",
            "parity-five",
            "--program",
            "parity-three",
            "--program",
            "parity-three-dup",
        ],
    );
    assert_eq!(cmp_run_exit, 0);
    let (explain_doc, _) = run_cmd(
        &dir,
        "compare",
        CommandFiles::default(),
        &["--explain", "--mutations", mut_str],
    );
    assert!(explain_doc["refusal"].is_null(), "{explain_doc:#}");
    let explain_of = |id: &str| {
        explain_doc["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["program"] == id)
            .unwrap()["views"][0]["explain"]["outcome"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    assert_eq!(explain_of("three"), "explained", "{explain_doc:#}");
    assert_eq!(explain_of("parity-five"), "unexplained", "{explain_doc:#}");
    assert_eq!(explain_of("parity-three"), "explained", "{explain_doc:#}");
    assert_eq!(explain_of("parity-three-dup"), "explained", "{explain_doc:#}");

    // All-`scope = "compare"` flow: `prune --mutations` succeeds cleanly, skipping `mutations`
    // and keeping every case with reason `"compare-only"`, while both malformed `PATTERNS.toml`
    // and a syntactically valid `PATTERNS.toml` claiming a `scope = "compare"` program refuse
    // `prune` with exit 2.
    write(
        &dir.join("FLOW.toml"),
        r#"[spec]
entry = "explain.k"
main_module = "COMPARE-EXPLAIN"
syntax_module = "COMPARE-EXPLAIN-SYNTAX"

[[program]]
id = "parity-five"
text = "print 5 ;"
scope = "compare"

[[implementation]]
name = "seven"
command = ["sh", "leg.sh"]
given = "inputs"
views = [{ name = "out", compare = ["out"], required = true }]
"#,
    );
    let (prune_doc, prune_exit) = run_cmd(
        &dir,
        "prune",
        CommandFiles {
            mutations: Some(mutations.clone()),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(prune_exit, 0, "{prune_doc:#}");
    assert_eq!(prune_doc["kept"][0]["case"], "parity-five", "{prune_doc:#}");
    assert_eq!(
        prune_doc["kept"][0]["reasons"][0]["reason"], "compare-only",
        "{prune_doc:#}"
    );

    let bad_patterns = dir.join("BAD-PATTERNS.toml");
    write(&bad_patterns, "not valid toml [[[");
    let (bad_prune_doc, bad_prune_exit) = run_cmd(
        &dir,
        "prune",
        CommandFiles {
            mutations: Some(mutations.clone()),
            patterns: Some(bad_patterns),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(bad_prune_exit, 2, "{bad_prune_doc:#}");
    assert_eq!(
        bad_prune_doc["refused"]["family"], "patterns",
        "{bad_prune_doc:#}"
    );

    let claiming_patterns = dir.join("CLAIMING-PATTERNS.toml");
    write(
        &claiming_patterns,
        "[[pattern]]\nid = \"hit\"\nprograms = [\"parity-five\"]\n\
         pattern = \"<T> <k> .K </k> <out> 5 </out> </T>\"\n",
    );
    let (claim_prune_doc, claim_prune_exit) = run_cmd(
        &dir,
        "prune",
        CommandFiles {
            mutations: Some(mutations),
            patterns: Some(claiming_patterns),
            ..CommandFiles::default()
        },
        &[],
    );
    assert_eq!(claim_prune_exit, 2, "{claim_prune_doc:#}");
    assert_eq!(
        claim_prune_doc["refused"]["family"], "patterns",
        "{claim_prune_doc:#}"
    );
    assert!(
        claim_prune_doc["refused"]["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("scope = \"compare\""),
        "{claim_prune_doc:#}"
    );
}
