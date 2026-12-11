//! The survivor report and `kink-flow report` (flow F-06 deliverables 1 and 3), and the root
//! README's "Using kink-flow" walkthrough, followed literally.
//!
//! The report adds fields to the run document and decides nothing: every status here is the
//! kill search's (pinned by tests/all/search.rs); these tests pin what a survivor's row says.

use kink_flow::{
    FlowManifest, MutationList,
    cli::{EXIT_UNASKED, EXIT_YES},
    report::{MISSING_SCHEMA, RUN_SCHEMA},
    results::CACHE_DIRECTORY,
    search::{REPORT_FILE, RunOptions, run},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use crate::flow_support;

fn flow(name: &str) -> PathBuf {
    kink_patch::repo::kink_root()
        .join("testdata/flow")
        .join(name)
}

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-report-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn copy_dir(from: &Path, to: &Path) {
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

/// A private copy of a testdata/flow fixture.
fn fixture(name: &str, test: &str) -> PathBuf {
    let dir = scratch(test).join(name);
    copy_dir(&flow(name), &dir);
    dir
}

/// `kink-flow run` through the library, as the binary runs it.
fn search(manifest: &Path, mutations: &Path, only: &[&str]) -> (Value, bool) {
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
            only: only.iter().map(|id| (*id).to_owned()).collect(),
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

fn mutation<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["id"] == id)
        .unwrap_or_else(|| panic!("no mutation {id}"))
}

/// `(program, outcome, cause)` of every program the mutant ran on, in the runner's order.
fn executed(document: &Value, id: &str) -> Vec<(String, String, Value)> {
    mutation(document, id)["executed"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| {
            (
                e["program"].as_str().unwrap().to_owned(),
                e["outcome"].as_str().unwrap().to_owned(),
                e["cause"].clone(),
            )
        })
        .collect()
}

fn triples(items: &[(&str, &str, Value)]) -> Vec<(String, String, Value)> {
    items
        .iter()
        .map(|(a, b, c)| ((*a).to_owned(), (*b).to_owned(), c.clone()))
        .collect()
}

fn binary(args: &[&str], dir: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap()
}

/// `excerpt` is contained in `actual`: every key of an excerpt object is in the actual object
/// with a contained value; arrays have the same length and contained elements; scalars are
/// equal.
fn contains(actual: &Value, excerpt: &Value) -> bool {
    match (actual, excerpt) {
        (Value::Object(actual), Value::Object(excerpt)) => excerpt
            .iter()
            .all(|(key, value)| actual.get(key).is_some_and(|a| contains(a, value))),
        (Value::Array(actual), Value::Array(excerpt)) => {
            actual.len() == excerpt.len() && actual.iter().zip(excerpt).all(|(a, e)| contains(a, e))
        }
        _ => actual == excerpt,
    }
}

/// One step of the README walkthrough: the action of its `<!-- example: ... -->` marker and
/// the fenced block after it.
struct Step {
    action: String,
    body: String,
}

/// The steps of the root README's "Using kink-flow" section, in order.
fn walkthrough() -> Vec<Step> {
    let readme = fs::read_to_string(kink_patch::repo::kink_root().join("README.md")).unwrap();
    let start = readme
        .find("\n## Using kink-flow\n")
        .expect("README has a Using kink-flow section");
    let section = &readme[start + 1..];
    let section = &section[..section[1..]
        .find("\n## ")
        .map_or(section.len(), |end| end + 1)];
    let mut steps = Vec::new();
    let mut lines = section.lines();
    while let Some(line) = lines.next() {
        let Some(action) = line
            .trim()
            .strip_prefix("<!-- example:")
            .and_then(|rest| rest.strip_suffix("-->"))
        else {
            continue;
        };
        let fence = lines.next().expect("a fenced block after the marker");
        assert!(fence.starts_with("```"), "{action}: {fence}");
        let body = lines
            .by_ref()
            .take_while(|line| *line != "```")
            .collect::<Vec<_>>()
            .join("\n");
        steps.push(Step {
            action: action.trim().to_owned(),
            body,
        });
    }
    steps
}

/// kink27 R5-WEAKENING fix round 1: the `inconsistent-mutant` action says a narrowing is
/// unkillable only under the rank condition. Narrowing an equation widens every equation of its
/// function ranked after it, so a narrowing beside a later-ranked equation can leave the mutant
/// with no model (review s5: `h(1)` then equals both a rank-60 `v(5)` and `v(9)`).
#[test]
fn the_inconsistent_mutant_action_states_the_rank_condition() {
    assert_eq!(
        kink_flow::report::action("not-admitted", Some("inconsistent-mutant")),
        Some(
            "fix the mutation: k-rust's check shows two equations of one function to differ \
             where both apply (inconsistent_pairs, a pair with differs: true), so the mutant may \
             have no model. If the edit widened a guard, make the guards exclusive or the \
             results equal; if it only narrowed one (the \
             equation gives every input it still covers the value the baseline gives) and \
             no equation of that function ranks after it (priority, owise), no program can kill \
             it whatever the check says, since the specification is one of its models: change a \
             right-hand side or a rewrite rule instead; a narrowing ranked before another \
             equation of its function widens that one, and the mutant may have no model"
        )
    );
}

/// A mutant whose pairs k-rust's check could not decide is `not-admitted` with reason
/// `consistency-open` (the kebab case of its failure's name), and its action says that no pair
/// is shown to differ, that this is a limit of the check and not shown to be a slip, and what to
/// rewrite; the guard guidance carries over, since a widened guard whose overlap the check does
/// not refute lands here, and it is not the action of `inconsistent-mutant` or of a compile
/// failure.
#[test]
fn the_consistency_open_action_names_a_limit_of_the_check() {
    let failure = kink_campaign::MutantScopeFailure::ConsistencyOpen;
    assert_eq!(format!("{failure:?}"), "ConsistencyOpen");
    assert_eq!(failure.status(), kink_campaign::MutantStatus::NotAdmitted);
    let action = kink_flow::report::action("not-admitted", Some("consistency-open")).unwrap();
    for part in [
        "could not decide",
        "each with differs: false",
        "a limit of the check",
        "not shown to be a slip",
        "refute or join the pair",
        "wait for k-rust",
        "no verdict is drawn",
        "make the guards exclusive or the results equal",
        "no equation of that function ranks after it (priority, owise)",
    ] {
        assert!(action.contains(part), "{part}: {action}");
    }
    assert_ne!(
        Some(action),
        kink_flow::report::action("not-admitted", Some("inconsistent-mutant"))
    );
    assert_ne!(
        Some(action),
        kink_flow::report::action("not-admitted", None)
    );
}

/// Under the Z3 profile the document `report` gives when there is no run document to print names
/// the Z3 build of the process that looked (`z3`), as every kink-flow document does; under the
/// portable profile it names none.
#[test]
fn the_missing_report_names_the_z3_build_under_the_z3_profile() {
    use kink_flow::report::{ReportOptions, report};
    let dir = fixture("calc", "missing-z3");
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let (document, ok) = report(&manifest, &ReportOptions::default());
    assert!(!ok, "{document:#}");
    assert_eq!(document["schema"], MISSING_SCHEMA);
    assert_eq!(document["outcome"], "missing");
    assert_eq!(
        document.get("z3"),
        flow_support::z3_member().as_ref(),
        "{document:#}"
    );
}

// The light tier's CLI and report smoke test (review of TG-F): `run` and `report` through the
// binary.
#[test]
fn report_reprints_the_same_bytes() {
    let dir = fixture("calc", "reprint");
    // The survivor the runs below select is a control, so each run exits 0.
    flow_support::calc_control(&dir);
    let cache = dir.join(CACHE_DIRECTORY);
    // No run yet: nothing to print.
    let output = binary(&["report", "FLOW.toml"], &dir);
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["schema"], MISSING_SCHEMA);
    assert_eq!(document["outcome"], "missing");
    // GUIDE-USABILITY 5 (KINK-R4 fix round): k-rust's build identity, as every document names it.
    assert_eq!(document["k_rust_revision"], k_rust::build_identity());
    // CF-44: under `--output verdicts` the reason goes to stderr, and nothing is rendered.
    let output = binary(&["report", "FLOW.toml", "--output", "verdicts"], &dir);
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.contains("missing run report") && stderr.contains("no run report"),
        "{stderr}"
    );
    // A manifest that does not decode names no cache to read: the refusal's stage, reason and
    // detail go to stderr.
    fs::write(dir.join("BROKEN.toml"), "[spec\n").unwrap();
    let output = binary(&["report", "BROKEN.toml", "--output", "verdicts"], &dir);
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.contains("no run report is read: spec: manifest invalid-manifest: invalid TOML"),
        "{stderr}"
    );

    let ran = binary(
        &[
            "run",
            "FLOW.toml",
            "MUTATIONS.toml",
            "--only",
            "add-swaps-operands",
        ],
        &dir,
    );
    assert_eq!(ran.status.code(), Some(i32::from(EXIT_YES)));
    let reported = binary(&["report", "FLOW.toml"], &dir);
    assert_eq!(reported.status.code(), Some(i32::from(EXIT_YES)));
    assert_eq!(reported.stdout, ran.stdout);
    let document: Value = serde_json::from_slice(&ran.stdout).unwrap();
    let stored: Value =
        serde_json::from_str(&fs::read_to_string(cache.join(REPORT_FILE)).unwrap()).unwrap();
    // The cache stores the document without `determination`, which printing derives from the
    // words beside it.
    assert_eq!(kink_flow::determination::annotated(&stored), document);
    assert_eq!(document["survivors"], json!(["add-swaps-operands"]));
    // CF-44: `report --output verdicts` renders the stored document, which is what `run
    // --output verdicts` prints.
    let rendered = kink_flow::verdicts(&document).unwrap();
    let reported = binary(&["report", "FLOW.toml", "--output", "verdicts"], &dir);
    assert_eq!(reported.status.code(), Some(i32::from(EXIT_YES)));
    assert_eq!(String::from_utf8(reported.stdout).unwrap(), rendered);
    let ran = binary(
        &[
            "run",
            "FLOW.toml",
            "MUTATIONS.toml",
            "--only",
            "add-swaps-operands",
            "--output",
            "verdicts",
        ],
        &dir,
    );
    assert_eq!(ran.status.code(), Some(i32::from(EXIT_YES)));
    let reported = binary(&["report", "FLOW.toml", "--output", "verdicts"], &dir);
    assert_eq!(reported.stdout, ran.stdout);
    assert_eq!(String::from_utf8(ran.stdout).unwrap(), rendered);

    // The report is the last run's: a run that selects no mutation replaces it too.
    fs::write(dir.join("EMPTY.toml"), "").unwrap();
    let empty = binary(&["run", "FLOW.toml", "EMPTY.toml"], &dir);
    assert_eq!(empty.status.code(), Some(i32::from(EXIT_YES)));
    let reported = binary(&["report", "FLOW.toml"], &dir);
    assert_eq!(reported.stdout, empty.stdout);
    let document: Value = serde_json::from_slice(&empty.stdout).unwrap();
    assert_eq!(document["mutations"], json!([]));

    // --cache selects another cache; a stored report that is not a current run document is
    // refused, not printed.
    let other = scratch("reprint-cache");
    let output = binary(
        &["report", "FLOW.toml", "--cache", other.to_str().unwrap()],
        &dir,
    );
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    fs::write(
        other.join(REPORT_FILE),
        r#"{"schema": "kink-flow-run", "version": 1}"#,
    )
    .unwrap();
    let output = binary(
        &["report", "FLOW.toml", "--cache", other.to_str().unwrap()],
        &dir,
    );
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["outcome"], "unreadable");
    fs::write(other.join(REPORT_FILE), "not json").unwrap();
    let output = binary(
        &["report", "FLOW.toml", "--cache", other.to_str().unwrap()],
        &dir,
    );
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    let output = binary(
        &[
            "report",
            "FLOW.toml",
            "--cache",
            other.to_str().unwrap(),
            "--output",
            "verdicts",
        ],
        &dir,
    );
    assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.contains("unreadable run report") && stderr.contains("not JSON"),
        "{stderr}"
    );
    for args in [
        vec!["report"],
        vec!["report", "missing.toml"],
        vec!["report", "FLOW.toml", "--cache"],
        vec!["report", "FLOW.toml", "--verify"],
        vec!["report", "FLOW.toml", "--output"],
        vec!["report", "FLOW.toml", "--output", "toml"],
        vec![
            "report",
            "FLOW.toml",
            "--output",
            "json",
            "--output",
            "json",
        ],
    ] {
        let output = binary(&args, &dir);
        assert_eq!(
            output.status.code(),
            Some(i32::from(EXIT_UNASKED)),
            "{args:?}"
        );
    }
}

/// FX1 (projections review run-projection 1), re-pinned by kink R1-UNDEF-REVERT: a baseline run
/// that ends on one path and takes an undefined step on another lists both ends, the undefined
/// step's pre-step configuration being final, and its program row and result record state the
/// undefined step (`undefined_steps`) as a fact of the run. `go(0)` steps to `left(0)` and to
/// `right(0)`: the first ends at `done(0)`, and the second's only rule, `div`, has no defined
/// successor (`10 /Int 0`), an undefined step, so `right(0)` is final; `go(1)` ends twice. The
/// member is absent where no path takes one, and the row read back from the stored record says
/// the same as the live one. Under kink27 R1-UNDEF `go(0)` listed `done(0)` alone.
#[test]
fn a_baseline_undefined_step_is_stated_on_its_program_row() {
    let dir = scratch("baseline-undefined-step");
    fs::write(
        dir.join("und.k"),
        r"module UND-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= go(Int) [symbol(go)] | left(Int) [symbol(left)] | right(Int) [symbol(right)]
                | done(Int) [symbol(done)]
endmodule

module UND
  imports UND-SYNTAX
  imports INT
  configuration <k> $PGM:Prog </k>
  rule [to-left]: <k> go(I) => left(I) </k>
  rule [to-right]: <k> go(I) => right(I) </k>
  rule [fin]: <k> left(I) => done(I) </k>
  rule [div]: <k> right(I) => done(10 /Int I) </k>
endmodule
",
    )
    .unwrap();
    fs::write(
        dir.join("FLOW.toml"),
        "[spec]\nentry = \"und.k\"\nmain_module = \"UND\"\nsyntax_module = \"UND-SYNTAX\"\n\n\
         [[program]]\nid = \"zero\"\ntext = \"go(0)\"\n\n[[program]]\nid = \"one\"\ntext = \"go(1)\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("MUTATIONS.toml"),
        "[[mutation]]\nid = \"fin-plus\"\nmisunderstanding = \"finishes one past\"\n\n  \
         [[mutation.edit]]\n  rule = \"fin\"\n  find = \"done(I)\"\n  replace = \"done(I +Int 1)\"\n",
    )
    .unwrap();
    let run_once = {
        let dir = dir.clone();
        move || {
            let dir = dir.clone();
            std::thread::Builder::new()
                .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
                .spawn(move || search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]))
                .unwrap()
                .join()
                .unwrap()
        }
    };
    for cached in [false, true] {
        let (document, ok) = run_once();
        assert!(ok, "{document:#}");
        let programs = document["programs"].as_array().unwrap();
        let row = |id: &str| {
            programs
                .iter()
                .find(|program| program["id"] == id)
                .unwrap_or_else(|| panic!("{id}: {document:#}"))
        };
        let (zero, one) = (row("zero"), row("one"));
        assert_eq!(
            (&zero["class"], &zero["cached"]),
            (&json!("comparable"), &json!(cached)),
            "{zero:#}"
        );
        assert_eq!(zero["ends"].as_array().map(Vec::len), Some(2), "{zero:#}");
        assert_eq!(zero["undefined_steps"], true, "{zero:#}");
        assert_eq!(one["ends"].as_array().map(Vec::len), Some(2), "{one:#}");
        assert!(one.get("undefined_steps").is_none(), "{one:#}");
    }
}

/// CF-03, the mini control: a mutant whose skipped operand becomes undefined on one program and
/// not on the other. The baseline's `at` applies `andThenBool` over `10 /Int (I +Int 1) >Int 0`,
/// which the analysis flags and which is defined at 0 and 1; the mutant writes `10 /Int I`. On
/// `at(0)` the mutant's run reads the undefined `10 /Int 0 >Int 0` that `andThenBool` skips after
/// the deciding `false`, so that program is `unknown` for the mutation (failure
/// `short-circuit-reading`), its executed entry naming the step (rule, operator, outcome,
/// operand); on `at(1)` both runs read defined operands and are compared (they agree). Both
/// baselines are comparable: the definition is no longer excluded as a whole.
#[test]
fn a_mutant_run_that_reads_a_skipped_undefined_operand_names_the_step() {
    let dir = scratch("short-circuit-step");
    fs::write(
        dir.join("scr.k"),
        r"module SCR-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  syntax Prog ::= at(Int) [symbol(at)] | res(Bool) [symbol(res)]
endmodule

module SCR
  imports SCR-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:Prog </k>
  rule [at]: <k> at(I) => res(false andThenBool 10 /Int (I +Int 1) >Int 0) </k>
endmodule
",
    )
    .unwrap();
    fs::write(
        dir.join("FLOW.toml"),
        "[spec]\nentry = \"scr.k\"\nmain_module = \"SCR\"\nsyntax_module = \"SCR-SYNTAX\"\n\n\
         [[program]]\nid = \"zero\"\ntext = \"at(0)\"\n\n[[program]]\nid = \"one\"\ntext = \"at(1)\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("MUTATIONS.toml"),
        "[[mutation]]\nid = \"divides-by-i\"\nmisunderstanding = \"divides by I\"\n\n  \
         [[mutation.edit]]\n  rule = \"at\"\n  find = \"I +Int 1\"\n  replace = \"I\"\n",
    )
    .unwrap();
    let (document, ok) = std::thread::Builder::new()
        .stack_size(kink_corpus::cli::DEFINITION_STACK_BYTES)
        .spawn(move || search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]))
        .unwrap()
        .join()
        .unwrap();
    assert!(ok, "{document:#}");
    for program in document["programs"].as_array().unwrap() {
        assert_eq!(program["class"], "comparable", "{program:#}");
    }
    let row = mutation(&document, "divides-by-i");
    assert_eq!(row["status"], "unknown", "{row:#}");
    let entries = row["executed"].as_array().unwrap();
    let entry = |id: &str| {
        entries
            .iter()
            .find(|entry| entry["program"] == id)
            .unwrap_or_else(|| panic!("{id}: {row:#}"))
    };
    let zero = entry("zero");
    assert_eq!(zero["failure"], "short-circuit-reading", "{zero:#}");
    let readings = zero["short_circuit_readings"].as_array().unwrap();
    assert!(!readings.is_empty(), "{zero:#}");
    for reading in readings {
        assert_eq!(reading["operator"], "BOOL.andThen", "{reading:#}");
        assert_eq!(reading["outcome"], "undefined", "{reading:#}");
        assert_eq!(reading["rule"]["label"], "SCR.at", "{reading:#}");
        assert_eq!(reading["operand"]["rendering"], "kore", "{reading:#}");
        assert!(
            reading["operand"]["text"].as_str().unwrap().contains("Int"),
            "{reading:#}"
        );
    }
    let cause = zero["cause"].as_str().unwrap();
    assert!(
        cause.contains("the mutant's run: in the work of rule SCR.at"),
        "{cause}"
    );
    let one = entry("one");
    assert_eq!(one["outcome"], "agree", "{one:#}");
    assert!(one.get("short_circuit_readings").is_none(), "{one:#}");
}

mod kink_tier {
    use super::*;

    #[test]
    #[ignore = "kink"]
    fn rows_of_the_other_statuses_say_what_to_fix() {
        let manifest = fixture("calc", "statuses").join("FLOW.toml");
        let (document, ok) = search(
            &manifest,
            &manifest.with_file_name("MUTATIONS-statuses.toml"),
            &["no-such-rule", "add-in-a-group", "add-unbound"],
        );
        assert!(ok, "{document:#}");
        // Neither an equivalent nor an invalid mutant is a survivor: no program can kill it.
        assert_eq!(document["survivors"], json!([]));
        let row = mutation(&document, "no-such-rule");
        assert_eq!(row["status"], "invalid-mutation");
        assert_eq!(row["rules"], Value::Null);
        assert!(
            row["action"]
                .as_str()
                .unwrap()
                .starts_with("fix the mutation")
        );
        for (id, status, action) in [
            ("add-in-a-group", "equivalent", "nothing can kill it"),
            ("add-unbound", "not-admitted", "fix the mutation"),
        ] {
            let row = mutation(&document, id);
            assert_eq!(row["status"], status, "{id}");
            assert_eq!(row["rules"][0]["label"], "CALC.add", "{id}");
            assert_eq!(
                row["rules"][0]["before"], "rule [add]: I1:Int + I2:Int => I1 +Int I2",
                "{id}"
            );
            assert!(
                row["action"].as_str().unwrap().starts_with(action),
                "{id}: {}",
                row["action"]
            );
        }
    }

    /// Packet CACHE-ID: the run document names kink's semantics identity (kink-campaign
    /// `identity`), and `report` refuses a stored document that names another value of any one
    /// component, or none (every document before CACHE-ID, version 6): its statuses may rest on
    /// algorithms this build no longer runs. Re-pin L1-2-land: so is one that lacks the one-sided
    /// rule's component (`one_sided`, as at 830c18e) or names another version of it.
    #[test]
    #[ignore = "kink"]
    fn a_report_written_under_another_identity_is_refused() {
        use kink_flow::report::{ReportOptions, report};
        let path = fixture("calc", "identity").join("FLOW.toml");
        let (document, ok) = search(
            &path,
            &path.with_file_name("MUTATIONS.toml"),
            &["add-becomes-sub"],
        );
        assert!(ok, "{document:#}");
        assert_eq!(document["kink"], kink_campaign::kink_identity());
        let manifest = FlowManifest::read(&path).unwrap();
        let stored = path.with_file_name(CACHE_DIRECTORY).join(REPORT_FILE);
        assert_eq!(
            report(&manifest, &ReportOptions::default()),
            (document.clone(), true)
        );
        let mut before = document.clone();
        before.as_object_mut().unwrap().remove("kink");
        // Re-pin L1-2-land: a document from before the one-sided rule was a component (830c18e).
        let mut before_one_sided = document.clone();
        before_one_sided["kink"]
            .as_object_mut()
            .unwrap()
            .remove("one_sided")
            .unwrap();
        let mut stale = vec![before, before_one_sided];
        for component in kink_campaign::KINK_IDENTITY {
            let mut changed = document.clone();
            changed["kink"][component.key] = json!(format!("{}-other", component.value));
            stale.push(changed);
        }
        for stale in stale {
            fs::write(&stored, stale.to_string()).unwrap();
            let (refused, ok) = report(&manifest, &ReportOptions::default());
            assert!(!ok, "{refused:#}");
            assert_eq!(refused["schema"], MISSING_SCHEMA);
            assert_eq!(refused["outcome"], "unreadable", "{refused:#}");
        }
    }

    #[test]
    #[ignore = "kink"]
    fn a_run_where_every_mutation_is_killed_lists_no_survivors() {
        let manifest = fixture("register", "all-killed").join("FLOW.toml");
        let (document, ok) = search(&manifest, &manifest.with_file_name("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(document["survivors"], json!([]));
        assert_eq!(document["counts"]["killed"], 4);
        for row in document["mutations"].as_array().unwrap() {
            assert_eq!(row["status"], "killed", "{row:#}");
            assert_eq!(row["rules"], Value::Null, "{row:#}");
            assert_eq!(row["action"], Value::Null, "{row:#}");
        }
    }

    #[test]
    #[ignore = "kink"]
    fn timeouts_unknowns_and_unusable_programs_carry_their_causes() {
        // countdown(3) never ends on the mutant: under a 500 ms bound and a depth bound it cannot
        // reach, its outcome is a timeout; twice agrees.
        let dir = fixture("loop", "causes");
        let mutations = dir.join("MUTATIONS.toml");
        let (document, ok) = search(&dir.join("FLOW-search.toml"), &mutations, &[]);
        assert!(ok, "{document:#}");
        assert_eq!(document["survivors"], json!(["countdown-escapes"]));
        assert_eq!(
            mutation(&document, "countdown-escapes")["status"],
            "timeout"
        );
        // F-13: a timeout's cause continues with the leaf census of the mutant's run
        // (host-dependent; tests/all/usability.rs pins its form).
        let mut entries = executed(&document, "countdown-escapes");
        let cause = entries[0].2.as_str().unwrap().to_owned();
        assert!(
            cause.starts_with(
                "the mutant's run did not end within time_ms = 500; when the bound fired "
            ),
            "{cause}"
        );
        entries[0].2 = json!("the mutant's run did not end within time_ms = 500");
        assert_eq!(
            entries,
            triples(&[
                (
                    "countdown",
                    "timeout",
                    json!("the mutant's run did not end within time_ms = 500")
                ),
                ("twice", "agree", Value::Null),
            ])
        );
        assert!(
            mutation(&document, "countdown-escapes")["action"]
                .as_str()
                .unwrap()
                .starts_with("write a program that ends under the mutant")
        );

        // Under a depth bound of 200 and a generous time bound the same run stops at the depth
        // bound: both oracle slots are unknown, for one cause.
        fs::remove_dir_all(dir.join(CACHE_DIRECTORY)).unwrap();
        let (document, ok) = search(&dir.join("FLOW-depth.toml"), &mutations, &[]);
        assert!(ok, "{document:#}");
        assert_eq!(document["survivors"], json!(["countdown-escapes"]));
        assert_eq!(
            mutation(&document, "countdown-escapes")["status"],
            "unknown"
        );
        let executed = executed(&document, "countdown-escapes");
        assert_eq!(executed.len(), 2);
        assert_eq!(executed[0].1, "unknown");
        assert!(
            executed[0].2.as_str().unwrap().starts_with(
                "exit-stop, whole-term: the mutant's run did not end in a value kink can compare \
                 (a path stopped at max_depth = 200"
            ),
            "{}",
            executed[0].2
        );
        assert_eq!(executed[1], ("twice".into(), "agree".into(), Value::Null));

        // A program that cannot kill is listed once, with its class and cause, and never run.
        fs::remove_dir_all(dir.join(CACHE_DIRECTORY)).unwrap();
        let (document, ok) = search(&dir.join("FLOW-timeout.toml"), &mutations, &[]);
        assert!(ok, "{document:#}");
        let mut unusable = document["unusable_programs"].clone();
        let cause = unusable[0]["cause"].as_str().unwrap().to_owned();
        assert!(
            cause.starts_with("the run did not finish within time_ms = 500; when the bound fired "),
            "{cause}"
        );
        unusable[0]["cause"] = json!("the run did not finish within time_ms = 500");
        assert_eq!(
            unusable,
            json!([{"id": "spin", "class": "timeout",
                    "cause": "the run did not finish within time_ms = 500"}])
        );
        assert_eq!(
            mutation(&document, "countdown-escapes")["calls"],
            json!([{"programs": ["countdown"], "status": "timeout"}])
        );
    }

    #[test]
    #[ignore = "kink"]
    fn a_survivor_row_carries_its_rule_texts_reaching_programs_and_outcomes() {
        let manifest = fixture("calc", "survivor").join("FLOW.toml");
        let (document, ok) = search(&manifest, &manifest.with_file_name("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(document["schema"], RUN_SCHEMA);
        assert_eq!(document["survivors"], json!(["add-swaps-operands"]));
        assert_eq!(document["unusable_programs"], json!([]));
        let survivor = mutation(&document, "add-swaps-operands");
        assert_eq!(survivor["status"], "survived");
        // The two edits of the mutation address one rule; its text before and after is sliced
        // from the sources by the sentence's span.
        assert_eq!(
            survivor["rules"],
            json!([{
                "module": "CALC",
                "index": 1,
                "file": "calc.k",
                "label": "CALC.add",
                "start_line": 21,
                "end_line": 21,
                "edits": [0, 1],
                "before": "rule [add]: I1:Int + I2:Int => I1 +Int I2",
                "after": "rule [add]: I1:Int + I2:Int => I2 +Int I1",
            }])
        );
        assert_eq!(survivor["witnesses"], json!(["add", "nested", "inline"]));
        assert_eq!(
            executed(&document, "add-swaps-operands"),
            triples(&[
                ("add", "agree", Value::Null),
                ("nested", "agree", Value::Null),
                ("inline", "agree", Value::Null),
                ("sub", "agree", Value::Null),
            ])
        );
        assert!(
            survivor["action"]
                .as_str()
                .unwrap()
                .starts_with("write a program that matches an edited rule")
        );
        // A killed row names its killer and carries no survivor fields.
        for id in [
            "add-becomes-sub",
            "sub-off-by-one",
            "mul-becomes-add",
            "no-mul",
        ] {
            let row = mutation(&document, id);
            assert_eq!(row["status"], "killed", "{id}");
            assert_eq!(row["rules"], Value::Null, "{id}");
            assert_eq!(row["action"], Value::Null, "{id}");
            assert!(row["killer"].is_string(), "{id}");
        }

        // A deleted rule has no text after the edit; with only `add` in the corpus, nothing
        // reaches the mul rule, so nothing can kill its deletion.
        let text = fs::read_to_string(&manifest).unwrap();
        let only_add = text[..text.find("[[program]]\nid = \"nested\"").unwrap()].to_owned();
        let manifest = manifest.with_file_name("FLOW-add.toml");
        fs::write(&manifest, only_add).unwrap();
        let (document, ok) = search(
            &manifest,
            &manifest.with_file_name("MUTATIONS.toml"),
            &["no-mul"],
        );
        assert!(ok, "{document:#}");
        assert_eq!(document["survivors"], json!(["no-mul"]));
        let row = mutation(&document, "no-mul");
        assert_eq!(row["status"], "survived");
        assert_eq!(row["witnesses"], json!([]));
        assert_eq!(
            row["rules"],
            json!([{
                "module": "CALC",
                "index": 2,
                "file": "calc.k",
                "label": "CALC.mul",
                "start_line": 22,
                "end_line": 22,
                "edits": [0],
                "before": "rule [mul]: I1:Int * I2:Int => I1 *Int I2",
                "after": null,
            }])
        );
        assert_eq!(
            executed(&document, "no-mul"),
            triples(&[("add", "agree", Value::Null)])
        );
    }

    /// Packet CACHE-ID-fix-1 (CACHE-ID review 1 major): the run document names the build that wrote
    /// it (`kink_build`, the executable's digest), and `report` prints only a document this build
    /// wrote: most verdict code has no version constant, so an equal semantics identity does not
    /// show that the statuses would be the same. Forged first (another build, none, and a version-7
    /// document from before CACHE-ID-fix-1), then two real builds: the `kink-flow` binary refuses
    /// the document this test binary wrote, and this test binary refuses the binary's.
    #[test]
    #[ignore = "kink"]
    fn a_report_written_by_another_build_is_refused() {
        use kink_flow::report::{ReportOptions, report};
        let this_build =
            kink_campaign::identity::build_identity_of(&std::env::current_exe().unwrap())
                .unwrap()
                .to_string();
        let dir = fixture("calc", "build");
        let path = dir.join("FLOW.toml");
        let (document, ok) = search(
            &path,
            &path.with_file_name("MUTATIONS.toml"),
            &["add-becomes-sub"],
        );
        assert!(ok, "{document:#}");
        assert_eq!(document["kink_build"], this_build);
        let manifest = FlowManifest::read(&path).unwrap();
        let stored = path.with_file_name(CACHE_DIRECTORY).join(REPORT_FILE);
        let written = fs::read_to_string(&stored).unwrap();
        let mut other = document.clone();
        other["kink_build"] = json!(kink_patch::sha256(b"another kink build").to_string());
        let mut none = document.clone();
        none.as_object_mut().unwrap().remove("kink_build");
        // Under the Z3 profile the statuses are also a function of the Z3 build, which a
        // dynamically linked Z3 keeps outside the executable `kink_build` digests: a document of
        // this build that names another Z3 build (or, under the portable profile, any) is refused,
        // and so, under the Z3 profile, is one that names none.
        assert_eq!(document.get("z3"), flow_support::z3_member().as_ref());
        let mut other_z3 = document.clone();
        other_z3["z3"] = json!({
            "version": "5.3.3.0",
            "library_sha256": kink_patch::sha256(b"another Z3 build").to_string(),
        });
        let mut stale = vec![other, none, other_z3];
        if document.get("z3").is_some() {
            let mut no_z3 = document.clone();
            no_z3.as_object_mut().unwrap().remove("z3");
            stale.push(no_z3);
        }
        for stale in stale {
            fs::write(&stored, stale.to_string()).unwrap();
            let (refused, ok) = report(&manifest, &ReportOptions::default());
            assert!(!ok, "{refused:#}");
            assert_eq!(refused["outcome"], "unreadable", "{refused:#}");
        }
        let mut other_z3 = document.clone();
        other_z3["z3"] = json!({"version": "5.3.3.0", "library_sha256": "00".repeat(32)});
        fs::write(&stored, other_z3.to_string()).unwrap();
        let (refused, _) = report(&manifest, &ReportOptions::default());
        let detail = refused["detail"].as_str().unwrap();
        assert!(
            detail.contains("not this Z3 build's") && detail.contains(&"00".repeat(32)),
            "{detail}"
        );
        assert_eq!(refused.get("z3"), flow_support::z3_member().as_ref());
        // Two real builds.
        fs::write(&stored, &written).unwrap();
        let by_binary = binary(&["report", "FLOW.toml"], &dir);
        assert_eq!(by_binary.status.code(), Some(i32::from(EXIT_UNASKED)));
        let refused: Value = serde_json::from_slice(&by_binary.stdout).unwrap();
        assert_eq!(refused["outcome"], "unreadable", "{refused:#}");
        let detail = refused["detail"].as_str().unwrap();
        assert!(detail.contains(&this_build), "{detail}");
        assert!(
            detail.contains("its kink identity is this build's"),
            "{detail}"
        );
        let ran = binary(
            &[
                "run",
                "FLOW.toml",
                "MUTATIONS.toml",
                "--only",
                "add-becomes-sub",
            ],
            &dir,
        );
        assert_eq!(ran.status.code(), Some(i32::from(EXIT_YES)));
        let reported = binary(&["report", "FLOW.toml"], &dir);
        assert_eq!(reported.status.code(), Some(i32::from(EXIT_YES)));
        assert_eq!(reported.stdout, ran.stdout);
        let (refused, ok) = report(&manifest, &ReportOptions::default());
        assert!(!ok, "{refused:#}");
        assert_eq!(refused["outcome"], "unreadable", "{refused:#}");
    }

    #[test]
    #[ignore = "kink"]
    fn the_readme_walkthrough_works_as_written() {
        let dir = fixture("calc", "readme");
        let steps = walkthrough();
        let mut kinds = Vec::new();
        // The last command's stdout and document; the stdout of the last `run`.
        let mut last: Option<(Vec<u8>, Value)> = None;
        let mut last_run: Option<Vec<u8>> = None;
        // Each `run` document, with the program ids of the manifest when it ran.
        let mut runs = Vec::new();
        for step in &steps {
            let (kind, argument) = step
                .action
                .split_once(' ')
                .unwrap_or((step.action.as_str(), ""));
            kinds.push(kind.to_owned());
            let text = format!("{}\n", step.body);
            match kind {
                // The fresh copy of testdata/flow/calc already holds the file, exactly as shown.
                "file" => assert_eq!(
                    fs::read_to_string(dir.join(argument)).unwrap(),
                    text,
                    "{argument}"
                ),
                "write" => fs::write(dir.join(argument), &text).unwrap(),
                "append" => {
                    let mut contents = fs::read_to_string(dir.join(argument)).unwrap();
                    contents.push_str(&text);
                    fs::write(dir.join(argument), contents).unwrap();
                }
                // `run N`: each command exits N (0 when no status is written).
                "run" => {
                    let status = if argument.is_empty() {
                        i32::from(EXIT_YES)
                    } else {
                        argument.parse().unwrap()
                    };
                    for command in step.body.lines().filter(|line| !line.trim().is_empty()) {
                        let words = command.split_whitespace().collect::<Vec<_>>();
                        assert_eq!(words[0], "kink-flow", "{command}");
                        kinds.push(words[1].to_owned());
                        let output = binary(&words[1..], &dir);
                        assert_eq!(
                            output.status.code(),
                            Some(status),
                            "{command}: {}",
                            String::from_utf8_lossy(&output.stdout)
                        );
                        let document: Value = serde_json::from_slice(&output.stdout)
                            .unwrap_or_else(|e| panic!("{command}: {e}"));
                        match words[1] {
                            "report" => assert_eq!(
                                Some(&output.stdout),
                                last_run.as_ref(),
                                "report reprints the last run"
                            ),
                            "run" => {
                                let manifest = FlowManifest::read(&dir.join(words[2])).unwrap();
                                let programs = manifest
                                    .programs
                                    .iter()
                                    .map(|p| p.id.clone())
                                    .collect::<Vec<_>>();
                                runs.push((document.clone(), programs));
                                last_run = Some(output.stdout.clone());
                            }
                            _ => {}
                        }
                        last = Some((output.stdout, document));
                    }
                }
                "output" => {
                    let (_, document) = last.as_ref().expect("an output follows a command");
                    let excerpt: Value = serde_json::from_str(&step.body)
                        .unwrap_or_else(|e| panic!("output {argument}: {e}"));
                    let actual = document
                        .pointer(argument)
                        .unwrap_or_else(|| panic!("output {argument}: no such value"));
                    assert!(
                        contains(actual, &excerpt),
                        "output {argument}: {actual:#} does not contain {excerpt:#}"
                    );
                }
                other => panic!("unknown example action {other:?}"),
            }
        }
        // The section shows every input file and every command of the loop.
        for kind in [
            "file", "write", "append", "run", "output", "check", "coverage", "report",
        ] {
            assert!(
                kinds.iter().any(|k| k == kind),
                "the walkthrough has no {kind}"
            );
        }
        // The first run leaves a survivor; after the program the walkthrough adds, the last run
        // kills it with that program, and nothing survives.
        let (first, before) = runs.first().expect("a run");
        let (last, _) = runs.last().unwrap();
        assert!(runs.len() >= 2);
        let survivors = first["survivors"].as_array().unwrap();
        assert!(!survivors.is_empty());
        assert_eq!(last["survivors"], json!([]));
        for id in survivors {
            let row = mutation(last, id.as_str().unwrap());
            assert_eq!(row["status"], "killed", "{id}");
            let killer = row["killer"].as_str().unwrap();
            assert!(
                !before.iter().any(|program| program == killer),
                "{id} is killed by {killer}, a program the first run already had"
            );
        }
    }

    /// kink27 R5-WEAKENING (`testdata/flow/weakening`): `f-pos-shift` rewrites `f`'s guard
    /// `I >Int 0` into `I >Int 1`, so no equation of the mutant reduces `f(1)`. The mutant's run
    /// of `f1` steps `runf(1)` to `f(1)` and stops there indeterminate: `out`'s left-hand side
    /// `v(I)` cannot be matched against the open application. The cause names the function and
    /// that leaf's depth (1: the one step of `runf`), and the application with its arguments. Fix
    /// round 1: only a function whose equations the mutation edits is named. `fz1`'s state
    /// `pair(z(5), f(1))` holds `z(5)` first, which no equation reduces in the baseline either,
    /// and `pair`'s `v(I)` cannot be matched against the open `f(1)`: the cause names `f`, never
    /// `z`. Every leaf of either run whose path is incomplete holds `f(1)` (the trivial leaf is an
    /// undefined step, no end), so the row's reason is `open-application`, with the replacement
    /// advice; a second run on the same cache reads both unknowns from the outcome cache and gives
    /// the same row reason, causes and action, since each record keeps whether its program is
    /// undecided by the open application.
    ///
    /// The other leaf of `f1`'s run is the step's instances where `f(1)` is undefined. With Z3 that
    /// set is shown nonempty (`f` uninterpreted), so it is `trivial`. Without a solver its
    /// emptiness is undecided, and since k-rust 10db054222 an undecided feasibility query ends the
    /// step `indeterminate` rather than keeping it on no evidence: the run's census is then
    /// `indeterminate 2`. That leaf's path is then incomplete, so the row's reason is
    /// `open-application` only if the census finds the open `f(1)` on it as well (the reason
    /// requires it of every incomplete leaf); the reason asserted below is the same in both
    /// profiles, as are the cause's opening, the action and the warm-cache row.
    #[test]
    #[ignore = "kink"]
    fn an_open_function_application_is_named_in_the_cause() {
        let manifest = fixture("weakening", "open-application").join("FLOW.toml");
        let (document, ok) = search(
            &manifest,
            &manifest.with_file_name("MUTATIONS.toml"),
            &["f-pos-shift"],
        );
        assert!(ok, "{document:#}");
        assert_eq!(mutation(&document, "f-pos-shift")["status"], "unknown");
        let entries = executed(&document, "f-pos-shift");
        let cause_of = |id: &str| {
            let entry = entries
                .iter()
                .find(|(program, ..)| program == id)
                .unwrap_or_else(|| panic!("{id} ran"));
            assert_eq!(entry.1, "unknown", "{id}");
            entry.2.as_str().unwrap().to_owned()
        };
        let f1 = cause_of("f1");
        let census = if cfg!(feature = "z3") {
            "trivial 1, indeterminate 1"
        } else {
            "indeterminate 2"
        };
        assert!(
            f1.starts_with(
                "its indeterminate leaf at depth 1 holds `f ( 1 )`, an application of the \
                 function `f`, whose equations the mutation edits, that no equation of the mutant \
                 reduces: the mutant leaves its value open there; "
            ) && f1.ends_with(&format!(
                "the mutant's run: k-rust returned 2 leaves ({census}), the deepest at depth 1"
            )) && !f1.contains("max_depth"),
            "{f1}"
        );
        let fz1 = cause_of("fz1");
        assert!(
            fz1.contains(
                "holds `f ( 1 )`, an application of the function `f`, whose equations the \
                 mutation edits"
            ),
            "{fz1}"
        );
        assert!(!fz1.contains("`z`"), "{fz1}");
        let row = mutation(&document, "f-pos-shift");
        assert_eq!(row["reason"], "open-application", "{row:#}");
        let action = row["action"].as_str().unwrap().to_owned();
        assert!(
            action.contains("write the misunderstanding as a replacement"),
            "{action}"
        );

        // The same inputs on the warm cache.
        let (again, ok) = search(
            &manifest,
            &manifest.with_file_name("MUTATIONS.toml"),
            &["f-pos-shift"],
        );
        assert!(ok, "{again:#}");
        let row = mutation(&again, "f-pos-shift");
        assert_eq!(row["status"], "unknown", "{row:#}");
        assert_eq!(row["reason"], "open-application", "{row:#}");
        assert_eq!(row["action"], action.as_str(), "{row:#}");
        for (id, cause) in [("f1", &f1), ("fz1", &fz1)] {
            let entry = row["executed"]
                .as_array()
                .unwrap()
                .iter()
                .find(|entry| entry["program"] == id)
                .unwrap_or_else(|| panic!("{id} listed: {row:#}"));
            assert_eq!(entry["cached"], true, "{entry:#}");
            assert_eq!(entry["outcome"], "unknown", "{entry:#}");
            assert_eq!(entry["cause"], cause.as_str(), "{entry:#}");
        }
    }
}
