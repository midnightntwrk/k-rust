//! The kill search with its killer record and `kink-flow run` (flow F-05 deliverables 1-5).
//!
//! Every test pins statuses and killer ids. Each verdict is the status kink-campaign's
//! runner derives; the tests only read the run document, the lock and the result records. Every
//! library run here uses the lock `kink.lock` beside the manifest (`--lock`), tier 2 of the
//! search: a test that pins the warm cost of a killer deletes tier 1 (`outcomes/`) first, so that
//! the recorded killer, not a cached outcome, decides the calls.

use crate::flow_support;

use kink_flow::{
    FlowManifest, MutationList,
    cli::{EXIT_UNASKED, EXIT_YES, coverage},
    coverage::CoverageOptions,
    outcomes::OUTCOMES_DIRECTORY,
    results::CACHE_DIRECTORY,
    search::{REPORT_FILE, RunOptions, run},
    verdicts::lock_text,
};
use kink_patch::Sha256Digest;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn flow(name: &str) -> PathBuf {
    kink_patch::repo::kink_root()
        .join("testdata/flow")
        .join(name)
}

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-search-{}", std::process::id()))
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

fn append(path: &Path, text: &str) {
    let mut contents = fs::read_to_string(path).unwrap();
    contents.push_str(text);
    fs::write(path, contents).unwrap();
}

/// `kink-flow run` through the library, as the binary runs it.
fn search(manifest: &Path, mutations: &Path, only: &[&str]) -> (Value, bool) {
    let lock = killers_file(manifest);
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
            lock: Some(lock),
            locked: false,
            from: Vec::new(),
        },
    )
}

/// `(id, status, killer, killer_from_cache)` of every mutation row.
fn verdicts(document: &Value) -> Vec<(String, String, Option<String>, bool)> {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| {
            (
                m["id"].as_str().unwrap().to_owned(),
                m["status"].as_str().unwrap().to_owned(),
                m["killer"].as_str().map(str::to_owned),
                m["killer_from_cache"].as_bool().unwrap(),
            )
        })
        .collect()
}

fn expect(
    rows: &[(&str, &str, Option<&str>, bool)],
) -> Vec<(String, String, Option<String>, bool)> {
    rows.iter()
        .map(|(id, status, killer, cached)| {
            (
                (*id).to_owned(),
                (*status).to_owned(),
                killer.map(str::to_owned),
                *cached,
            )
        })
        .collect()
}

fn mutation<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["id"] == id)
        .unwrap_or_else(|| panic!("no mutation {id}"))
}

/// The programs of each campaign call of a mutation.
fn calls(document: &Value, id: &str) -> Vec<Vec<String>> {
    mutation(document, id)["calls"]
        .as_array()
        .unwrap()
        .iter()
        .map(|call| {
            call["programs"]
                .as_array()
                .unwrap()
                .iter()
                .map(|p| p.as_str().unwrap().to_owned())
                .collect()
        })
        .collect()
}

/// `(program, outcome)` of every program the mutant ran on, in the runner's order.
fn executed(document: &Value, id: &str) -> Vec<(String, String)> {
    mutation(document, id)["executed"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| {
            (
                e["program"].as_str().unwrap().to_owned(),
                e["outcome"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

fn strings(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| (*s).to_owned()).collect()
}

fn pairs(items: &[(&str, &str)]) -> Vec<(String, String)> {
    items
        .iter()
        .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
        .collect()
}

/// The execution digest a document names, which names the result cache's directory.
fn execution_digest(document: &Value) -> Sha256Digest {
    Sha256Digest::parse(
        document["spec"]["execution_digest"]["digest"]
            .as_str()
            .unwrap(),
    )
    .unwrap()
}

fn program_digest(document: &Value, id: &str) -> String {
    document["programs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["id"] == id)
        .unwrap()["digest"]
        .as_str()
        .unwrap()
        .to_owned()
}

fn cache_of(manifest: &Path) -> PathBuf {
    manifest.parent().unwrap().join(CACHE_DIRECTORY)
}

/// The lock every library run of this binary uses.
fn killers_file(manifest: &Path) -> PathBuf {
    manifest.with_file_name("kink.lock")
}

/// Delete tier 1 of the outcome cache, so that the next run's calls come from the lock.
fn forget_outcomes(manifest: &Path) {
    let _ = fs::remove_dir_all(cache_of(manifest).join(OUTCOMES_DIRECTORY));
}

/// The lock's recorded killers: (mutation id, program id), in the lock's order; none without a
/// lock.
fn killers(manifest: &Path, _document: &Value) -> Vec<(String, String)> {
    let Ok(text) = fs::read_to_string(killers_file(manifest)) else {
        return Vec::new();
    };
    let lock: toml::Table = text.parse().unwrap();
    lock.get("run")
        .and_then(|run| run.get("mutation"))
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|row| {
            Some((
                row["id"].as_str()?.to_owned(),
                row.get("killer")?.as_str()?.to_owned(),
            ))
        })
        .collect()
}

fn killer_of(manifest: &Path, document: &Value, id: &str) -> Option<String> {
    killers(manifest, document)
        .into_iter()
        .find(|(mutation, _)| mutation == id)
        .map(|(_, program)| program)
}

/// Replace the recorded killer of mutation `id` by hand, adding its row when the lock has none.
fn set_killer(manifest: &Path, id: &str, program: &str) {
    let path = killers_file(manifest);
    let mut lock: toml::Table = fs::read_to_string(&path)
        .unwrap_or_else(|_| {
            "schema = \"kink-flow-verdicts\"\n\n[run]\nprofile = \"no-z3\"\n".to_owned()
        })
        .parse()
        .unwrap();
    // The record's `[run]` section, whose own line the serializer writes since it has `profile`.
    let rows = lock
        .get_mut("run")
        .and_then(toml::Value::as_table_mut)
        .unwrap()
        .entry("mutation")
        .or_insert_with(|| toml::Value::Array(Vec::new()))
        .as_array_mut()
        .unwrap();
    let mut row = toml::Table::new();
    row.insert("id".into(), toml::Value::String(id.to_owned()));
    row.insert("killer".into(), toml::Value::String(program.to_owned()));
    match rows.iter_mut().find(|row| row["id"].as_str() == Some(id)) {
        Some(existing) => {
            existing
                .as_table_mut()
                .unwrap()
                .insert("killer".into(), toml::Value::String(program.to_owned()));
        }
        None => rows.push(toml::Value::Table(row)),
    }
    fs::write(path, toml::to_string(&lock).unwrap()).unwrap();
}

fn record_path(manifest: &Path, document: &Value, program: &str) -> PathBuf {
    cache_of(manifest)
        .join("results")
        .join(execution_digest(document).to_string())
        .join(format!("{}.json", program_digest(document, program)))
}

/// Hand-edit program `program`'s cached run digest, as a stale record would have it.
fn corrupt_run_digest(manifest: &Path, document: &Value, program: &str) {
    let path = record_path(manifest, document, program);
    let mut record: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
    assert_eq!(record["class"], "comparable");
    record["run_sha256"] = json!("0".repeat(64));
    fs::write(&path, serde_json::to_string(&record).unwrap()).unwrap();
}

const CALC_VERDICTS: [(&str, &str, Option<&str>); 5] = [
    // 1 + 2 is 3 on the baseline and -1 on the mutant: the first program reaching add.
    ("add-becomes-sub", "killed", Some("add")),
    // 10 - 4 - 3 is 3 on the baseline and 1 on the mutant: the only program reaching sub.
    ("sub-off-by-one", "killed", Some("sub")),
    // (1 + 2) * 3 is 9 on the baseline and 6 on the mutant.
    ("mul-becomes-add", "killed", Some("nested")),
    // Without the mul rule, (1 + 2) * 3 is stuck at 3 * 3.
    ("no-mul", "killed", Some("nested")),
    // I2 +Int I1 equals I1 +Int I2 on every input: no program can tell.
    ("add-swaps-operands", "survived", None),
];

#[test]
fn the_runner_runs_the_mutant_in_the_chosen_order() {
    // The scheduling premise of README 5.6: under FirstKill and no coverage selection the
    // runner runs the mutant on Campaign.tests in the order given. The survivor runs on every
    // program, so its executed list is the whole order: the programs reaching the add rule
    // (add, nested, inline) in corpus order, then sub; the corpus order is add, nested, sub,
    // inline.
    let manifest = fixture("calc", "order").join("FLOW.toml");
    let (document, ok) = search(
        &manifest,
        &manifest.with_file_name("MUTATIONS.toml"),
        &["add-swaps-operands"],
    );
    assert!(ok);
    assert_eq!(
        verdicts(&document),
        expect(&[("add-swaps-operands", "survived", None, false)])
    );
    assert_eq!(
        executed(&document, "add-swaps-operands"),
        pairs(&[
            ("add", "agree"),
            ("nested", "agree"),
            ("inline", "agree"),
            ("sub", "agree"),
        ])
    );
    assert_eq!(
        calls(&document, "add-swaps-operands"),
        vec![strings(&["add", "nested", "inline"])]
    );
    // An `--only` run writes no lock.
    assert!(killers(&manifest, &document).is_empty());
}

/// Writes an inline flow fixture: the K file, a specification with `programs` (id, text), and a
/// mutation list with one edit per mutation (id, rule, find, replace).
fn inline_flow(
    name: &str,
    file: &str,
    text: &str,
    (main, syntax): (&str, &str),
    programs: &[(&str, &str)],
    mutations: &[(&str, &str, &str, &str)],
) -> PathBuf {
    let dir = scratch(name);
    fs::write(dir.join(file), text).unwrap();
    let mut flow = format!(
        "[spec]\nentry = \"{file}\"\nmain_module = \"{main}\"\nsyntax_module = \"{syntax}\"\n"
    );
    for (id, text) in programs {
        flow.push_str(&format!(
            "\n[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n"
        ));
    }
    fs::write(dir.join("FLOW.toml"), flow).unwrap();
    let mut list = String::new();
    for (id, rule, find, replace) in mutations {
        list.push_str(&format!(
            "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"a test mutation\"\n\n  [[mutation.edit]]\n  rule = \"{rule}\"\n  \
             find = \"{find}\"\n  replace = \"{replace}\"\n\n"
        ));
    }
    fs::write(dir.join("MUTATIONS.toml"), list).unwrap();
    dir
}

/// The labels of a row's typing diagnostics.
fn diagnosed(document: &Value, id: &str) -> Vec<Value> {
    mutation(document, id)["typing_diagnostics"]
        .as_array()
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
        .iter()
        .map(|diagnostic| diagnostic["label"].clone())
        .collect()
}

mod kink_tier {
    use super::*;

    /// A program whose entry states that it must be rejected before it runs (PJ-32) is never run on
    /// a mutant, whether admission meets the statement (`bad`: `+ +` does not parse) or not
    /// (`stated`: `5 + 5` parses, though the corpus says it must not; first in corpus order, so it
    /// would be the first killer of `add-becomes-sub` if it ran). Its row has the class `rejected`
    /// or `accepted` with its expectation, no record and no run; neither is a failure of the run, and
    /// every verdict, killer and call is the calc corpus's.
    #[test]
    #[ignore = "kink"]
    fn a_program_rejected_before_it_runs_is_never_run_on_a_mutant() {
        let dir = fixture("calc", "rejected");
        // The list's one survivor is a control, so the run's status is its verdicts' (0).
        flow_support::calc_control(&dir);
        let manifest = dir.join("FLOW.toml");
        let text = fs::read_to_string(&manifest).unwrap();
        let (head, programs) = text.split_once("[[program]]").unwrap();
        fs::write(
            &manifest,
            format!(
                "{head}[[program]]\nid = \"stated\"\ntext = \"5 + 5\"\nexpect = {{ rejected = \"parse\" }}\n\n\
                 [[program]]\nid = \"bad\"\ntext = \"+ +\"\nexpect = {{ rejected = \"parse\" }}\n\n\
                 [[program]]{programs}"
            ),
        )
        .unwrap();
        let (document, ok) = search(&manifest, &manifest.with_file_name("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(kink_flow::cli::run_status(&document), EXIT_YES);
        assert_eq!(
            verdicts(&document),
            expect(
                &CALC_VERDICTS
                    .iter()
                    .map(|&(id, status, killer)| (id, status, killer, false))
                    .collect::<Vec<_>>()
            )
        );
        // `sub` never reaches the add rule: agreement pruning proves it agrees with no run.
        assert_eq!(
            calls(&document, "add-swaps-operands"),
            vec![strings(&["add", "nested", "inline"])]
        );
        let row = |id: &str| {
            document["programs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["id"] == id)
                .unwrap_or_else(|| panic!("no row {id}: {document:#}"))
        };
        let (stated, bad) = (row("stated"), row("bad"));
        assert_eq!(bad["class"], "rejected", "{bad:#}");
        assert_eq!(bad["expectation"]["verdict"], "holds", "{bad:#}");
        assert!(
            bad["cause"].as_str().unwrap().starts_with("inputs/parse: "),
            "{bad:#}"
        );
        assert_eq!(stated["class"], "accepted", "{stated:#}");
        assert_eq!(
            stated["expectation"]["verdict"], "does-not-hold",
            "{stated:#}"
        );
        assert_eq!(stated["cause"], stated["expectation"]["detail"]);
        for row in [stated, bad] {
            assert_eq!(row["cached"], false, "{row:#}");
            assert!(row["wall_ms"].is_null(), "{row:#}");
        }
        // Each has the digest its inputs give (a K text is read before it is parsed), and no record
        // of either is written.
        for id in ["stated", "bad"] {
            assert!(!record_path(&manifest, &document, id).exists(), "{id}");
        }
    }

    #[test]
    #[ignore = "kink"]
    fn the_binarys_run_command() {
        let binary = env!("CARGO_BIN_EXE_kink-flow");
        let dir = fixture("register", "binary");
        let manifest = dir.join("FLOW.toml");
        let mutations = dir.join("MUTATIONS.toml");
        let cache = scratch("binary-cache");
        // The search order is fixed (store, increment and double each measure 1-3 ms on this
        // fixture: a cost order made increment the killer on a loaded host, R0c-fix-2 review
        // major 3).
        let output = Command::new(binary)
            .arg("run")
            .arg(&manifest)
            .arg(&mutations)
            .args(["--only", "put-offset", "--cache"])
            .arg(&cache)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(i32::from(EXIT_YES)));
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(document["schema"], "kink-flow-run");
        assert_eq!(
            verdicts(&document),
            expect(&[("put-offset", "killed", Some("store"), false)])
        );
        assert!(cache.join(REPORT_FILE).is_file());
        // Without `--lock` nothing is written outside the cache.
        assert!(!killers_file(&manifest).exists());
        assert!(!dir.join(CACHE_DIRECTORY).exists());

        let bad = dir.join("BAD.toml");
        fs::write(
            &bad,
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nlabel = \"x\"\n",
        )
        .unwrap();
        for (args, code) in [
            (vec!["run"], EXIT_UNASKED),
            (vec!["run", "FLOW.toml"], EXIT_UNASKED),
            (
                vec!["run", "FLOW.toml", "MUTATIONS.toml", "--only"],
                EXIT_UNASKED,
            ),
            (
                vec!["run", "FLOW.toml", "MUTATIONS.toml", "--only", "nope"],
                EXIT_UNASKED,
            ),
            (
                vec!["run", "FLOW.toml", "MUTATIONS.toml", "--frobnicate"],
                EXIT_UNASKED,
            ),
            (vec!["run", "FLOW.toml", "missing.toml"], EXIT_UNASKED),
            (vec!["run", "FLOW.toml", "BAD.toml"], EXIT_UNASKED),
        ] {
            let output = Command::new(binary)
                .args(&args)
                .current_dir(&dir)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(i32::from(code)), "{args:?}");
            if args.contains(&"BAD.toml") {
                let document: Value = serde_json::from_slice(&output.stdout).unwrap();
                assert_eq!(document["mutation_list"]["outcome"], "refused");
            }
        }
    }

    #[test]
    #[ignore = "kink"]
    fn the_register_mutations_have_the_statuses_their_programs_imply() {
        let manifest = fixture("register", "register").join("FLOW.toml");
        let (document, ok) = search(&manifest, &manifest.with_file_name("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(
            verdicts(&document),
            expect(&[
                // put(5) leaves 6 in <reg> instead of 5. The correlated get edit returns 6 - 1 =
                // 5 for every read, so a program that only compares values it reads back could
                // not tell; but the whole-term oracle sees the final <reg> cell, so the first
                // program reaching put (store) kills it.
                ("put-and-get-offset", "killed", Some("store"), false),
                // put alone: put(5) leaves 6 in <reg>.
                ("put-offset", "killed", Some("store"), false),
                // get alone: store never reads; increment's put(get + 1) stores 5 instead of 6.
                ("get-offset", "killed", Some("increment"), false),
                // Without seq, put(5); put(get + 1) is stuck at the first ';'.
                ("no-seq", "killed", Some("increment"), false),
            ])
        );
        // get-offset reaches the get rule through increment and double only; store never matches
        // it, so agreement pruning proves it agrees with no run.
        assert_eq!(
            mutation(&document, "get-offset")["witnesses"],
            json!(["increment", "double"])
        );
        assert_eq!(
            calls(&document, "get-offset"),
            vec![strings(&["increment", "double"])]
        );
        assert_eq!(
            killer_of(&manifest, &document, "put-and-get-offset").as_deref(),
            Some("store")
        );
    }

    /// Re-pin L2-1-tail (review L2-1-1, D2): the first tier of O and the row's `witnesses` are the
    /// programs whose coverage witnesses the edit. `by-zero` (`1 / 0`) matches the division rule
    /// and refutes its guard, so it reached the rule without firing it: it witnesses an edit of the
    /// `requires` (alone or with the right-hand side), never one of the right-hand side alone.
    /// `guard-dropped` survives (kink R1-UNDEF-REVERT): without the guard the rule's result
    /// `1 /Int 0` has no value, so the rule applies but gives no successor (t02 [ruling.kore] (3)),
    /// and `1 / 0` is final as the baseline's stuck one is. kink27 R1-UNDEF killed it by `by-zero`.
    #[test]
    #[ignore = "kink"]
    fn the_first_tier_is_the_programs_whose_coverage_witnesses_the_edit() {
        let dir = fixture("divide", "witness");
        let mutations = dir.join("MUTATIONS-witness.toml");
        fs::write(
            &mutations,
            r#"
[[mutation]]
id = "guard-dropped"
note = "requires"
  [[mutation.edit]]
  rule = "div"
  find = " requires I2 =/=Int 0"
  replace = ""

[[mutation]]
id = "operands-swapped"
note = "right-hand side"
  [[mutation.edit]]
  rule = "div"
  find = "I1 /Int I2"
  replace = "I2 /Int I1"

[[mutation]]
id = "both"
note = "requires and right-hand side"
  [[mutation.edit]]
  rule = "div"
  find = "I1 /Int I2 requires I2 =/=Int 0"
  replace = "I2 /Int I1 requires I1 =/=Int 0"
"#,
        )
        .unwrap();
        let (document, _) = search(&dir.join("FLOW.toml"), &mutations, &[]);
        for (id, reaching) in [
            ("guard-dropped", json!(["quotient", "by-zero"])),
            ("operands-swapped", json!(["quotient"])),
            ("both", json!(["quotient", "by-zero"])),
        ] {
            assert_eq!(mutation(&document, id)["witnesses"], reaching, "{id}");
        }
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("guard-dropped", "survived", None, false),
                ("operands-swapped", "killed", Some("quotient"), false),
                ("both", "killed", Some("quotient"), false),
            ])
        );
        // The witnesses are read from the compiled mutant, which the outcome file keeps: a warm
        // run decides every row from tier 1 with no compile and names the same witnesses.
        let (warm, _) = search(&dir.join("FLOW.toml"), &mutations, &[]);
        assert_eq!(mutation(&warm, "guard-dropped")["status"], "survived");
        assert_eq!(
            mutation(&warm, "guard-dropped")["witnesses"],
            mutation(&document, "guard-dropped")["witnesses"]
        );
        for id in ["operands-swapped", "both"] {
            let row = mutation(&warm, id);
            assert_eq!(row["status"], "killed", "{id}");
            assert_eq!(row["killer_source"], "outcome-cache", "{id}");
            assert_eq!(row["calls"], json!([]), "{id}");
            assert_eq!(
                row["witnesses"],
                mutation(&document, id)["witnesses"],
                "{id}"
            );
        }
    }

    /// On the diamonds fixture `end-guard-dropped` drops the `end` rule's guard, and the compiler
    /// lifts the literal `0` the left-hand side and the guard share, so the compiled rule's
    /// left-hand side changes with its `requires`. `by-zero` (`go(14, 0)`) matches `end` and
    /// refutes its guard: it witnesses that edit, since the edited rule takes the step the guard
    /// refused (and `by-zero` is the program that reaches it). An edit of the right-hand side alone
    /// keeps the guard, so only `equal-ends`, which applied `end`, witnesses it. `end-guard-dropped`
    /// survives (kink R1-UNDEF-REVERT): at `go(0, 0)`, after the diamonds, the edited rule's result
    /// `100 /Int 0` has no value, so the rule applies but gives no successor, and the configuration
    /// is final, the baseline's stuck one.
    /// kink27 R1-UNDEF killed it by `by-zero`.
    #[test]
    #[ignore = "kink"]
    fn an_edit_of_the_left_hand_side_is_witnessed_by_the_programs_that_matched_the_rule() {
        let dir = fixture("diamonds", "witness-lhs");
        let mutations = dir.join("MUTATIONS-witness.toml");
        fs::write(
            &mutations,
            r#"
[[mutation]]
id = "end-guard-dropped"
note = "left-hand side and requires"
  [[mutation.edit]]
  rule = "end"
  find = " requires D =/=Int 0"
  replace = ""

[[mutation]]
id = "end-result"
note = "right-hand side"
  [[mutation.edit]]
  rule = "end"
  find = "fin(100 /Int D)"
  replace = "fin(200 /Int D)"
"#,
        )
        .unwrap();
        let (document, _) = search(&dir.join("FLOW.toml"), &mutations, &[]);
        for (id, witnesses) in [
            ("end-guard-dropped", json!(["equal-ends", "by-zero"])),
            ("end-result", json!(["equal-ends"])),
        ] {
            assert_eq!(mutation(&document, id)["witnesses"], witnesses, "{id}");
        }
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("end-guard-dropped", "survived", None, false),
                ("end-result", "killed", Some("equal-ends"), false),
            ])
        );
    }

    #[test]
    #[ignore = "kink"]
    fn only_runs_the_named_mutations() {
        let manifest = fixture("register", "only").join("FLOW.toml");
        let (document, ok) = search(
            &manifest,
            &manifest.with_file_name("MUTATIONS.toml"),
            &["no-seq", "get-offset"],
        );
        assert!(ok);
        // File order, not --only order.
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("get-offset", "killed", Some("increment"), false),
                ("no-seq", "killed", Some("increment"), false),
            ])
        );
        // An `--only` run judged part of the list: the lock is not written.
        assert_eq!(
            (&document["lock"]["status"], &document["lock"]["reason"]),
            (&json!("not-written"), &json!("only"))
        );
        assert!(killers(&manifest, &document).is_empty());
    }

    /// L2-2 (decision 4; findings C-02, C-03 (a)): `TWICE` imports only `INT-SYNTAX`, so its own
    /// module's typing view lacks the `K` sequence order and types neither `twice` nor `first`;
    /// compilation types both in the main module's view and compiles. Until L2-2 kink-patch typed
    /// every edited rule in its own module, so both mutations were `invalid-mutation`
    /// (`patch-rejected`) although their mutants compile. Now compilation decides, and each mutant
    /// goes through claim removal, the compiled-effect diff and the consistency check before it
    /// runs: `second-steps` edits a rewrite rule (no claim to remove), `first-zero` edits the
    /// equation of the total function `first`, whose `total` claim the mutant loses. Both are
    /// killed by `go(1)`, whose baseline result is `done(1) ~> done(1) ~> done(1)`.
    #[test]
    #[ignore = "kink"]
    fn a_rule_typed_only_in_compilations_view_is_mutated_and_run() {
        let dir = scratch("module-view");
        fs::write(
            dir.join("modview.k"),
            "module MODVIEW-SYNTAX\n  imports INT-SYNTAX\n  syntax Pgm ::= go(Int)\nendmodule\n\n\
             module TWICE\n  imports INT-SYNTAX\n  syntax KItem ::= step(Int) | done(Int)\n  \
             syntax K ::= first(Int) [function, total]\n  \
             rule [twice]: step(X) => done(X) ~> done(X)\n  rule [first]: first(X) => done(X)\n\
             endmodule\n\n\
             module MODVIEW\n  imports MODVIEW-SYNTAX\n  imports TWICE\n  imports INT\n  \
             configuration <k> $PGM:Pgm </k>\n  rule [go]: go(X) => step(X) ~> first(X)\nendmodule\n",
        )
        .unwrap();
        fs::write(
            dir.join("FLOW.toml"),
            "[spec]\nentry = \"modview.k\"\nmain_module = \"MODVIEW\"\nsyntax_module = \"MODVIEW-SYNTAX\"\n\n\
             [[program]]\nid = \"one\"\ntext = \"go(1)\"\n",
        )
        .unwrap();
        fs::write(
            dir.join("MUTATIONS.toml"),
            "[[mutation]]\nid = \"second-steps\"\nmisunderstanding = \"a test mutation\"\n\n  [[mutation.edit]]\n  rule = \"twice\"\n  \
             find = \"~> done(X)\"\n  replace = \"~> step(X)\"\n\n\
             [[mutation]]\nid = \"first-zero\"\nmisunderstanding = \"a test mutation\"\n\n  [[mutation.edit]]\n  rule = \"first\"\n  \
             find = \"done(X)\"\n  replace = \"done(0)\"\n",
        )
        .unwrap();
        let (document, ok) = search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("second-steps", "killed", Some("one"), false),
                ("first-zero", "killed", Some("one"), false),
            ]),
            "{document:#}"
        );
        for id in ["second-steps", "first-zero"] {
            assert_eq!(
                mutation(&document, id)["inconsistent_pairs"],
                json!([]),
                "{id}"
            );
            assert_eq!(
                mutation(&document, id)["removed_claims"]["unsupported"],
                json!([]),
                "{id}"
            );
        }
        assert_eq!(
            mutation(&document, "second-steps")["removed_claims"]["removed"],
            json!([])
        );
        let removed = mutation(&document, "first-zero")["removed_claims"]["removed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|claim| (claim["label"].clone(), claim["key"].clone()))
            .collect::<Vec<_>>();
        assert_eq!(removed, [(Value::Null, json!("total"))], "{document:#}");
    }

    /// Re-pin L2-2-fix-1 (review L2-2-review-1, minor 1; probe synout3): the syntax module, which the
    /// main module does not import, is loaded with its rules, outside the main module's import
    /// closure. Compilation never emits them, so an edit of one compiles equal to the baseline and is
    /// `equivalent` (`equivalent-compilation`), with no typing diagnostic (compilation's view says
    /// nothing outside the closure) and no withdrawn claim. An edit that does not parse is `edited-load-failed`. The main
    /// module's rule is a control.
    #[test]
    #[ignore = "kink"]
    fn a_syntax_module_rule_outside_the_main_closure_is_an_equivalent_mutation() {
        let dir = inline_flow(
            "typing-syntax-outside",
            "synout3.k",
            "module SYN3-CFG\n  imports INT\n  syntax Pgm ::= go(Int) [symbol(go)]\n  \
             syntax KItem ::= aux(Int) [symbol(aux)] | done(Int) [symbol(done)]\n  \
             syntax Int ::= sf(Int) [function, total, symbol(sf)]\n  \
             configuration <k> $PGM:Pgm </k>\n  rule [sfr]: sf(X) => X +Int 10\nendmodule\n\n\
             module SYN3-SYNTAX\n  imports SYN3-CFG\n  \
             rule [srule]: <k> aux(X) => done(X +Int 100) ... </k>\n  rule [sfr2]: sf(0) => 5\n\
             endmodule\n\nmodule SYN3\n  imports SYN3-CFG\n  rule [go]: go(X) => aux(sf(X))\n  \
             rule [mrule]: aux(X) => done(X +Int 1) [owise]\nendmodule\n",
            ("SYN3", "SYN3-SYNTAX"),
            &[("one", "go(1)"), ("zero", "go(0)")],
            &[
                ("srule-edit", "srule", "X +Int 100", "X +Int 200"),
                ("sfr2-edit", "sfr2", "=> 5", "=> 6"),
                ("srule-ill", "srule", "done(X +Int 100)", "done(true)"),
                ("mrule-edit", "mrule", "X +Int 1", "X +Int 2"),
            ],
        );
        let (document, ok) = search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("srule-edit", "equivalent", None, false),
                ("sfr2-edit", "equivalent", None, false),
                ("srule-ill", "invalid-mutation", None, false),
                ("mrule-edit", "killed", Some("one"), false),
            ]),
            "{document:#}"
        );
        // An equivalent mutant is the specification's theory, so it withdraws no claim, though
        // `sfr2-edit` edits an equation of the `total` function `sf`.
        for id in ["srule-edit", "sfr2-edit"] {
            let row = mutation(&document, id);
            assert_eq!(row["reason"], "equivalent-compilation", "{id}");
            assert_eq!(row["typing_diagnostics"], json!([]), "{id}");
            assert_eq!(
                row["removed_claims"],
                json!({"removed": [], "unsupported": []}),
                "{id}: {row:#}"
            );
        }
        assert_eq!(
            mutation(&document, "srule-ill")["reason"],
            "edited-load-failed"
        );
    }

    #[test]
    #[ignore = "kink"]
    fn programs_that_cannot_kill_are_never_run() {
        // A refused program fails the command but not the search; a timeout program is never
        // given to the runner.
        let manifest = fixture("calc", "refused").join("FLOW-bad-program.toml");
        let (document, ok) = search(
            &manifest,
            &manifest.with_file_name("MUTATIONS.toml"),
            &["add-becomes-sub"],
        );
        assert!(!ok);
        assert_eq!(
            verdicts(&document),
            expect(&[("add-becomes-sub", "killed", Some("add"), false)])
        );
        // `sub` never reaches the add rule: agreement pruning proves it agrees with no run.
        assert_eq!(calls(&document, "add-becomes-sub"), vec![strings(&["add"])]);

        let manifest = fixture("loop", "no-comparable").join("FLOW-timeout.toml");
        let text = fs::read_to_string(&manifest).unwrap().replace(
            "[[program]]\nid = \"countdown\"\nfile = \"programs/countdown.loop\"\n",
            "",
        );
        fs::write(&manifest, text).unwrap();
        let (document, ok) = search(&manifest, &manifest.with_file_name("MUTATIONS.toml"), &[]);
        assert!(!ok);
        assert_eq!(document["programs"][0]["class"], "timeout");
        assert_eq!(
            verdicts(&document),
            expect(&[("countdown-escapes", "error", None, false)])
        );
        assert_eq!(
            mutation(&document, "countdown-escapes")["reason"],
            json!("no-comparable-program")
        );
        // O is empty, so no program of it witnesses the edit, whatever the edit: `witnesses` is
        // exactly empty, not unknown.
        assert_eq!(
            mutation(&document, "countdown-escapes")["witnesses"],
            json!([])
        );
        assert_eq!(
            mutation(&document, "countdown-escapes")["witnesses_global"],
            Value::Null
        );
        assert_eq!(
            calls(&document, "countdown-escapes"),
            Vec::<Vec<String>>::new()
        );
    }

    /// Re-pin L2-2-fix-1 (review L2-2-review-1, minor 4; probe cellc): C-03 case (c), a local
    /// function whose equation has a variable in the body of a cell with children
    /// (`SentenceTypingError::CellCompletion`, k-rust's stated exception), run to a verdict. Both
    /// mutations were `patch-rejected` at 1ee9955; each compiles, removes no claim, passes the
    /// consistency check and is killed by `go` (final `barK(..)` against `fooK(..)`, and a stuck `go`
    /// against `fooK(..)`), with the CellCompletion message as its typing diagnostic.
    #[test]
    #[ignore = "kink"]
    fn a_cell_completion_shape_is_mutated_and_run_to_a_verdict() {
        let dir = inline_flow(
            "typing-cellc",
            "cellc.k",
            "module CELLC-SYNTAX\n  syntax KItem ::= \"go\" [symbol(go)]\nendmodule\n\n\
             module CELLC\n  imports CELLC-SYNTAX\n  imports INT\n  imports BOOL\n  \
             configuration <t>\n    <k> $PGM:K </k>\n    <accounts> <account multiplicity=\"*\" \
             type=\"Map\"> <id> 0 </id> <bal> 0 </bal> </account> </accounts>\n  </t>\n  \
             syntax KItem ::= \"stop\" | box(AccountsCell) | fooK(K) | barK(K)\n  \
             rule [completed]: <k> go => #fun(box(<accounts> B </accounts>) => fooK(B))\
             (box(<accounts> A </accounts>)) ... </k> <accounts> A </accounts>\n  \
             rule [plain]: <k> stop => .K ... </k>\nendmodule\n",
            ("CELLC", "CELLC-SYNTAX"),
            &[("go", "go")],
            &[
                ("lambda-body", "completed", "=> fooK(B)", "=> barK(B)"),
                (
                    "outer-requires",
                    "completed",
                    "</k> <accounts> A </accounts>",
                    "</k> <accounts> A </accounts> requires false",
                ),
            ],
        );
        let (document, ok) = search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("lambda-body", "killed", Some("go"), false),
                ("outer-requires", "killed", Some("go"), false),
            ]),
            "{document:#}"
        );
        for id in ["lambda-body", "outer-requires"] {
            assert_eq!(diagnosed(&document, id), [json!("CELLC.completed")], "{id}");
            let row = mutation(&document, id);
            assert!(
                row["typing_diagnostics"][0]["message"]
                    .as_str()
                    .unwrap()
                    .contains("local function"),
                "{id}: {row:#}"
            );
            assert_eq!(row["inconsistent_pairs"], json!([]), "{id}");
            assert_eq!(
                row["removed_claims"],
                json!({"removed": [], "unsupported": []}),
                "{id}"
            );
        }
    }

    #[test]
    #[ignore = "kink"]
    fn every_status_and_an_invalid_mutation_that_does_not_stop_the_others() {
        let manifest = fixture("calc", "statuses").join("FLOW.toml");
        let mutations = manifest.with_file_name("MUTATIONS-statuses.toml");
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{document:#}");
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("no-such-rule", "invalid-mutation", None, false),
                ("add-becomes-sub", "killed", Some("add"), false),
                ("add-commutes", "survived", None, false),
                ("add-in-a-group", "equivalent", None, false),
                ("add-unbound", "not-admitted", None, false),
                ("add-ill-sorted", "invalid-mutation", None, false),
            ])
        );
        let reason = |id: &str| mutation(&document, id)["reason"].clone();
        assert_eq!(reason("no-such-rule"), json!("unknown-label"));
        assert_eq!(reason("add-ill-sorted"), json!("edited-load-failed"));
        assert_eq!(reason("add-in-a-group"), json!("equivalent-compilation"));
        assert_eq!(reason("add-unbound"), json!("rejected"));
        // A mutation that does not resolve is never compiled or run.
        for id in ["no-such-rule", "add-ill-sorted"] {
            assert_eq!(mutation(&document, id)["calls"], json!([]), "{id}");
            assert_eq!(mutation(&document, id)["digest"], Value::Null, "{id}");
        }
        // Equivalent and Invalid are mutant-scope statuses: the mutant runs on no program.
        for id in ["add-in-a-group", "add-unbound"] {
            assert_eq!(executed(&document, id), Vec::new(), "{id}");
            assert_eq!(calls(&document, id).len(), 1, "{id}");
        }
        assert_eq!(
            killers(&manifest, &document),
            vec![("add-becomes-sub".to_owned(), "add".to_owned())]
        );
        assert_eq!(
            document["counts"],
            json!({"killed": 1, "survived": 1, "equivalent": 1, "unkillable": 0, "not-admitted": 1,
                   "timeout": 0, "unknown": 0, "error": 0, "invalid-mutation": 2})
        );
    }

    /// Re-pin R0c-fix-3 deliverable 1 (`testdata/flow/overlap`): a mutation that makes two equations
    /// of one function apply to one input with different values is `invalid`, runs no program and
    /// writes no outcome record, and its row names the pair. Its reason is `consistency-open`, not
    /// `inconsistent-mutant`: the guards `I >=Int -5` and `I <Int 0` both hold at -1, where the
    /// values are 1 and -1, but k-rust's check neither refutes their conjunction nor shows it to
    /// hold on every instance, so it reports the pair as `ConditionOpen`, not shown to differ
    /// (`differs: false`; kink-native `consistency`,
    /// `a_widened_guard_whose_overlap_the_check_leaves_open_is_not_shown_to_differ`); a
    /// rewrite-rule edit changes no equation and runs (killed by `minus-one`: `0` against
    /// `-1`). A second cold run of the same list gives the same rows: the refusal is a function of
    /// the mutant, and no record of the refused mutation exists for tier 1 to read.
    #[test]
    #[ignore = "kink"]
    fn an_inconsistent_mutation_is_invalid_and_names_its_pair() {
        let dir = fixture("overlap", "inconsistent");
        let (document, ok) = search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]);
        assert!(ok, "{document:#}");
        // Re-pin L2-2-fix-1: version 6 adds each row's `typing_diagnostics`; packet CACHE-ID:
        // version 7 adds the document's `kink` identity; packet CACHE-ID-fix-1: version 8 adds its
        // `kink_build`; re-pin adoption A-1: version 9 adds `specification_diagnostics` and
        // `smt_unknowns`; fz26 KINK-BASELINE-FINDINGS: version 10 adds `data`, a row's
        // `findings` and `unable_to_kill`; kink27 R5-WEAKENING: version 11 adds the status
        // `unkillable` and a row's `weakening`; CF-16: version 12 adds `difference` and `ends`;
        // CF-02: version 13 adds `spec.exclusion`; version 14 adds `result`, the compared cells;
        // CF-03: version 15 adds `short_circuit_readings`, the step that excluded a run; CF-23:
        // version 16 adds `schedule`, `matrix` and a row's `killed_by`; version 17 reads a row's
        // `reaching` from the compiled mutant; CF-40c2: version 18 names it `witnesses` and the
        // status `invalid` `not-admitted`; version 19 witnesses a rewrite rule edit that is not
        // confined to its right-hand side or ensures by `matched`; CF-21-U3: version 20 adds
        // `stop`; CF-24f: version 21 names each `difference`'s format; version 22 adds named
        // cases and a case's `expectation`; CF-33: version 23 adds `decider_smt_unknowns`; CF-33d: version 24 caches an unknown with its cause;
        // U8 stage 4b: version 25 names cells inside `?` and `*` cells in `result`.
        // Version 26 reads a left-hand side's aliases and adds `witnesses_global`; version 27 names
        // an open application of a stuck end and adds the reason `open-application`; version 32
        // names the Z3 build and a compared lock's `header_changes`.
        // Under the Z3 profile the document names the Z3 build its verdicts were decided on,
        // k-rust's; the portable document has no such member.
        let z3 = k_rust::backend::z3_build().filter(|_| cfg!(feature = "z3"));
        assert_eq!(
            document.get("z3"),
            z3.map(
                |build| json!({"version": build.version, "library_sha256": build.library_sha256})
            )
            .as_ref()
        );
        // GUIDE-USABILITY 5 (KINK-R4 fix round): every kink-flow document names k-rust's build
        // identity, not the version alone.
        assert_eq!(document["k_rust_revision"], k_rust::build_identity());
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("pos-widened", "not-admitted", None, false),
                ("sgn-plus-one", "killed", Some("minus-one"), false),
            ])
        );
        let refused = mutation(&document, "pos-widened");
        assert_eq!(refused["reason"], "consistency-open");
        assert_eq!(
            refused["calls"],
            json!([{"programs": ["minus-one"], "status": "not-admitted"}])
        );
        assert_eq!(refused["executed"], json!([]));
        let pairs = refused["inconsistent_pairs"].as_array().unwrap();
        assert_eq!(pairs.len(), 1, "{pairs:?}");
        let mut names = [
            pairs[0]["first"].as_str().unwrap(),
            pairs[0]["second"].as_str().unwrap(),
        ];
        names.sort_unstable();
        assert_eq!(names, ["OVERLAP.neg", "OVERLAP.pos"]);
        assert_eq!(pairs[0]["differs"], false, "{pairs:?}");
        assert!(
            refused["action"]
                .as_str()
                .unwrap()
                .contains("inconsistent_pairs")
        );
        // kink27 R5-WEAKENING fix round 1: a narrowing is unkillable only under the rank
        // condition, which the action states.
        assert!(
            refused["action"]
                .as_str()
                .unwrap()
                .contains("no equation of that function ranks after it (priority, owise)")
        );
        assert_eq!(
            mutation(&document, "sgn-plus-one")["inconsistent_pairs"],
            json!([])
        );
        assert_eq!(document["outcome_cache"]["records_written"], 1);

        let (again, ok) = search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]);
        assert!(ok);
        assert_eq!(verdicts(&again)[0], verdicts(&document)[0]);
        assert_eq!(
            mutation(&again, "pos-widened")["inconsistent_pairs"],
            refused["inconsistent_pairs"]
        );
    }

    /// A `pending` marker on the overlap fixture (`testdata/flow/overlap`), whose widened mutant
    /// is `not-admitted`, `consistency-open`: on that row the marker holds, and the run, whose
    /// other mutation is killed, exits 0 in place of 3, listing the row and its ticket under
    /// `pending`. On the killed row the marker has lapsed: exit 1. In both, the rows' statuses,
    /// reasons and killers, and the lock, are those of the run without markers, which exits 3.
    #[test]
    #[ignore = "kink"]
    fn a_pending_marker_accounts_for_the_open_mutant_and_lapses_on_a_kill() {
        let list = |pos: &str, sgn: &str| {
            format!(
                "[[mutation]]\nid = \"pos-widened\"\nnote = \"pos also applies to -5 .. -1\"\n{pos}\n\
                 \n  [[mutation.edit]]\n  rule = \"pos\"\n  find = \"I >=Int 0\"\n  replace = \"I >=Int -5\"\n\n\
                 [[mutation]]\nid = \"sgn-plus-one\"\nnote = \"the rewrite rule adds one\"\n{sgn}\n\
                 \n  [[mutation.edit]]\n  rule = \"sgn\"\n  find = \"=> sign(I)\"\n  replace = \"=> sign(I) +Int 1\"\n"
            )
        };
        let marker = "pending = { ticket = \"krust-confluence-complement-as-written\", reason = \
                      \"the check does not refute C against notBool C\" }";
        let run_list = |test: &str, text: String| {
            let dir = fixture("overlap", test);
            fs::write(dir.join("MUTATIONS.toml"), text).unwrap();
            let manifest = dir.join("FLOW.toml");
            let (document, _) = search(&manifest, &dir.join("MUTATIONS.toml"), &[]);
            let lock = fs::read_to_string(killers_file(&manifest)).unwrap();
            (document, lock)
        };
        let (plain, plain_lock) = run_list("pending-none", list("", ""));
        assert_eq!(
            kink_flow::cli::run_status(&plain),
            kink_flow::cli::EXIT_UNANSWERED
        );
        assert_eq!(plain.get("pending"), None);

        let (held, held_lock) = run_list("pending-held", list(marker, ""));
        assert_eq!(verdicts(&held), verdicts(&plain));
        assert_eq!(mutation(&held, "pos-widened")["reason"], "consistency-open");
        assert_eq!(kink_flow::cli::run_status(&held), EXIT_YES, "{held:#}");
        assert_eq!(
            held["pending"],
            json!({"count": 1, "lapsed": [],
                   "rows": [{"id": "pos-widened", "ticket": "krust-confluence-complement-as-written"}]})
        );
        assert_eq!(
            mutation(&held, "pos-widened")["expectation"]["verdict"],
            "pending"
        );
        assert_eq!(held["counts"], plain["counts"]);
        assert_eq!(held_lock, plain_lock);

        let (lapsed, lapsed_lock) = run_list("pending-lapsed", list("", marker));
        assert_eq!(verdicts(&lapsed), verdicts(&plain));
        assert_eq!(kink_flow::cli::run_status(&lapsed), kink_flow::cli::EXIT_NO);
        assert_eq!(
            mutation(&lapsed, "sgn-plus-one")["expectation"]["pending"]["outcome"],
            "lapsed"
        );
        assert_eq!(lapsed_lock, plain_lock);
    }

    /// Re-pin L2-2-fix-1 (review L2-2-review-1, major defect; probes lub, lubbase and lubmain): no
    /// typing error makes a mutation `patch-rejected`. k-rust's typing view gives a `Sort` error (no
    /// unique least upper bound of `A` and `B`, since the main module adds a second common supersort
    /// `D`) on a rule `a(X) => b(X)` that compilation accepts. Each mutation compiles, goes through
    /// claim removal (nothing to remove: rewrite rules only), the compiled-effect diff and the
    /// consistency check, and runs, and `go(1)` kills it with a final configuration of another
    /// constructor; the error is the row's `typing_diagnostics`.
    /// - `lub-a-to-b` (imported module `LUBB`, edit `a2(X)` -> `b(X)`): killed at 1ee9955,
    ///   patch-rejected at L2-2, killed again.
    /// - `lubbase-b-arg` (imported module, baseline rule `a(X) => b(X)`, edit to `b(0)`): the same;
    ///   its control `a(X) => a2(X)` types.
    /// - `lubmain-a-to-b` (main module, edit `a2(X)` -> `b(X)`): patch-rejected at 1ee9955 and L2-2,
    ///   since both views refuse it; now compiled, run and killed.
    ///
    /// The controls have no diagnostic and are killed.
    #[test]
    #[ignore = "kink"]
    fn a_typing_error_compilation_accepts_is_a_diagnostic_and_the_mutant_runs() {
        let imported = |module: &str, rule: &str| {
            format!(
                "module {module}-SYNTAX\n  imports INT-SYNTAX\n  syntax Pgm ::= go(Int) [symbol(go)]\n\
                 endmodule\n\nmodule {module}B\n  imports INT-SYNTAX\n  \
                 syntax A ::= a(Int) [symbol(a)] | a2(Int) [symbol(a2)]\n  \
                 syntax B ::= b(Int) [symbol(b)]\n  syntax C ::= A | B\n  rule [ab]: {rule}\n\
                 endmodule\n\nmodule {module}\n  imports {module}-SYNTAX\n  imports {module}B\n  \
                 imports INT\n  syntax D ::= A | B\n  configuration <k> $PGM:Pgm </k>\n  \
                 rule [go]: go(X) => a(X)\nendmodule\n"
            )
        };
        let main = "module LUBM-SYNTAX\n  imports INT-SYNTAX\n  syntax Pgm ::= go(Int) [symbol(go)]\n\
                    endmodule\n\nmodule LUBM\n  imports LUBM-SYNTAX\n  imports INT\n  \
                    syntax A ::= a(Int) [symbol(a)] | a2(Int) [symbol(a2)]\n  \
                    syntax B ::= b(Int) [symbol(b)]\n  syntax C ::= A | B\n  syntax D ::= A | B\n  \
                    configuration <k> $PGM:Pgm </k>\n  rule [go]: go(X) => a(X)\n  \
                    rule [ab]: a(X) => a2(X)\nendmodule\n";
        // The last column names the rule whose typing error the row carried at 501f18b9 (re-pin
        // probe P-1: none now).
        for (name, text, modules, mutations, _label) in [
            (
                "lub",
                imported("LUB", "a(X) => a2(X)"),
                ("LUB", "LUB-SYNTAX"),
                [("a-to-b", "a2(X)", "b(X)"), ("control", "a2(X)", "a2(0)")],
                "LUBB.ab",
            ),
            (
                "lubbase",
                imported("LUBBASE", "a(X) => b(X)"),
                ("LUBBASE", "LUBBASE-SYNTAX"),
                [
                    ("b-arg", "b(X)", "b(0)"),
                    ("control", "=> b(X)", "=> a2(X)"),
                ],
                "LUBBASEB.ab",
            ),
            (
                "lubmain",
                main.to_owned(),
                ("LUBM", "LUBM-SYNTAX"),
                [("a-to-b", "a2(X)", "b(X)"), ("control", "a2(X)", "a2(0)")],
                "LUBM.ab",
            ),
        ] {
            let file = format!("{name}.k");
            let rows = mutations.map(|(id, find, replace)| (id, "ab", find, replace));
            let dir = inline_flow(
                &format!("typing-{name}"),
                &file,
                &text,
                modules,
                &[("one", "go(1)")],
                &rows,
            );
            let (document, ok) = search(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"), &[]);
            assert!(ok, "{name}: {document:#}");
            let [(edited, ..), (control, ..)] = mutations;
            assert_eq!(
                verdicts(&document),
                expect(&[
                    (edited, "killed", Some("one"), false),
                    (control, "killed", Some("one"), false),
                ]),
                "{name}: {document:#}"
            );
            // Re-pin probe P-1 (k-rust 58720d2e5; KINK-21/1, head e7b166360, merge 79fa4c823): the
            // typing view now types a rule that
            // compilation wraps in the computation cell at `K`, as compilation does, so `a(X) => b(X)`
            // asks no least upper bound of `A` and `B` and has no typing error in any of the three
            // shapes. The verdicts above are unchanged; only the row's diagnostic is gone.
            assert_eq!(diagnosed(&document, edited), [] as [Value; 0], "{name}");
            assert_eq!(
                mutation(&document, edited)["typing_diagnostics"],
                json!([]),
                "{name}"
            );
            assert_eq!(diagnosed(&document, control), [] as [Value; 0], "{name}");
            for id in [edited, control] {
                let row = mutation(&document, id);
                assert_eq!(row["inconsistent_pairs"], json!([]), "{name} {id}");
                assert_eq!(
                    row["removed_claims"],
                    json!({"removed": [], "unsupported": []}),
                    "{name} {id}"
                );
            }
        }
    }

    #[test]
    #[ignore = "kink"]
    fn a_killed_mutation_caches_its_killer_and_a_second_run_runs_only_that_program() {
        // The cold run, shared with the other tests of this binary (`flow_support::after_cold`).
        let dir = scratch("warm").join("calc");
        let first = flow_support::after_cold("calc", "FLOW.toml", "MUTATIONS.toml", &dir);
        let manifest = dir.join("FLOW.toml");
        let mutations = manifest.with_file_name("MUTATIONS.toml");
        // The lock the cold run writes.
        fs::write(killers_file(&manifest), lock_text(&first).unwrap()).unwrap();
        assert_eq!(
            verdicts(&first),
            CALC_VERDICTS
                .iter()
                .map(|(id, status, killer)| (
                    (*id).to_owned(),
                    (*status).to_owned(),
                    killer.map(str::to_owned),
                    false
                ))
                .collect::<Vec<_>>()
        );
        // Cold cache: one call over every comparable program, those reaching the edited rule
        // first; under FirstKill the mutant stops at its first kill.
        // `sub` never reaches the add rule: agreement pruning proves it agrees with no run.
        assert_eq!(
            calls(&first, "add-becomes-sub"),
            vec![strings(&["add", "nested", "inline"])]
        );
        assert_eq!(
            executed(&first, "add-becomes-sub"),
            pairs(&[("add", "distinguish")])
        );
        assert_eq!(
            mutation(&first, "add-becomes-sub")["witnesses"],
            json!(["add", "nested", "inline"])
        );
        // The lock records exactly the killed mutations, each with its killer; the survivor has
        // none.
        let mut entries = killers(&manifest, &first);
        entries.sort();
        assert_eq!(
            entries,
            vec![
                ("add-becomes-sub".to_owned(), "add".to_owned()),
                ("mul-becomes-add".to_owned(), "nested".to_owned()),
                ("no-mul".to_owned(), "nested".to_owned()),
                ("sub-off-by-one".to_owned(), "sub".to_owned()),
            ]
        );
        assert_eq!(killer_of(&manifest, &first, "add-swaps-operands"), None);
        // The report file is the document.
        let report: Value = serde_json::from_str(
            &fs::read_to_string(cache_of(&manifest).join(REPORT_FILE)).unwrap(),
        )
        .unwrap();
        assert_eq!(report, first);
        assert_eq!(
            first["counts"],
            json!({"killed": 4, "survived": 1, "equivalent": 0, "unkillable": 0, "not-admitted": 0,
                   "timeout": 0, "unknown": 0, "error": 0, "invalid-mutation": 0})
        );

        // Warm cache: a killed mutation costs one campaign call over its recorded killer, whose
        // baseline and mutant run once each; the survivor is scanned again. (Tier 1 is deleted:
        // with it, a killed mutation and the survivor cost no call at all; tests/all/outcomes.rs.)
        forget_outcomes(&manifest);
        let (second, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{second:#}");
        assert_eq!(
            verdicts(&second),
            CALC_VERDICTS
                .iter()
                .map(|(id, status, killer)| (
                    (*id).to_owned(),
                    (*status).to_owned(),
                    killer.map(str::to_owned),
                    false
                ))
                .collect::<Vec<_>>()
        );
        for (id, _, killer) in CALC_VERDICTS {
            if let Some(killer) = killer {
                assert_eq!(calls(&second, id), vec![strings(&[killer])], "{id}");
                assert_eq!(
                    executed(&second, id),
                    pairs(&[(killer, "distinguish")]),
                    "{id}"
                );
            }
        }
        // `sub` never reaches the add rule: agreement pruning proves it agrees with no run.
        assert_eq!(
            calls(&second, "add-swaps-operands"),
            vec![strings(&["add", "nested", "inline"])]
        );
        for (id, _, killer) in CALC_VERDICTS {
            if killer.is_some() {
                assert_eq!(mutation(&second, id)["killer_source"], "record", "{id}");
            }
        }
        assert_eq!(second["lock"]["status"], "unchanged");
        assert_eq!(killers(&manifest, &second), killers(&manifest, &first));
    }

    #[test]
    #[ignore = "kink"]
    fn a_timeout_is_never_cached_and_a_later_clean_kill_is() {
        let manifest = fixture("loop", "timeout").join("FLOW-search.toml");
        let mutations = manifest.with_file_name("MUTATIONS.toml");
        // countdown(3) never ends on the mutant (3 steps to 3); twice(4) does not reach the
        // countdown rule and agrees. The status is the runner's Timeout, and nothing is cached.
        let (first, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{first:#}");
        assert_eq!(
            verdicts(&first),
            expect(&[("countdown-escapes", "timeout", None, false)])
        );
        assert_eq!(
            executed(&first, "countdown-escapes"),
            pairs(&[("countdown", "timeout"), ("twice", "agree")])
        );
        assert!(killers(&manifest, &first).is_empty());

        // A hand-made record naming the program that times out: its call is a timeout, so the
        // canonical call decides, and the rewritten lock records no killer. Its status stays
        // Timeout: a stale record never turns the verdict into the status of the other programs
        // alone.
        set_killer(&manifest, "countdown-escapes", "countdown");
        forget_outcomes(&manifest);
        let (stale, ok) = search(&manifest, &mutations, &[]);
        assert!(ok);
        assert_eq!(
            verdicts(&stale),
            expect(&[("countdown-escapes", "timeout", None, false)])
        );
        // `countdown` was already executed live in Tier 2 (timed out), and `twice` never reaches
        // the edited rule (pruned), so no duplicate canonical call runs and Step 5 preserves the
        // Tier 2 timeout.
        assert_eq!(
            calls(&stale, "countdown-escapes"),
            vec![strings(&["countdown"])]
        );
        assert!(killers(&manifest, &stale).is_empty());

        // countdown-one reaches countdown(1) through a chain of `unused` steps, which the
        // mutation leaves alone, so its baseline takes more polls than countdown(3)'s and the
        // search, ranking by the baseline's polls, runs it after the program that times out.
        // countdown(1) ends at countdown(-1) on the mutant and at 0 on the baseline, and
        // FirstKill folds the clean kill above the timeout: Killed, with countdown-one cached.
        let chain = (0..24).fold("1".to_owned(), |inner, _| format!("unused({inner})"));
        append(
            &manifest,
            &format!("\n[[program]]\nid = \"countdown-one\"\ntext = \"countdown({chain})\"\n"),
        );
        forget_outcomes(&manifest);
        let (second, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{second:#}");
        assert_eq!(
            verdicts(&second),
            expect(&[("countdown-escapes", "killed", Some("countdown-one"), false)])
        );
        assert_eq!(
            executed(&second, "countdown-escapes"),
            pairs(&[("countdown", "timeout"), ("countdown-one", "distinguish")])
        );
        assert_eq!(
            killer_of(&manifest, &second, "countdown-escapes").as_deref(),
            Some("countdown-one")
        );
        forget_outcomes(&manifest);
        let (third, ok) = search(&manifest, &mutations, &[]);
        assert!(ok);
        assert_eq!(
            verdicts(&third),
            expect(&[("countdown-escapes", "killed", Some("countdown-one"), false)])
        );
        assert_eq!(
            mutation(&third, "countdown-escapes")["killer_source"],
            "record"
        );
        assert_eq!(
            calls(&third, "countdown-escapes"),
            vec![strings(&["countdown-one"])]
        );

        // A recorded killer that times out is not replaced: its run says nothing on this host, so
        // the canonical call decides the verdict (another program kills) and the lock keeps the
        // recorded killer, unverified (README, "What decides a verdict").
        set_killer(&manifest, "countdown-escapes", "countdown");
        forget_outcomes(&manifest);
        let (fourth, ok) = search(&manifest, &mutations, &[]);
        assert!(ok);
        assert_eq!(
            verdicts(&fourth),
            expect(&[("countdown-escapes", "killed", Some("countdown-one"), false)])
        );
        assert_eq!(
            calls(&fourth, "countdown-escapes"),
            vec![strings(&["countdown"]), strings(&["countdown-one"])]
        );
        assert_eq!(
            mutation(&fourth, "countdown-escapes")["killer_change"],
            "clock-stopped"
        );
        assert_eq!(
            killer_of(&manifest, &fourth, "countdown-escapes").as_deref(),
            Some("countdown")
        );
        assert_eq!(fourth["lock"]["kept"].as_array().map(Vec::len), Some(1));
    }

    #[test]
    #[ignore = "kink"]
    fn a_baseline_mismatch_stops_the_run_without_a_verdict() {
        // Cold killer cache: the first call over every comparable program finds that add's
        // baseline run no longer has its cached run digest.
        let manifest = fixture("calc", "mismatch-cold").join("FLOW.toml");
        let mutations = manifest.with_file_name("MUTATIONS.toml");
        let (filled, status) = coverage(&manifest, &CoverageOptions::default());
        assert_eq!(status, EXIT_YES);
        let filled = json!({"spec": filled["spec"], "programs": filled["programs"]});
        corrupt_run_digest(&manifest, &filled, "add");
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(!ok);
        assert_eq!(
            verdicts(&document),
            expect(&[("add-becomes-sub", "error", None, false)])
        );
        assert_eq!(
            mutation(&document, "add-becomes-sub")["reason"],
            json!("baseline-mismatch:add")
        );
        assert_eq!(
            document["stopped"],
            json!({"mutation": "add-becomes-sub", "reason": "baseline-mismatch:add"})
        );
        // A run a corpus error stopped judged part of the list: it writes no lock.
        assert_eq!(document["lock"]["reason"], "stopped");
        assert!(!killers_file(&manifest).exists());

        // A warm lock: the one-program call over a recorded killer checks its baseline too.
        // The mutations before it keep their verdicts; the lock is not touched.
        let manifest = fixture("calc", "mismatch-warm").join("FLOW.toml");
        let (warm, ok) = search(&manifest, &mutations, &[]);
        assert!(ok);
        let before = killers(&manifest, &warm);
        corrupt_run_digest(&manifest, &warm, "nested");
        forget_outcomes(&manifest);
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(!ok);
        assert_eq!(
            verdicts(&document),
            expect(&[
                ("add-becomes-sub", "killed", Some("add"), false),
                ("sub-off-by-one", "killed", Some("sub"), false),
                ("mul-becomes-add", "error", None, false),
            ])
        );
        assert_eq!(
            mutation(&document, "mul-becomes-add")["reason"],
            json!("baseline-mismatch:nested")
        );
        assert_eq!(
            calls(&document, "mul-becomes-add"),
            vec![strings(&["nested"])]
        );
        assert_eq!(killers(&manifest, &document), before);
        let report: Value = serde_json::from_str(
            &fs::read_to_string(cache_of(&manifest).join(REPORT_FILE)).unwrap(),
        )
        .unwrap();
        assert_eq!(report, document);
    }

    #[test]
    #[ignore = "kink"]
    fn a_wrong_or_stale_recorded_killer_changes_cost_but_never_the_verdict() {
        let manifest = fixture("calc", "stale").join("FLOW.toml");
        let mutations = manifest.with_file_name("MUTATIONS.toml");
        let (first, _) = search(&manifest, &mutations, &[]);
        assert_eq!(
            killer_of(&manifest, &first, "add-becomes-sub").as_deref(),
            Some("add")
        );

        // A record naming a comparable program that does not kill: one call over it alone, then
        // the canonical call decides, and the rewritten lock records the new killer.
        set_killer(&manifest, "add-becomes-sub", "sub");
        // A record for the survivor naming a program that does not kill it.
        set_killer(&manifest, "add-swaps-operands", "add");
        forget_outcomes(&manifest);
        let (second, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{second:#}");
        assert_eq!(
            verdicts(&second)
                .into_iter()
                .filter(|(id, ..)| id == "add-becomes-sub" || id == "add-swaps-operands")
                .collect::<Vec<_>>(),
            expect(&[
                ("add-becomes-sub", "killed", Some("add"), false),
                ("add-swaps-operands", "survived", None, false),
            ])
        );
        // The stale recorded killer `sub` never reaches the add rule: agreement pruning proves it
        // agrees with no run, so only the canonical call runs.
        assert_eq!(
            calls(&second, "add-becomes-sub"),
            vec![strings(&["add", "nested", "inline"])]
        );
        assert_eq!(
            executed(&second, "add-becomes-sub"),
            pairs(&[("sub", "agree"), ("add", "distinguish")])
        );
        assert_eq!(
            calls(&second, "add-swaps-operands"),
            vec![strings(&["add"]), strings(&["nested", "inline"])]
        );
        for id in ["add-becomes-sub", "add-swaps-operands"] {
            assert_eq!(
                mutation(&second, id)["killer_change"],
                "no-longer-kills",
                "{id}"
            );
        }
        assert_eq!(second["lock"]["status"], "written");
        assert_eq!(
            killer_of(&manifest, &second, "add-becomes-sub").as_deref(),
            Some("add")
        );
        assert_eq!(killer_of(&manifest, &second, "add-swaps-operands"), None);

        // A record naming a program that is not in the corpus: the mutation is scanned as with
        // no record.
        set_killer(&manifest, "add-becomes-sub", "gone");
        forget_outcomes(&manifest);
        let (third, ok) = search(&manifest, &mutations, &["add-becomes-sub"]);
        assert!(ok);
        assert_eq!(
            verdicts(&third),
            expect(&[("add-becomes-sub", "killed", Some("add"), false)])
        );
        assert_eq!(
            mutation(&third, "add-becomes-sub")["killer_change"],
            "not-in-corpus"
        );
        assert_eq!(
            calls(&third, "add-becomes-sub"),
            vec![strings(&["add", "nested", "inline"])]
        );

        // A lock that does not decode refuses the run.
        fs::write(killers_file(&manifest), "{ not toml").unwrap();
        let (fifth, ok) = search(&manifest, &mutations, &["add-becomes-sub"]);
        assert!(!ok);
        assert_eq!(fifth["lock"]["outcome"], "refused", "{fifth:#}");
        assert!(fifth.get("mutations").is_none());
    }

    /// kink27 R5-WEAKENING (`testdata/flow/weakening`): a mutation whose edit only deletes
    /// equations of functions or lemmas, or narrows an equation's `requires`, is `unkillable`
    /// with reason `weakening`: every model of the specification is a model of the mutant, so
    /// no program can kill it. It runs nothing and writes no outcome record, and it is no
    /// survivor. Deleting an equation ranked before a kept one of its head widens that one, so
    /// `g-zero-del` (beside an owise equation) and `h-one-del` (beside a rank-60 one) are real
    /// kills, as is a changed right-hand side: the rank condition is needed. A second run decides
    /// the unkillable rows from the resolution memo with the same rows.
    #[test]
    #[ignore = "kink"]
    fn a_weakening_is_unkillable_and_runs_nothing() {
        let manifest = fixture("weakening", "weakening").join("FLOW.toml");
        let mutations = manifest.with_file_name("MUTATIONS.toml");
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{document:#}");
        let weakenings = [
            ("f-zero-del", "WEAK.f-zero", "f", "deleted"),
            ("f-pos-narrow", "WEAK.f-pos", "f", "narrowed"),
            ("f-zero-guarded", "WEAK.f-zero", "f", "narrowed"),
            ("f-neg-then", "WEAK.f-neg", "f", "narrowed"),
            ("g-else-del", "WEAK.g-else", "g", "deleted"),
            ("h-low-del", "WEAK.h-low", "h", "deleted"),
            ("w-lemma-del", "WEAK.w-lemma", "", "deleted"),
        ];
        for (id, label, head, kind) in weakenings {
            let row = mutation(&document, id);
            assert_eq!(row["status"], "unkillable", "{id}");
            assert_eq!(row["reason"], "weakening", "{id}");
            assert_eq!(row["executed"], json!([]), "{id}");
            assert_eq!(row["calls"], json!([]), "{id}");
            assert!(
                row["action"]
                    .as_str()
                    .unwrap()
                    .starts_with("nothing can kill it"),
                "{id}"
            );
            let weakening = row["weakening"].as_array().unwrap();
            assert_eq!(weakening.len(), 1, "{id}");
            assert_eq!(weakening[0]["label"], label, "{id}");
            assert_eq!(weakening[0]["module"], "WEAK", "{id}");
            assert_eq!(
                weakening[0]["head"],
                if head.is_empty() {
                    Value::Null
                } else {
                    json!(head)
                },
                "{id}"
            );
            assert_eq!(weakening[0]["kind"], kind, "{id}");
        }
        // `s-macro-and` conjoins `true` through a macro hooked `BOOL.and` that negates its left
        // operand: the guards of `s` swap, so s5 ends `out(5)` where the baseline ends `out(6)`.
        for (id, killer) in [
            ("g-zero-del", "g0"),
            ("h-one-del", "h1"),
            ("f-zero-value", "f0"),
            ("s-macro-and", "s5"),
        ] {
            let row = mutation(&document, id);
            assert_eq!(row["status"], "killed", "{id}");
            assert_eq!(row["killer"], killer, "{id}");
            assert_eq!(row["weakening"], Value::Null, "{id}");
        }
        // An edit of an equation's result is witnessed by the programs that applied it; an edit
        // of its attributes by every program, since a changed rank or pattern can make it apply
        // where no baseline run tried it.
        assert_eq!(
            mutation(&document, "f-zero-value")["witnesses_global"],
            false
        );
        assert_eq!(mutation(&document, "f-zero-attr")["witnesses_global"], true);
        // A guard rewritten into a narrower one is missed by the syntactic test and runs: f1
        // meets the open `f(1)` (unknown), as the mixed mutation's f0 meets the open `f(0)`. A
        // changed rank that no overlap reads survives; a deleted rewrite rule is killed.
        for (id, status, killer) in [
            ("f-pos-shift", "unknown", None),
            ("f-zero-attr", "survived", None),
            // Every program kills it (`--full`); the search tries g0 first, ranking by the
            // baseline's polls.
            ("out-del", "killed", Some("g0")),
            ("mixed", "unknown", None),
        ] {
            let row = mutation(&document, id);
            assert_eq!(row["status"], status, "{id}");
            assert_eq!(row["killer"], json!(killer), "{id}");
            assert_eq!(row["weakening"], Value::Null, "{id}");
        }
        assert_eq!(document["counts"]["unkillable"], 7);
        let survivors = document["survivors"].as_array().unwrap();
        for (id, ..) in weakenings {
            assert!(!survivors.contains(&json!(id)), "{id}");
        }
        // No outcome record names an unkillable mutation (under the Z3 profile tier 1 is off and
        // there is none at all).
        let mut pending = vec![cache_of(&manifest).join(OUTCOMES_DIRECTORY)];
        let mut recorded = Vec::new();
        while let Some(path) = pending.pop() {
            if path.is_dir() {
                pending.extend(fs::read_dir(&path).unwrap().map(|e| e.unwrap().path()));
            } else if path.extension().is_some_and(|e| e == "json") {
                let record: Value =
                    serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
                recorded.push(
                    record["mutation_id"]
                        .as_str()
                        .unwrap_or_default()
                        .to_owned(),
                );
            }
        }
        for (id, ..) in weakenings {
            assert!(!recorded.iter().any(|r| r == id), "{id}");
        }
        // The resolution memo decides the unkillable rows of a second run, with the same rows.
        let (again, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{again:#}");
        for (id, ..) in weakenings {
            assert_eq!(mutation(&again, id), mutation(&document, id), "{id}");
        }
    }

    /// kink27 R5-WEAKENING fix round 2 (`testdata/flow/weakening/findings`): the baseline's
    /// equations `k-one` and `k-two` give `k(X)` two values over a sort with no element (an
    /// undecided finding, so that a premise can assume it), a finding no `[spec] assume_joined`
    /// names. A narrowing of `h` on it is a weakening, but it is `unknown` with reason
    /// `baseline-findings`, not `unkillable`: the weakening argument reads the baseline's normal
    /// forms as a model, which the unassumed finding puts in doubt, so the baseline-findings
    /// verdict is decided first. With the finding named as a premise the same mutation is
    /// `unkillable` with reason `weakening`, so the finding is what decides the first verdict.
    #[test]
    #[ignore = "kink"]
    fn a_weakening_on_a_baseline_with_findings_is_baseline_findings() {
        let dir = fixture("weakening/findings", "weakening-findings");
        let manifest = dir.join("FLOW.toml");
        let mutations = dir.join("MUTATIONS.toml");
        let weakened = |row: &Value| {
            let weakening = row["weakening"].as_array().unwrap();
            assert_eq!(weakening.len(), 1, "{row:#}");
            assert_eq!(weakening[0]["label"], "WEAKF.h-small");
            assert_eq!(weakening[0]["head"], "h");
            assert_eq!(weakening[0]["kind"], "narrowed");
        };
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{document:#}");
        let row = mutation(&document, "h-small-narrow");
        assert_eq!(row["status"], "unknown", "{row:#}");
        assert_eq!(row["reason"], "baseline-findings");
        assert_eq!(row["killer"], Value::Null);
        assert_eq!(row["calls"], json!([]));
        assert_eq!(row["executed"], json!([]));
        weakened(row);
        let findings = row["findings"].as_array().unwrap();
        assert_eq!(findings.len(), 1, "{row:#}");
        let finding = findings[0]["name"].as_str().unwrap().to_owned();
        assert!(
            finding.starts_with("root:WEAKF.k-one,WEAKF.k-two#"),
            "{finding}"
        );
        assert_eq!(findings[0]["verdict"], "undecided");
        assert_eq!(findings[0]["assumed"], false);
        assert_eq!(document["counts"]["unknown"], 1);
        assert_eq!(document["counts"]["unkillable"], 0);

        // The finding named as a premise: the weakening decides.
        let text = fs::read_to_string(&manifest).unwrap().replacen(
            "[spec]\n",
            &format!("[spec]\nassume_joined = [{finding:?}]\n"),
            1,
        );
        fs::write(&manifest, text).unwrap();
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{document:#}");
        let row = mutation(&document, "h-small-narrow");
        assert_eq!(row["status"], "unkillable", "{row:#}");
        assert_eq!(row["reason"], "weakening");
        assert_eq!(row["calls"], json!([]));
        weakened(row);
        assert_eq!(document["counts"]["unkillable"], 1);
    }

    /// KINK-narrowing-unkillable (`tests/narrowing/narrow.k`): a mutation that replaces an
    /// equation by an instance of itself, `plus-succ` narrowed to a nonzero second argument with
    /// the same value on every input it still covers, is `unkillable` with reason `weakening` and
    /// runs nothing: every model of the specification is a model of the mutant. A rewrite rule
    /// narrowed the same way is killed: `run(zero)` ends `<k> zero </k>` on the specification,
    /// and on the mutant no rule rewrites `run(zero)`, a stuck end that is data, so the narrowed
    /// rule changes an end, as it does in every model. The instance test reads each variable's
    /// sort from the loaded rule, so a widening written without sorts is still no instance and
    /// runs: `hn(_X:Nat)` given the inferred sort `KItem`, and `hp`'s wildcard of sort `Nat` met
    /// by an unsorted one of sort `KItem`. No program applies either function, so both survive.
    #[test]
    #[ignore = "kink"]
    fn a_pattern_narrowing_is_unkillable_and_a_rewrite_narrowing_is_killed() {
        let dir = scratch("narrowing");
        fs::write(
            dir.join("narrow.k"),
            kink_patch::repo::repo_text("kink/crates/kink-flow/tests/narrowing/narrow.k"),
        )
        .unwrap();
        let manifest = dir.join("FLOW.toml");
        fs::write(
            &manifest,
            "[spec]\nentry = \"narrow.k\"\nmain_module = \"NARROW\"\nsyntax_module = \"NARROW-SYNTAX\"\n\n\
             [[program]]\nid = \"zero\"\ntext = \"run(zero)\"\n\n\
             [[program]]\nid = \"one\"\ntext = \"run(s(zero))\"\n\n\
             [budget]\n# the clock never decides a run of the tests (R4-WALLCLOCK)\ntime_ms = 600000\n",
        )
        .unwrap();
        let mutations = dir.join("MUTATIONS.toml");
        fs::write(
            &mutations,
            "[[mutation]]\nid = \"plus-needs-nonzero\"\nmisunderstanding = \"adds only to a nonzero number\"\n\n\
             \x20 [[mutation.edit]]\n  rule = \"plus-succ\"\n\
             \x20 find = \"plus(s(M:Nat), N:Nat) => s(plus(M:Nat, N:Nat))\"\n\
             \x20 replace = \"plus(s(M:Nat), s(N:Nat)) => s(plus(M:Nat, s(N:Nat)))\"\n\n\
             [[mutation]]\nid = \"run-needs-nonzero\"\nmisunderstanding = \"runs only a nonzero number\"\n\n\
             \x20 [[mutation.edit]]\n  rule = \"run\"\n\
             \x20 find = \"run(N:Nat) => plus(N:Nat, zero)\"\n\
             \x20 replace = \"run(s(N:Nat)) => plus(s(N:Nat), zero)\"\n\n\
             [[mutation]]\nid = \"hn-widened-unsorted\"\nmisunderstanding = \"takes any item\"\n\n\
             \x20 [[mutation.edit]]\n  rule = \"hn-def\"\n\
             \x20 find = \"hn(_X:Nat)\"\n\
             \x20 replace = \"hn(_X)\"\n\n\
             [[mutation]]\nid = \"hp-wildcard-widened-unsorted\"\nmisunderstanding = \"takes any item first\"\n\n\
             \x20 [[mutation.edit]]\n  rule = \"hp-def\"\n\
             \x20 find = \"hp(_:Nat, N:Nat)\"\n\
             \x20 replace = \"hp(_, N)\"\n",
        )
        .unwrap();
        let (document, ok) = search(&manifest, &mutations, &[]);
        assert!(ok, "{document:#}");
        let row = mutation(&document, "plus-needs-nonzero");
        assert_eq!(row["status"], "unkillable", "{row:#}");
        assert_eq!(row["reason"], "weakening", "{row:#}");
        assert_eq!(row["executed"], json!([]), "{row:#}");
        assert_eq!(row["calls"], json!([]), "{row:#}");
        assert!(
            row["action"]
                .as_str()
                .unwrap()
                .starts_with("nothing can kill it"),
            "{row:#}"
        );
        let weakening = row["weakening"].as_array().unwrap();
        assert_eq!(weakening.len(), 1, "{row:#}");
        assert_eq!(weakening[0]["label"], "NARROW.plus-succ", "{row:#}");
        assert_eq!(weakening[0]["head"], "plus", "{row:#}");
        assert_eq!(weakening[0]["kind"], "narrowed", "{row:#}");
        let row = mutation(&document, "run-needs-nonzero");
        assert_eq!(row["status"], "killed", "{row:#}");
        assert_eq!(row["killer"], "zero", "{row:#}");
        assert_eq!(row["weakening"], Value::Null, "{row:#}");
        for widened in ["hn-widened-unsorted", "hp-wildcard-widened-unsorted"] {
            let row = mutation(&document, widened);
            assert_eq!(row["weakening"], Value::Null, "{row:#}");
            assert_eq!(row["status"], "survived", "{row:#}");
            assert_ne!(row["executed"], json!([]), "{row:#}");
        }
        assert_eq!(document["counts"]["unkillable"], 1);
    }

    /// AGREEPRUNE2, item 5: where coverage is sparse, agreement pruning pays off. The sparse fixture's
    /// programs each run one operation's rule, so a mutation of one rule is reached by its three
    /// programs alone, and the full matrix of 8 mutations on 24 programs (192 cells) is decided by
    /// 87 live cells with pruning on: 3 for each of the five mutations the plan admits, which prune
    /// the other 21 programs each (105 cells), and all 24 for three it refuses: `bump-by-two`
    /// withdraws `total` (C2 fails closed), and the edit classification refuses `dbl-as-sum` (its
    /// backend rules do not pair one to one in their buckets) and `sq-as-dbl` (not read as a
    /// right-hand side edit), each conservatively. The verdicts and the matrix are those of
    /// `--prune off`, which runs all 192. The warm run with pruning on makes no call (the pruned
    /// records serve), `--verify` re-proves all 192 records live with no mismatch, and a warm
    /// `--prune off` run reads no pruned record: it runs exactly the 105 pruned cells, whose live
    /// records then replace the pruned ones.
    #[test]
    #[ignore = "kink"]
    fn agreement_pruning_pays_off_where_coverage_is_sparse() {
        let run_jobs = |dir: &Path, prune: bool, mode: kink_flow::search::RunMode, jobs: usize| {
            let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
            let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
            let (document, ok) = kink_flow::search::run_with(
                &manifest,
                &list,
                &RunOptions {
                    schedule: kink_campaign::ScheduleMode::Full,
                    prune: Some(prune),
                    jobs: std::num::NonZeroUsize::new(jobs),
                    ..RunOptions::default()
                },
                mode,
            );
            assert!(ok, "{document:#}");
            document
        };
        let run_full = |dir: &Path, prune: bool, mode: kink_flow::search::RunMode| {
            run_jobs(dir, prune, mode, 1)
        };
        let search_mode = kink_flow::search::RunMode::Search;
        let off_dir = fixture("sparse", "sparse-off");
        let on_dir = fixture("sparse", "sparse-on");
        let off = run_full(&off_dir, false, search_mode);
        let on = run_full(&on_dir, true, search_mode);
        assert_eq!(verdicts(&on), verdicts(&off));
        assert_eq!(on["matrix"], off["matrix"]);
        assert_eq!(live_cells(&off), 192);
        assert_eq!(pruned_cells(&off), 0);
        assert_eq!(live_cells(&on), 87, "{on:#}");
        assert_eq!(pruned_cells(&on), 105, "{on:#}");
        for row in on["mutations"].as_array().unwrap() {
            let pruned = row["executed"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|entry| entry["pruned"] == true)
                .count();
            let refused = ["bump-by-two", "dbl-as-sum", "sq-as-dbl"];
            let expected = if refused.iter().any(|id| row["id"] == *id) {
                0
            } else {
                21
            };
            assert_eq!(pruned, expected, "{row:#}");
        }
        // `--jobs 4` (each call's admission load shared with its jobs) prunes the same cells.
        let jobs = run_jobs(&fixture("sparse", "sparse-jobs"), true, search_mode, 4);
        assert_eq!(statuses(&jobs), statuses(&on));
        assert_eq!(jobs["matrix"], on["matrix"]);
        assert_eq!(live_cells(&jobs), 87, "{jobs:#}");
        assert_eq!(pruned_cells(&jobs), 105, "{jobs:#}");
        // Warm, pruning on: every cell is served by a record, the pruned ones included.
        let warm = run_full(&on_dir, true, search_mode);
        assert_eq!(live_cells(&warm), 0, "{warm:#}");
        assert_eq!(warm["outcome_cache"]["mutations_from_cache"], 8, "{warm:#}");
        assert_eq!(statuses(&warm), statuses(&off));
        assert_eq!(warm["matrix"], off["matrix"]);
        // The rows tier 1 decides from pruned records are the resolution memo's: a forged line in
        // every memo record shows in the warm row of `clamp-at-zero`, a survivor whose 21 other
        // programs are pruned, and the records are restored before `--verify` reads them.
        let memo = on_dir
            .join(CACHE_DIRECTORY)
            .join("memo")
            .join("resolutions");
        let mut saved = Vec::new();
        for spec in fs::read_dir(&memo).unwrap() {
            for entry in fs::read_dir(spec.unwrap().path()).unwrap() {
                let path = entry.unwrap().path();
                let text = fs::read_to_string(&path).unwrap();
                let record: Value = serde_json::from_str(&text).unwrap();
                let mut value = record["value"].clone();
                fn forge(value: &mut Value) {
                    match value {
                        Value::Object(members) => {
                            if members.contains_key("start_line") {
                                members.insert("start_line".into(), json!(9999));
                            }
                            members.values_mut().for_each(forge);
                        }
                        Value::Array(items) => items.iter_mut().for_each(forge),
                        _ => {}
                    }
                }
                forge(&mut value);
                // Sealed as the memo seals a record (`record_sha256`), so the forgery is read.
                let facts = kink_flow::memo::Facts::from_value(&value).expect("memo facts");
                kink_flow::memo::write_facts(
                    &kink_corpus::Store::new(on_dir.join(CACHE_DIRECTORY)),
                    &path,
                    &record["key"],
                    &facts,
                );
                saved.push((path, text));
            }
        }
        assert_eq!(saved.len(), 8, "a memo record per mutation");
        let from_memo = run_full(&on_dir, true, search_mode);
        let clamp = mutation(&from_memo, "clamp-at-zero");
        assert_eq!(clamp["rules"][0]["start_line"], 9999, "{clamp:#}");
        assert_eq!(clamp["calls"], json!([]), "{clamp:#}");
        for (path, text) in saved {
            fs::write(path, text).unwrap();
        }
        // `--verify` re-proves every record live: the 87 runs' and the 105 proofs'.
        let verified = run_full(&on_dir, true, kink_flow::search::RunMode::Verify);
        assert_eq!(verified["mismatches"], json!([]), "{verified:#}");
        assert_eq!(
            verified["outcome_cache"]["verified"],
            json!({"records": 192, "pruned_pairs": 105, "not_run": 0}),
            "{verified:#}"
        );
        // A first-kill `--verify` re-proves every record too: those its search does not reach run
        // in audit calls of their own, so none is left unrun (`not_run`, counted apart and never a
        // mismatch, is a record whose audit call's plan leaves its program unrun).
        let (first_kill, ok) = kink_flow::search::run_with(
            &FlowManifest::read(&on_dir.join("FLOW.toml")).unwrap(),
            &MutationList::read(&on_dir.join("MUTATIONS.toml")).unwrap(),
            &RunOptions {
                prune: Some(true),
                ..RunOptions::default()
            },
            kink_flow::search::RunMode::Verify,
        );
        assert!(ok, "{first_kill:#}");
        assert_eq!(first_kill["mismatches"], json!([]), "{first_kill:#}");
        assert_eq!(
            first_kill["outcome_cache"]["verified"],
            json!({"records": 192, "pruned_pairs": 105, "not_run": 0}),
            "{first_kill:#}"
        );
        assert_eq!(statuses(&first_kill), statuses(&off));
        // Warm, pruning off: the pruned records are not read, so exactly the pruned cells run, and
        // their live records replace the proofs; pruning on again then reads the live records.
        let unpruned = run_full(&on_dir, false, search_mode);
        assert_eq!(live_cells(&unpruned), 105, "{unpruned:#}");
        assert_eq!(statuses(&unpruned), statuses(&off));
        let again = run_full(&on_dir, true, search_mode);
        assert_eq!(live_cells(&again), 0, "{again:#}");
        assert_eq!(pruned_cells(&again), 0, "{again:#}");
    }

    /// C6: pruning reads a program's coverage only where the record's `prune_seal` is the seal of the
    /// members it reads, so a record whose seal is gone, whose `tie_matched` was emptied after the run,
    /// or which lacks `definedness_trusted` (a reader's default would empty it) proves nothing: those
    /// programs run live, while the intact records of the other operations' programs still prune.
    #[test]
    #[ignore = "kink"]
    fn agreement_pruning_reads_no_coverage_whose_seal_does_not_hold() {
        let dir = fixture("sparse", "sparse-seal");
        let manifest_path = dir.join("FLOW.toml");
        let run_full = |only: &str| {
            let manifest = FlowManifest::read(&manifest_path).unwrap();
            let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
            let (document, ok) = run(
                &manifest,
                &list,
                &RunOptions {
                    schedule: kink_campaign::ScheduleMode::Full,
                    only: vec![only.to_owned()],
                    prune: Some(true),
                    ..RunOptions::default()
                },
            );
            assert!(ok, "{document:#}");
            document
        };
        // The first run records every program's baseline result; its mutant prunes nothing.
        let first = run_full("bump-by-two");
        let tamper = |program: &str, edit: &dyn Fn(&mut Value)| {
            let path = record_path(&manifest_path, &first, program);
            let mut record: Value =
                serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            assert!(record["coverage"]["prune_seal"].is_string(), "{record:#}");
            edit(&mut record["coverage"]);
            fs::write(&path, serde_json::to_string(&record).unwrap()).unwrap();
        };
        // A seal that is not the seal of what the record holds. (A record without a seal does not
        // answer a pruning command at all: its baseline runs again, `record_holds_prune_telemetry`.)
        tamper("inc-a", &|coverage| {
            coverage["prune_seal"] = json!("0".repeat(64));
        });
        tamper("inc-b", &|coverage| {
            assert_ne!(coverage["tie_matched"], json!([]));
            coverage["tie_matched"] = json!([]);
        });
        tamper("inc-c", &|coverage| {
            coverage
                .as_object_mut()
                .unwrap()
                .remove("definedness_trusted");
        });
        let document = run_full("dec-by-two");
        let row = mutation(&document, "dec-by-two");
        let mut live = calls(&document, "dec-by-two").concat();
        live.sort();
        assert_eq!(
            live,
            strings(&["dec-a", "dec-b", "dec-c", "inc-a", "inc-b", "inc-c"]),
            "{row:#}"
        );
        assert_eq!(pruned_cells(&document), 18, "{row:#}");
        assert_eq!(row["status"], "killed", "{row:#}");

        // A record without a seal does not answer a pruning command: the program's baseline runs
        // again, and its record is written anew with the seal of what it holds.
        tamper("inc-a", &|coverage| {
            coverage.as_object_mut().unwrap().remove("prune_seal");
        });
        run_full("dec-by-two");
        let path = record_path(&manifest_path, &first, "inc-a");
        let record: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        let seal = kink_flow::results::prune_seal(&record["coverage"]);
        assert!(seal.is_some(), "{record:#}");
        assert_eq!(record["coverage"]["prune_seal"], json!(seal), "{record:#}");
    }
}

/// Sound per-program agreement pruning:
/// 1. A surviving mutation on an unreached rule is proved `survived` with 0 live runs (`calls == []`)
///    and every program marked `"pruned": true`, `"cached": false`, `"outcome": "agree"`.
/// 2. A surviving mutation on a rule reached by `p1` (not `p2`) runs only `p1` live and prunes `p2`.
/// 3. A refused mutation (`equivalent` / `compile-failed`) on an unreached rule is still reported
///    with its canonical refusal status, never falsely pruned to `survived`.
/// 4. `--full` cold and warm runs produce identical `executed` rows (`p2` pruned on both: the
///    cold run's pruned record, `outcomes::OutcomeRecord::pruned`, serves the warm run).
/// 5. `--verify` (both `FirstKill` and `Full`) disables pruning, runs every program live, and
///    confirms every pruned-eligible program agrees live with 0 mismatches.
/// 6. `--jobs 4` matches `--jobs 1` on statuses, executed entries, and lock output.
#[test]
fn agreement_pruning_proves_unreached_programs_agree_and_matches_verify_and_jobs() {
    let spec = r#"
module PRUNE-SYNTAX
  imports INT
  syntax Exp ::= "a" "(" Int ")" | "b" "(" Int ")" | "c" "(" Int ")"
endmodule

module PRUNE
  imports PRUNE-SYNTAX
  configuration <k> $PGM:Exp </k>
  rule [ra]: a(I:Int) => I +Int 0
  rule [rb]: b(I:Int) => I +Int 1
  rule [rc]: c(I:Int) => I +Int 2
endmodule
"#;
    let dir = inline_flow(
        "agree-prune-e2e",
        "prune.k",
        spec,
        ("PRUNE", "PRUNE-SYNTAX"),
        &[("p1", "a(5)"), ("p2", "b(5)")],
        &[
            // Reached only by `p1`; survives on `p1`, prunes `p2`.
            ("ra-noop", "ra", "I +Int 0", "0 +Int I"),
            // Reached by neither `p1` nor `p2`; prunes BOTH -> 0 live runs!
            ("rc-unreached", "rc", "I +Int 2", "I +Int 3"),
            // Unreached rule with `[group(noop)]` -> compiles to identical KORE -> must be
            // `equivalent`, never falsely pruned to `survived`.
            ("rc-equiv", "rc", "c(I:Int) => I +Int 2", "c(I:Int) => I +Int 2 [group(noop)]"),
            // Unreached rule with an unbound variable -> must fail admission (`not-admitted`),
            // never falsely pruned to `survived`.
            ("rc-bad", "rc", "I +Int 2", "I +Int Z"),
        ],
    );
    let manifest = dir.join("FLOW.toml");
    let mutations = dir.join("MUTATIONS.toml");
    let flow = FlowManifest::read(&manifest).unwrap();
    let list = MutationList::read(&mutations).unwrap();

    // 1. Cold FirstKill run (`--jobs 1`).
    let (doc1, ok1) = kink_flow::search::run(
        &flow,
        &list,
        &RunOptions {
            jobs: std::num::NonZeroUsize::new(1),
            ..RunOptions::default()
        },
    );
    assert!(ok1, "{doc1:#}");

    let ra = mutation(&doc1, "ra-noop");
    assert_eq!(ra["status"], "survived", "{ra:#}");
    assert_eq!(calls(&doc1, "ra-noop"), vec![strings(&["p1"])], "{ra:#}");
    let ra_exec = ra["executed"].as_array().unwrap();
    let ra_p2 = ra_exec.iter().find(|e| e["program"] == "p2").unwrap();
    assert_eq!(ra_p2["outcome"], "agree", "{ra_p2:#}");
    assert_eq!(ra_p2["pruned"], true, "{ra_p2:#}");
    assert_eq!(ra_p2["cached"], false, "{ra_p2:#}");

    let rc = mutation(&doc1, "rc-unreached");
    assert_eq!(rc["status"], "survived", "{rc:#}");
    assert_eq!(rc["calls"], json!([]), "{rc:#}");
    let rc_exec = rc["executed"].as_array().unwrap();
    assert_eq!(rc_exec.len(), 2, "{rc:#}");
    assert!(
        rc_exec
            .iter()
            .all(|e| e["outcome"] == "agree" && e["pruned"] == true && e["cached"] == false),
        "{rc:#}"
    );

    let eq = mutation(&doc1, "rc-equiv");
    assert_eq!(eq["status"], "equivalent", "{eq:#}");
    let bad = mutation(&doc1, "rc-bad");
    assert_eq!(bad["status"], "not-admitted", "{bad:#}");

    // 2. `--full` cold vs warm parity.
    let (full_cold, ok_fc) = kink_flow::search::run(
        &flow,
        &list,
        &RunOptions {
            schedule: kink_campaign::ScheduleMode::Full,
            jobs: std::num::NonZeroUsize::new(1),
            ..RunOptions::default()
        },
    );
    assert!(ok_fc, "{full_cold:#}");
    let (full_warm, ok_fw) = kink_flow::search::run(
        &flow,
        &list,
        &RunOptions {
            schedule: kink_campaign::ScheduleMode::Full,
            jobs: std::num::NonZeroUsize::new(1),
            ..RunOptions::default()
        },
    );
    assert!(ok_fw, "{full_warm:#}");
    for id in ["ra-noop", "rc-unreached"] {
        let cold_exec: Vec<_> = mutation(&full_cold, id)["executed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| (e["program"].clone(), e["outcome"].clone(), e["pruned"].clone()))
            .collect();
        let warm_exec: Vec<_> = mutation(&full_warm, id)["executed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| (e["program"].clone(), e["outcome"].clone(), e["pruned"].clone()))
            .collect();
        assert_eq!(cold_exec, warm_exec, "{id}: cold vs warm executed mismatch");
    }
    assert_eq!(mutation(&full_warm, "rc-unreached")["calls"], json!([]));

    // 3. `--verify` under both FirstKill and Full (and both `--jobs 1` and `--jobs 2`) disables
    //    pruning and proves live agreement with zero mismatches.
    for schedule in [
        kink_campaign::ScheduleMode::FirstKill,
        kink_campaign::ScheduleMode::Full,
    ] {
        for jobs in [1usize, 2usize] {
            let (verified, ok_v) = kink_flow::search::run_with(
                &flow,
                &list,
                &RunOptions {
                    schedule,
                    jobs: std::num::NonZeroUsize::new(jobs),
                    ..RunOptions::default()
                },
                kink_flow::search::RunMode::Verify,
            );
            assert!(ok_v, "verify {schedule:?} jobs={jobs}: {verified:#}");
            assert_eq!(verified["mismatches"], json!([]), "{verified:#}");
            assert_eq!(
                calls(&verified, "rc-unreached"),
                vec![strings(&["p1", "p2"])],
                "verify {schedule:?} jobs={jobs} must run all programs cold: {verified:#}"
            );
            for id in ["ra-noop", "rc-unreached"] {
                let row = mutation(&verified, id);
                assert_eq!(
                    row["status"],
                    "survived",
                    "{schedule:?} jobs={jobs} {id}: {row:#}"
                );
                assert!(
                    row["executed"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(|e| e["pruned"] != true),
                    "{schedule:?} jobs={jobs} {id} must run live under --verify: {row:#}"
                );
            }
        }
    }

    // 4. `--jobs 4` parity with `--jobs 1` on a fresh cache.
    let _ = fs::remove_dir_all(dir.join(kink_flow::results::CACHE_DIRECTORY));
    let (par, ok_p) = kink_flow::search::run(
        &flow,
        &list,
        &RunOptions {
            jobs: std::num::NonZeroUsize::new(4),
            ..RunOptions::default()
        },
    );
    assert!(ok_p, "{par:#}");
    assert_eq!(verdicts(&par), verdicts(&doc1));
    assert_eq!(mutation(&par, "rc-unreached")["calls"], json!([]));
    assert_eq!(calls(&par, "ra-noop"), vec![strings(&["p1"])]);
}

/// Adversarial differential soundness suite (`--verify` with `Full` schedule) exercising the
/// highest-risk agreement-pruning boundaries simultaneously:
/// - `[function, total]` with transitive callers (`ClaimSupport::withdraw` stripping `total` from
///   both `leafFn` and its caller `midFn`),
/// - `requires` guard weakening/strengthening with `[owise]` siblings (induced `\not(...)` guard
///   changes),
/// - `Map` terms holding `total` function applications (`ceil_free` collection propagation),
/// - short-circuit operators (`andThenBool` / `orBool`) beside a withdrawn `total` function
///   (`has_short_circuit_readings` fail-closed gate),
/// - RHS edits on a rewrite rule.
///
/// Asserts BOTH (a) zero `--verify` mismatches across every mutation and every program (soundness),
/// and (b) non-zero pruning on genuinely unaffected programs (non-vacuousness).
#[test]
fn agreement_pruning_adversarial_differential_soundness_under_verify() {
    let spec = r#"
module DIFF-PRUNE-SYNTAX
  imports INT
  imports BOOL
  imports MAP
  syntax Exp ::= "useMid" "(" Int ")"
               | "useMid2" "(" Int ")"
               | "useOther" "(" Int ")"
               | "useSc" "(" Int ")"
               | "useMap" "(" Int ")"
               | "useGuarded" "(" Int ")"
               | "usePlain" "(" Int ")"
               | "box" "(" Int ")"
               | "done" "(" Int ")"
               | "doneMap" "(" Map ")"
endmodule

module DIFF-PRUNE
  imports DIFF-PRUNE-SYNTAX
  configuration <k> $PGM:Exp </k>

  syntax Int ::= leafFn(Int) [function, total]
  rule [leaf-pos]: leafFn(I:Int) => I +Int 10 requires I >Int 0
  rule [leaf-ow]:  leafFn(I:Int) => I [owise]

  syntax Int ::= midFn(Int) [function, total]
  rule [mid-call]: midFn(I:Int) => leafFn(I) +Int 1

  syntax Int ::= leaf2Fn(Int) [function, total]
  rule [leaf2-pos]: leaf2Fn(I:Int) => I +Int 20 requires I >Int 0
  rule [leaf2-ow]:  leaf2Fn(I:Int) => I [owise]

  syntax Int ::= mid2Fn(Int) [function, total]
  rule [mid2-call]: mid2Fn(I:Int) => leaf2Fn(I) +Int 1

  syntax Int ::= otherFn(Int) [function, total]
  rule [other-zero]: otherFn(0) => 42
  rule [other-ow]:   otherFn(I:Int) => I +Int 2 [owise]

  syntax Bool ::= scCheck(Int) [function, total]
  rule [sc-guard]: scCheck(0) => true requires false andThenBool (1 /Int 0 ==Int 0)
  rule [sc-ow]:    scCheck(_) => false [owise]

  rule [r-mid]:     useMid(I:Int)     => done(midFn(I))
  rule [r-mid2]:    useMid2(I:Int)    => done(mid2Fn(I))
  rule [r-other]:   useOther(I:Int)   => done(otherFn(I))
  rule [r-sc]:      useSc(I:Int)      => done(1) requires scCheck(I) orBool (leafFn(I) >Int 0)
  rule [r-sc-ow]:   useSc(_)          => done(0) [owise]
  rule [r-map]:     useMap(I:Int)     => doneMap(I |-> leaf2Fn(I))
  rule [r-guarded]: useGuarded(I:Int) => done(I) requires I >Int 0
  rule [r-plain]:   usePlain(I:Int)   => box(I)
  rule [r-box]:     box(I:Int)        => done(I +Int I)
endmodule
"#;
    let dir = inline_flow(
        "agree-prune-diff-soundness",
        "diff_prune.k",
        spec,
        ("DIFF-PRUNE", "DIFF-PRUNE-SYNTAX"),
        &[
            ("p_mid_neg", "useMid(-1)"),
            ("p_mid2_neg", "useMid2(-1)"),
            ("p_mid2_pos", "useMid2(3)"),
            ("p_other_zero", "useOther(0)"),
            ("p_other_five", "useOther(5)"),
            ("p_sc_zero", "useSc(0)"),
            ("p_map_neg", "useMap(-2)"),
            ("p_guarded_zero", "useGuarded(0)"),
            ("p_plain", "usePlain(7)"),
        ],
        &[
            // 1. `requires` edit on `leafFn` which sits under `orBool` in `r-sc`: stripping `total`
            //    from `leafFn` flips `mutant_exclusions.short_circuit_flagged()` from false -> true
            //    and turns `p_sc_zero` into `unknown: short-circuit-reading`. Must fail closed
            //    (0 programs pruned, status `unknown`).
            ("leaf-req-sc-flip", "leaf-pos", "I >Int 0", "I >=Int 0"),
            // 2. `requires` edit on `[function, total]` `leaf2Fn` with `[owise]` sibling,
            //    transitive caller `mid2Fn`, and `Map` usage (`p_map_neg`): strips `total` from
            //    both `leaf2Fn` and `mid2Fn` without flipping short-circuit flags. It withdraws
            //    claims, so it prunes nothing (C2 fails closed) and every program runs live.
            ("leaf2-req-weaken", "leaf2-pos", "I >Int 0", "I >=Int 0"),
            // 3. Pure RHS edit on `otherFn` `[owise]` sibling: withdraws `total` from `otherFn`,
            //    so it prunes nothing (C2 fails closed).
            ("other-ow-rhs", "other-ow", "I +Int 2", "I +Int 3"),
            // 4. Guard weakening on rewrite rule `r-guarded`.
            ("guarded-weaken", "r-guarded", "I >Int 0", "I >=Int 0"),
            // 5. RHS edit on `r-plain` reusing subterm.
            ("plain-rhs", "r-plain", "box(I)", "box(I +Int 0)"),
        ],
    );
    let manifest = dir.join("FLOW.toml");
    let mutations = dir.join("MUTATIONS.toml");
    let flow = FlowManifest::read(&manifest).unwrap();
    let list = MutationList::read(&mutations).unwrap();

    // 1. Full run with pruning enabled: verify fail-closed on short-circuit flip AND non-vacuous
    //    pruning on genuinely unaffected programs.
    let (pruned_doc, ok_p) = kink_flow::search::run(
        &flow,
        &list,
        &RunOptions {
            schedule: kink_campaign::ScheduleMode::Full,
            jobs: std::num::NonZeroUsize::new(2),
            ..RunOptions::default()
        },
    );
    assert!(ok_p, "{pruned_doc:#}");
    let pruned_programs = |id: &str| -> Vec<String> {
        mutation(&pruned_doc, id)["executed"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|e| e["pruned"] == true)
            .map(|e| e["program"].as_str().unwrap().to_owned())
            .collect()
    };
    assert_eq!(
        mutation(&pruned_doc, "leaf-req-sc-flip")["status"],
        "unknown",
        "short-circuit flip must remain unknown: {:#}",
        mutation(&pruned_doc, "leaf-req-sc-flip")
    );
    assert!(
        pruned_programs("leaf-req-sc-flip").is_empty(),
        "short-circuit flip must fail closed with 0 pruned programs"
    );
    // C2 fails closed: a mutant that withdraws a claim prunes nothing, whatever its programs'
    // recorded `definedness_trusted` says, since not every reader of a claim records it.
    // An edit of a `total` function's equation withdraws `total` from it (and from its callers),
    // so `other-ow-rhs` prunes nothing either.
    for mut_id in ["leaf2-req-weaken", "other-ow-rhs"] {
        assert!(
            pruned_programs(mut_id).is_empty(),
            "{mut_id}: a mutant that withdraws `total` must fail closed with 0 pruned programs: {:#}",
            mutation(&pruned_doc, mut_id)
        );
    }
    for (mut_id, expected_pruned) in [("guarded-weaken", "p_plain"), ("plain-rhs", "p_other_zero")]
    {
        let pruned = pruned_programs(mut_id);
        assert!(
            pruned.iter().any(|p| p == expected_pruned),
            "{mut_id}: expected {expected_pruned} to be pruned, got pruned={pruned:?}, row={:#}",
            mutation(&pruned_doc, mut_id)
        );
    }
    // `p_sc_zero` carries `short_circuit_readings` on baseline, so `B5-H1` must NEVER prune it
    // even on unrelated mutations like `other-ow-rhs` or `plain-rhs`.
    for mut_id in ["leaf2-req-weaken", "other-ow-rhs", "guarded-weaken", "plain-rhs"] {
        assert!(
            !pruned_programs(mut_id).iter().any(|p| p == "p_sc_zero"),
            "{mut_id}: p_sc_zero has baseline short_circuit_readings and must not be pruned"
        );
    }

    // 2. Full `--verify` run: proves live execution agrees with every single pruning decision
    //    across all 5 adversarial mutations and all 9 corpus programs (`mismatches == []`).
    let (verified, ok_v) = kink_flow::search::run_with(
        &flow,
        &list,
        &RunOptions {
            schedule: kink_campaign::ScheduleMode::Full,
            jobs: std::num::NonZeroUsize::new(2),
            ..RunOptions::default()
        },
        kink_flow::search::RunMode::Verify,
    );
    assert!(ok_v, "verify failed: {verified:#}");
    assert_eq!(
        verified["mismatches"],
        json!([]),
        "differential soundness mismatch detected: {verified:#}"
    );
    assert_eq!(
        verdicts(&pruned_doc),
        verdicts(&verified),
        "pruned verdicts must match live --verify verdicts"
    );
}

/// Each row's id, status and killer, whatever served it.
fn statuses(document: &Value) -> Vec<(String, String, Option<String>)> {
    verdicts(document)
        .into_iter()
        .map(|(id, status, killer, _)| (id, status, killer))
        .collect()
}

/// The live cells of a document: every program of every row's calls.
fn live_cells(document: &Value) -> usize {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|row| row["calls"].as_array().unwrap())
        .map(|call| call["programs"].as_array().unwrap().len())
        .sum()
}

/// The pruned cells of a document: every executed entry marked `pruned`.
fn pruned_cells(document: &Value) -> usize {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|row| row["executed"].as_array().unwrap())
        .filter(|entry| entry["pruned"] == true)
        .count()
}
