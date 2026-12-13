//! `kink-flow prune` (FB54-PRUNE): which programs of a corpus are redundant, read from the
//! obligations `coverage`, the kill search and the pattern walk decide in process; a cell of the
//! kill and pattern matrices is asked only where a decision needs it, with the decisions `run
//! --full` and `query --full` give (FB56, `--full`).
//!
//! The corpus is calc's language with three pairs of programs: `a1` and `a2` each add, so each is
//! the other's only alternative on what addition discharges; `s1` and `s2` each subtract, and a
//! pattern claims `s1`; `m1` and `m2` each multiply, and a mutation that makes a product count up
//! forever leaves both cells unknown under the work budget, with no other program that kills it.
//! A unique-cause requirement (`[coverage] mcdc`, the mcdc fixture's definition) is discharged
//! by a pair of programs together, so each side of its only pair is kept.

use crate::flow_support;

use flow_support::flow;
use kink_flow::{
    FlowManifest, FrontEnd, MutationList,
    cli::{CommandFiles, EXIT_UNASKED, EXIT_YES, FlowCommand},
    dispatch,
    lock::LOCK_FILE,
    prune::CorpusLists,
    results::CACHE_DIRECTORY,
    search::{REPORT_FILE, RunMode, RunOptions, run_with},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const MANIFEST: &str = r#"[spec]
entry = "calc.k"
main_module = "CALC"
syntax_module = "CALC-SYNTAX"

[[program]]
id = "a1"
text = "1 + 2"

[[program]]
id = "a2"
text = "3 + 4"

[[program]]
id = "s1"
text = "5 - 1"

[[program]]
id = "s2"
text = "4 - 2"

[[program]]
id = "m1"
text = "2 * 3"

[[program]]
id = "m2"
text = "4 * 5"
"#;

const MUTATIONS: &str = r#"[[mutation]]
id = "add-becomes-sub"
misunderstanding = "addition evaluates as subtraction"
  [[mutation.edit]]
  rule = "add"
  find = "I1 +Int I2"
  replace = "I1 -Int I2"

[[mutation]]
id = "sub-off-by-one"
misunderstanding = "subtraction subtracts one more"
  [[mutation.edit]]
  line = 23
  find = "I1 -Int I2"
  replace = "I1 -Int I2 -Int 1"

[[mutation]]
id = "mul-becomes-add"
misunderstanding = "multiplication evaluates as addition"
  [[mutation.edit]]
  rule = "mul"
  find = "I1 *Int I2"
  replace = "I1 +Int I2"

[[mutation]]
id = "mul-never-ends"
misunderstanding = "multiplication counts its left operand up and never ends"
  [[mutation.edit]]
  rule = "mul"
  find = "=> I1 *Int I2"
  replace = "=> (I1 +Int 1) * I2"
"#;

const PATTERNS: &str = r#"[[pattern]]
id = "sub-four"
pattern = "<k> 4 </k>"
programs = ["s1"]

[[pattern]]
id = "above-two"
pattern = "<k> I:Int </k> requires I >Int 2"
"#;

/// A fresh corpus for one test, under the target's temporary directory.
fn corpus(name: &str) -> PathBuf {
    corpus_of(name, MANIFEST, PATTERNS)
}

/// A fresh corpus of `manifest` and `patterns` with the calc definition and mutations.
fn corpus_of(name: &str, manifest: &str, patterns: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-prune-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::copy(flow("calc").join("calc.k"), dir.join("calc.k")).unwrap();
    fs::write(dir.join("FLOW.toml"), manifest).unwrap();
    fs::write(dir.join("MUTATIONS.toml"), MUTATIONS).unwrap();
    fs::write(dir.join("PATTERNS.toml"), patterns).unwrap();
    dir
}

/// `kink-flow prune` through the library, with the files `files` gives.
fn prune(dir: &Path, files: CommandFiles, options: &[&str]) -> (Value, u8) {
    prune_with(dir, files, options, None)
}

/// [`prune`], with what a front end states of the corpus's own lists.
fn prune_with(
    dir: &Path,
    files: CommandFiles,
    options: &[&str],
    lists: Option<CorpusLists>,
) -> (Value, u8) {
    let options = options.iter().map(|o| (*o).to_owned()).collect::<Vec<_>>();
    let mut command = FlowCommand::parse("prune", files, &options).unwrap();
    if let Some(lists) = lists {
        command.set_corpus_lists(lists);
    }
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).unwrap()
}

/// What a prune document decides, without its evidence: each case redundant alone with whether
/// the removable set removes it and what kept it there, the removable set, and each kept case
/// with its reasons. A lazy report and a `--full` one decide the same.
fn decisions(document: &Value) -> Value {
    json!({
        "redundant": document["redundant"]
            .as_array()
            .unwrap_or_else(|| panic!("no report: {document:#}"))
            .iter()
            .map(|entry| json!({
                "case": entry["case"],
                "removable": entry["removable"],
                "kept_for": entry["kept_for"],
            }))
            .collect::<Vec<_>>(),
        "removable": document["removable"]["cases"],
        "kept": document["kept"],
    })
}

fn every_file(dir: &Path) -> CommandFiles {
    CommandFiles {
        mutations: Some(dir.join("MUTATIONS.toml")),
        patterns: Some(dir.join("PATTERNS.toml")),
        templates: None,
    }
}

fn ids(value: &Value) -> Vec<&str> {
    value
        .as_array()
        .unwrap_or_else(|| panic!("not a list: {value}"))
        .iter()
        .map(|id| id.as_str().unwrap())
        .collect()
}

fn entry<'d>(list: &'d Value, case: &str) -> &'d Value {
    list.as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["case"] == case)
        .unwrap_or_else(|| panic!("no entry for {case}: {list:#}"))
}

fn family<'d>(document: &'d Value, name: &str) -> &'d Value {
    document["families"]
        .as_array()
        .unwrap()
        .iter()
        .find(|family| family["family"] == name)
        .unwrap()
}

/// A corpus of the mcdc fixture's definition with `[coverage] mcdc` selecting `both` (A
/// andThenBool B) and the programs `programs` (each `(id, text)`).
fn mcdc_corpus(name: &str, programs: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-prune-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::copy(flow("mcdc").join("mcdc.k"), dir.join("mcdc.k")).unwrap();
    let mut manifest = "[coverage]\nmcdc = [\"MCDC.both\"]\n\n[spec]\nentry = \"mcdc.k\"\n\
                        main_module = \"MCDC\"\nsyntax_module = \"MCDC-SYNTAX\"\n"
        .to_owned();
    for (id, text) in programs {
        manifest.push_str(&format!(
            "\n[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n"
        ));
    }
    fs::write(dir.join("FLOW.toml"), manifest).unwrap();
    dir
}

const BOTH_A: &str = "requirement:MCDC.both:A:Bool:mcdc";

/// FB54-PRUNE, PRUNE-MCDC-PAIR: A of `both` has one unique-cause pair, `x`'s (true, true),
/// where the condition holds, with `y`'s (false, true), where it is refuted; no other program
/// gives either. Its covering list names both, but neither discharges it alone, so both are
/// kept as its sole dischargers, though every other obligation `y` discharges has another
/// discharger (`z`'s (true, false) and `w`'s (false, false) are refuted too, and `w` has A
/// false). With `y2` also giving (false, true), `y` and `y2` are each redundant alone, each
/// naming the pair that holds without it, and the walk removes `y2` and keeps `y`. Lazily and
/// with `--full` the decisions are the same.
#[test]
fn each_side_of_a_unique_cause_pair_is_kept() {
    let programs = [
        ("x", "both(true, true)"),
        ("y", "both(false, true)"),
        ("z", "both(true, false)"),
        ("w", "both(false, false)"),
    ];
    let sole = json!({"reason": "sole-discharger", "family": "requirements", "id": BOTH_A});
    let dir = mcdc_corpus("mcdc-pair", &programs);
    let (lazy, status) = prune(&dir, CommandFiles::default(), &[]);
    assert_eq!(status, EXIT_YES, "{lazy:#}");
    let (full, status) = prune(&dir, CommandFiles::default(), &["--full"]);
    assert_eq!(status, EXIT_YES, "{full:#}");
    assert_eq!(decisions(&lazy), decisions(&full));
    for case in ["x", "y"] {
        let kept = entry(&full["kept"], case);
        assert!(
            kept["reasons"].as_array().unwrap().contains(&sole),
            "{kept:#}"
        );
    }
    assert_eq!(
        entry(&full["kept"], "y")["reasons"],
        json!([sole]),
        "{full:#}"
    );
    assert_eq!(ids(&full["removable"]["cases"]), ["w"], "{full:#}");

    let dir = mcdc_corpus(
        "mcdc-pair-side",
        &[
            programs.as_slice(),
            &[("y2", "both(false, true) ; both(false, true)")],
        ]
        .concat(),
    );
    let (lazy, status) = prune(&dir, CommandFiles::default(), &[]);
    assert_eq!(status, EXIT_YES, "{lazy:#}");
    let (full, status) = prune(&dir, CommandFiles::default(), &["--full"]);
    assert_eq!(status, EXIT_YES, "{full:#}");
    assert_eq!(decisions(&lazy), decisions(&full));
    assert_eq!(ids(&full["removable"]["cases"]), ["w", "y2"], "{full:#}");
    let y = entry(&full["redundant"], "y");
    assert_eq!(y["removable"], false, "{y:#}");
    // Once the walk removed `w` and `y2`, `y` is also A's only reached-false case.
    assert!(y["kept_for"].as_array().unwrap().contains(&sole), "{y:#}");
    let pair = |refuted: &str| {
        json!({"family": "requirements", "id": BOTH_A,
               "pairs": [{"held": ["x"], "refuted": [refuted]}], "complete": true})
    };
    assert!(
        y["obligations"].as_array().unwrap().contains(&pair("y2")),
        "{y:#}"
    );
    let y2 = entry(&full["redundant"], "y2");
    assert!(
        y2["obligations"].as_array().unwrap().contains(&pair("y")),
        "{y2:#}"
    );
    let text = kink_flow::prune::text_rendering(&full).unwrap();
    assert!(
        text.contains(&format!(
            "requirements {BOTH_A} (also the pair held by x and refuted by y2)"
        )),
        "{text}"
    );
}

/// The unobservable fixture's `plain.k` (`emit` adds to `<out>`, `note` sets `<scratch>`) with
/// three projections: `out` and `scratch`, each comparing one cell and judged per program, and
/// `all`, comparing both, which is the run's own observation. `scratch`'s domain is `noted`
/// alone. `both-offset` changes both cells.
const PROJECTED: &str = r#"[spec]
entry = "plain.k"
main_module = "UNOBS"
syntax_module = "UNOBS-SYNTAX"

[[projection]]
name = "out"
compare = ["out"]

[[projection]]
name = "scratch"
compare = ["scratch"]
domain = ["noted"]

[[projection]]
name = "all"
compare = ["out", "scratch"]

[[program]]
id = "noted"
text = "note(5)"

[[program]]
id = "emitted"
text = "emit(3)"

[[program]]
id = "emitted2"
text = "emit(4)"

[[program]]
id = "mixed"
text = "emit(1) ; note(2)"
"#;

const PROJECTED_MUTATIONS: &str = r#"[[mutation]]
id = "note-offset"
misunderstanding = "note records its argument plus one"
  [[mutation.edit]]
  rule = "note"
  find = "_ => I </scratch>"
  replace = "_ => I +Int 1 </scratch>"

[[mutation]]
id = "emit-offset"
misunderstanding = "emit adds its argument plus one"
  [[mutation.edit]]
  rule = "emit"
  find = "O => O +Int I </out>"
  replace = "O => O +Int I +Int 1 </out>"

[[mutation]]
id = "both-offset"
misunderstanding = "emit and note each record one more"
  [[mutation.edit]]
  rule = "emit"
  find = "O => O +Int I </out>"
  replace = "O => O +Int I +Int 1 </out>"
  [[mutation.edit]]
  rule = "note"
  find = "_ => I </scratch>"
  replace = "_ => I +Int 1 </scratch>"
"#;

/// A fresh corpus of `plain.k` with `manifest` and the projected mutations.
fn projected_corpus(name: &str, manifest: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-prune-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::copy(flow("unobservable").join("plain.k"), dir.join("plain.k")).unwrap();
    fs::write(dir.join("FLOW.toml"), manifest).unwrap();
    fs::write(dir.join("MUTATIONS.toml"), PROJECTED_MUTATIONS).unwrap();
    dir
}

fn mutations_only(dir: &Path) -> CommandFiles {
    CommandFiles {
        mutations: Some(dir.join("MUTATIONS.toml")),
        ..CommandFiles::default()
    }
}

/// PJ-34: prune reads a grammar mutation as `run`'s default search judges it. Under a `[stop]`
/// the baseline's run of each case reaches, the mutant that spells `+` as `plus` rejects both
/// cases at parse, so `run`'s first-kill search kills it by its reparse, and its row states both
/// cases' verdicts: prune reads that row whole and asks none of its cells, so `add` and `add2`
/// are each other's alternative, and the walk removes `add2`. `run --full` judges a grammar
/// mutation as the first-kill search does, every case with its cell (R3), so `prune --full`
/// decides as the lazy report does.
#[test]
fn a_grammar_mutation_is_read_from_its_reparse() {
    let manifest = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\nsyntax_module = \"CALC-SYNTAX\"\n\n\
                    [stop]\nbefore = [\"CALC.add\"]\n\n\
                    [[program]]\nid = \"add\"\ntext = \"1 + 2\"\n\n\
                    [[program]]\nid = \"add2\"\ntext = \"3 + 4\"\n";
    let dir = corpus_of("grammar", manifest, PATTERNS);
    fs::write(
        dir.join("MUTATIONS.toml"),
        "[[mutation]]\nid = \"plus-literal\"\nmisunderstanding = \"addition is spelled plus\"\n\
         \x20 [[mutation.edit]]\n  production = \"add\"\n  find = \"\\\"+\\\"\"\n  \
         replace = \"\\\"plus\\\"\"\n",
    )
    .unwrap();
    let files = || CommandFiles {
        mutations: Some(dir.join("MUTATIONS.toml")),
        ..CommandFiles::default()
    };
    let (lazy, status) = prune(&dir, files(), &[]);
    assert_eq!(status, EXIT_YES, "{lazy:#}");
    let mutations = family(&lazy, "mutations");
    assert_eq!(mutations["obligations"], 1, "{mutations:#}");
    assert_eq!(mutations["complete"], true, "{mutations:#}");
    assert_eq!(
        lazy["accounting"]["cells"]["mutations"]["asked"], 0,
        "{lazy:#}"
    );
    assert_eq!(ids(&lazy["removable"]["cases"]), ["add2"], "{lazy:#}");
    assert!(
        entry(&lazy["redundant"], "add")["kept_for"]
            .as_array()
            .unwrap()
            .contains(&json!({"reason": "sole-discharger", "family": "mutations",
                              "id": "plus-literal"})),
        "{lazy:#}"
    );
    let (full, status) = prune(&dir, files(), &["--full"]);
    assert_eq!(status, EXIT_YES, "{full:#}");
    assert_eq!(decisions(&full), decisions(&lazy));
}

/// R3: prune reads a grammar mutation under each projection over the cases of its domain. In
/// steps.k, `-` made right-associative regroups `10 - 4 - 3` (`sub`), whose run then leaves
/// another result in `<k>` and counts the same steps: the default observation (`whole`) is killed
/// by `sub`, and `steps`, which compares `<steps>` alone, survives, every case judged. So `sub`
/// is the only discharger under `whole` and no discharger under `steps`, whose obligation no case
/// discharges; lazily and with `--full` the decisions are the same.
#[test]
fn a_grammar_mutation_is_read_under_each_projection() {
    let manifest = "[spec]\nentry = \"steps.k\"\nmain_module = \"STEPS\"\nsyntax_module = \"STEPS-SYNTAX\"\n\n\
                    [[projection]]\nname = \"whole\"\n\n\
                    [[projection]]\nname = \"steps\"\ncompare = [\"steps\"]\n\n\
                    [[program]]\nid = \"sub\"\ntext = \"10 - 4 - 3\"\n\n\
                    [[program]]\nid = \"one\"\ntext = \"5 - 2\"\n";
    let dir = corpus_of("grammar-projected", manifest, PATTERNS);
    fs::write(
        dir.join("steps.k"),
        kink_patch::repo::repo_text("kink/testdata/flow/steps/steps.k"),
    )
    .unwrap();
    fs::write(
        dir.join("MUTATIONS.toml"),
        "[[mutation]]\nid = \"right-sub\"\nmisunderstanding = \"subtraction groups to the right\"\n\
         \x20 [[mutation.edit]]\n  production = \"sub\"\n  find = \"> left:\"\n  \
         replace = \"> right:\"\n",
    )
    .unwrap();
    let files = || CommandFiles {
        mutations: Some(dir.join("MUTATIONS.toml")),
        ..CommandFiles::default()
    };
    let (lazy, status) = prune(&dir, files(), &[]);
    assert_eq!(status, EXIT_YES, "{lazy:#}");
    let (full, status) = prune(&dir, files(), &["--full"]);
    assert_eq!(status, EXIT_YES, "{full:#}");
    assert_eq!(decisions(&full), decisions(&lazy));
    for document in [&lazy, &full] {
        let mutations = family(document, "mutations");
        assert_eq!(mutations["obligations"], 2, "{mutations:#}");
        assert_eq!(mutations["discharged"], 1, "{mutations:#}");
        let reasons = entry(&document["kept"], "sub")["reasons"].clone();
        assert!(
            reasons.as_array().unwrap().contains(&json!({
                "reason": "sole-discharger", "family": "mutations", "id": "right-sub",
                "projection": "whole"
            })),
            "{document:#}"
        );
        assert!(
            !reasons
                .as_array()
                .unwrap()
                .iter()
                .any(|reason| reason["projection"] == "steps"),
            "{document:#}"
        );
    }
}

/// Two K flows of calc on one corpus root (PJ-31): `add` reads every case and lists a mutation
/// of addition, `mul` reads `m1.calc` and `a2.calc` and lists a mutation of multiplication.
fn two_flows(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-prune-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("corpus")).unwrap();
    for (file, text) in [
        ("a1.calc", "1 + 2"),
        ("a2.calc", "3 + 4"),
        ("m1.calc", "2 * 3"),
    ] {
        fs::write(dir.join("corpus").join(file), text).unwrap();
    }
    let spec = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\nsyntax_module = \
                \"CALC-SYNTAX\"\n\n[corpus]\nroot = \"../corpus\"\n\n";
    let mutation = |id: &str, rule: &str, find: &str, replace: &str| {
        format!(
            "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"{id}\"\n  [[mutation.edit]]\n  \
             rule = \"{rule}\"\n  find = \"{find}\"\n  replace = \"{replace}\"\n"
        )
    };
    for (flow, programs, list, mutations) in [
        (
            "add",
            "[[program]]\nfiles = \"*.calc\"\n",
            "ADD.toml",
            mutation("add-becomes-sub", "add", "I1 +Int I2", "I1 -Int I2"),
        ),
        (
            "mul",
            "[[program]]\nfiles = \"m*.calc\"\n\n[[program]]\nfiles = \"a2*.calc\"\n",
            "MUL.toml",
            mutation("mul-becomes-add", "mul", "I1 *Int I2", "I1 +Int I2"),
        ),
    ] {
        let directory = dir.join(flow);
        fs::create_dir_all(&directory).unwrap();
        fs::copy(
            flow_support::flow("calc").join("calc.k"),
            directory.join("calc.k"),
        )
        .unwrap();
        fs::write(
            directory.join("FLOW.toml"),
            format!("{spec}[mutations]\nlists = [\"{list}\"]\n\n{programs}"),
        )
        .unwrap();
        fs::write(directory.join(list), mutations).unwrap();
    }
    dir
}

/// `kink-flow` in `dir` with `args`: the exit status, stdout and stderr.
fn kink_flow(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// PJ-31: `check FLOW.toml FLOW.toml...` checks each K flow named; a KRS flow, which only `krs
/// kink` binds, is an other flow of each and is not checked itself, as `--with` read it.
#[test]
fn check_names_a_krs_flow_without_checking_it() {
    let dir = two_flows("check-krs");
    fs::create_dir_all(dir.join("krs")).unwrap();
    fs::write(
        dir.join("krs/FLOW.toml"),
        "[spec]\nkrs = { package = \"story\", definition = \"main\" }\n\n[corpus]\nroot = \
         \"../corpus\"\n\n[[program]]\nfiles = \"*.calc\"\n",
    )
    .unwrap();
    let (code, stdout, stderr) = kink_flow(&dir, &["check", "add/FLOW.toml", "krs/FLOW.toml"]);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    let document: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(document.get("flows"), None, "{document:#}");
    assert_eq!(
        document["with"],
        json!([{"flow": "krs/FLOW.toml", "outcome": "ok", "definition": "main", "detail": null}]),
        "{document:#}"
    );
    let (code, stdout, stderr) = kink_flow(
        &dir,
        &["check", "add/FLOW.toml", "mul/FLOW.toml", "krs/FLOW.toml"],
    );
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    let document: Value = serde_json::from_str(&stdout).unwrap();
    let flows = document["flows"].as_array().unwrap();
    assert_eq!(
        flows
            .iter()
            .map(|flow| flow["flow"].clone())
            .collect::<Vec<_>>(),
        ["add/FLOW.toml", "mul/FLOW.toml"],
        "{document:#}"
    );
    assert_eq!(
        flows[1]["with"].as_array().unwrap().len(),
        2,
        "{document:#}"
    );
}

/// PJ-31: the flows of one prune read one corpus root and each names its mutation lists; a
/// flow on another root, one that names no list, and a record or cache with several flows
/// refuse the command (exit 2), naming the flow.
#[test]
fn flows_on_other_roots_or_without_lists_are_refused() {
    let dir = two_flows("two-flows-refused");
    fs::create_dir_all(dir.join("own")).unwrap();
    fs::copy(dir.join("add/calc.k"), dir.join("own/calc.k")).unwrap();
    fs::copy(dir.join("add/ADD.toml"), dir.join("own/ADD.toml")).unwrap();
    fs::write(dir.join("own/x.calc"), "1 + 1").unwrap();
    fs::write(
        dir.join("own/FLOW.toml"),
        "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\nsyntax_module = \"CALC-SYNTAX\"\n\n\
         [mutations]\nlists = [\"ADD.toml\"]\n\n[[program]]\nfiles = \"*.calc\"\n",
    )
    .unwrap();
    let (code, stdout, stderr) = kink_flow(&dir, &["prune", "add/FLOW.toml", "own/FLOW.toml"]);
    assert_eq!(code, Some(i32::from(EXIT_UNASKED)), "{stdout}{stderr}");
    let document: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(document["refused"]["flow"], "own/FLOW.toml", "{document:#}");
    assert_eq!(document["refused"]["family"], "flows", "{document:#}");

    let unlisted = fs::read_to_string(dir.join("mul/FLOW.toml"))
        .unwrap()
        .replace("[mutations]\nlists = [\"MUL.toml\"]\n", "");
    fs::write(dir.join("mul/FLOW.toml"), unlisted).unwrap();
    let (code, stdout, stderr) = kink_flow(&dir, &["prune", "add/FLOW.toml", "mul/FLOW.toml"]);
    assert_eq!(code, Some(i32::from(EXIT_UNASKED)), "{stdout}{stderr}");
    let document: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(document["refused"]["flow"], "mul/FLOW.toml", "{document:#}");
    assert_eq!(document["refused"]["family"], "mutations", "{document:#}");

    let (code, stdout, stderr) = kink_flow(
        &dir,
        &["prune", "add/FLOW.toml", "mul/FLOW.toml", "--cache", "c"],
    );
    assert_eq!(code, Some(i32::from(EXIT_UNASKED)), "{stdout}{stderr}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(stderr.contains("a prune of several flows"), "{stderr}");
}

mod kink_tier {
    use super::*;

    /// PJ-31: `prune FLOW.toml FLOW.toml...` decides over every flow given. Alone, `add` removes
    /// `a2.calc` (its add kill and add coverage are also `a1.calc`'s); with `mul`, which reads
    /// `a2.calc` as its only case that adds, `a2.calc` is kept for `mul`, and `a1.calc` is removable
    /// instead. Every reason names its flow; lazily and with `--full` the decisions are the same; one
    /// flow named alone gives that flow's document, its lists named from `[mutations] lists`.
    #[test]
    #[ignore = "kink"]
    fn a_case_is_removable_only_when_every_flow_given_lets_it_go() {
        let dir = two_flows("two-flows");
        let (code, stdout, stderr) = kink_flow(&dir, &["prune", "add/FLOW.toml"]);
        assert_eq!(code, Some(0), "{stdout}{stderr}");
        let alone: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(alone["removable"]["cases"], json!(["a2.calc"]), "{alone:#}");
        assert_eq!(
            family(&alone, "mutations")["list"],
            json!({"path": null, "corpus_own": true, "declared": ["ADD.toml"]})
        );
        assert!(!stdout.contains("\"flow\""), "{alone:#}");

        let (code, stdout, stderr) = kink_flow(&dir, &["prune", "add/FLOW.toml", "mul/FLOW.toml"]);
        assert_eq!(code, Some(0), "{stdout}{stderr}");
        let joint: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(joint["cases"], 3, "{joint:#}");
        assert_eq!(joint["removable"]["order"], "reverse-flow-manifest");
        assert_eq!(joint["removable"]["cases"], json!(["a1.calc"]), "{joint:#}");
        // a2.calc is not even redundant alone: mul keeps it against the whole root.
        assert!(
            joint["redundant"]
                .as_array()
                .unwrap()
                .iter()
                .all(|entry| entry["case"] != "a2.calc"),
            "{joint:#}"
        );
        let kept = entry(&joint["kept"], "a2.calc");
        assert!(
            kept["reasons"]
                .as_array()
                .unwrap()
                .iter()
                .all(|reason| reason["flow"] == "mul/FLOW.toml"),
            "{joint:#}"
        );
        assert!(
            kept["reasons"]
                .as_array()
                .unwrap()
                .iter()
                .any(|reason| reason["reason"] == "sole-discharger"),
            "{joint:#}"
        );
        assert_eq!(
            kept["classes"],
            json!([{"flow": "add/FLOW.toml", "class": "comparable"},
               {"flow": "mul/FLOW.toml", "class": "comparable"}])
        );
        // m1.calc is mul's only killer of its mutation.
        assert!(
            entry(&joint["kept"], "m1.calc")["reasons"]
                .as_array()
                .unwrap()
                .iter()
                .any(|reason| reason
                    == &json!({"reason": "sole-discharger", "family": "mutations",
                           "id": "mul-becomes-add", "flow": "mul/FLOW.toml"})),
            "{joint:#}"
        );
        assert_eq!(joint["scope"]["flow_only"], false);
        assert_eq!(
            joint["scope"]["flows"],
            json!([{"flow": "add/FLOW.toml", "corpus_root": "../corpus"},
               {"flow": "mul/FLOW.toml", "corpus_root": "../corpus"}])
        );
        assert_eq!(
            joint["flows"]
                .as_array()
                .unwrap()
                .iter()
                .map(|flow| flow["flow"].clone())
                .collect::<Vec<_>>(),
            ["add/FLOW.toml", "mul/FLOW.toml"]
        );
        assert!(
            joint["limits"]
                .as_array()
                .unwrap()
                .iter()
                .any(|limit| limit["limit"] == "flows")
        );

        let (code, stdout, stderr) =
            kink_flow(&dir, &["prune", "add/FLOW.toml", "mul/FLOW.toml", "--full"]);
        assert_eq!(code, Some(0), "{stdout}{stderr}");
        let full: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(full["mode"], "full");
        assert_eq!(decisions(&full), decisions(&joint));

        let (code, text, stderr) = kink_flow(
            &dir,
            &[
                "prune",
                "add/FLOW.toml",
                "mul/FLOW.toml",
                "--output",
                "text",
            ],
        );
        assert_eq!(code, Some(0), "{text}{stderr}");
        assert!(
        text.starts_with(
            "3 cases: 1 redundant alone, 1 removable together (in reverse-flow-manifest order): \
             a1.calc\n"
        ),
        "{text}"
    );
        assert!(
            text.contains("the only discharger of mul/FLOW.toml: mutations mul-becomes-add"),
            "{text}"
        );
        assert!(
            text.contains("  mul/FLOW.toml: mutations: 1 obligations"),
            "{text}"
        );

        // Two manifests in one directory share its cache (`.kink-flow`), both sessions open at once.
        let beside = fs::read_to_string(dir.join("mul/FLOW.toml")).unwrap();
        fs::write(
            dir.join("add/MUL.toml"),
            fs::read(dir.join("mul/MUL.toml")).unwrap(),
        )
        .unwrap();
        fs::write(dir.join("add/FLOW-mul.toml"), beside).unwrap();
        let (code, stdout, stderr) =
            kink_flow(&dir, &["prune", "add/FLOW.toml", "add/FLOW-mul.toml"]);
        assert_eq!(code, Some(0), "{stdout}{stderr}");
        let shared: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(
            shared["removable"]["cases"],
            json!(["a1.calc"]),
            "{shared:#}"
        );
    }

    /// PJ-12: in a flow that declares `[[projection]]` a kill obligation is a (mutation,
    /// projection) pair. `noted` kills `note-offset` and `both-offset` under `scratch`, and is the
    /// only case of `scratch`'s domain that does: `mixed` changes `<scratch>` too, but outside the
    /// domain it gives no kill under `scratch`. So `noted` is kept as their only discharger under
    /// `scratch`, though `mixed` kills both under `all`; without projections (the same corpus, the
    /// row's own obligations) `mixed` stands in for it and `noted` is removable. `mixed` is kept
    /// by coverage (it alone fires `seq`); `emitted` and `emitted2` are each other's and `mixed`'s
    /// alternatives under `out` and `all`. Lazily and with `--full` the decisions are the same, a
    /// cell asked once answers every projection, and a second lazy report runs no mutant.
    #[test]
    #[ignore = "kink"]
    fn a_kill_obligation_is_a_mutation_under_a_projection() {
        let dir = projected_corpus("projected", PROJECTED);
        let lines = std::sync::Mutex::new(Vec::<String>::new());
        let progress = |line: &str| lines.lock().unwrap().push(line.to_owned());
        let manifest = || FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let command = |options: &[&str]| {
            let options = options.iter().map(|o| (*o).to_owned()).collect::<Vec<_>>();
            FlowCommand::parse("prune", mutations_only(&dir), &options).unwrap()
        };
        let (lazy, status) = dispatch(
            manifest(),
            command(&[]),
            FrontEnd {
                progress: Some(&progress),
                ..FrontEnd::default()
            },
        )
        .unwrap();
        assert_eq!(status, EXIT_YES, "{lazy:#}");
        let (full, status) = prune(&dir, mutations_only(&dir), &["--full"]);
        assert_eq!(status, EXIT_YES, "{full:#}");
        assert_eq!(decisions(&lazy), decisions(&full));
        assert_eq!(
            ids(&full["removable"]["cases"]),
            ["emitted", "emitted2"],
            "{full:#}"
        );
        // Three mutations under three projections; `note-offset` survives under `out` and
        // `emit-offset` under `scratch`.
        let mutations = family(&full, "mutations");
        assert_eq!(mutations["obligations"], 9, "{mutations:#}");
        assert_eq!(mutations["discharged"], 7, "{mutations:#}");
        let sole = |id: &str| {
            json!({"reason": "sole-discharger", "family": "mutations", "id": id,
               "projection": "scratch"})
        };
        assert_eq!(
            entry(&full["kept"], "noted")["reasons"],
            json!([sole("note-offset"), sole("both-offset")]),
            "{full:#}"
        );
        // `mixed` is no discharger under `scratch`, outside its domain; under `all` it is one.
        let emitted = entry(&full["redundant"], "emitted");
        assert!(
            emitted["obligations"].as_array().unwrap().contains(&json!({
                "family": "mutations", "id": "both-offset", "projection": "all",
                "others": ["noted", "emitted2", "mixed"], "complete": true
            })),
            "{emitted:#}"
        );
        let text = kink_flow::prune::text_rendering(&full).unwrap();
        assert!(
            text.contains("noted: the only discharger of mutations note-offset under scratch"),
            "{text}"
        );
        // Lazily, every cell is asked once whatever the projections that read it: the matrix is
        // (mutation, case) cells, and an answer one projection asked is read again for another.
        let cells = &lazy["accounting"]["cells"]["mutations"];
        assert_eq!(cells["matrix"], 12, "{cells:#}");
        let lines = lines.into_inner().unwrap();
        assert!(
            lines
                .iter()
                .any(|line| line.ends_with("(asked for another projection)")),
            "{lines:#?}"
        );
        assert!(
            lines
                .iter()
                .any(|line| line.starts_with("prune: mutations `") && line.contains("` under `")),
            "{lines:#?}"
        );
        let (again, status) = prune(&dir, mutations_only(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{again:#}");
        assert_eq!(decisions(&again), decisions(&lazy));
        assert_eq!(
            again["accounting"]["mutations"]["outcome_cache"]["records_written"], 0,
            "{:#}",
            again["accounting"]
        );

        // The same corpus without projections: the row's own obligations, `mixed` stands in for
        // `noted`, and no entry names a projection.
        let plain = PROJECTED
            .split("[[program]]")
            .enumerate()
            .map(|(at, part)| {
                if at == 0 {
                    part.split("[[projection]]").next().unwrap().to_owned()
                } else {
                    format!("[[program]]{part}")
                }
            })
            .collect::<String>();
        let dir = projected_corpus("projected-plain", &plain);
        let (unprojected, status) = prune(&dir, mutations_only(&dir), &["--full"]);
        assert_eq!(status, EXIT_YES, "{unprojected:#}");
        assert_eq!(
            ids(&unprojected["removable"]["cases"]),
            ["noted", "emitted", "emitted2"],
            "{unprojected:#}"
        );
        assert!(
            entry(&unprojected["redundant"], "noted")["obligations"]
                .as_array()
                .unwrap()
                .contains(
                    &json!({"family": "mutations", "id": "note-offset", "others": ["mixed"],
                              "complete": true})
                ),
            "{unprojected:#}"
        );
        assert!(!unprojected.to_string().contains("\"projection\""));
    }

    /// A removable case that the corpus record names as a killer is flagged with the rows its
    /// removal moves; the record and the stored run report are left as they were. The record here is
    /// one whose killer of `add-becomes-sub` is `a2`, as a record written while `a2` was the first
    /// adding program would be.
    #[test]
    #[ignore = "kink"]
    fn a_removable_recorded_killer_is_flagged() {
        let dir = corpus("lock");
        let lock = dir.join(LOCK_FILE);
        let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
        let (_, ok) = run_with(
            &manifest,
            &list,
            &RunOptions {
                lock: Some(lock.clone()),
                compile_workers: Some(1),
                ..RunOptions::default()
            },
            RunMode::Search,
        );
        assert!(ok);
        let recorded = fs::read_to_string(&lock).unwrap();
        assert!(recorded.contains("killer = \"a1\""), "{recorded}");
        fs::write(
            &lock,
            recorded.replace("killer = \"a1\"", "killer = \"a2\""),
        )
        .unwrap();
        let before = fs::read(&lock).unwrap();
        let report = dir.join(CACHE_DIRECTORY).join(REPORT_FILE);
        let stored = fs::read(&report).unwrap();
        let (document, status) = prune(&dir, every_file(&dir), &["--lock", lock.to_str().unwrap()]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        assert_eq!(ids(&document["removable"]["cases"]), ["a2", "s2"]);
        assert_eq!(
            document["removable"]["lock"],
            json!([{"case": "a2", "rows": {"run": ["add-becomes-sub"]}}])
        );
        assert_eq!(
            entry(&document["redundant"], "a2")["lock"],
            json!({"run": ["add-becomes-sub"]})
        );
        assert_eq!(entry(&document["redundant"], "s2")["lock"], Value::Null);
        assert_eq!(document["lock"]["sections"], json!(["run"]));
        // The lazy search tried the recorded killer a2 first; the full report decides the same.
        let (full, status) = prune(
            &dir,
            every_file(&dir),
            &["--full", "--lock", lock.to_str().unwrap()],
        );
        assert_eq!(status, EXIT_YES, "{full:#}");
        assert_eq!(decisions(&full), decisions(&document));
        assert_eq!(full["removable"]["lock"], document["removable"]["lock"]);
        assert_eq!(fs::read(&lock).unwrap(), before);
        assert_eq!(fs::read(&report).unwrap(), stored);
    }

    /// A second killer the walk had removed is searched past: `a3` adds too and a pattern claims it.
    /// Judging `a1` (the first-kill search's killer of `add-becomes-sub`) alone finds `a2`, the next
    /// adding program; the walk removes `a2` (`a1` still kills), and at `a1` the one known killer
    /// kept is `a1` itself, so the walk asks on and finds `a3`, which it never asked before: `a1` is
    /// removable. The full report decides the same.
    #[test]
    #[ignore = "kink"]
    fn the_walk_searches_past_a_removed_second_killer() {
        const MANIFEST3: &str = r#"[spec]
entry = "calc.k"
main_module = "CALC"
syntax_module = "CALC-SYNTAX"

[[program]]
id = "a1"
text = "1 + 2"

[[program]]
id = "a2"
text = "3 + 4"

[[program]]
id = "a3"
text = "2 + 2"

[[program]]
id = "s1"
text = "5 - 1"

[[program]]
id = "s2"
text = "4 - 2"

[[program]]
id = "m1"
text = "2 * 3"

[[program]]
id = "m2"
text = "4 * 5"
"#;
        let patterns = format!(
            "{PATTERNS}\n[[pattern]]\nid = \"two-plus-two\"\npattern = \"<k> 4 </k>\"\n\
         programs = [\"a3\"]\n"
        );
        let dir = corpus_of("removed-second", MANIFEST3, &patterns);
        let (lazy, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{lazy:#}");
        assert_eq!(
            ids(&lazy["removable"]["cases"]),
            ["a1", "a2", "s2"],
            "{lazy:#}"
        );
        let a1 = entry(&lazy["redundant"], "a1");
        assert_eq!(a1["removable"], true);
        assert!(
            a1["obligations"].as_array().unwrap().contains(&json!({
                "family": "mutations", "id": "add-becomes-sub", "others": ["a2", "a3"],
                "complete": false
            })),
            "{a1:#}"
        );
        let (full, status) = prune(&dir, every_file(&dir), &["--full"]);
        assert_eq!(status, EXIT_YES, "{full:#}");
        assert_eq!(decisions(&lazy), decisions(&full));
        let lazy_cells = &lazy["accounting"]["cells"]["mutations"];
        assert_eq!(lazy_cells["matrix"], 28, "{lazy_cells:#}");
        assert!(
            lazy_cells["searched"].as_u64().unwrap() + lazy_cells["asked"].as_u64().unwrap() < 28,
            "{lazy_cells:#}"
        );
    }

    /// A flow that names its corpus root reads cases other flows may read, so its report says that
    /// it holds for this flow alone, in the document (`scope`) and in one line of the text; its
    /// decisions are those of the same flow with the cases in its own directory, whose document has
    /// no `scope` and whose text has no such line.
    #[test]
    #[ignore = "kink"]
    fn a_flow_that_names_its_corpus_root_says_its_report_holds_for_this_flow_alone() {
        let own = corpus("scope-own");
        let (own_document, status) = prune(&own, every_file(&own), &[]);
        assert_eq!(status, EXIT_YES, "{own_document:#}");
        assert!(own_document.get("scope").is_none(), "{own_document:#}");
        let own_text = kink_flow::prune::text_rendering(&own_document).unwrap();
        assert!(!own_text.contains("this flow alone"), "{own_text}");

        let manifest = MANIFEST.replacen(
            "\n[[program]]",
            "\n[corpus]\nroot = \".\"\n\n[[program]]",
            1,
        );
        assert_ne!(manifest, MANIFEST);
        let dir = corpus_of("scope-root", &manifest, PATTERNS);
        let (document, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        let detail = "the cases are read from the corpus root `.`, which other flows may name: the \
                  report holds for this flow alone, and a case redundant here may be the only \
                  discharger of another flow's obligation";
        assert_eq!(
            document["scope"],
            json!({"flow_only": true, "corpus_root": ".", "detail": detail})
        );
        assert_eq!(decisions(&document), decisions(&own_document));
        let text = kink_flow::prune::text_rendering(&document).unwrap();
        let lines = text.lines().collect::<Vec<_>>();
        assert_eq!(lines[1], format!("note: {detail}"), "{text}");
        assert_eq!(
            text.replace(&format!("note: {detail}\n"), ""),
            own_text.replace("scope-own", "scope-root"),
            "{text}"
        );
    }

    /// A second lazy report asks the same cells as the first, each from the outcome cache: no
    /// mutant runs and no record is written.
    #[test]
    #[ignore = "kink"]
    fn a_second_lazy_report_runs_no_mutant() {
        let dir = corpus("again");
        let (first, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{first:#}");
        let (second, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{second:#}");
        assert_eq!(decisions(&first), decisions(&second));
        let cells = &second["accounting"]["cells"]["mutations"];
        assert_eq!(
            cells["asked"],
            first["accounting"]["cells"]["mutations"]["asked"]
        );
        assert_eq!(cells["from_cache"], cells["asked"], "{cells:#}");
        assert_eq!(
            second["accounting"]["mutations"]["outcome_cache"]["records_written"], 0,
            "{:#}",
            second["accounting"]
        );
    }

    /// A family whose input is absent is skipped, and the document says so: with no pattern list
    /// (none named, none declared) the pattern family, and with no mutation list (a front end's
    /// layout with none) the mutation family. Without the patterns nothing claims `s1`, so it is
    /// redundant alone; without the mutations nothing is unknown, so `m1` and `m2` are each other's
    /// alternative.
    #[test]
    #[ignore = "kink"]
    fn a_missing_family_is_skipped() {
        let dir = corpus("skipped");
        let (document, status) = prune(
            &dir,
            CommandFiles {
                mutations: Some(dir.join("MUTATIONS.toml")),
                ..CommandFiles::default()
            },
            &[],
        );
        assert_eq!(status, EXIT_YES, "{document:#}");
        let patterns = family(&document, "patterns");
        assert_eq!(patterns["run"], false);
        assert_eq!(patterns["reason"], "no-patterns");
        assert!(entry(&document["redundant"], "s1")["obligations"].is_array());
        assert_eq!(ids(&document["removable"]["cases"]), ["a2", "s2"]);
        let files = || CommandFiles {
            mutations: Some(dir.join("MUTATIONS.toml")),
            ..CommandFiles::default()
        };
        let (full, _) = prune(&dir, files(), &["--full"]);
        assert_eq!(decisions(&full), decisions(&document));

        let (document, status) = prune(&dir, CommandFiles::default(), &[]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        let mutations = family(&document, "mutations");
        assert_eq!(mutations["run"], false);
        assert_eq!(mutations["reason"], "no-mutation-list");
        assert_eq!(document["unanswered"]["cells"], 0);
        assert_eq!(ids(&document["removable"]["cases"]), ["a2", "s2", "m2"]);
        assert_eq!(document["kept"], json!([]));
        let (full, _) = prune(&dir, CommandFiles::default(), &["--full"]);
        assert_eq!(decisions(&full), decisions(&document));
    }

    /// A removable case that the record names as a mutation's killer under a projection moves that
    /// row: `run --lock` records `emitted` as `both-offset`'s killer under `out` (the row's own
    /// killer is `noted`), and `prune --lock` names the row for `emitted`. The lazy search tries the
    /// recorded killers first, and decides as `--full` does.
    #[test]
    #[ignore = "kink"]
    fn a_removable_killer_under_a_projection_moves_its_row() {
        let dir = projected_corpus("projected-lock", PROJECTED);
        let lock = dir.join(LOCK_FILE);
        let (_, ok) = run_with(
            &FlowManifest::read(&dir.join("FLOW.toml")).unwrap(),
            &MutationList::read(&dir.join("MUTATIONS.toml")).unwrap(),
            &RunOptions {
                lock: Some(lock.clone()),
                compile_workers: Some(1),
                ..RunOptions::default()
            },
            RunMode::Search,
        );
        assert!(ok);
        let recorded = fs::read_to_string(&lock).unwrap();
        assert!(
            recorded.contains(
                "killer = \"noted\"\nprojections = [\n  { name = \"out\", status = \"killed\", \
             killer = \"emitted\" },"
            ),
            "{recorded}"
        );
        let before = fs::read(&lock).unwrap();
        let (document, status) = prune(
            &dir,
            mutations_only(&dir),
            &["--lock", lock.to_str().unwrap()],
        );
        assert_eq!(status, EXIT_YES, "{document:#}");
        let (full, _) = prune(
            &dir,
            mutations_only(&dir),
            &["--full", "--lock", lock.to_str().unwrap()],
        );
        assert_eq!(decisions(&full), decisions(&document));
        let rows = &entry(&document["redundant"], "emitted")["lock"]["run"];
        assert!(
            rows.as_array()
                .is_some_and(|rows| rows.contains(&json!("both-offset"))),
            "{recorded}\n{document:#}"
        );
        assert_eq!(fs::read(&lock).unwrap(), before);
    }

    /// The report of the whole corpus: `a1`, `a2` and `s2` are redundant alone; `a1` and `a2` are
    /// each other's only alternative, so the reverse walk removes `a2` and keeps `a1`; `s1` is kept
    /// by its claim, so `s2` is removable; `m1` and `m2` are kept by their unknown cells, though each
    /// is the other's alternative on everything else. The command exits 0, writes no lock and stores
    /// no run report.
    ///
    /// Lazily (no `--full`, on a fresh cache), the decisions are the full report's, and it asks
    /// fewer cells: each killer and hitter the searches found is judged alone by a second-killer
    /// (second-hitter) search, and the walk asks again only where the known second one is removed.
    #[test]
    #[ignore = "kink"]
    fn the_report_keeps_claims_unknowns_and_one_of_two_alternatives() {
        let dir = corpus("report");
        let (lazy, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{lazy:#}");
        assert_eq!(lazy["mode"], "lazy");
        let (document, status) = prune(&dir, every_file(&dir), &["--full"]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        assert_eq!(document["mode"], "full");
        assert_eq!(decisions(&lazy), decisions(&document));
        // The full matrix is 4 mutations of 6 comparable cases. The lazy report held the 9 cells of
        // the first-kill search and asked 6 more: the second killer of each of the three killers
        // (a2, s2, m2), and, once the walk removed a2, the 3 kept cases' cells of add-becomes-sub
        // that show a1 is its only killer left. 3 of the 6 are cells agreement pruning proved
        // during the search, whose pruned records serve them; the other 3 run live. Of the 12 pattern cells it held 2
        // (each pattern's search meets its first hitter on the first case it tries, the search
        // ranking the cases by their baseline's polls) and asked 7.
        let cells = &lazy["accounting"]["cells"];
        assert_eq!(
            cells["mutations"],
            json!({"matrix": 24, "searched": 9, "asked": 6, "from_cache": 3}),
            "{cells:#}"
        );
        assert_eq!(
            cells["patterns"],
            json!({"matrix": 12, "searched": 2, "asked": 7, "from_cache": 0}),
            "{cells:#}"
        );
        assert_eq!(family(&lazy, "mutations")["complete"], false);
        assert_eq!(lazy["unanswered"]["complete"], false);
        assert!(
            lazy["limits"]
                .as_array()
                .unwrap()
                .iter()
                .any(|limit| limit["limit"] == "lazy")
        );
        // The full report holds every cell, all 24 from the outcome cache: the 15 the lazy one
        // held or asked, and the 9 agreement pruning proved while they ran.
        let full_cells = &document["accounting"]["cells"]["mutations"];
        assert_eq!(full_cells["searched"], 24, "{full_cells:#}");
        assert_eq!(full_cells["asked"], 0, "{full_cells:#}");
        assert_eq!(
            document["accounting"]["mutations"]["outcome_cache"]["programs_from_cache"],
            24
        );
        assert_eq!(document["unanswered"]["complete"], true);
        assert_eq!(document["schema"], "kink-flow-prune");
        assert_eq!(document["cases"], 6);
        let redundant = document["redundant"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["case"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(redundant, ["a1", "a2", "s2"]);
        assert_eq!(document["removable"]["order"], "reverse-manifest");
        assert_eq!(ids(&document["removable"]["cases"]), ["a2", "s2"]);

        // Redundant alone, with the other dischargers of each obligation it discharges.
        let a2 = entry(&document["redundant"], "a2");
        assert_eq!(a2["removable"], true);
        let obligations = a2["obligations"].as_array().unwrap();
        assert!(
            obligations.contains(&json!({"family": "mutations", "id": "add-becomes-sub",
                                     "others": ["a1"], "complete": true})),
            "{a2:#}"
        );
        assert!(
            obligations.contains(&json!({"family": "patterns", "id": "above-two",
                                     "others": ["a1", "s1", "m1", "m2"], "complete": true})),
            "{a2:#}"
        );
        // The mutual alternative: once a2 is removed, a1 is the only killer of add-becomes-sub.
        let a1 = entry(&document["redundant"], "a1");
        assert_eq!(a1["removable"], false);
        assert!(
            a1["kept_for"].as_array().unwrap().contains(&json!({
                "reason": "sole-discharger", "family": "mutations", "id": "add-becomes-sub"
            })),
            "{a1:#}"
        );

        // A claimed case is kept, and so is a case whose unknown cell has no other discharger.
        let s1 = entry(&document["kept"], "s1");
        assert!(
            s1["reasons"].as_array().unwrap().contains(&json!({
                "reason": "claimed", "family": "patterns", "id": "sub-four"
            })),
            "{s1:#}"
        );
        for case in ["m1", "m2"] {
            let kept = entry(&document["kept"], case);
            assert_eq!(
                kept["reasons"],
                json!([{"reason": "unknown", "family": "mutations", "id": "mul-never-ends"}]),
                "{kept:#}"
            );
        }
        assert_eq!(document["unanswered"]["cells"], 2);
        assert_eq!(family(&document, "mutations")["unanswered"], 2);
        assert_eq!(family(&document, "patterns")["obligations"], 2);
        assert_eq!(family(&document, "flips")["run"], false);

        // Read-only: no lock, and the run's report is not stored.
        assert!(!dir.join(LOCK_FILE).exists());
        assert!(!dir.join(CACHE_DIRECTORY).join(REPORT_FILE).exists());
    }

    /// The command line: the verb's operands, its text rendering and its exit statuses (0 for a
    /// computed report, 2 for an input that does not decode or a missing operand; never 1).
    #[test]
    #[ignore = "kink"]
    fn the_command_line_prints_the_report_and_refuses_bad_input() {
        let dir = corpus("command-line");
        let binary = env!("CARGO_BIN_EXE_kink-flow");
        let output = Command::new(binary)
            .current_dir(&dir)
            .args([
                "prune",
                "FLOW.toml",
                "MUTATIONS.toml",
                "PATTERNS.toml",
                "--output",
                "text",
            ])
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(output.status.code(), Some(0), "{text}");
        assert!(
            text.starts_with(
                "6 cases: 3 redundant alone, 2 removable together (in reverse-manifest order): a2, s2\n"
            ),
            "{text}"
        );
        assert!(
            text.contains("  s1: claimed by the pattern sub-four; "),
            "{text}"
        );
        assert!(
            text.contains(
                "  m1: its cell is unknown on mutations mul-never-ends, which no other case \
                 discharges\n"
            ),
            "{text}"
        );
        assert!(text.contains("unanswered cells: 2;"), "{text}");
        assert!(
            text.contains(
                "cells (lazy, as each decision needs them; --full asks every one): mutations 9 held \
                 by the search and 6 asked after it, of 24; patterns 2 held by the search and 7 \
                 asked after it, of 12\n"
            ),
            "{text}"
        );
        assert!(
            text.contains("  a2: mutations add-becomes-sub (also a1, of the cases asked); "),
            "{text}"
        );

        fs::write(dir.join("BAD.toml"), "[[mutation]]\nid = 3\n").unwrap();
        let output = Command::new(binary)
            .current_dir(&dir)
            .args(["prune", "FLOW.toml", "BAD.toml"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(document["refused"]["family"], "mutations", "{document:#}");

        let output = Command::new(binary)
            .current_dir(&dir)
            .args(["prune", "FLOW.toml"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(i32::from(EXIT_UNASKED)));
    }

    /// Each list-reading family names its list and whether it is the corpus's own: unknown (null)
    /// for kink-flow's own command line, which has no corpus layout, and as a front end states it
    /// otherwise; `--output text` notes a list that is not the corpus's own.
    #[test]
    #[ignore = "kink"]
    fn the_report_names_its_lists_and_whether_they_are_the_corpus_own() {
        let dir = corpus("lists");
        let (document, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        let mutations = family(&document, "mutations");
        assert_eq!(
            mutations["list"],
            json!({"path": dir.join("MUTATIONS.toml").display().to_string(), "corpus_own": null})
        );
        assert_eq!(
            family(&document, "patterns")["list"]["corpus_own"],
            Value::Null
        );
        assert!(family(&document, "rules").get("list").is_none());

        let lists = CorpusLists {
            mutations: false,
            patterns: true,
        };
        let (document, status) = prune_with(&dir, every_file(&dir), &[], Some(lists));
        assert_eq!(status, EXIT_YES, "{document:#}");
        assert_eq!(family(&document, "mutations")["list"]["corpus_own"], false);
        assert_eq!(family(&document, "patterns")["list"]["corpus_own"], true);
        let text = kink_flow::prune::text_rendering(&document).unwrap();
        assert!(
            text.contains(&format!(
                "note: the mutations family read `{}`, not the corpus's own list: the report holds \
                 for that list, not for the corpus\n",
                dir.join("MUTATIONS.toml").display()
            )),
            "{text}"
        );
        assert!(!text.contains("note: the patterns family"), "{text}");
    }

    /// A case whose entry states that it must be rejected before it runs (PJ-32) is never prunable,
    /// whether admission meets the statement (`bad`, `+ +` does not parse) or not (`stated`, `9 - 9`
    /// parses, a finding coverage exits 1 for, which prune does not refuse): no command runs it or
    /// asks it of a mutant or a pattern, so it discharges nothing prune reads, and what it is in the
    /// corpus for prune does not read. The other cases' decisions are the corpus's without them.
    #[test]
    #[ignore = "kink"]
    fn a_case_rejected_before_it_runs_is_never_prunable() {
        let manifest = format!(
            "{MANIFEST}\n[[program]]\nid = \"bad\"\ntext = \"+ +\"\nexpect = {{ rejected = \"parse\" }}\n\n\
             [[program]]\nid = \"stated\"\ntext = \"9 - 9\"\nexpect = {{ rejected = \"parse\" }}\n"
        );
        let dir = corpus_of("rejected", &manifest, PATTERNS);
        let (document, status) = prune(&dir, every_file(&dir), &["--full"]);
        assert_eq!(status, EXIT_YES, "{document:#}");
        assert_eq!(document["cases"], 8);
        let redundant = document["redundant"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["case"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(redundant, ["a1", "a2", "s2"]);
        assert_eq!(ids(&document["removable"]["cases"]), ["a2", "s2"]);
        assert_eq!(
            entry(&document["kept"], "bad")["reasons"],
            json!([{"reason": "rejected-before-run", "class": "rejected"}]),
            "{document:#}"
        );
        assert_eq!(
            entry(&document["kept"], "stated")["reasons"],
            json!([
                {"reason": "rejected-before-run", "class": "accepted"},
                {"reason": "refutes", "family": "expectations", "id": "stated"},
            ]),
            "{document:#}"
        );
        // No cell of either was asked: the unknown cells and the matrices are the corpus's.
        assert_eq!(document["unanswered"]["cells"], 2);
        let cells = &document["accounting"]["cells"];
        assert_eq!(
            (&cells["mutations"]["matrix"], &cells["patterns"]["matrix"]),
            (&json!(24), &json!(12)),
            "{cells:#}"
        );
        let (lazy, status) = prune(&dir, every_file(&dir), &[]);
        assert_eq!(status, EXIT_YES, "{lazy:#}");
        assert_eq!(decisions(&lazy), decisions(&document));
    }
}

/// Prompt 21: `prune --jobs 3` (both lazy default and `--full`, cold and warm cache) produces
/// the exact same decisions, unanswered counts, cell accounting, and `accounting.patterns` as
/// serial `prune` while evaluating pattern waves in multi-pattern batches and discarding wave
/// overshoot without writing cache records or inflating `accounting.patterns`.
#[test]
fn prune_jobs_matches_serial_lazy_and_full_with_batched_patterns() {
    let patterns = format!(
        "{PATTERNS}\n[[pattern]]\nid = \"five-or-more\"\npattern = \"<k> I:Int </k> requires I >=Int 5\"\n"
    );
    for (label, extra_serial, extra_parallel) in [
        ("lazy", &[][..], &["--jobs", "3"][..]),
        ("full", &["--full"][..], &["--full", "--jobs", "3"][..]),
    ] {
        let serial_dir = corpus_of(&format!("jobs-{label}-serial"), MANIFEST, &patterns);
        let parallel_dir = corpus_of(&format!("jobs-{label}-parallel"), MANIFEST, &patterns);
        for round in ["cold", "warm"] {
            let (serial, s_status) = prune(&serial_dir, every_file(&serial_dir), extra_serial);
            let (parallel, p_status) =
                prune(&parallel_dir, every_file(&parallel_dir), extra_parallel);
            assert_eq!(s_status, EXIT_YES, "{label} {round} serial: {serial:#}");
            assert_eq!(p_status, EXIT_YES, "{label} {round} parallel: {parallel:#}");
            assert_eq!(
                decisions(&parallel),
                decisions(&serial),
                "{label} {round} decisions differed"
            );
            assert_eq!(
                parallel["unanswered"], serial["unanswered"],
                "{label} {round} unanswered differed"
            );
            assert_eq!(
                parallel["accounting"]["patterns"], serial["accounting"]["patterns"],
                "{label} {round} accounting.patterns differed:\nparallel={:#}\nserial={:#}",
                parallel["accounting"]["patterns"], serial["accounting"]["patterns"],
            );
            assert_eq!(
                parallel["accounting"]["cells"], serial["accounting"]["cells"],
                "{label} {round} accounting.cells differed:\nparallel={:#}\nserial={:#}",
                parallel["accounting"]["cells"], serial["accounting"]["cells"],
            );
        }
    }
}

/// Prompt 21: multi-flow (`Joint`) `prune --jobs 2` with declared patterns matches serial
/// `Joint` `prune` on decisions and unanswered cells.
#[test]
fn joint_prune_jobs_matches_serial_with_patterns() {
    let setup = |name: &str| {
        let dir = two_flows(name);
        for flow in ["add", "mul"] {
            let flow_dir = dir.join(flow);
            fs::write(
                flow_dir.join("PATTERNS.toml"),
                "[[pattern]]\nid = \"above-two\"\npattern = \"<k> I:Int </k> requires I >Int 2\"\n\n\
                 [[pattern]]\nid = \"six-or-more\"\npattern = \"<k> I:Int </k> requires I >=Int 6\"\n",
            )
            .unwrap();
            let mut manifest = fs::read_to_string(flow_dir.join("FLOW.toml")).unwrap();
            manifest.push_str("\n[[patterns]]\nfiles = \"PATTERNS.toml\"\n");
            fs::write(flow_dir.join("FLOW.toml"), manifest).unwrap();
        }
        dir
    };
    let serial_dir = setup("joint-jobs-serial");
    let parallel_dir = setup("joint-jobs-parallel");
    let (s_code, s_out, s_err) =
        kink_flow(&serial_dir, &["prune", "add/FLOW.toml", "mul/FLOW.toml"]);
    assert_eq!(s_code, Some(0), "{s_out}{s_err}");
    let (p_code, p_out, p_err) = kink_flow(
        &parallel_dir,
        &["prune", "add/FLOW.toml", "mul/FLOW.toml", "--jobs", "2"],
    );
    assert_eq!(p_code, Some(0), "{p_out}{p_err}");
    let serial: Value = serde_json::from_str(&s_out).unwrap();
    let parallel: Value = serde_json::from_str(&p_out).unwrap();
    assert_eq!(decisions(&parallel), decisions(&serial));
    assert_eq!(parallel["unanswered"], serial["unanswered"]);
}
