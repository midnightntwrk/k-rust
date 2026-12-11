//! `compare --fill` (README "Filling the answers"): the selected implementations' requests are
//! run and their answers kept (their committed records and the cache), with no baseline of the
//! definition run and nothing judged, so that a later `compare` reads every answer as if it had
//! made the run itself.

use kink_flow::{
    CommandFiles, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_UNASKED, EXIT_YES, dispatch},
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

/// A definition with a finished end (`print N ;` ran), a refused one (`fail N` has no rule), and
/// a program with no end (`spin N` counts up forever, so its baseline is cut by the budget).
const ENDS_K: &str = r#"
module ENDS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "fail" Int [symbol(fail)]
                | "spin" Int [symbol(spin)]
endmodule

module ENDS
  imports ENDS-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [run]: <k> print I ; => .K ... </k> <out> _ => I </out>
  rule [spin]: <k> spin I => spin (I +Int 1) ... </k>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:OutCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> _:OutCell </T>) => true
  rule failed(_) => false [owise]
endmodule
"#;

/// The implementation `./run NAME`: one file under `runs/` per run, then the definition's
/// acceptance of the program.
const RUN: &str = r#"#!/bin/sh
req=$(cat)
mkdir -p runs
mktemp "runs/$1.XXXXXX" > /dev/null
case "$req" in
  *'"print 3 ;"'*) echo '{"end": "final", "readings": []}' ;;
  *) echo '{"end": "rejected", "readings": [], "refused": {"end": "failed"}, "message": "fails"}' ;;
esac
"#;

/// Two implementations, `run` and `other`, each recording its answers, and the check that they
/// agree on acceptance: a compare of the flow asks both on every program, whatever the
/// definition's runs give. Beside a finished and a refused program, `spin` has no end (its
/// baseline is cut by `baseline_max_work`: `unknown`), and `rejected` is rejected at parse
/// before it runs, as its entry states.
fn manifest(check: bool) -> String {
    let implementation = |name: &str| {
        format!(
            "[[implementation]]\nname = \"{name}\"\ncommand = [\"./run\", \"{name}\"]\n\
             given = \"inputs\"\nidentity = {{ file = \"pin\" }}\nanswers = \"answers-{name}\"\n\
             time_ms = 5000\nviews = [{{ projection = \"acc\", required = true }}]\n\n"
        )
    };
    let check = if check {
        "[[check]]\nname = \"agree\"\nprojection = \"acc\"\nsubjects = [\"run\", \"other\"]\n"
    } else {
        ""
    };
    format!(
        "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\nsyntax_module = \"ENDS-SYNTAX\"\n\n\
         [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
         [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n\
         [[program]]\nid = \"print\"\ntext = \"print 3 ;\"\n\n\
         [[program]]\nid = \"fail\"\ntext = \"fail 4\"\n\n\
         [[program]]\nid = \"spin\"\ntext = \"spin 0\"\n\n\
         [[program]]\nid = \"rejected\"\ntext = \"print 4\"\nexpect = {{ rejected = \"parse\" }}\n\n\
         [budget]\nbaseline_max_work = 2000\n\n\
         [[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n{}{}{check}",
        implementation("run"),
        implementation("other"),
    )
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// A fresh flow at `<scratch>/<root>/flow`: the same directory name under each root, so two
/// flows' documents name the same relative paths.
fn flow(root: &str, check: bool) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-compare-fill-{}", std::process::id()))
        .join(root)
        .join("flow");
    let _ = fs::remove_dir_all(&dir);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("pin"), "build 1\n");
    write(&dir.join("FLOW.toml"), &manifest(check));
    write(&dir.join("run"), RUN);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(dir.join("run"), fs::Permissions::from_mode(0o755)).unwrap();
    }
    dir
}

fn compare(dir: &Path, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("compare", CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

/// The files under `dir`, recursively, by relative path, with their bytes.
fn files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    fn walk(root: &Path, dir: &Path, out: &mut BTreeMap<String, Vec<u8>>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(root, &path, out);
            } else {
                let name = path.strip_prefix(root).unwrap().display().to_string();
                out.insert(name, fs::read(&path).unwrap());
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(dir, dir, &mut out);
    out
}

/// The number of runs the implementation `name` made in `dir`.
fn runs(dir: &Path, name: &str) -> usize {
    files(&dir.join("runs"))
        .keys()
        .filter(|file| file.starts_with(&format!("{name}.")))
        .count()
}

/// The committed records of both implementations and the answer cache: what a fill writes.
fn kept(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    for sub in [
        "answers-run",
        "answers-other",
        ".kink-flow/implementation-answers",
    ] {
        for (name, bytes) in files(&dir.join(sub)) {
            out.insert(format!("{sub}/{name}"), bytes);
        }
    }
    out
}

/// `document` without what differs between a run and a read of the same answer: each row's
/// `wall_ms`, `answer_source` and `cached`, and the records the run wrote.
fn judged(document: &Value) -> Value {
    let mut document = document.clone();
    for row in document["rows"].as_array_mut().unwrap() {
        for member in ["wall_ms", "answer_source", "cached"] {
            row[member] = Value::Null;
        }
    }
    document["records"]["written"] = Value::Null;
    document
}

fn entry<'d>(document: &'d Value, name: &str) -> &'d Value {
    document["implementations"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|entry| entry["implementation"] == name)
        .unwrap_or_else(|| panic!("{name}: {document:#}"))
}

/// A cold fill then a compare gives the compare document a cold compare alone gives, with the
/// same records and cached answers byte for byte; the compare after the fill runs nothing, and
/// the fill runs no baseline of the definition: the cache holds the answers alone.
#[test]
fn a_fill_then_a_compare_is_a_compare() {
    // The cold compare alone, and the runs it makes of each implementation.
    let plain = flow("plain", true);
    let (cold, cold_status) = compare(&plain, &[]);
    assert!(cold["refusal"].is_null(), "{cold:#}");
    let spin = cold["programs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|program| program["id"] == "spin")
        .unwrap();
    assert_eq!(spin["class"], "unknown", "{cold:#}");
    let cold_runs = ["run", "other"].map(|name| runs(&plain, name));
    // Every program is asked: `spin`, which has no end, for the check, and `rejected` for its
    // acceptance.
    assert_eq!(cold_runs, [4, 4], "{cold:#}");
    let cold_kept = kept(&plain);

    let filled = flow("filled", true);
    let (fill, status) = compare(&filled, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(fill["schema"], "kink-flow-compare-fill", "{fill:#}");
    assert_eq!(fill["format"], "kink-compare-fill/1", "{fill:#}");
    for (name, made) in ["run", "other"].into_iter().zip(cold_runs) {
        let counts = &entry(&fill, name)["counts"];
        assert_eq!(
            json!([counts["ran"], counts["present"], counts["failed"]]),
            json!([made, 0, 0]),
            "{fill:#}"
        );
        assert_eq!(runs(&filled, name), made);
    }
    // No baseline record, no definition trace: the cache holds the implementations' answers, and
    // the admission's memos (`memo/baseline/<spec>.bin`, `memo/census/<spec>.json`), which record no run.
    let names = |dir: &std::path::Path| {
        let mut names = fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect::<Vec<_>>();
        names.sort();
        names
    };
    let cache = filled.join(".kink-flow");
    assert_eq!(
        names(&cache),
        vec!["implementation-answers".to_owned(), "memo".to_owned()]
    );
    assert_eq!(
        names(&cache.join("memo")),
        vec!["baseline".to_owned(), "census".to_owned()]
    );
    let after_fill = kept(&filled);
    assert_eq!(after_fill, cold_kept);

    // A second fill finds every answer kept and runs nothing.
    let (again, status) = compare(&filled, &["--fill", "--only", "other"]);
    assert_eq!(status, EXIT_YES, "{again:#}");
    assert_eq!(entry(&again, "other")["counts"]["ran"], 0, "{again:#}");
    assert!(
        entry(&again, "other")["present"]
            .as_array()
            .unwrap()
            .iter()
            .all(|present| present["source"] == "record"),
        "{again:#}"
    );
    assert_eq!(runs(&filled, "other"), cold_runs[1]);

    // The compare after the fill runs nothing and reads every answer from its record.
    let (after, status) = compare(&filled, &[]);
    assert_eq!(status, cold_status, "{after:#}");
    assert_eq!(["run", "other"].map(|name| runs(&filled, name)), cold_runs);
    let asked = after["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| !row["answer_source"].is_null())
        .collect::<Vec<_>>();
    assert_eq!(asked.len(), 8, "{after:#}");
    assert!(
        asked.iter().all(|row| row["answer_source"] == "record"),
        "{after:#}"
    );
    assert_eq!(after["records"]["written"], json!([]), "{after:#}");
    assert_eq!(judged(&after), judged(&cold));
    assert_eq!(kept(&filled), cold_kept);
}

/// Runs at once keep what one run at a time keeps.
#[test]
fn a_fill_keeps_the_same_answers_at_any_number_of_jobs() {
    let one = flow("jobs-1", true);
    let (document, status) = compare(&one, &["--fill", "--jobs", "1"]);
    assert_eq!(status, EXIT_YES, "{document:#}");
    let four = flow("jobs-4", true);
    let (document, status) = compare(&four, &["--fill", "--jobs", "4"]);
    assert_eq!(status, EXIT_YES, "{document:#}");
    assert_eq!(kept(&one), kept(&four));
    // Four programs asked of two implementations: a record and a cached answer each.
    assert_eq!(kept(&one).len(), 16);
}

/// An implementation whose asking rests on the definition's runs is refused before anything
/// runs: without the check, compare asks `run` only where the definition's baseline has an end.
#[test]
fn a_fill_refuses_an_implementation_whose_requests_rest_on_the_definition() {
    let dir = flow("no-check", false);
    let (document, status) = compare(&dir, &["--fill", "--only", "run"]);
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    assert_eq!(
        json!([document["refusal"]["stage"], document["refusal"]["reason"]]),
        json!(["fill", "rests-on-definition"]),
        "{document:#}"
    );
    assert_eq!(runs(&dir, "run"), 0);
    assert!(kept(&dir).is_empty());
    // The text rendering names the refusal.
    let text = kink_flow::cli::text(&document).unwrap();
    assert!(
        text.starts_with("compare --fill refused at fill: rests-on-definition"),
        "{text}"
    );
}

/// `--fill` judges nothing, so it takes no option of a judgement; `--lock` is read for nothing.
#[test]
fn a_fill_takes_no_option_of_a_judgement() {
    let parse = |args: &[&str]| {
        let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
        FlowCommand::parse("compare", CommandFiles::default(), &args)
    };
    for args in [
        &["--fill", "--explain"][..],
        &["--fill", "--explain", "--mutations", "m.toml"],
        &["--fill", "--mutations", "m.toml"],
        &["--fill", "--summary", "c.json"],
        &["--fill", "--lock", "kink.lock", "--locked"],
    ] {
        let error = parse(args).err().unwrap_or_else(|| panic!("{args:?}"));
        assert!(
            error.starts_with("--fill keeps the implementations' answers and judges nothing"),
            "{args:?}: {error}"
        );
    }
    let error = parse(&["--fill", "--output", "verdicts"]).err().unwrap();
    assert!(
        error.starts_with("--fill prints what it ran and kept"),
        "{error}"
    );
    let dir = flow("lock", true);
    let (document, status) = compare(&dir, &["--fill", "--lock", "kink.lock", "--output", "text"]);
    assert_eq!(status, EXIT_YES, "{document:#}");
    assert!(!dir.join("kink.lock").exists());
    let text = kink_flow::cli::text(&document).unwrap();
    assert!(
        text.contains("run: 4 ran, 0 present, 0 refused, 0 failed\n"),
        "{text}"
    );
}
