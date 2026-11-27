//! `admit --compare` (kc3, KC3-D; README "Admitting a case found elsewhere"): every
//! `[[implementation]]` of the flow runs on each admitted candidate as `compare` runs it on a
//! corpus program, the candidate's row carrying compare's rows, pair verdicts and summary of it.
//! A difference is an answer about the candidate, never a finding; a verdict not decided joins
//! the status. The answers are cached as `compare` caches them, and the committed answer records
//! are neither read nor written, on a K flow with kink-flow's own front end.

use kink_flow::{
    CommandFiles, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, dispatch},
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

/// A definition with a finished end (`print N ;` ran) and a refused one (`fail N` has no rule).
const ENDS_K: &str = r#"
module ENDS-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "print" Int ";" [symbol(print)]
                | "fail" Int [symbol(fail)]
endmodule

module ENDS
  imports ENDS-SYNTAX
  imports BASIC-K
  imports INT
  imports BOOL
  configuration <T> <k> $PGM:Stmt </k> <out> 0 </out> </T>

  rule [run]: <k> print I ; => .K ... </k> <out> _ => I </out>

  syntax Bool ::= done(TCell) [function, total, symbol(done)]
  rule done(<T> <k> .K </k> _:OutCell </T>) => true
  rule done(_) => false [owise]

  syntax Bool ::= failed(TCell) [function, total, symbol(failed)]
  rule failed(<T> <k> fail _ </k> _:OutCell </T>) => true
  rule failed(_) => false [owise]
endmodule
"#;

/// The specification, the corpus program `print`, and the case document `cand/four.toml` as a
/// corpus program too (a `cases` pattern), so that an expected difference can name its id.
const HEAD: &str = "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\nsyntax_module = \
                    \"ENDS-SYNTAX\"\n\n[[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
                    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n";

/// `run`: by the file `mode` beside the flow, `exhausted` on every request; otherwise it rejects
/// `print 4 ;`, accepts every other `print` and rejects the rest.
const RUN: &str = r#"#!/bin/sh
req=$(cat); mode=$(cat mode)
case "$mode:$req" in
  exhausted:*) echo '{"end": "exhausted", "readings": [], "reason": "out of fuel"}' ;;
  *'"print 4 ;"'*) echo '{"end": "rejected", "readings": [], "message": "four"}' ;;
  *'"print '*) echo '{"end": "final", "readings": [], "cells": {}}' ;;
  *) echo '{"end": "rejected", "readings": [], "message": "fails"}' ;;
esac
"#;

/// `twin`, which claims to compute what `run` computes: it accepts every program.
const TWIN: &str = r#"#!/bin/sh
cat > /dev/null
echo '{"end": "final", "readings": [], "cells": {}}'
"#;

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-admit-compare-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn executable(path: &Path, text: &str) {
    write(path, text);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

/// One implementation `name`, the script `./<name>`, its answers recorded under `answers/`
/// and cached by the identity `pin`, with one required acceptance view and `keys` after it.
fn implementation(name: &str, keys: &str) -> String {
    format!(
        "[[implementation]]\nname = \"{name}\"\n\
         command = [\"./{name}\"]\ngiven = \"inputs\"\nidentity = {{ file = \"pin\" }}\n\
         answers = \"answers\"\ntime_ms = 5000\n\
         views = [{{ name = \"accepts\", kind = \"accepts\", required = true }}]\n{keys}\n"
    )
}

/// The flow `name`: `ENDS_K`, the corpus program `print` (`print 3 ;`) and the case document
/// `cand/four.toml` (`print 4 ;`), and `implementations`; the mode `ok`.
fn flow(name: &str, implementations: &str) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("pin"), "build 1\n");
    write(&dir.join("mode"), "ok");
    executable(&dir.join("run"), RUN);
    executable(&dir.join("twin"), TWIN);
    candidate(&dir, "four", "print 4 ;", "");
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "{HEAD}[[program]]\nid = \"print\"\ntext = \"print 3 ;\"\n\n[[program]]\ncases = \
             \"cand/four.toml\"\n\n{implementations}"
        ),
    );
    dir
}

/// The implementations of the flow of [`kink_tier::admit_compare_runs_the_implementations_on_each_candidate`]:
/// `run`, whose difference on the corpus program `cand/four.toml` the flow waives, and `twin`,
/// which a check (`[[check]]`, [`TWINS`]) says gives `run`'s value.
fn both() -> String {
    // A check compares its subjects through their views of one projection.
    let named = |name: &str| {
        implementation(name, "").replace(
            "views = [{ name = \"accepts\", kind = \"accepts\", required = true }]",
            "views = [{ projection = \"accepts\", required = true }]",
        )
    };
    format!(
        "[[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n{}{}{TWINS}[[waiver]]\ncheck = \"view\"\nimplementation = \"run\"\nprogram = \
         \"cand/four.toml\"\nview = \"accepts\"\ncites = \"the build\"\nreason = \"four is \
         refused by the build\"\n",
        named("run"),
        named("twin")
    )
}

/// The check that `run` and `twin` give one value of the acceptance projection.
const TWINS: &str =
    "[[check]]\nname = \"twins\"\nprojection = \"accepts\"\nsubjects = [\"run\", \"twin\"]\n";

/// The case document `cand/<name>.toml` binding `PGM` to `text`, with `rest` after it.
fn candidate(dir: &Path, name: &str, text: &str, rest: &str) -> String {
    let path = dir.join("cand").join(format!("{name}.toml"));
    write(&path, &format!("inputs = {{ PGM = \"{text}\" }}\n{rest}"));
    path.display().to_string()
}

fn command(dir: &Path, verb: &str, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse(verb, CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

/// Every file under `dir` with its bytes.
fn tree(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut files = BTreeMap::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(at) = pending.pop() {
        let Ok(entries) = fs::read_dir(&at) else {
            continue;
        };
        for entry in entries {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else {
                let bytes = fs::read(&path).unwrap();
                files.insert(path.strip_prefix(dir).unwrap().to_path_buf(), bytes);
            }
        }
    }
    files
}

/// The candidate row `id` of an admit document.
#[track_caller]
fn row<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["candidates"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
}

/// The `compare` rows of candidate `id` as `[implementation, verdict, answer_source]`, the
/// verdict of its one view.
#[track_caller]
fn verdicts(document: &Value, id: &str) -> Vec<Value> {
    row(document, id)["compare"]["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
        .iter()
        .map(|row| {
            json!([
                row["implementation"],
                row["views"][0]["verdict"],
                row["answer_source"]
            ])
        })
        .collect()
}

/// The `compare` check rows of candidate `id` as `[verdict, status]`.
#[track_caller]
fn checks(document: &Value, id: &str) -> Vec<Value> {
    row(document, id)["compare"]["checks"]
        .as_array()
        .unwrap_or_else(|| panic!("{id}: {document:#}"))
        .iter()
        .map(|pair| json!([pair["verdict"], pair["status"]]))
        .collect()
}

/// `document` with every candidate's `compare` removed.
fn without_compare(document: &Value) -> Value {
    let mut document = document.clone();
    for row in document["candidates"].as_array_mut().unwrap() {
        if let Some(row) = row.as_object_mut() {
            row.remove("compare");
        }
    }
    document
}

/// A verdict that is not decided joins the status: `run` answering `exhausted` is status 3,
/// beside `twin`'s difference on the same candidate, which is an answer (`exhausted` is no
/// finding hidden by a difference). An `exhausted` answer is cached as an answer is.
#[test]
fn admit_compare_joins_an_undecided_verdict() {
    let dir = flow("exhausted", &both());
    write(&dir.join("mode"), "exhausted");
    let fail = candidate(&dir, "fail", "fail 2", "");
    let (document, status) = command(&dir, "admit", &[fail.as_str(), "--compare"]);
    assert_eq!(status, EXIT_UNANSWERED, "{document:#}");
    let part = &row(&document, "cand/fail.toml")["compare"];
    assert_eq!(part["rows"][0]["implementation"], "run", "{document:#}");
    assert_eq!(
        part["rows"][0]["failure"]["kind"], "exhausted",
        "{document:#}"
    );
    assert_eq!(
        part["rows"][1]["views"][0]["verdict"], "different",
        "{document:#}"
    );
    assert_eq!(part["summary"]["failures"], 1, "{document:#}");
    // The `exhausted` answer is read from the cache.
    let (alone, status) = command(&dir, "admit", &[fail.as_str(), "--compare"]);
    assert_eq!(status, EXIT_UNANSWERED, "{alone:#}");
    let rows = row(&alone, "cand/fail.toml")["compare"]["rows"].clone();
    assert_eq!(rows[0]["answer_source"], "cache", "{alone:#}");
    assert_eq!(rows[0]["failure"]["kind"], "exhausted", "{alone:#}");

    // Another build answers, and `twin`'s difference alone is an answer: exit 0.
    write(&dir.join("FLOW.toml"), &{
        let text = fs::read_to_string(dir.join("FLOW.toml")).unwrap();
        text.replace(TWINS, "")
    });
    write(&dir.join("pin"), "build 2\n");
    write(&dir.join("mode"), "ok");
    let (answered, status) = command(&dir, "admit", &[fail.as_str(), "--compare"]);
    assert_eq!(status, EXIT_YES, "{answered:#}");
    assert_eq!(
        verdicts(&answered, "cand/fail.toml"),
        [
            json!(["run", "equal", "run"]),
            json!(["twin", "different", "run"])
        ],
        "{answered:#}"
    );
}

/// `--compare` on a flow with no `[[implementation]]` is refused before any candidate runs
/// (stage `admit`, reason `no-implementation`, exit 2); a command without `--compare` on the same
/// flow is answered.
#[test]
fn admit_compare_needs_an_implementation() {
    let dir = flow("none", "");
    let seven = candidate(&dir, "seven", "print 7 ;", "");
    let (document, status) = command(&dir, "admit", &[seven.as_str(), "--compare"]);
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    assert_eq!(
        (
            &document["refusal"]["stage"],
            &document["refusal"]["reason"]
        ),
        (&json!("admit"), &json!("no-implementation")),
        "{document:#}"
    );
    assert_eq!(document["spec"], Value::Null, "{document:#}");
    let (plain, status) = command(&dir, "admit", &[seven.as_str()]);
    assert_eq!(status, EXIT_YES, "{plain:#}");
    assert_eq!(row(&plain, "cand/seven.toml")["outcome"], "accepted");
    assert!(plain.get("refusal").is_none(), "{plain:#}");
}

/// A required snapshot view judges a candidate against a value accepted for it, and a candidate
/// has no accepted past: its `pending` asks nothing of it, so it decides no status (exit 0), the
/// row and the summary keeping `pending` as compare writes them. A snapshot that cannot be read
/// is `not-compared` and keeps its status (exit 2).
#[test]
fn admit_compare_reads_no_pending_snapshot_as_a_question() {
    let run = implementation("run", "")
        .replace(
            "views = [{ name = \"accepts\", kind = \"accepts\", required = true }]",
            "views = [{ name = \"accepts\", kind = \"accepts\", required = true }, { projection \
             = \"msg\", required = true }]",
        )
        .replace("answers = \"answers\"\n", "");
    let dir = flow(
        "snapshot",
        &format!(
            "{run}[[projection]]\nname = \"default\"\n\n[[projection]]\nname = \"msg\"\nkind = \
             \"accepts\"\nrelation = \"snapshot\"\n"
        ),
    );
    let seven = candidate(&dir, "seven", "print 7 ;", "");
    let (document, status) = command(&dir, "admit", &[seven.as_str(), "--compare"]);
    assert_eq!(status, EXIT_YES, "{document:#}");
    let part = &row(&document, "cand/seven.toml")["compare"];
    let views = &part["rows"][0]["views"];
    assert_eq!(
        (
            &views[0]["verdict"],
            &views[1]["verdict"],
            &views[1]["required"]
        ),
        (&json!("equal"), &json!("pending"), &json!(true)),
        "{document:#}"
    );
    assert_eq!(views[1]["status"], EXIT_UNANSWERED, "{document:#}");
    assert_eq!(part["summary"]["verdicts"]["pending"], 1, "{document:#}");

    let file = kink_flow::snapshot::path(&dir, "msg", "cand/seven.toml");
    write(&file, "no JSON");
    let (unreadable, status) = command(&dir, "admit", &[seven.as_str(), "--compare"]);
    assert_eq!(status, EXIT_UNASKED, "{unreadable:#}");
    let view = &row(&unreadable, "cand/seven.toml")["compare"]["rows"][0]["views"][1];
    assert_eq!(
        (&view["verdict"], &view["reason"]),
        (&json!("not-compared"), &json!("snapshot-unreadable")),
        "{unreadable:#}"
    );
}

/// A flow whose `identity` file cannot be read is refused before any candidate runs, with
/// compare's reason and detail (stage `compare`, reason `identity`, exit 2).
#[test]
fn admit_compare_refuses_an_unreadable_identity_before_any_run() {
    let dir = flow("identity", &implementation("run", ""));
    fs::remove_file(dir.join("pin")).unwrap();
    let seven = candidate(&dir, "seven", "print 7 ;", "");
    let (document, status) = command(&dir, "admit", &[seven.as_str(), "--compare"]);
    assert_eq!(status, EXIT_UNASKED, "{document:#}");
    assert_eq!(
        (
            &document["refusal"]["stage"],
            &document["refusal"]["reason"]
        ),
        (&json!("compare"), &json!("identity")),
        "{document:#}"
    );
    // Refused before the specification is admitted: nothing ran.
    assert_eq!(document["spec"], Value::Null, "{document:#}");
    assert!(
        !dir.join(kink_flow::results::CACHE_DIRECTORY).exists(),
        "{document:#}"
    );
}

mod kink_tier {
    use super::*;

    /// Each implementation runs on each admitted candidate as compare runs it on a case: a candidate
    /// both implementations accept as the definition does is `equal` and its pair `agree`; one `run`
    /// rejects is `different` with no view waiver, though a `[[waiver]] check = "view"` names its id,
    /// and its pair `disagree`, and neither decides a
    /// status (exit 0). A refused candidate has no `compare`. The answers are cached and read back
    /// (`answer_source` `cache`), the committed records are neither read nor written, and nothing
    /// else under the flow changes. Without `--compare` the document is the same but for `compare`.
    #[test]
    #[ignore = "kink"]
    fn admit_compare_runs_the_implementations_on_each_candidate() {
        let dir = flow("both", &both());
        // The corpus's compare records an answer of `print 3 ;` in `answers/`, and caches it.
        let (corpus, _) = command(&dir, "compare", &[]);
        assert!(
            corpus["records"]["written"]
                .as_array()
                .is_some_and(|written| !written.is_empty()),
            "{corpus:#}"
        );
        fs::remove_dir_all(dir.join(".kink-flow/implementation-answers")).unwrap();
        let records = tree(&dir.join("answers"));
        assert!(!records.is_empty());

        let three = candidate(&dir, "three", "print 3 ;", "");
        let four = dir.join("cand/four.toml").display().to_string();
        let bad = candidate(&dir, "bad", "print x", "");
        let args = [three.as_str(), four.as_str(), bad.as_str(), "--compare"];
        let before = tree(&dir);
        let (document, status) = command(&dir, "admit", &args);
        assert_eq!(status, EXIT_YES, "{document:#}");
        // `print 3 ;`'s request is the corpus program's (a request names no program), and its record in
        // `answers/` is not read: the implementation runs.
        assert_eq!(
            verdicts(&document, "cand/three.toml"),
            [
                json!(["run", "equal", "run"]),
                json!(["twin", "equal", "run"])
            ],
            "{document:#}"
        );
        assert_eq!(
            checks(&document, "cand/three.toml"),
            [json!(["holds", 0])],
            "{document:#}"
        );
        let three_part = &row(&document, "cand/three.toml")["compare"];
        assert_eq!(three_part["not_run"], Value::Null, "{document:#}");
        assert_eq!(
            three_part["summary"]["verdicts"]["equal"], 2,
            "{document:#}"
        );
        assert_eq!(three_part["summary"]["checks"]["holds"], 1, "{document:#}");
        // `run` rejects `print 4 ;`, which the definition accepts: a plain difference.
        assert_eq!(
            verdicts(&document, "cand/four.toml"),
            [
                json!(["run", "different", "run"]),
                json!(["twin", "equal", "run"])
            ],
            "{document:#}"
        );
        let four_part = &row(&document, "cand/four.toml")["compare"];
        assert!(
            four_part["rows"][0]["views"][0].get("waiver").is_none(),
            "{document:#}"
        );
        assert_eq!(
            four_part["summary"]["verdicts"]["different"], 1,
            "{document:#}"
        );
        assert!(
            four_part["summary"].get("waivers").is_none(),
            "{document:#}"
        );
        assert_eq!(
            checks(&document, "cand/four.toml"),
            [json!(["does-not-hold", EXIT_NO])],
            "{document:#}"
        );
        let refused = row(&document, "cand/bad.toml");
        assert_eq!(refused["outcome"], "refused", "{document:#}");
        assert!(refused.get("compare").is_none(), "{document:#}");

        // Only the answers' cache changed: the committed records are as they were.
        let after = tree(&dir);
        assert_eq!(tree(&dir.join("answers")), records);
        let changed = after
            .iter()
            .filter(|(path, bytes)| before.get(*path) != Some(*bytes))
            .map(|(path, _)| path.clone())
            .collect::<Vec<_>>();
        assert!(!changed.is_empty());
        for path in &changed {
            assert!(
                path.starts_with(".kink-flow/implementation-answers"),
                "{path:?} changed"
            );
        }
        assert!(before.keys().all(|path| after.contains_key(path)));

        // A second run reads every answer from the cache.
        let (again, status) = command(&dir, "admit", &args);
        assert_eq!(status, EXIT_YES, "{again:#}");
        for id in ["cand/three.toml", "cand/four.toml"] {
            for row in row(&again, id)["compare"]["rows"].as_array().unwrap() {
                assert_eq!(
                    (&row["cached"], &row["answer_source"]),
                    (&json!(true), &json!("cache")),
                    "{id}: {again:#}"
                );
            }
        }
        assert_eq!(tree(&dir), after);

        // Without `--compare`, the document has no `compare`, and is otherwise the same.
        let (plain, status) = command(&dir, "admit", &args[..args.len() - 1]);
        assert_eq!(status, EXIT_YES, "{plain:#}");
        assert_eq!(plain, without_compare(&document));
        assert_eq!(tree(&dir), after);

        // A candidate that states it is rejected at parse is asked as compare asks such a case:
        // `run` accepts what the definition rejects. One whose statement admission does not meet
        // runs nothing, so nothing is asked of it (`not_run`), and its unmet statement is exit 1.
        let met = candidate(
            &dir,
            "met",
            "print y",
            "expect = { rejected = \"parse\" }\n",
        );
        let unmet = candidate(
            &dir,
            "unmet",
            "print 5 ;",
            "expect = { rejected = \"parse\" }\n",
        );
        let (stated, status) = command(&dir, "admit", &[met.as_str(), unmet.as_str(), "--compare"]);
        assert_eq!(status, EXIT_NO, "{stated:#}");
        assert_eq!(row(&stated, "cand/met.toml")["outcome"], "rejected");
        assert_eq!(
            verdicts(&stated, "cand/met.toml"),
            [
                json!(["run", "different", "run"]),
                json!(["twin", "different", "run"])
            ],
            "{stated:#}"
        );
        let unmet_part = &row(&stated, "cand/unmet.toml")["compare"];
        assert_eq!(row(&stated, "cand/unmet.toml")["outcome"], "accepted");
        assert_eq!(
            unmet_part["not_run"]["reason"], "unmet-statement",
            "{stated:#}"
        );
        assert_eq!(unmet_part["rows"], json!([]), "{stated:#}");
        assert_eq!(unmet_part["checks"], json!([]), "{stated:#}");
        assert_eq!(unmet_part["summary"]["verdicts"]["equal"], 0, "{stated:#}");

        // A command whose candidates compare asks nothing of is answered all the same: a refused
        // candidate alone (exit 0, no `compare`), an unmet statement alone (exit 1, `not_run`).
        let (alone, status) = command(&dir, "admit", &[bad.as_str(), "--compare"]);
        assert_eq!(status, EXIT_YES, "{alone:#}");
        assert!(alone.get("refusal").is_none(), "{alone:#}");
        assert!(
            row(&alone, "cand/bad.toml").get("compare").is_none(),
            "{alone:#}"
        );
        let (alone, status) = command(&dir, "admit", &[unmet.as_str(), "--compare"]);
        assert_eq!(status, EXIT_NO, "{alone:#}");
        assert_eq!(
            row(&alone, "cand/unmet.toml")["compare"],
            *unmet_part,
            "{alone:#}"
        );
    }
}
