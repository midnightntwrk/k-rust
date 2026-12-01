//! Memoized backend calls (`[[implementation]] calls = { identity }`, `compare/staged.rs`): each
//! call the adapter states is recorded under the bytes of its session and of its request and the
//! calls' identity, and the answer is derived from the replies on every compare. A fake adapter
//! stands in for the binding (`binding`, which decides call 2's bytes) and for kore.k's compiled
//! definition (`def`, which decides the answer); its fake backend counts the calls it makes and
//! the sessions it starts.

use kink_flow::{
    CommandFiles, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_YES, dispatch},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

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

/// The adapter: a "binding" (`binding`) decides call 2's bytes (`call-2b` where it says `bytes2`,
/// else `call-2a`, whatever else it says), and a "definition" (`def`) the answer it derives. Each
/// call is stated to kink first; a call kink has it make (`run`) is the fake backend's: one file
/// under `runs/` per call made, and one under `sessions/` per session started (lazily, at the
/// first call made in an adapter process). With a `crash` file it exits 1 after call 1.
const ADAPTER: &str = r#"#!/bin/sh
read -r req
session=$(cat session)
started=no
call() {
  printf '{"call":{"session":"%s","request":"%s"}}\n' "$session" "$1"
  read -r reply
  case "$reply" in
    *'"run":true'*)
      if [ $started = no ]; then mkdir -p sessions; mktemp sessions/s.XXXXXX > /dev/null; started=yes; fi
      mkdir -p runs; mktemp runs/run.XXXXXX > /dev/null
      printf '{"raw":"ran %s"}\n' "$1" ;;
    *'"raw"'*) ;;
    *) exit 0 ;;
  esac
}
call call-1
[ -e crash ] && exit 1
if grep -q bytes2 binding; then call call-2b; else call call-2a; fi
case "$(cat def)" in
  accept*) echo '{"end":"final","readings":[]}' ;;
  garbage*) echo 'not json' ;;
  unavailable*) echo '{"end":"unavailable","reason":"no tool","readings":[]}' ;;
  *) echo '{"end":"rejected","readings":[],"refused":{"end":"failed"},"message":"no"}' ;;
esac
"#;

const MANIFEST: &str = "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\n\
    syntax_module = \"ENDS-SYNTAX\"\n\n\
    [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n\
    [[program]]\nid = \"print\"\ntext = \"print 3 ;\"\n\n\
    [[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n\
    [[implementation]]\nname = \"ref\"\ncommand = [\"./adapter\"]\ngiven = \"inputs\"\n\
    identity = { file = \"adapter\" }\nanswers = \"answers-ref\"\n\
    calls = { identity = { files = [\"pin\"] } }\n\
    time_ms = 10000\nviews = [{ projection = \"acc\", required = true }]\n\n\
    [[implementation]]\nname = \"other\"\ncommand = [\"./other\"]\ngiven = \"inputs\"\n\
    identity = { file = \"other\" }\nviews = [{ projection = \"acc\", required = true }]\n\n\
    [[check]]\nname = \"agree\"\nprojection = \"acc\"\nsubjects = [\"ref\", \"other\"]\n";

/// An unstaged implementation that accepts every program: the check's other subject, so that a
/// fill asks `ref` on every program.
const OTHER: &str = "#!/bin/sh\ncat > /dev/null\necho '{\"end\": \"final\", \"readings\": []}'\n";

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn flow(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-compare-stages-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("FLOW.toml"), MANIFEST);
    write(&dir.join("pin"), "toolchain 1\n");
    write(&dir.join("binding"), "build 1\n");
    write(&dir.join("def"), "accept\n");
    write(&dir.join("session"), "def-A");
    for (file, text) in [("adapter", ADAPTER), ("other", OTHER)] {
        write(&dir.join(file), text);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(dir.join(file), fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
    dir
}

fn compare(dir: &Path, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("compare", CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

/// The files under `sub`: the fake backend's calls made (`runs`) or sessions started (`sessions`).
fn count(dir: &Path, sub: &str) -> usize {
    fs::read_dir(dir.join(sub)).map_or(0, Iterator::count)
}

fn runs(dir: &Path) -> usize {
    count(dir, "runs")
}

/// `ref`'s row of the one program.
fn row(document: &Value) -> &Value {
    let rows = document["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .filter(|row| row["implementation"] == "ref")
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 1, "{document:#}");
    rows[0]
}

/// The records the flow keeps, each `(version, name)`, sorted by name.
fn records(dir: &Path) -> Vec<(String, String)> {
    let mut names = fs::read_dir(dir.join("answers-ref"))
        .map(|entries| {
            entries
                .map(|entry| {
                    let path = entry.unwrap().path();
                    let record: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
                    let version = record["version"].as_str().unwrap().to_owned();
                    (version, path.file_name().unwrap().to_str().unwrap().to_owned())
                })
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    names.sort_by(|a, b| a.1.cmp(&b.1));
    names
}

const CALL: &str = "kink-flow/implementation-call/v1";
const NOTE: &str = "kink-flow/implementation-calls-answer/v1";

fn of(dir: &Path, version: &str) -> Vec<Value> {
    records(dir)
        .into_iter()
        .filter(|(v, _)| v == version)
        .map(|(_, name)| {
            serde_json::from_slice(&fs::read(dir.join("answers-ref").join(name)).unwrap()).unwrap()
        })
        .collect()
}

/// A fill makes both calls in one session and records them, with the answer's note; a compare
/// then serves both from their records and makes none.
fn filled(name: &str) -> PathBuf {
    let dir = flow(name);
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!((runs(&dir), count(&dir, "sessions")), (2, 1), "{fill:#}");
    assert_eq!(fill["records"]["written"].as_array().unwrap().len(), 3, "{fill:#}");
    let mut raws = of(&dir, CALL).iter().map(|r| r["raw"].clone()).collect::<Vec<_>>();
    raws.sort_by_key(ToString::to_string);
    assert_eq!(raws, [json!("ran call-1"), json!("ran call-2a")]);
    let notes = of(&dir, NOTE);
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0]["answer"]["end"], "final", "{:#}", notes[0]);
    assert_eq!(notes[0]["calls"].as_array().unwrap().len(), 2, "{:#}", notes[0]);
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "calls", "{compared:#}");
    assert_eq!(row(&compared)["answer"]["end"], "final", "{compared:#}");
    assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
    assert_eq!(compared["records"]["stale"], json!([]), "{compared:#}");
    assert_eq!(runs(&dir), 2, "a compare runs no reference");
    dir
}

/// The soundness property: a change of what derives the answer from the replies (the definition
/// the adapter reads) re-derives it from the same records, makes no call, and reports the answer
/// as moved.
#[test]
fn a_changed_conversion_moves_the_answer_and_runs_nothing() {
    let dir = filled("conversion");
    write(&dir.join("def"), "reject\n");
    let (compared, _) = compare(&dir, &[]);
    assert_eq!(runs(&dir), 2, "no call is made again: {compared:#}");
    let row = row(&compared);
    assert_eq!(row["answer_source"], "calls", "{compared:#}");
    assert_eq!(row["answer"]["end"], "rejected", "derived under today's definition: {compared:#}");
    let moved = compared["records"]["moved"].as_array().unwrap();
    assert_eq!(moved.len(), 1, "{compared:#}");
    assert_eq!(moved[0]["program"], "print");
    assert_eq!(moved[0]["recorded"]["end"], "final", "{compared:#}");
    assert_eq!(moved[0]["derived"]["end"], "rejected", "{compared:#}");
    assert!(compared["records"]["missing"].as_array().unwrap().is_empty());
    // A fill finds every record present: still no call, and the same move reported.
    let (fill, _) = compare(&dir, &["--fill"]);
    assert_eq!(runs(&dir), 2, "{fill:#}");
    assert_eq!(fill["records"]["moved"].as_array().unwrap().len(), 1, "{fill:#}");
}

/// A change of the adapter's side that leaves every call's bytes as they were (a rebuilt
/// binding, an edited adapter) keeps the records: no call, the same answer, nothing moved.
#[test]
fn a_rebuilt_binding_with_the_same_call_bytes_keeps_the_records() {
    let dir = filled("rebuilt");
    write(&dir.join("binding"), "build 2, rebuilt\n");
    write(&dir.join("adapter"), &format!("{ADAPTER}# edited\n"));
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 2, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "calls", "{compared:#}");
    assert_eq!(row(&compared)["answer"]["end"], "final", "{compared:#}");
    assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
    assert_eq!(records(&dir).len(), 3);
}

/// A chain whose binding change alters only call 2's bytes: call 1 is served from its record;
/// without `--fill` call 2 is unrecorded (listed with the call that missed, no reference run);
/// with it, only call 2 is made (in a session started for it), after which the old call 2's
/// record and the old note are stale.
#[test]
fn a_binding_change_of_call_two_runs_only_call_two() {
    let dir = filled("chain");
    let before = records(&dir);
    write(&dir.join("binding"), "bytes2\n");
    let (compared, status) = compare(&dir, &[]);
    assert_ne!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 2, "{compared:#}");
    let unrecorded = row(&compared);
    assert_eq!(unrecorded["failure"]["kind"], "unrecorded", "{compared:#}");
    assert_eq!(unrecorded["answer_source"], "unrecorded", "{compared:#}");
    let missing = compared["records"]["missing"].as_array().unwrap();
    assert_eq!(missing.len(), 1, "{compared:#}");
    assert_eq!(missing[0]["stage"], "call", "{compared:#}");
    assert_eq!(missing[0]["call"], 1, "call 1 was served; call 2 missed: {compared:#}");
    assert_eq!(missing[0]["program"], "print", "{compared:#}");
    // Call 2 is unrecorded, so the sequence gave no answer: stale is undecided.
    assert_eq!(compared["records"]["stale"], Value::Null, "{compared:#}");

    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 3, "only call 2 is made: {fill:#}");
    assert_eq!(count(&dir, "sessions"), 2, "a session is started for the call made: {fill:#}");
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 3, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "calls", "{compared:#}");
    let after = records(&dir);
    let mut stale = compared["records"]["stale"]
        .as_array()
        .unwrap_or_else(|| panic!("{compared:#}"))
        .iter()
        .map(|entry| entry["record"].as_str().unwrap().to_owned())
        .collect::<Vec<_>>();
    stale.sort();
    // The old call 2 and the old note: kept, listed, never deleted.
    assert_eq!(stale.len(), 2, "{compared:#}");
    for record in &stale {
        let name = record.strip_prefix("answers-ref/").unwrap();
        assert!(before.iter().any(|(_, n)| n == name), "{record} is one of the first fill's");
        assert!(after.iter().any(|(_, n)| n == name), "{record} is kept");
    }
    assert_eq!(after.len(), 5, "call 1, both call 2s, both notes");
}

/// A change of the calls' identity (the run side's code or the toolchain's pin) is another key
/// for every call.
#[test]
fn a_changed_calls_identity_rekeys_every_call() {
    let dir = filled("pin");
    write(&dir.join("pin"), "toolchain 2\n");
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 4, "{fill:#}");
}

/// Must-fix (a): an answer the protocol does not read (no JSON, or `unavailable`) is never kept
/// as a note, and a moved report needs an answer on both sides.
#[test]
fn an_unread_answer_is_never_noted_nor_moved() {
    for (name, def) in [("garbage", "garbage\n"), ("unavailable", "unavailable\n")] {
        // Written while the answer is unread: the calls are recorded, no note.
        let dir = flow(&format!("unread-{name}"));
        write(&dir.join("def"), def);
        let (fill, _) = compare(&dir, &["--fill"]);
        assert_eq!(runs(&dir), 2, "{fill:#}");
        assert_eq!(of(&dir, CALL).len(), 2, "{fill:#}");
        assert!(of(&dir, NOTE).is_empty(), "no note of an unread answer: {fill:#}");
        // Read today: no note to compare it with, so nothing moved; a fill then notes it.
        write(&dir.join("def"), "accept\n");
        let (compared, status) = compare(&dir, &[]);
        assert_eq!(status, EXIT_YES, "{compared:#}");
        assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
        compare(&dir, &["--fill"]);
        assert_eq!(of(&dir, NOTE).len(), 1);
        // Unread today against a noted answer: nothing moved either.
        write(&dir.join("def"), def);
        let (compared, _) = compare(&dir, &[]);
        assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
        assert_eq!(runs(&dir), 2);
    }
}

/// Must-fix (b): a program whose sequence gives no answer (the adapter fails after call 1) leaves
/// stale undecided, so the valid call 2 record it did not read is not listed stale.
#[test]
fn a_failed_sequence_leaves_stale_undecided() {
    let dir = filled("crash");
    write(&dir.join("crash"), "");
    let (compared, _) = compare(&dir, &[]);
    assert_eq!(row(&compared)["failure"]["kind"], "exit", "{compared:#}");
    assert_eq!(compared["records"]["stale"], Value::Null, "{compared:#}");
    assert_eq!(
        compared["records"]["stale_undecided"],
        json!([{"implementation": "ref", "program": "print"}]),
        "{compared:#}"
    );
    assert_eq!(runs(&dir), 2);
}
