//! Memoized backend calls (`[[implementation]] calls = { identity }`, `compare/staged.rs`): each
//! call the adapter states is recorded under the bytes of its session and of its request and the
//! calls' identity, and the answer is derived from the replies on every compare. A fake adapter
//! stands in for the binding (`binding`, which decides call 2's bytes) and for kore.k's compiled
//! definition (`def`, which decides the answer); its fake backend counts the calls it makes and
//! the sessions it starts, and the earlier requests it sends a session it starts lazily.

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
/// else `call-2a`, whatever else it says), and a "definition" (`def`) the answer it derives; call
/// 3's bytes are always `call-3`. Each call is stated to kink first; a call kink has it make
/// (`run`) is the fake backend's: one file under `runs/` per call made, and one under `sessions/`
/// per session started (lazily, at the first call made in an adapter process), which is first
/// sent the session's earlier requests, one file under `replays/` each. With a `crash` file it
/// exits 1 after call 1.
const ADAPTER: &str = r#"#!/bin/sh
read -r req
session=$(cat session)
started=no
earlier=""
call() {
  printf '{"call":{"session":"%s","request":"%s"}}\n' "$session" "$1"
  read -r reply
  case "$reply" in
    *'"run":true'*)
      if [ $started = no ]; then
        mkdir -p sessions; mktemp sessions/s.XXXXXX > /dev/null; started=yes
        for sent in $earlier; do mkdir -p replays; mktemp replays/r.XXXXXX > /dev/null; done
      fi
      mkdir -p runs; mktemp runs/run.XXXXXX > /dev/null
      printf '{"raw":"ran %s"}\n' "$1" ;;
    *'"raw"'*) ;;
    *) exit 0 ;;
  esac
  earlier="$earlier $1"
}
call call-1
[ -e crash ] && exit 1
if grep -q bytes2 binding; then call call-2b; else call call-2a; fi
call call-3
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
    command(dir, "compare", args)
}

fn command(dir: &Path, verb: &str, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse(verb, CommandFiles::default(), &args).unwrap();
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
                    (
                        version,
                        path.file_name().unwrap().to_str().unwrap().to_owned(),
                    )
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

/// A fill makes the three calls in one session and records them, with the answer's note; a
/// compare then serves them from their records and makes none.
fn filled(name: &str) -> PathBuf {
    let dir = flow(name);
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!((runs(&dir), count(&dir, "sessions")), (3, 1), "{fill:#}");
    assert_eq!(
        count(&dir, "replays"),
        0,
        "a session started at its first call: {fill:#}"
    );
    assert_eq!(
        fill["records"]["written"].as_array().unwrap().len(),
        4,
        "{fill:#}"
    );
    let mut raws = of(&dir, CALL)
        .iter()
        .map(|r| r["raw"].clone())
        .collect::<Vec<_>>();
    raws.sort_by_key(ToString::to_string);
    assert_eq!(
        raws,
        [
            json!("ran call-1"),
            json!("ran call-2a"),
            json!("ran call-3")
        ]
    );
    // Each call's key names the requests its session was sent before it, in order.
    let mut earlier = of(&dir, CALL)
        .iter()
        .map(|r| r["earlier_sha256"].as_array().unwrap().len())
        .collect::<Vec<_>>();
    earlier.sort_unstable();
    assert_eq!(earlier, [0, 1, 2]);
    let notes = of(&dir, NOTE);
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0]["answer"]["end"], "final", "{:#}", notes[0]);
    assert_eq!(
        notes[0]["calls"].as_array().unwrap().len(),
        3,
        "{:#}",
        notes[0]
    );
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "calls", "{compared:#}");
    assert_eq!(row(&compared)["answer"]["end"], "final", "{compared:#}");
    assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
    assert_eq!(compared["records"]["stale"], json!([]), "{compared:#}");
    assert_eq!(runs(&dir), 3, "a compare runs no reference");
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
    assert_eq!(runs(&dir), 3, "no call is made again: {compared:#}");
    let row = row(&compared);
    assert_eq!(row["answer_source"], "calls", "{compared:#}");
    assert_eq!(
        row["answer"]["end"], "rejected",
        "derived under today's definition: {compared:#}"
    );
    let moved = compared["records"]["moved"].as_array().unwrap();
    assert_eq!(moved.len(), 1, "{compared:#}");
    assert_eq!(moved[0]["program"], "print");
    assert_eq!(moved[0]["recorded"]["end"], "final", "{compared:#}");
    assert_eq!(moved[0]["derived"]["end"], "rejected", "{compared:#}");
    assert!(
        compared["records"]["missing"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    // The move names the note's path.
    let note = dir.join(moved[0]["record"].as_str().unwrap());
    let bytes = fs::read(&note).unwrap();
    let recorded: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(recorded["version"], NOTE, "{compared:#}");
    // A fill finds every record present: still no call, and the same move reported; the note is
    // written once and never over.
    let (fill, _) = compare(&dir, &["--fill"]);
    assert_eq!(runs(&dir), 3, "{fill:#}");
    assert_eq!(
        fill["records"]["moved"].as_array().unwrap().len(),
        1,
        "{fill:#}"
    );
    assert_eq!(
        fs::read(&note).unwrap(),
        bytes,
        "the note is not written over"
    );
    // The moved answer judged right is accepted by deleting its note: the next fill writes the
    // answer of today, still with no call, and nothing is moved after it.
    fs::remove_file(&note).unwrap();
    let (fill, _) = compare(&dir, &["--fill"]);
    assert_eq!(runs(&dir), 3, "{fill:#}");
    assert_eq!(fill["records"]["moved"], json!([]), "{fill:#}");
    assert_eq!(of(&dir, NOTE)[0]["answer"]["end"], "rejected", "{fill:#}");
    let (compared, _) = compare(&dir, &[]);
    assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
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
    assert_eq!(runs(&dir), 3, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "calls", "{compared:#}");
    assert_eq!(row(&compared)["answer"]["end"], "final", "{compared:#}");
    assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
    assert_eq!(records(&dir).len(), 4);
}

/// A chain whose binding change alters call 2's bytes: no call is assumed stateless, so call 3,
/// whose own bytes did not change, is another call too (its key names call 2's request). Call 1
/// is served from its record; without `--fill` call 2 is unrecorded (listed with the call that
/// missed, no reference run); with it, calls 2 and 3 are made, in a session started for them that
/// is first sent call 1's request, after which the old calls 2 and 3 and the old note are stale.
#[test]
fn a_binding_change_of_call_two_runs_call_two_and_every_later_call() {
    let dir = filled("chain");
    let before = records(&dir);
    write(&dir.join("binding"), "bytes2\n");
    let (compared, status) = compare(&dir, &[]);
    assert_ne!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 3, "{compared:#}");
    let unrecorded = row(&compared);
    assert_eq!(unrecorded["failure"]["kind"], "unrecorded", "{compared:#}");
    assert_eq!(unrecorded["answer_source"], "unrecorded", "{compared:#}");
    let missing = compared["records"]["missing"].as_array().unwrap();
    assert_eq!(missing.len(), 1, "{compared:#}");
    assert_eq!(missing[0]["stage"], "call", "{compared:#}");
    assert_eq!(
        missing[0]["call"], 1,
        "call 1 was served; call 2 missed: {compared:#}"
    );
    assert_eq!(missing[0]["program"], "print", "{compared:#}");
    // Call 2 is unrecorded, so the sequence gave no answer: stale is undecided.
    assert_eq!(compared["records"]["stale"], Value::Null, "{compared:#}");

    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(
        runs(&dir),
        5,
        "calls 2 and 3 are made, call 1 is not: {fill:#}"
    );
    assert_eq!(
        count(&dir, "sessions"),
        2,
        "a session is started for the calls made: {fill:#}"
    );
    assert_eq!(
        count(&dir, "replays"),
        1,
        "it is first sent call 1's request: {fill:#}"
    );
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 5, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "calls", "{compared:#}");
    let after = records(&dir);
    let mut stale = compared["records"]["stale"]
        .as_array()
        .unwrap_or_else(|| panic!("{compared:#}"))
        .iter()
        .map(|entry| entry["record"].as_str().unwrap().to_owned())
        .collect::<Vec<_>>();
    stale.sort();
    // The old calls 2 and 3 and the old note: kept, listed, never deleted.
    assert_eq!(stale.len(), 3, "{compared:#}");
    for record in &stale {
        let name = record.strip_prefix("answers-ref/").unwrap();
        assert!(
            before.iter().any(|(_, n)| n == name),
            "{record} is one of the first fill's"
        );
        assert!(after.iter().any(|(_, n)| n == name), "{record} is kept");
    }
    assert_eq!(
        after.len(),
        7,
        "call 1, both calls 2, both calls 3, both notes"
    );
}

/// A change of the calls' identity (the run side's code or the toolchain's pin) is another key
/// for every call.
#[test]
fn a_changed_calls_identity_rekeys_every_call() {
    let dir = filled("pin");
    write(&dir.join("pin"), "toolchain 2\n");
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 6, "{fill:#}");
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
        assert_eq!(runs(&dir), 3, "{fill:#}");
        assert_eq!(of(&dir, CALL).len(), 3, "{fill:#}");
        assert!(
            of(&dir, NOTE).is_empty(),
            "no note of an unread answer: {fill:#}"
        );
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
        assert_eq!(runs(&dir), 3);
    }
}

/// Must-fix (b): a program whose sequence gives no answer (the adapter fails after call 1) leaves
/// stale undecided, so the valid records it did not read are not listed stale.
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
    assert_eq!(runs(&dir), 3);
}

/// The files of the answers directory with their bytes.
fn answers(dir: &Path) -> Vec<(String, Vec<u8>)> {
    records(dir)
        .into_iter()
        .map(|(_, name)| {
            let bytes = fs::read(dir.join("answers-ref").join(&name)).unwrap();
            (name, bytes)
        })
        .collect()
}

/// `ref`'s row of the one candidate of an `admit --compare` document.
fn candidate_row(document: &Value) -> &Value {
    let rows = document["candidates"][0]["compare"]["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .filter(|row| row["implementation"] == "ref")
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 1, "{document:#}");
    rows[0]
}

/// A candidate (`admit --compare`) is no corpus program, but a call record is keyed by the call's
/// bytes, none of the program's: the candidate's calls are served from the records where they
/// have one, and a call with no record is made live and kept nowhere, so a candidate never writes
/// into the answers directory (and is never `unrecorded`).
#[test]
fn a_candidate_is_served_from_the_call_records_and_writes_none() {
    let dir = filled("candidate");
    let candidate = dir.join("cand").join("three.toml");
    write(&candidate, "inputs = { PGM = \"print 3 ;\" }\n");
    let candidate = candidate.display().to_string();
    let before = answers(&dir);
    let (document, _) = command(&dir, "admit", &[candidate.as_str(), "--compare"]);
    let served = candidate_row(&document);
    assert_eq!(served["answer_source"], "calls", "{document:#}");
    assert_eq!(served["answer"]["end"], "final", "{document:#}");
    assert_eq!(runs(&dir), 3, "every call is served: {document:#}");

    write(&dir.join("binding"), "bytes2\n");
    let (document, _) = command(&dir, "admit", &[candidate.as_str(), "--compare"]);
    let live = candidate_row(&document);
    assert!(live["failure"].is_null(), "{document:#}");
    assert_eq!(live["answer_source"], "run", "{document:#}");
    assert_eq!(live["answer"]["end"], "final", "{document:#}");
    assert_eq!(runs(&dir), 5, "calls 2 and 3 are made live: {document:#}");
    assert_eq!(count(&dir, "replays"), 1, "{document:#}");
    assert_eq!(answers(&dir), before, "nothing is written: {document:#}");
}
