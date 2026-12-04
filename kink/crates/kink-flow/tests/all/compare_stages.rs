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
/// per session started (lazily, at the first call made in an adapter process). Before a call is
/// made, the backend is sent the session's earlier requests it was not sent (all of them at its
/// start), one file under `replays/` each, and each replayed reply is stated to kink, which
/// answers whether to go on; with a `diverge` file the backend replies otherwise to a replayed
/// request. With a `crash` file it exits 1 after call 1; with a `nobackend` file it exits 4 where
/// kink has it make a call. Each request line is kept in
/// `requests`; a request with no `calls` (the leg declared none) is answered at once.
const ADAPTER: &str = r#"#!/bin/sh
read -r req
printf '%s\n' "$req" >> requests
case "$req" in
  *'"calls"'*) ;;
  *) echo '{"end":"final","readings":[]}'; exit 0 ;;
esac
session=$(cat session)
started=no
pending=""
call() {
  printf '{"call":{"session":"%s","request":"%s"}}\n' "$session" "$1"
  read -r reply
  case "$reply" in
    *'"run":true'*)
      if [ -e nobackend ]; then echo 'no backend here' >&2; exit 4; fi
      if [ $started = no ]; then
        mkdir -p sessions; mktemp sessions/s.XXXXXX > /dev/null; started=yes
      fi
      for sent in $pending; do
        mkdir -p replays; mktemp replays/r.XXXXXX > /dev/null
        if [ -e diverge ]; then printf '{"replayed":"ran %s differently"}\n' "$sent"
        else printf '{"replayed":"ran %s"}\n' "$sent"; fi
        read -r go
        case "$go" in *'"continue":true'*) ;; *) exit 0 ;; esac
      done
      pending=""
      mkdir -p runs; mktemp runs/run.XXXXXX > /dev/null
      printf '{"raw":"ran %s"}\n' "$1" ;;
    *'"raw"'*) pending="$pending $1" ;;
    *) exit 0 ;;
  esac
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

/// The manifests' projection, implementations and check.
macro_rules! implementations {
    () => {
        "[[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n\
    [[implementation]]\nname = \"ref\"\ncommand = [\"./adapter\"]\ngiven = \"inputs\"\n\
    identity = { file = \"adapter\" }\nanswers = \"answers-ref\"\n\
    calls = { identity = { files = [\"pin\"] } }\n\
    time_ms = 10000\nviews = [{ projection = \"acc\", required = true }]\n\n\
    [[implementation]]\nname = \"other\"\ncommand = [\"./other\"]\ngiven = \"inputs\"\n\
    identity = { file = \"other\" }\nviews = [{ projection = \"acc\", required = true }]\n\n\
    [[check]]\nname = \"agree\"\nprojection = \"acc\"\nsubjects = [\"ref\", \"other\"]\n"
    };
}

/// The manifest of the one program `print`.
const MANIFEST: &str = concat!(
    "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\n\
    syntax_module = \"ENDS-SYNTAX\"\n\n\
    [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n\
    [[program]]\nid = \"print\"\ntext = \"print 3 ;\"\n\n",
    implementations!()
);

/// The manifest of three programs, `p1` to `p3`, on each of which the adapter states the same
/// three calls: the first program's records serve the others'.
const MANY: &str = concat!(
    "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\n\
    syntax_module = \"ENDS-SYNTAX\"\n\n\
    [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n\
    [[program]]\nid = \"p1\"\ntext = \"print 1 ;\"\n\n\
    [[program]]\nid = \"p2\"\ntext = \"print 2 ;\"\n\n\
    [[program]]\nid = \"p3\"\ntext = \"print 3 ;\"\n\n",
    implementations!()
);

/// An unstaged implementation that accepts every program: the check's other subject, so that a
/// fill asks `ref` on every program.
const OTHER: &str = "#!/bin/sh\ncat > /dev/null\necho '{\"end\": \"final\", \"readings\": []}'\n";

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn flow(name: &str) -> PathBuf {
    flow_of(name, MANIFEST)
}

fn flow_of(name: &str, manifest: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-compare-stages-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("FLOW.toml"), manifest);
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
    assert_eq!(live["answer_source"], "live", "{document:#}");
    assert_eq!(live["answer"]["end"], "final", "{document:#}");
    assert_eq!(runs(&dir), 5, "calls 2 and 3 are made live: {document:#}");
    assert_eq!(count(&dir, "replays"), 1, "{document:#}");
    assert_eq!(answers(&dir), before, "nothing is written: {document:#}");
}

/// The requests the adapter was sent, in order.
fn requests(dir: &Path) -> Vec<Value> {
    fs::read_to_string(dir.join("requests"))
        .unwrap_or_default()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

/// Each request states what a call with no record comes to: `record` under `--fill`, `stop` under
/// a plain compare, `live` for a candidate.
#[test]
fn the_request_states_its_misses() {
    let dir = filled("misses");
    let candidate = dir.join("cand").join("three.toml");
    write(&candidate, "inputs = { PGM = \"print 3 ;\" }\n");
    command(
        &dir,
        "admit",
        &[candidate.display().to_string().as_str(), "--compare"],
    );
    let misses = requests(&dir)
        .iter()
        .map(|request| {
            assert_eq!(request["calls"]["protocol"], "kink-implementation-calls/1");
            request["calls"]["misses"].as_str().unwrap().to_owned()
        })
        .collect::<Vec<_>>();
    assert_eq!(misses, ["record", "stop", "live"]);
}

/// A replay is checked by kink, never by the adapter: a backend whose reply to a replayed request
/// differs from that call's record is no function of its keyed inputs, so the program fails with
/// `replay-diverged` (naming the session and the call), the pending call is not made, nothing is
/// written and stale stays undecided; under `--fill` and for a candidate alike.
#[test]
fn a_replay_that_diverges_fails_the_program_and_records_nothing() {
    let dir = filled("diverge");
    write(&dir.join("binding"), "bytes2\n");
    write(&dir.join("diverge"), "");
    let before = answers(&dir);
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, kink_flow::cli::EXIT_UNASKED, "{fill:#}");
    assert_eq!(runs(&dir), 3, "call 2 is not made: {fill:#}");
    assert_eq!(count(&dir, "replays"), 1, "{fill:#}");
    let entry = fill["implementations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["implementation"] == "ref")
        .unwrap_or_else(|| panic!("{fill:#}"));
    let failed = entry["failed"].as_array().unwrap();
    assert_eq!(failed.len(), 1, "{fill:#}");
    let failure = &failed[0]["failure"];
    assert_eq!(failure["kind"], "replay-diverged", "{fill:#}");
    let detail = failure["detail"].as_str().unwrap();
    assert!(
        detail.starts_with("call 1 (request 1 of session ")
            && detail.contains("request 0 (call 0)"),
        "{detail}"
    );
    assert_eq!(answers(&dir), before, "nothing is written: {fill:#}");
    assert_eq!(fill["records"]["stale"], Value::Null, "{fill:#}");

    let candidate = dir.join("cand").join("three.toml");
    write(&candidate, "inputs = { PGM = \"print 3 ;\" }\n");
    let (document, _) = command(
        &dir,
        "admit",
        &[candidate.display().to_string().as_str(), "--compare"],
    );
    let row = candidate_row(&document);
    assert_eq!(row["failure"]["kind"], "replay-diverged", "{document:#}");
    assert_eq!(runs(&dir), 3, "{document:#}");

    // A backend that replays as it replied makes the call.
    fs::remove_file(dir.join("diverge")).unwrap();
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 5, "{fill:#}");
}

/// A leg that declares `calls` reads no answer record: the records its programs' requests had
/// before (whatever identity they were written under) are stale, so a fill's commit removes
/// them; a record of another command, or of a request no program of the flow sends, is not
/// listed (it may be another flow's in a shared directory).
#[test]
fn answer_records_from_before_calls_are_stale() {
    let dir = flow("before-calls");
    let calls = "calls = { identity = { files = [\"pin\"] } }\n";
    let plain = MANIFEST.replace(calls, "");
    // The leg before it declared `calls`, on two programs, and under another command.
    let two = plain.replace(
        "[[projection]]",
        "[[program]]\nid = \"four\"\ntext = \"print 4 ;\"\n\n[[projection]]",
    );
    write(&dir.join("FLOW.toml"), &two);
    let (first, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{first:#}");
    let print = first["records"]["written"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["program"] == "print")
        .unwrap_or_else(|| panic!("{first:#}"))["record"]
        .clone();
    write(
        &dir.join("FLOW.toml"),
        &plain.replace(
            "command = [\"./adapter\"]",
            "command = [\"sh\", \"./adapter\"]",
        ),
    );
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    let old = records(&dir);
    assert_eq!(old.len(), 3, "{old:?}");
    // The leg declares `calls`, its identity moved too (as an identity's `env` dropped does).
    write(&dir.join("FLOW.toml"), MANIFEST);
    write(&dir.join("adapter"), &format!("{ADAPTER}# edited\n"));
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    let stale = fill["records"]["stale"]
        .as_array()
        .unwrap_or_else(|| panic!("{fill:#}"));
    assert_eq!(
        stale,
        &[json!({"implementation": "ref", "record": print})],
        "{fill:#}"
    );
}

/// An adapter that exits where kink awaits a call's reply (its backend did not start) fails the
/// program by its exit, with its stderr, and nothing is written.
#[test]
fn an_adapter_that_exits_instead_of_replying_fails_by_its_exit() {
    let dir = filled("nobackend");
    write(&dir.join("binding"), "bytes2\n");
    write(&dir.join("nobackend"), "");
    let before = answers(&dir);
    let (fill, _) = compare(&dir, &["--fill"]);
    let failed = fill["implementations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["implementation"] == "ref")
        .unwrap_or_else(|| panic!("{fill:#}"))["failed"]
        .clone();
    let failure = &failed[0]["failure"];
    assert_eq!(failure["kind"], "exit", "{fill:#}");
    assert_eq!(failure["exit_code"], 4, "{fill:#}");
    assert!(
        failure["stderr"]
            .as_str()
            .is_some_and(|stderr| stderr.contains("no backend here")),
        "{fill:#}"
    );
    assert_eq!(answers(&dir), before, "{fill:#}");
}

/// A document with what `--jobs` above one alone changes taken out: `admitted_on_reserve`, and
/// each row's `wall_ms` (host time).
fn without_jobs(mut document: Value) -> Value {
    if let Some(object) = document.as_object_mut() {
        object.remove("admitted_on_reserve");
    }
    for row in document["rows"].as_array_mut().into_iter().flatten() {
        row["wall_ms"] = Value::Null;
    }
    document
}

/// The misses word of each request the adapter was sent since `requests` was last removed,
/// sorted (walks on slots may start in any order beside the command's conversations).
fn misses(dir: &Path) -> Vec<String> {
    let mut misses = requests(dir)
        .iter()
        .map(|request| request["calls"]["misses"].as_str().unwrap().to_owned())
        .collect::<Vec<_>>();
    misses.sort();
    misses
}

/// The fake backend's work: calls made, sessions started, requests replayed.
fn backend(dir: &Path) -> (usize, usize, usize) {
    (runs(dir), count(dir, "sessions"), count(dir, "replays"))
}

/// `command` on `one` with `--jobs 1` and on `many` with `--jobs 4`, two flows of the same
/// history: the same document (but for what N alone changes), status, records and backend work.
fn alike(one: &Path, many: &Path, args: &[&str]) -> Value {
    let (serial, serial_status) = compare(one, &[args, &["--jobs", "1"]].concat());
    let (parallel, parallel_status) = compare(many, &[args, &["--jobs", "4"]].concat());
    assert_eq!(
        without_jobs(parallel.clone()),
        without_jobs(serial.clone()),
        "{args:?}"
    );
    assert_eq!(parallel_status, serial_status, "{serial:#}");
    assert_eq!(answers(many), answers(one), "{serial:#}");
    assert_eq!(backend(many), backend(one), "{serial:#}");
    serial
}

/// `--jobs N` keeps what `--jobs 1` keeps (`compare/staged.rs`, "The schedule"). A fill over
/// three programs that share their calls makes each call once, the first program's records
/// serving the others whether or not their walks ran first; a fill where every call has a record
/// makes every program's walk on a slot and starts no backend (no request under `record` at
/// all); and with one call record removed it makes exactly that call and writes exactly its
/// record. A plain compare gives the same rows and `missing` either way.
#[test]
fn a_fill_at_n_jobs_walks_programs_and_keeps_what_one_job_keeps() {
    let one = flow_of("jobs-1", MANY);
    let many = flow_of("jobs-4", MANY);

    // Cold: no record. Every walk is unrecorded, then each program converses under `record` in
    // turn: p1 makes the three calls, and p2 and p3 are served by its records.
    let cold = alike(&one, &many, &["--fill"]);
    assert_eq!(backend(&one), (3, 1, 0), "{cold:#}");
    assert_eq!(
        cold["records"]["written"].as_array().unwrap().len(),
        6,
        "three calls and three notes: {cold:#}"
    );
    assert_eq!(misses(&one), ["record"; 3]);
    // Every program is walked; a walk made after p1's records were written stands, so one to
    // three programs converse under `record`, as the slots and the host's memory let them.
    let cold_misses = misses(&many);
    let recorded = cold_misses.iter().filter(|m| *m == "record").count();
    assert_eq!(cold_misses.len() - recorded, 3, "{cold_misses:?}");
    assert!((1..=3).contains(&recorded), "{cold_misses:?}");

    // Warm: every call has a record. With N above one each program is walked on a slot and
    // stands: no conversation under `record`, so no backend could start.
    for dir in [&one, &many] {
        fs::remove_file(dir.join("requests")).unwrap();
    }
    let warm = alike(&one, &many, &["--fill"]);
    assert_eq!(backend(&many), (3, 1, 0), "{warm:#}");
    assert_eq!(warm["records"]["written"], json!([]), "{warm:#}");
    let present = &warm["implementations"][0]["present"];
    assert_eq!(present.as_array().unwrap().len(), 3, "{warm:#}");
    assert!(
        present
            .as_array()
            .unwrap()
            .iter()
            .all(|p| p["source"] == "calls"),
        "{warm:#}"
    );
    assert_eq!(misses(&one), ["record"; 3]);
    assert_eq!(misses(&many), ["stop"; 3]);
    // A plain compare of the warm flow: the same rows, every call served, either way.
    let compared = alike(&one, &many, &[]);
    assert_eq!(backend(&many), (3, 1, 0), "{compared:#}");
    assert_eq!(compared["records"]["missing"], json!([]), "{compared:#}");

    // One call record removed (call 3, whose session was sent two requests before it): only
    // that call is made, by p1 (its backend sent calls 1 and 2 again first), and only its
    // record written; p2 and p3 are served by it.
    let third = of(&one, CALL)
        .into_iter()
        .find(|record| record["earlier_sha256"].as_array().unwrap().len() == 2)
        .unwrap();
    let name = records(&one)
        .into_iter()
        .map(|(_, name)| name)
        .find(|name| {
            serde_json::from_slice::<Value>(&fs::read(one.join("answers-ref").join(name)).unwrap())
                .unwrap()
                == third
        })
        .unwrap();
    for dir in [&one, &many] {
        fs::remove_file(dir.join("answers-ref").join(&name)).unwrap();
        fs::remove_file(dir.join("requests")).unwrap();
    }
    // A plain compare first: the same rows, each `unrecorded`, and the same `missing`, in order.
    let (compared, _) = compare(&one, &["--jobs", "1"]);
    let (compared_n, _) = compare(&many, &["--jobs", "4"]);
    assert_eq!(without_jobs(compared_n), without_jobs(compared.clone()));
    let missing = compared["records"]["missing"].as_array().unwrap();
    assert_eq!(
        missing
            .iter()
            .map(|m| m["program"].clone())
            .collect::<Vec<_>>(),
        [json!("p1"), json!("p2"), json!("p3")],
        "{compared:#}"
    );
    assert!(
        missing
            .iter()
            .all(|m| m["record"] == format!("answers-ref/{name}")),
        "{compared:#}"
    );
    let filled = alike(&one, &many, &["--fill"]);
    assert_eq!(backend(&one), (4, 2, 2), "{filled:#}");
    let written = filled["records"]["written"].as_array().unwrap();
    assert_eq!(written.len(), 1, "{filled:#}");
    assert_eq!(
        written[0]["record"],
        format!("answers-ref/{name}"),
        "{filled:#}"
    );
    assert_eq!(written[0]["program"], "p1", "{filled:#}");
}

/// An adapter of two sessions whose calls several programs share: call 1 of session `def-A`
/// (every program's), call 2 of `def-A`, whose bytes are the request line's length with the
/// `misses` word's own length taken out (`stop` and `live` are two bytes shorter than `record`),
/// so programs of distinct lengths make distinct calls 2 and a walk states the calls its record
/// conversation makes, and call 1 of `def-B` (every program's). A call made writes its bytes to
/// a file of its own under `runs/` after a third of a second; a session is started lazily, as
/// [`ADAPTER`]'s, its earlier requests replayed first. Under `record`, with a `meet` file, the
/// conversation first waits until two have started (each marks `started/`, at most five
/// seconds), so two record conversations that may overlap do; each writes its start and end
/// under `convs/`.
const SHARED: &str = r#"#!/bin/sh
read -r req
printf '%s\n' "$req" >> requests
case "$req" in
  *'"calls"'*) ;;
  *) echo '{"end":"final","readings":[]}'; exit 0 ;;
esac
n=${#req}
record=no
case "$req" in *'"misses":"record"'*) record=yes ;; *) n=$((n + 2)) ;; esac
start=$(date +%s%N)
if [ $record = yes ] && [ -e meet ]; then
  mkdir -p started; mktemp started/c.XXXXXX > /dev/null
  i=0
  while [ "$(ls started | wc -l)" -lt 2 ] && [ $i -lt 100 ]; do sleep 0.05; i=$((i + 1)); done
fi
started_A=no; started_B=no; pending_A=""; pending_B=""
call() {
  printf '{"call":{"session":"def-%s","request":"%s"}}\n' "$1" "$2"
  read -r reply
  case "$reply" in
    *'"run":true'*)
      eval "started=\$started_$1; pending=\$pending_$1"
      if [ "$started" = no ]; then
        mkdir -p sessions; mktemp sessions/s.XXXXXX > /dev/null; eval "started_$1=yes"
      fi
      for sent in $pending; do
        printf '{"replayed":"ran %s"}\n' "$sent"
        read -r go
        case "$go" in *'"continue":true'*) ;; *) exit 0 ;; esac
      done
      eval "pending_$1=''"
      sleep 0.3
      mkdir -p runs; printf '%s\n' "$2" > "$(mktemp runs/run.XXXXXX)"
      printf '{"raw":"ran %s"}\n' "$2" ;;
    *'"raw"'*) eval "pending_$1=\"\$pending_$1 $2\"" ;;
    *) exit 0 ;;
  esac
}
call A call-1
call A "call-2-$n"
call B call-3
if [ $record = yes ]; then
  mkdir -p convs; echo "$start $(date +%s%N)" > "$(mktemp convs/c.XXXXXX)"
fi
echo '{"end":"final","readings":[]}'
"#;

/// Five programs, `p3` the same text as `p1` (so the same request: every call, and the answer
/// note, shared), the others of distinct lengths, under `ref` declaring a peak for its record
/// conversations (`calls.memory_mb`), so that they are made at once.
const SHARED_MANIFEST: &str = "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\n\
    syntax_module = \"ENDS-SYNTAX\"\n\n\
    [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n\
    [[program]]\nid = \"p1\"\ntext = \"print 1 ;\"\n\n\
    [[program]]\nid = \"p2\"\ntext = \"print 22 ;\"\n\n\
    [[program]]\nid = \"p3\"\ntext = \"print 1 ;\"\n\n\
    [[program]]\nid = \"p4\"\ntext = \"print 333 ;\"\n\n\
    [[program]]\nid = \"p5\"\ntext = \"print 4444 ;\"\n\n\
    [[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n\
    [[implementation]]\nname = \"ref\"\ncommand = [\"./adapter\"]\ngiven = \"inputs\"\n\
    identity = { file = \"adapter\" }\nanswers = \"answers-ref\"\n\
    calls = { identity = { files = [\"pin\"] }, memory_mb = 1 }\n\
    time_ms = 30000\nviews = [{ projection = \"acc\", required = true }]\n\n\
    [[implementation]]\nname = \"other\"\ncommand = [\"./other\"]\ngiven = \"inputs\"\n\
    identity = { file = \"other\" }\nviews = [{ projection = \"acc\", required = true }]\n\n\
    [[check]]\nname = \"agree\"\nprojection = \"acc\"\nsubjects = [\"ref\", \"other\"]\n";

/// A flow of [`SHARED_MANIFEST`] whose adapter is [`SHARED`].
fn shared_flow(name: &str) -> PathBuf {
    let dir = flow_of(name, SHARED_MANIFEST);
    write(&dir.join("adapter"), SHARED);
    dir
}

/// The bytes of every call the fake backend made, sorted.
fn made(dir: &Path) -> Vec<String> {
    let mut made = fs::read_dir(dir.join("runs"))
        .map(|entries| {
            entries
                .map(|entry| fs::read_to_string(entry.unwrap().path()).unwrap())
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    made.sort();
    made
}

/// The most record conversations of `dir`'s adapter in flight at one instant (`convs/`).
fn most_at_once(dir: &Path) -> usize {
    let mut edges = Vec::new();
    for entry in fs::read_dir(dir.join("convs")).unwrap() {
        let text = fs::read_to_string(entry.unwrap().path()).unwrap();
        let (start, end) = text.trim().split_once(' ').unwrap();
        edges.push((start.parse::<u128>().unwrap(), 1_i64));
        edges.push((end.parse::<u128>().unwrap(), -1_i64));
    }
    edges.sort_unstable();
    let (mut now, mut most) = (0_i64, 0_i64);
    for (_, edge) in edges {
        now += edge;
        most = most.max(now);
    }
    usize::try_from(most).unwrap()
}

/// KFILL-2: with N above one the record conversations of a fill are made at once on the pool
/// (`compare/staged.rs`, "The schedule"), and keep what `--jobs 1` keeps. Every call misses, and
/// calls are shared: call 1 of each session by every program, and every call (with the answer
/// note) by `p1` and `p3`. At N four two record conversations overlap, each call is made exactly
/// once (a call in flight is awaited, then served from the record its maker wrote), and the
/// document (each row's source, `records.written` with each record under the program `--jobs 1`
/// makes it in, in that order), the records and the notes, byte for byte, are `--jobs 1`'s. A
/// plain compare of either then reads every call and gives the same rows.
#[test]
fn a_fill_at_n_jobs_makes_its_record_conversations_at_once_and_keeps_what_one_job_keeps() {
    let one = shared_flow("shared-1");
    let many = shared_flow("shared-4");
    write(&many.join("meet"), "");
    let (serial, serial_status) = compare(&one, &["--fill", "--jobs", "1"]);
    let (parallel, parallel_status) = compare(&many, &["--fill", "--jobs", "4"]);
    assert_eq!(serial_status, EXIT_YES, "{serial:#}");
    assert_eq!(parallel_status, serial_status, "{parallel:#}");
    assert_eq!(
        without_jobs(parallel.clone()),
        without_jobs(serial.clone()),
        "{parallel:#}"
    );
    assert_eq!(answers(&many), answers(&one), "{serial:#}");
    // `--jobs 1` makes each distinct call once: call 1 of each session, and the four distinct
    // calls 2 (`p3`'s is `p1`'s).
    let calls = made(&one);
    assert_eq!(calls.len(), 6, "{calls:?}");
    let mut distinct = calls.clone();
    distinct.dedup();
    assert_eq!(distinct, calls, "{calls:?}");
    assert_eq!(made(&many), calls, "each shared call is made exactly once");
    let written = serial["records"]["written"].as_array().unwrap();
    assert_eq!(written.len(), 6 + 4, "six calls and four notes: {serial:#}");
    let programs = written
        .iter()
        .map(|entry| entry["program"].as_str().unwrap())
        .collect::<Vec<_>>();
    // p1 makes its three calls and writes its note; p2, p4 and p5 their call 2 and note; p3
    // nothing, served by p1's records and note.
    assert_eq!(
        programs,
        ["p1", "p1", "p1", "p1", "p2", "p2", "p4", "p4", "p5", "p5"],
        "{serial:#}"
    );
    let sources = serial["implementations"][0]["present"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["source"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        sources,
        ["fill", "fill", "calls", "fill", "fill"],
        "{serial:#}"
    );
    assert_eq!(most_at_once(&one), 1);
    assert!(most_at_once(&many) >= 2, "{parallel:#}");
    // Every call has its record: a plain compare of either makes none and gives the same rows.
    let (compared, _) = compare(&one, &["--jobs", "1"]);
    let (compared_n, _) = compare(&many, &["--jobs", "4"]);
    assert_eq!(without_jobs(compared_n), without_jobs(compared.clone()));
    assert_eq!(compared["records"]["missing"], json!([]), "{compared:#}");
    assert_eq!(compared["records"]["moved"], json!([]), "{compared:#}");
    assert_eq!(made(&many), calls);
}

/// A server of `ref` (`[[implementation]] serve`, `compare/serve.rs`): its handshake, then each
/// row a run of `./adapter` whose lines it relays, the conversation's (`call`, `replayed`, `raw`,
/// `unavailable`) as they come and kink's replies to the run's stdin, and the rest of the run's
/// stdout, its exit status and its stderr as the row's end. Each start leaves a file under
/// `servers-ref/`. With a `servecrash` file the server dies after it relayed the first `raw`
/// line (the file removed: once); with a `serverestart` file it answers its first row as a
/// defect's (`oneshot`, `restart`), without running it, and exits.
const SERVE_REF: &str = r#"#!/bin/sh
mkdir -p servers-ref; mktemp servers-ref/s.XXXXXX > /dev/null
echo '{"serve":"kink-adapter-serve/1","leg":"ref"}'
esc() { sed 's/\\/\\\\/g; s/"/\\"/g' | awk '{printf "%s\\n", $0}'; }
while IFS= read -r req; do
  if [ -e serverestart ]; then
    rm -f serverestart
    printf '%s\n' '{"row":{"status":1,"stdout":"","stderr":"serve: threw\n","oneshot":true,"restart":true}}'
    exit 0
  fi
  d=$(mktemp -d)
  mkfifo "$d/in" "$d/out"
  ./adapter < "$d/in" > "$d/out" 2> "$d/err" &
  pid=$!
  exec 4> "$d/in" 5< "$d/out"
  printf '%s\n' "$req" >&4
  : > "$d/answer"
  while IFS= read -r line <&5; do
    case "$line" in
      '{"call"'*|'{"replayed"'*)
        printf '%s\n' "$line"
        IFS= read -r reply || exit 0
        printf '%s\n' "$reply" >&4 ;;
      '{"raw"'*|'{"unavailable"'*)
        printf '%s\n' "$line"
        if [ -e servecrash ]; then rm -f servecrash; kill $pid; exit 7; fi ;;
      *) printf '%s\n' "$line" > "$d/answer"; cat <&5 >> "$d/answer"; break ;;
    esac
  done
  exec 4>&- 5<&-
  wait $pid
  status=$?
  printf '{"row":{"status":%d,"stdout":"%s","stderr":"%s"}}\n' "$status" "$(esc < "$d/answer")" "$(esc < "$d/err")"
  rm -rf "$d"
done
"#;

/// A server of `other`: each row answered as `OTHER` answers it.
const SERVE_OTHER: &str = r#"#!/bin/sh
mkdir -p servers-other; mktemp servers-other/s.XXXXXX > /dev/null
echo '{"serve":"kink-adapter-serve/1","leg":"other"}'
while IFS= read -r req; do
  printf '%s\n' '{"row":{"status":0,"stdout":"{\"end\": \"final\", \"readings\": []}\n","stderr":""}}'
done
"#;

/// `flow_of(name, manifest)` with both implementations served (`serve`).
fn served_flow(name: &str, manifest: &str) -> PathBuf {
    let manifest = manifest
        .replace(
            "command = [\"./adapter\"]",
            "command = [\"./adapter\"]\nserve = [\"./serve-ref\"]",
        )
        .replace(
            "command = [\"./other\"]",
            "command = [\"./other\"]\nserve = [\"./serve-other\"]",
        );
    let dir = flow_of(name, &manifest);
    for (file, text) in [("serve-ref", SERVE_REF), ("serve-other", SERVE_OTHER)] {
        write(&dir.join(file), text);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(dir.join(file), fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
    dir
}

/// `args` on `runs`, whose rows are runs of `command`, and on `served`, whose rows are rows of
/// servers: the same document (but each row's `wall_ms`), status, records and backend work, and
/// at `--jobs 1` the same requests (above it, how many walks a record conversation follows
/// depends on timing, `a_fill_at_n_jobs_walks_programs_and_keeps_what_one_job_keeps`).
fn served_alike(runs_flow: &Path, served: &Path, args: &[&str]) -> Value {
    let (run, run_status) = compare(runs_flow, args);
    let (serve, serve_status) = compare(served, args);
    assert_eq!(
        without_jobs(serve.clone()),
        without_jobs(run.clone()),
        "{args:?}"
    );
    assert_eq!(serve_status, run_status, "{run:#}");
    assert_eq!(answers(served), answers(runs_flow), "{run:#}");
    if !args.contains(&"4") {
        assert_eq!(requests(served), requests(runs_flow), "{run:#}");
    }
    assert_eq!(backend(served), backend(runs_flow), "{run:#}");
    run
}

/// A served leg keeps what runs keep (`compare/serve.rs`): a cold fill, a warm fill and a plain
/// compare over three programs give the same documents, records and backend work whether each
/// row is a run of `command` or a row of a server, at `--jobs 1` and above; at `--jobs 1` one
/// server of each leg answers every row of the command, the stopped walks (`unrecorded`)
/// included.
#[test]
fn a_served_leg_keeps_what_runs_keep() {
    for jobs in ["1", "4"] {
        let runs_flow = flow_of(&format!("runs-{jobs}"), MANY);
        let served = served_flow(&format!("served-{jobs}"), MANY);
        let jobs = ["--jobs", jobs];
        // A plain compare of the cold flow: every walk is `unrecorded`, its row ended by kink.
        let cold = served_alike(&runs_flow, &served, &jobs);
        assert_eq!(cold["records"]["missing"].as_array().unwrap().len(), 3);
        let filled = served_alike(&runs_flow, &served, &[&["--fill"][..], &jobs].concat());
        assert_eq!(backend(&served), (3, 1, 0), "{filled:#}");
        served_alike(&runs_flow, &served, &[&["--fill"][..], &jobs].concat());
        let warm = served_alike(&runs_flow, &served, &jobs);
        assert_eq!(warm["records"]["missing"], json!([]), "{warm:#}");
        if jobs[1] == "1" {
            // `other`'s answers are cached after the first command, which asks it of one server.
            assert_eq!(
                (
                    count(&served, "servers-ref"),
                    count(&served, "servers-other")
                ),
                (4, 1),
                "one server of a leg per command that asks it"
            );
        }
    }
}

/// A server that dies mid-row, after its row's first call was made and recorded, gave the row no
/// answer: the row is conversed again by a run of `command`, served that call from its record
/// (its backend, started for the next call, is first sent it again: a replay), and the fill keeps
/// what a fill of runs keeps (the document, each call made once and recorded under the row, the
/// row's source `fill`). A row the server marks `oneshot` and `restart` is conversed again so too,
/// with nothing made twice.
#[test]
fn a_lost_row_is_conversed_again_by_a_run() {
    for (lost, work) in [("servecrash", (3, 2, 1)), ("serverestart", (3, 1, 0))] {
        let runs_flow = flow(&format!("runs-{lost}"));
        let served = served_flow(&format!("served-{lost}"), MANIFEST);
        write(&served.join(lost), "");
        let (run, run_status) = compare(&runs_flow, &["--fill"]);
        let (fill, status) = compare(&served, &["--fill"]);
        assert_eq!(without_jobs(fill.clone()), without_jobs(run), "{lost}");
        assert_eq!(status, run_status, "{fill:#}");
        assert_eq!(answers(&served), answers(&runs_flow), "{fill:#}");
        let present = &fill["implementations"][0]["present"];
        assert_eq!(present[0]["source"], "fill", "{fill:#}");
        assert!(!served.join(lost).exists(), "the server met its {lost}");
        assert_eq!(backend(&served), work, "{lost}: {fill:#}");
        assert_eq!(count(&served, "servers-ref"), 1, "{lost}");
    }
}
