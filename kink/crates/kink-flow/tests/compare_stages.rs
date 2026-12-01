//! Staged implementations (`[[implementation]] run = { command, identity }`, `compare/staged.rs`):
//! the reference's run is recorded under what it was given (the prepared files, the run stage's
//! command and identity), and the answer is converted from the recorded raw output on every
//! compare. A fake adapter stands in for the binding (`binding`, read by the prepare stage) and
//! for kore.k's compiled definition (`def`, read by the convert stage); the fake reference counts
//! its runs.

use kink_flow::{
    CommandFiles, FlowCommand, FlowManifest, FrontEnd,
    cli::{EXIT_YES, dispatch},
};
use serde_json::Value;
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

/// The prepare and convert stages. Prepare writes `input`, whose bytes the "binding" decides:
/// `prepared-2` where `binding` says `bytes2`, else `prepared-1`, whatever else it says. Convert
/// answers by the "definition" `def`: accepted where it says `accept`, rejected otherwise.
const ADAPTER: &str = r#"#!/bin/sh
req=$(cat)
dir=$(printf '%s' "$req" | sed -n 's/.*"prepared":"\([^"]*\)".*/\1/p')
case "$req" in
  *'"stage":"prepare"'*)
    if grep -q bytes2 binding; then printf 'prepared-2' > "$dir/input"; else printf 'prepared-1' > "$dir/input"; fi
    echo '{"prepared":true}' ;;
  *'"stage":"convert"'*)
    if grep -q accept def; then echo '{"end":"final","readings":[]}'
    else echo '{"end":"rejected","readings":[],"refused":{"end":"failed"},"message":"no"}'; fi ;;
  *) exit 3 ;;
esac
"#;

/// The reference: one file under `runs/` per run, its raw output the prepared input's text.
const REFERENCE: &str = r#"#!/bin/sh
req=$(cat)
dir=$(printf '%s' "$req" | sed -n 's/.*"prepared":"\([^"]*\)".*/\1/p')
mkdir -p runs
mktemp runs/run.XXXXXX > /dev/null
printf '{"raw":"%s"}\n' "$(cat "$dir/input")"
"#;

const MANIFEST: &str = "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\n\
    syntax_module = \"ENDS-SYNTAX\"\n\n\
    [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
    [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n\
    [[program]]\nid = \"print\"\ntext = \"print 3 ;\"\n\n\
    [[projection]]\nname = \"acc\"\nkind = \"accepts\"\n\n\
    [[implementation]]\nname = \"ref\"\ncommand = [\"./adapter\"]\ngiven = \"inputs\"\n\
    identity = { file = \"adapter\" }\nanswers = \"answers-ref\"\n\
    run = { command = [\"./reference\"], identity = { files = [\"reference\", \"pin\"] } }\n\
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
    for (file, text) in [("adapter", ADAPTER), ("reference", REFERENCE), ("other", OTHER)] {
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

/// The reference's runs so far.
fn runs(dir: &Path) -> usize {
    fs::read_dir(dir.join("runs")).map_or(0, Iterator::count)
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

/// The run records the flow keeps.
fn records(dir: &Path) -> Vec<String> {
    let mut names = fs::read_dir(dir.join("answers-ref"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect::<Vec<_>>();
    names.sort();
    names
}

/// A fill runs the reference once and records it; a compare then reads the record and runs none.
fn filled(name: &str) -> PathBuf {
    let dir = flow(name);
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 1, "{fill:#}");
    assert_eq!(fill["records"]["written"].as_array().unwrap().len(), 1, "{fill:#}");
    let record: Value =
        serde_json::from_slice(&fs::read(dir.join("answers-ref").join(&records(&dir)[0])).unwrap())
            .unwrap();
    assert_eq!(record["version"], "kink-flow/implementation-run/v1", "{record:#}");
    assert_eq!(record["raw"], "prepared-1", "{record:#}");
    assert_eq!(record["answer"]["end"], "final", "{record:#}");
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "record", "{compared:#}");
    assert_eq!(row(&compared)["answer"]["end"], "final", "{compared:#}");
    assert_eq!(compared["records"]["moved"], serde_json::json!([]), "{compared:#}");
    assert_eq!(runs(&dir), 1, "a compare runs no reference");
    dir
}

/// Required test 1, the soundness property: a change of what converts the raw output (the
/// definition the convert stage reads) re-derives the answer from the same record, runs no
/// reference, and reports the answer as moved.
#[test]
fn a_changed_conversion_moves_the_answer_and_runs_nothing() {
    let dir = filled("conversion");
    write(&dir.join("def"), "reject\n");
    let (compared, _) = compare(&dir, &[]);
    assert_eq!(runs(&dir), 1, "the run is not made again: {compared:#}");
    let row = row(&compared);
    assert_eq!(row["answer_source"], "record", "{compared:#}");
    assert_eq!(row["answer"]["end"], "rejected", "derived under today's definition: {compared:#}");
    let moved = compared["records"]["moved"].as_array().unwrap();
    assert_eq!(moved.len(), 1, "{compared:#}");
    assert_eq!(moved[0]["program"], "print");
    assert_eq!(moved[0]["recorded"]["end"], "final", "{compared:#}");
    assert_eq!(moved[0]["derived"]["end"], "rejected", "{compared:#}");
    assert!(compared["records"]["missing"].as_array().unwrap().is_empty());
    // A fill finds the record present: still no run, and the same move reported.
    let (fill, _) = compare(&dir, &["--fill"]);
    assert_eq!(runs(&dir), 1, "{fill:#}");
    assert_eq!(fill["records"]["moved"].as_array().unwrap().len(), 1, "{fill:#}");
}

/// Required test 2: a change of the prepare side's code that leaves the prepared bytes as they
/// were (a rebuilt binding) keeps the run's key: no run, the same answer, nothing moved.
#[test]
fn a_rebuilt_binding_with_the_same_prepared_bytes_keeps_the_record() {
    let dir = filled("rebuilt");
    write(&dir.join("binding"), "build 2, rebuilt\n");
    write(&dir.join("adapter"), &format!("{ADAPTER}# edited\n"));
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 1, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "record", "{compared:#}");
    assert_eq!(row(&compared)["answer"]["end"], "final", "{compared:#}");
    assert_eq!(compared["records"]["moved"], serde_json::json!([]), "{compared:#}");
    assert_eq!(records(&dir).len(), 1);
}

/// Required test 3: other prepared bytes are another key. Without `--fill` the program is
/// unrecorded (listed with the missing records, no reference run); with it, the reference runs
/// once and its record is written, after which the first record is stale.
#[test]
fn other_prepared_bytes_rekey_the_run() {
    let dir = filled("rekeyed");
    let first = records(&dir);
    write(&dir.join("binding"), "bytes2\n");
    let (compared, status) = compare(&dir, &[]);
    assert_ne!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 1, "{compared:#}");
    let unrecorded = row(&compared);
    assert_eq!(unrecorded["failure"]["kind"], "unrecorded", "{compared:#}");
    assert_eq!(unrecorded["answer_source"], "unrecorded", "{compared:#}");
    let missing = compared["records"]["missing"].as_array().unwrap();
    assert_eq!(missing.len(), 1, "{compared:#}");
    assert_eq!(missing[0]["stage"], "run", "{compared:#}");
    assert_eq!(missing[0]["program"], "print", "{compared:#}");

    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 2, "one run for the new key: {fill:#}");
    let (compared, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{compared:#}");
    assert_eq!(runs(&dir), 2, "{compared:#}");
    assert_eq!(row(&compared)["answer_source"], "record", "{compared:#}");
    assert_eq!(
        compared["records"]["stale"],
        serde_json::json!([{"implementation": "ref", "record": format!("answers-ref/{}", first[0])}]),
        "{compared:#}"
    );
    assert!(compared["records"]["unreadable"].as_array().unwrap().is_empty(), "{compared:#}");
}

/// A change of the run stage's identity (its code or the toolchain's pin) is another key.
#[test]
fn a_changed_run_identity_rekeys_the_run() {
    let dir = filled("pin");
    write(&dir.join("pin"), "toolchain 2\n");
    let (fill, status) = compare(&dir, &["--fill"]);
    assert_eq!(status, EXIT_YES, "{fill:#}");
    assert_eq!(runs(&dir), 2, "{fill:#}");
}
