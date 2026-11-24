//! Committed answer records (`[[implementation]] answers = "<dir>"`, kc3 R15, README "Committed
//! answer records"): `compare` reads an answer's record before the cache and the cache before it
//! runs the implementation, names where each row's answer came from (`answer_source`), writes the
//! record of every answer that has none and never of a failure, writes nothing under `--locked`
//! (a missing record is then a finding), and lists the records no request of the run reads
//! (`records.stale`) without deleting them.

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

const SPEC: &str = "[spec]\nentry = \"ends.k\"\nmain_module = \"ENDS\"\nsyntax_module = \"ENDS-SYNTAX\"\n\n\
     [[end]]\nclass = \"finished\"\nfunction = \"done\"\n\n\
     [[end]]\nclass = \"refused\"\nfunction = \"failed\"\n\n";

/// The implementation, `./run`: it answers by the file `mode` beside the flow, `ok` the
/// definition's acceptance of both programs (and, under `/5`, `<out>` as K text), every other
/// mode one way an answer fails, or `exhausted`.
const RUN: &str = r#"#!/bin/sh
req=$(cat); mode=$(cat mode)
case "$mode:$req" in
  malformed:*) echo 'no answer' ;;
  refusal:*) echo '{"end": "rejected", "refused": {"end": "nope"}}' ;;
  exit:*) exit 3 ;;
  timeout:*) exec sleep 5 ;;
  unavailable:*) echo '{"end": "unavailable", "reason": "no toolchain"}' ;;
  exhausted:*) echo '{"end": "exhausted", "reason": "out of fuel"}' ;;
  *'"print 3 ;"'*'kink-implementation/4'*) echo '{"end": "final"}' ;;
  *'"print 3 ;"'*) echo '{"end": "final", "cells": {"out": "3"}}' ;;
  *) echo '{"end": "rejected", "refused": {"end": "failed"}, "message": "fails"}' ;;
esac
"#;

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-answer-records-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn program(id: &str, text: &str) -> String {
    format!("[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n\n")
}

/// The manifest of `programs` and one implementation `run` of `protocol` whose answers are
/// recorded under `answers/`, named by the file `pin`: an acceptance view, and under `/5` an end
/// view of `<out>` as K text.
fn manifest(programs: &str, protocol: &str) -> String {
    let out = if protocol == "kink-implementation/5" {
        ", { name = \"out\", compare = [\"out\"] }"
    } else {
        ""
    };
    format!(
        "{SPEC}{programs}[[implementation]]\nname = \"run\"\nprotocol = \"{protocol}\"\n\
         command = [\"./run\"]\ngiven = \"inputs\"\nidentity = {{ file = \"pin\" }}\n\
         answers = \"answers\"\ntime_ms = 2000\n\
         views = [{{ name = \"accepts\", kind = \"accepts\", required = true }}{out}]\n"
    )
}

fn install_run(dir: &Path) {
    write(&dir.join("run"), RUN);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(dir.join("run"), fs::Permissions::from_mode(0o755)).unwrap();
    }
}

/// A flow of `ENDS_K` with `run`, its pin, and the mode `ok`.
fn flow(name: &str, programs: &str, protocol: &str) -> PathBuf {
    let dir = scratch(name);
    write(&dir.join("ends.k"), ENDS_K);
    write(&dir.join("pin"), "build 1\n");
    write(&dir.join("mode"), "ok");
    write(&dir.join("FLOW.toml"), &manifest(programs, protocol));
    install_run(&dir);
    dir
}

fn compare(dir: &Path, args: &[&str]) -> (Value, u8) {
    let args = args.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>();
    let command = FlowCommand::parse("compare", CommandFiles::default(), &args).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    dispatch(manifest, command, FrontEnd::default()).expect("the command's thread does not panic")
}

/// Each row's `[program, answer_source, cached]`.
fn sources(document: &Value) -> Value {
    json!(
        document["rows"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .map(|row| json!([row["program"], row["answer_source"], row["cached"]]))
            .collect::<Vec<_>>()
    )
}

/// The files under `dir/answers`, by name, with their bytes.
fn records(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let Ok(entries) = fs::read_dir(dir.join("answers")) else {
        return BTreeMap::new();
    };
    entries
        .map(|entry| {
            let entry = entry.unwrap();
            (
                entry.file_name().into_string().unwrap(),
                fs::read(entry.path()).unwrap(),
            )
        })
        .collect()
}

/// A member of `records` as `[implementation, program, record]` triples (`stale`: pairs).
fn listed(document: &Value, member: &str) -> Vec<Value> {
    document["records"][member]
        .as_array()
        .unwrap_or_else(|| panic!("{member}: {document:#}"))
        .iter()
        .map(|entry| {
            if member == "stale" {
                json!([entry["implementation"], entry["record"]])
            } else {
                json!([entry["implementation"], entry["program"], entry["record"]])
            }
        })
        .collect()
}

fn remove_cache(dir: &Path) {
    let _ = fs::remove_dir_all(dir.join(kink_flow::results::CACHE_DIRECTORY));
}

/// The first `compare` writes one record per answered request, each the canonical JSON of the
/// cache's record and one newline; a second, with the implementation's command gone and no
/// cache, answers every row from its record (exit 0) and writes nothing. An implementation that
/// answers the same thing writes the same bytes, from a run or from the cache. `--locked` with a
/// record missing answers it (from the cache, else a run), writes nothing, and exits 1 listing
/// it, the lock itself unchanged. A record no current program's request reads is `stale`,
/// listed and kept.
#[test]
fn answers_are_recorded_beside_the_flow_and_read_first() {
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = flow("recorded", &programs, "kink-implementation/5");

    let (first, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{first:#}");
    assert_eq!(first["version"], 19, "{first:#}");
    assert_eq!(
        first["implementations"][0]["answers"], "answers",
        "{first:#}"
    );
    assert_eq!(
        sources(&first),
        json!([["print", "run", false], ["fail", "run", false]]),
        "{first:#}"
    );
    let written = records(&dir);
    assert_eq!(written.len(), 2, "{first:#}");
    let names = written
        .keys()
        .map(|name| format!("answers/{name}"))
        .collect::<Vec<_>>();
    let mut listed_written = listed(&first, "written")
        .iter()
        .map(|entry| entry[2].as_str().unwrap().to_owned())
        .collect::<Vec<_>>();
    listed_written.sort();
    assert_eq!(listed_written, names, "{first:#}");
    // A record is the cache's record: its key, named by the key's digest, and the answer.
    for (name, bytes) in &written {
        let text = std::str::from_utf8(bytes).unwrap();
        let mut record: Value = serde_json::from_str(text).unwrap();
        assert_eq!(
            text,
            format!("{}\n", kink_patch::canonical_json(&record)),
            "{name}"
        );
        assert!(record["answer"].is_string(), "{record:#}");
        record.as_object_mut().unwrap().remove("answer");
        assert_eq!(record["version"], "kink-flow/implementation-answer/v1");
        assert_eq!(record["command"], json!(["./run"]));
        assert_eq!(
            format!(
                "{}.json",
                kink_patch::sha256(kink_patch::canonical_json(&record).as_bytes())
            ),
            *name
        );
    }
    let modified = |dir: &Path| {
        fs::read_dir(dir.join("answers"))
            .unwrap()
            .map(|entry| entry.unwrap().metadata().unwrap().modified().unwrap())
            .collect::<Vec<_>>()
    };
    let times = modified(&dir);

    // The command removed, the cache gone: every answer is its record's.
    fs::remove_file(dir.join("run")).unwrap();
    remove_cache(&dir);
    let (replayed, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{replayed:#}");
    assert_eq!(
        sources(&replayed),
        json!([["print", "record", true], ["fail", "record", true]]),
        "{replayed:#}"
    );
    // The same verdicts: the rows differ only in where their answers came from.
    let without_source = |document: &Value| {
        let mut rows = document["rows"].clone();
        for row in rows.as_array_mut().unwrap() {
            for key in ["answer_source", "cached", "wall_ms"] {
                row.as_object_mut().unwrap().remove(key);
            }
        }
        rows
    };
    assert_eq!(
        without_source(&replayed),
        without_source(&first),
        "{replayed:#}"
    );
    assert!(listed(&replayed, "written").is_empty(), "{replayed:#}");
    assert!(listed(&replayed, "stale").is_empty(), "{replayed:#}");
    assert_eq!(records(&dir), written);
    assert_eq!(
        modified(&dir),
        times,
        "a record already there is never written again"
    );

    // The same answers, from a run and then from the cache, write the same bytes.
    install_run(&dir);
    fs::remove_dir_all(dir.join("answers")).unwrap();
    remove_cache(&dir);
    let (rerun, _) = compare(&dir, &[]);
    assert_eq!(listed(&rerun, "written").len(), 2, "{rerun:#}");
    assert_eq!(records(&dir), written);
    fs::remove_dir_all(dir.join("answers")).unwrap();
    let (cached, _) = compare(&dir, &[]);
    assert_eq!(
        sources(&cached),
        json!([["print", "cache", true], ["fail", "cache", true]]),
        "{cached:#}"
    );
    assert_eq!(records(&dir), written);

    // `--locked` with a record missing: answered, written nowhere, exit 1 naming it.
    let lock = dir.join("kink.lock");
    let lock_arg = lock.to_str().unwrap().to_owned();
    let (locking, status) = compare(&dir, &["--lock", &lock_arg]);
    assert_eq!(status, EXIT_YES, "{locking:#}");
    let fail_record = listed(&first, "written")
        .into_iter()
        .find(|entry| entry[1] == "fail")
        .unwrap()[2]
        .as_str()
        .unwrap()
        .to_owned();
    fs::remove_file(dir.join(&fail_record)).unwrap();
    for (source, wipe) in [("cache", false), ("run", true)] {
        if wipe {
            remove_cache(&dir);
        }
        let (locked, status) = compare(&dir, &["--lock", &lock_arg, "--locked"]);
        assert_eq!(status, EXIT_NO, "{locked:#}");
        assert_eq!(locked["lock"]["status"], "unchanged", "{locked:#}");
        assert_eq!(
            sources(&locked),
            json!([["print", "record", true], ["fail", source, source != "run"]]),
            "{locked:#}"
        );
        assert_eq!(
            listed(&locked, "missing"),
            vec![json!(["run", "fail", fail_record])],
            "{locked:#}"
        );
        assert!(listed(&locked, "written").is_empty(), "{locked:#}");
        assert!(!dir.join(&fail_record).exists());
        let lines = kink_flow::answer_records::record_lines(&locked);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(
            lines[0].starts_with(&format!("{fail_record}: no record of run's answer to fail")),
            "{lines:?}"
        );
    }
    // Without `--locked` the record is written, and `--locked` then passes.
    let (_, status) = compare(&dir, &["--lock", &lock_arg]);
    assert_eq!(status, EXIT_YES);
    assert_eq!(records(&dir), written);
    let (locked, status) = compare(&dir, &["--lock", &lock_arg, "--locked"]);
    assert_eq!(status, EXIT_YES, "{locked:#}");
    assert!(listed(&locked, "missing").is_empty(), "{locked:#}");

    // A program removed: its record is stale, listed and kept.
    write(
        &dir.join("FLOW.toml"),
        &manifest(&program("print", "print 3 ;"), "kink-implementation/5"),
    );
    let (removed, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{removed:#}");
    assert_eq!(
        listed(&removed, "stale"),
        vec![json!(["run", fail_record])],
        "{removed:#}"
    );
    assert_eq!(records(&dir), written);
    let text = kink_flow::compare::text(&removed).unwrap();
    assert!(
        text.contains("records: 0 written, 0 missing, 0 unwritten, 1 stale\n"),
        "{text}"
    );

    // Renamed under `/5`, whose request names no program: the record answers the new name.
    write(
        &dir.join("FLOW.toml"),
        &manifest(
            &[
                program("printed", "print 3 ;"),
                program("failing", "fail 4"),
            ]
            .concat(),
            "kink-implementation/5",
        ),
    );
    fs::remove_file(dir.join("run")).unwrap();
    remove_cache(&dir);
    let (renamed, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{renamed:#}");
    assert_eq!(
        sources(&renamed),
        json!([["printed", "record", true], ["failing", "record", true]]),
        "{renamed:#}"
    );
    assert_eq!(records(&dir), written);
}

/// Under `kink-implementation/4` the request names the program, so a renamed case is another
/// request: it is asked again, its record written, and the old name's record is stale.
#[test]
fn a_renamed_case_under_protocol_4_is_another_request() {
    let dir = flow(
        "renamed-4",
        &program("print", "print 3 ;"),
        "kink-implementation/4",
    );
    let (first, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{first:#}");
    let old = listed(&first, "written")[0][2].clone();
    write(
        &dir.join("FLOW.toml"),
        &fs::read_to_string(dir.join("FLOW.toml"))
            .unwrap()
            .replace("id = \"print\"", "id = \"printed\""),
    );
    let (renamed, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_YES, "{renamed:#}");
    assert_eq!(
        sources(&renamed),
        json!([["printed", "run", false]]),
        "{renamed:#}"
    );
    assert_eq!(listed(&renamed, "written").len(), 1, "{renamed:#}");
    assert_eq!(
        listed(&renamed, "stale"),
        vec![json!(["run", old])],
        "{renamed:#}"
    );
    assert_eq!(records(&dir).len(), 2);
}

/// A failure is never recorded (`malformed` by the protocol or by the front end's reading of
/// `refused`, `exit`, `timeout`, `unavailable`, `spawn`); an `exhausted` answer is.
#[test]
fn failures_are_never_recorded_and_exhausted_is() {
    let programs = [program("print", "print 3 ;"), program("fail", "fail 4")].concat();
    let dir = flow("failures", &programs, "kink-implementation/5");
    for (mode, kind, status) in [
        ("malformed", "malformed", EXIT_UNASKED),
        ("refusal", "malformed", EXIT_UNASKED),
        ("exit", "exit", EXIT_NO),
        ("timeout", "timeout", EXIT_UNANSWERED),
        ("unavailable", "unavailable", EXIT_UNASKED),
        ("spawn", "spawn", EXIT_UNASKED),
    ] {
        // The mode is no part of the identity, so no cached answer of another mode is read.
        remove_cache(&dir);
        write(&dir.join("mode"), mode);
        if mode == "spawn" {
            fs::remove_file(dir.join("run")).unwrap();
        }
        let (document, got) = compare(&dir, &[]);
        assert_eq!(got, status, "{mode}: {document:#}");
        let rows = document["rows"].as_array().unwrap();
        for row in rows {
            assert_eq!(row["failure"]["kind"], kind, "{mode}: {document:#}");
            assert_eq!(row["answer_source"], "run", "{mode}: {document:#}");
        }
        assert!(
            listed(&document, "written").is_empty(),
            "{mode}: {document:#}"
        );
        assert!(records(&dir).is_empty(), "{mode}: {:?}", records(&dir));
    }
    install_run(&dir);
    remove_cache(&dir);
    write(&dir.join("mode"), "exhausted");
    let (document, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_UNANSWERED, "{document:#}");
    assert_eq!(listed(&document, "written").len(), 2, "{document:#}");
    fs::remove_file(dir.join("run")).unwrap();
    remove_cache(&dir);
    let (replayed, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_UNANSWERED, "{replayed:#}");
    for row in replayed["rows"].as_array().unwrap() {
        assert_eq!(row["answer_source"], "record", "{replayed:#}");
        assert_eq!(row["failure"]["kind"], "exhausted", "{replayed:#}");
    }

    // A record that cannot be written (`answers` is a file) is `unwritten`, exit 2.
    install_run(&dir);
    remove_cache(&dir);
    fs::remove_dir_all(dir.join("answers")).unwrap();
    write(&dir.join("answers"), "not a directory");
    write(&dir.join("mode"), "ok");
    let (unwritten, status) = compare(&dir, &[]);
    assert_eq!(status, EXIT_UNASKED, "{unwritten:#}");
    assert_eq!(listed(&unwritten, "unwritten").len(), 2, "{unwritten:#}");
    assert!(listed(&unwritten, "written").is_empty(), "{unwritten:#}");
    let lines = kink_flow::answer_records::record_lines(&unwritten);
    assert_eq!(lines.len(), 2, "{lines:?}");
    assert!(lines[0].contains("cannot be written"), "{lines:?}");
}
