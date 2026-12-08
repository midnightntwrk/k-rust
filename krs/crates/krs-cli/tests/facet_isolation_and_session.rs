//! Regression tests for:
//! 1. Multi-crate facet isolation: editing unrelated workspace members or unrelated entries in
//!    the root workspace `Cargo.toml`, or enabling features on a facet from an unrelated workspace
//!    member, does not leak features into the facet's collector or invalidate `ResultCache` /
//!    `DefinitionCache`, and collectors share `<target>/krs/collector-target`.
//! 2. `krs session`: loading a definition once and evaluating multiple sequential typed
//!    configurations (including `save_state`/`state_id` resumption, rule observations, and
//!    coverage) produces bit-for-bit identical typed `end` values and `krs-observations/1`
//!    observations as single-shot `krs run`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};
use serde_json::{Value, json};

const FACET_LIB: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Int, KSequence};

k::sorts! {
    Prog: k::KItem;
}

#[k::constructors(sort = Prog, result = KResult)]
pub enum ProgSyntax {
    #[k::syntax("step ( {n} , {delta} )")]
    Step { n: Int, delta: Int },
    #[k::syntax("yield ( {n} )")]
    Yield { n: Int },
    #[k::syntax("done ( {n} )")]
    Done { n: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "acc")]
    pub acc: Int,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] program: Prog) -> Self {
        Self {
            k: k::k![program],
            acc: 0,
        }
    }
}

k::rules! {
    for Machine;
    use ProgSyntax::*;

    apply_step: { k: [Step { n, delta }, ..], acc: a } => {
        k: [Yield { n: n + delta }, ..],
        acc: a + n + delta,
    };

    finish_yield: { k: [Yield { n }, ..], acc: a } => {
        k: [Done { n: n + a }, ..],
        acc: a,
    };
}
"#;

fn create_workspace() -> (krs_test_support::TempDir, std::path::PathBuf) {
    let dir = temp_dir();
    let root = dir.path();
    let krs_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    let krs_toml = serde_json::to_string(krs_path.to_str().unwrap()).unwrap();

    fs::create_dir_all(root.join("syntax_facet/src")).unwrap();
    fs::create_dir_all(root.join("unrelated_app/src")).unwrap();

    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"[workspace]
members = ["syntax_facet", "unrelated_app"]
resolver = "3"

[workspace.dependencies]
k = {{ package = "krs", path = {krs_toml} }}
"#
        ),
    )
    .unwrap();

    fs::write(
        root.join("syntax_facet/Cargo.toml"),
        r#"[package]
name = "syntax_facet"
version = "0.1.0"
edition = "2024"
publish = false

[features]
default = []
extra = []

[dependencies]
k = { workspace = true }

[package.metadata.krs]
k-namespace = "ORG-KRS-FACET-ISOLATION"

[package.metadata.krs.definitions.main]
"#,
    )
    .unwrap();
    fs::write(root.join("syntax_facet/src/lib.rs"), FACET_LIB).unwrap();

    // Unrelated workspace member that enables `syntax_facet/extra`!
    fs::write(
        root.join("unrelated_app/Cargo.toml"),
        r#"[package]
name = "unrelated_app"
version = "0.1.0"
edition = "2024"
publish = false

[dependencies]
syntax_facet = { path = "../syntax_facet", features = ["extra"] }
"#,
    )
    .unwrap();
    fs::write(
        root.join("unrelated_app/src/lib.rs"),
        "pub fn unrelated() -> u32 { 1 }\n",
    )
    .unwrap();

    let manifest = root.join("syntax_facet/Cargo.toml");
    (dir, manifest)
}

fn krs_cmd(target: &Path, root: &Path) -> Command {
    let mut command = krs_command(env!("CARGO_BIN_EXE_krs"));
    fixture_build_env(&mut command, target);
    command.current_dir(root);
    command
}

#[test]
fn unrelated_workspace_edits_and_features_do_not_invalidate_facet_cache() {
    let target = shared_fixture_target();
    let (dir, manifest) = create_workspace();
    let root = dir.path();
    let m1 = root.join("m1.json");
    let m2 = root.join("m2.json");
    let m3 = root.join("m3.json");

    // 1. Initial `krs check` on `syntax_facet`.
    let out1 = krs_cmd(target.path(), root)
        .args([
            "check",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "syntax_facet",
            "--definition",
            "main",
            "--timings",
            m1.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out1.status.success(),
        "initial check failed:\n{}",
        String::from_utf8_lossy(&out1.stderr)
    );

    // Verify shared collector target directory was used, and `syntax_facet`'s generated collector
    // did NOT inherit `unrelated_app`'s `extra` feature!
    assert!(
        target.path().join("krs/collector-target").is_dir(),
        "expected shared collector-target directory under {}",
        target.path().display()
    );
    let collector_manifest = fs::read_dir(target.path().join("krs/collectors"))
        .unwrap()
        .filter_map(Result::ok)
        .filter_map(|entry| fs::read_to_string(entry.path().join("Cargo.toml")).ok())
        .find(|text| text.contains("syntax_facet"))
        .expect("collector manifest for syntax_facet must exist");
    assert!(
        !collector_manifest.contains("\"extra\""),
        "unrelated workspace member's `extra` feature leaked into collector:\n{collector_manifest}"
    );

    // 2. Edit BOTH the unrelated member source AND the root workspace `Cargo.toml` (adding a new
    // unrelated member + an unrelated workspace dependency comment/entry).
    fs::write(
        root.join("unrelated_app/src/lib.rs"),
        "pub fn unrelated() -> u32 { 42 }\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("unrelated_extra/src")).unwrap();
    fs::write(
        root.join("unrelated_extra/Cargo.toml"),
        "[package]\nname = \"unrelated_extra\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    )
    .unwrap();
    fs::write(root.join("unrelated_extra/src/lib.rs"), "pub fn x() {}\n").unwrap();
    let old_root_toml = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    let new_root_toml = old_root_toml.replace(
        "members = [\"syntax_facet\", \"unrelated_app\"]",
        "members = [\"syntax_facet\", \"unrelated_app\", \"unrelated_extra\"]",
    ) + "unrelated_extra = { path = \"unrelated_extra\" }\n";
    fs::write(root.join("Cargo.toml"), new_root_toml).unwrap();

    // Re-run `krs check` on `syntax_facet`: ResultCache MUST hit (`result.reused == 1`)!
    let out2 = krs_cmd(target.path(), root)
        .args([
            "check",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "syntax_facet",
            "--definition",
            "main",
            "--timings",
            m2.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out2.status.success(),
        "second check failed:\n{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let has_span = |doc: &Value, id: &str| {
        doc["spans"]
            .as_array()
            .is_some_and(|spans| spans.iter().any(|span| span["id"] == id))
    };
    let doc2: Value = serde_json::from_slice(&fs::read(&m2).unwrap()).unwrap();
    assert!(
        has_span(&doc2, "result.reuse") && !has_span(&doc2, "collector.run"),
        "unrelated workspace edit invalidated syntax_facet cache:\n{doc2:#}"
    );

    // 3. Edit `syntax_facet/src/lib.rs` itself: ResultCache MUST invalidate (no `result.reuse`,
    // `collector.run` executes)!
    let updated_lib = FACET_LIB.replace("acc: 0,", "acc: 1,");
    fs::write(root.join("syntax_facet/src/lib.rs"), updated_lib).unwrap();
    let out3 = krs_cmd(target.path(), root)
        .args([
            "check",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "syntax_facet",
            "--definition",
            "main",
            "--timings",
            m3.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out3.status.success(),
        "third check failed:\n{}",
        String::from_utf8_lossy(&out3.stderr)
    );
    let doc3: Value = serde_json::from_slice(&fs::read(&m3).unwrap()).unwrap();
    assert!(
        !has_span(&doc3, "result.reuse") && has_span(&doc3, "collector.run"),
        "editing syntax_facet itself should invalidate cache:\n{doc3:#}"
    );
}

#[test]
fn session_sequential_typed_runs_match_single_shot_krs_run() {
    let target = shared_fixture_target();
    let (dir, manifest) = create_workspace();
    let root = dir.path();

    let observe_file = root.join("observe.toml");
    fs::write(
        &observe_file,
        r#"[[observe.point]]
name = "yielded"
after = ["crate::apply_step"]
cells = ["acc"]
stutter = "count"
"#,
    )
    .unwrap();

    // Baseline single-shot `krs run` for input 1 (typed `--input PGM=...`, `--output end` and `--output observations`).
    let input1 = r#"{"Step":{"n":10,"delta":5}}"#;
    let input2 = r#"{"Step":{"n":20,"delta":7}}"#;

    let run_single = |input: &str, output_mode: &str, extra: &[&str]| -> Value {
        let out = krs_cmd(target.path(), root)
            .args([
                "run",
                "--manifest-path",
                manifest.to_str().unwrap(),
                "--package",
                "syntax_facet",
                "--definition",
                "main",
                "--input",
                &format!("PGM={input}"),
                "--output",
                output_mode,
            ])
            .args(extra)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "single-shot krs run ({output_mode}) failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };

    let single_end_1 = run_single(input1, "end", &[]);
    let single_obs_1 = run_single(
        input1,
        "observations",
        &["--observe", observe_file.to_str().unwrap()],
    );
    let single_end_2 = run_single(input2, "end", &[]);

    // Spawn a single persistent `krs session` process and run multiple sequential typed requests.
    let mut child = krs_cmd(target.path(), root)
        .args([
            "session",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "syntax_facet",
            "--definition",
            "main",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    let mut send = |req: Value| -> Value {
        writeln!(stdin, "{}", serde_json::to_string(&req).unwrap()).unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        let n = stdout.read_line(&mut line).unwrap();
        assert!(n > 0, "unexpected EOF from krs session");
        serde_json::from_str(&line).unwrap()
    };

    // Request 1: full run of input1 with observations + coverage.
    let r1 = send(json!({
        "id": "req-1",
        "inputs": { "PGM": { "Step": { "n": 10, "delta": 5 } } },
        "observe_file": observe_file,
        "coverage": true,
    }));
    assert_eq!(r1["schema"], "krs-session/1");
    assert_eq!(r1["id"], "req-1");
    assert_eq!(r1["ok"], true, "{r1:#}");
    assert_eq!(r1["end"], single_end_1, "session end != single-shot krs run");
    assert_eq!(
        r1["observations"], single_obs_1,
        "session observations != single-shot krs run"
    );
    assert!(
        r1["coverage"].is_object(),
        "expected coverage payload: {r1:#}"
    );

    // Request 1b: inline `observe` JSON (without double-nesting `"observe"`).
    let r1b = send(json!({
        "id": "req-1b",
        "inputs": { "PGM": { "Step": { "n": 10, "delta": 5 } } },
        "observe": {
            "point": [{
                "name": "yielded",
                "after": ["crate::apply_step"],
                "cells": ["acc"],
                "stutter": "count"
            }]
        }
    }));
    assert_eq!(r1b["ok"], true, "{r1b:#}");
    assert_eq!(r1b["observations"], single_obs_1);

    // Request 2a & 2b: two-stage stopped + resumed run of input2 (`stop_after: ["crate::apply_step"]`
    // with `save_state: true`, then resume `state_id` to completion), verifying final end matches
    // single-shot `krs run` bit-for-bit!
    let r2a = send(json!({
        "id": "req-2a",
        "inputs": { "PGM": { "Step": { "n": 20, "delta": 7 } } },
        "stop_after": ["crate::apply_step"],
        "save_state": true,
    }));
    assert_eq!(r2a["ok"], true, "{r2a:#}");
    assert_eq!(r2a["halt"], "stopped");
    let state_id = r2a["state_id"].as_str().unwrap().to_owned();

    let r2b = send(json!({
        "id": "req-2b",
        "state_id": state_id,
    }));
    assert_eq!(r2b["ok"], true, "{r2b:#}");
    assert_eq!(r2b["halt"], "stuck");
    assert_eq!(
        r2b["end"], single_end_2,
        "resumed session end != single-shot krs run"
    );

    // Request 3: drop_state + clear_states + correlation `id` preserved on schema/field errors + shutdown.
    let r3 = send(json!({ "id": "req-3", "op": "drop_state", "state_id": state_id }));
    assert_eq!(r3["ok"], true);
    assert_eq!(r3["dropped"], true);

    let r3b = send(json!({ "id": "req-3b", "op": "clear_states" }));
    assert_eq!(r3b["ok"], true);
    assert_eq!(r3b["cleared"], 0);

    let r4 = send(json!({ "id": "req-4", "state_id": state_id }));
    assert_eq!(r4["ok"], false, "dropped state_id should error cleanly");
    assert_eq!(r4["id"], "req-4");

    let r4b = send(json!({ "id": "req-4b", "unknown_field": 123 }));
    assert_eq!(r4b["ok"], false, "unknown field should error cleanly");
    assert_eq!(r4b["id"], "req-4b", "id must be echoed on invalid request");

    let r5 = send(json!({ "id": "req-5", "op": "shutdown" }));
    assert_eq!(r5["ok"], true);

    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success(), "krs session exited with {status:?}");
}
