//! k-rust's whole-text answer about a run's definition (`crate::whole_text`): a report on the
//! run document (`definition_whole_text`, its counts), a mark on each program row where a
//! sentence is decided false (`definition_nomodel`), and one stderr line where the answer is not
//! `"none"`. It refuses nothing: the program's class and expectation are the run's own.
//!
//! The fixtures `testdata/flow/whole-text/*` are run with `--baselines-only` through the binary,
//! on private copies: `nomodel` writes `B orBool true => B` at the symbol hooked BOOL.or, which
//! k-rust decides false of every model; `model` writes no sentence at a hooked symbol.

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_flow::whole_text::{COUNTS_MEMBER, MEMBER, ROW_MEMBER};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// A private copy of `whole-text/<name>` under `<dir_name>`; its `FLOW.toml`.
fn fixture_named(name: &str, dir_name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-whole-text-{}", std::process::id()))
        .join(dir_name);
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&flow(&format!("whole-text/{name}")), &dir);
    dir.join("FLOW.toml")
}

/// A private copy of `whole-text/<name>`; its `FLOW.toml`.
fn fixture(name: &str) -> PathBuf {
    fixture_named(name, name)
}

/// `kink-flow run FLOW.toml --baselines-only` on the fixture: its document and its stderr.
fn baselines(name: &str) -> (Value, String) {
    let manifest = fixture(name);
    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
        .arg("run")
        .arg(&manifest)
        .args(["--baselines-only", "--compile-workers", "1"])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let document: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|e| panic!("{name}: {e}\nstderr: {stderr}"));
    assert_eq!(document["spec"]["outcome"], "admitted", "{document:#}");
    (document, stderr)
}

fn programs(document: &Value) -> &[Value] {
    document["programs"].as_array().unwrap()
}

/// The kink tier's tests: each runs `run --baselines-only` on a small K flow (kink/.config/kink-tiers.toml).
mod kink_tier {
    use super::*;

    /// The text with a hook sentence k-rust decides false: `decided_false` names it, the counts
    /// count it, the program row carries `definition_nomodel`, the stderr line says so, and the
    /// program is judged as it would be without the report (its run is comparable).
    #[test]
    #[ignore = "kink"]
    fn a_sentence_decided_false_is_reported_on_the_document_the_rows_and_stderr() {
        let (document, stderr) = baselines("nomodel");
        let answer = &document[MEMBER];
        let decided_false = answer["decided_false"]
            .as_array()
            .unwrap_or_else(|| panic!("{answer:#}"));
        assert!(!decided_false.is_empty(), "{answer:#}");
        assert!(
            decided_false
                .iter()
                .any(|id| id.as_str().is_some_and(|id| id.contains("BOOL.or"))),
            "{answer:#}"
        );
        assert!(answer["undecided"].is_array(), "{answer:#}");
        assert_eq!(
            document[COUNTS_MEMBER]["decided_false"],
            decided_false.len(),
            "{document:#}"
        );
        for row in programs(&document) {
            assert_eq!(row[ROW_MEMBER], true, "{row:#}");
            assert_eq!(row["class"], "comparable", "{row:#}");
        }
        assert!(
            stderr.lines().any(|line| line.starts_with(&format!(
                "kink-flow: the definition's whole text: {} sentences decided false (no model: \
             every answer is vacuous)",
                decided_false.len()
            ))),
            "{stderr}"
        );
    }

    /// The contrast: no sentence decided false, so no row carries the mark and no line is printed. The answer is `"none"` only without undecided sentences, and every K text
    /// carries the prelude's ceil equation at MAP.concat (hook-never-paired), so here it is an
    /// `undecided` list; `"none"` itself is checked on the value (`whole_text`'s unit tests).
    #[test]
    #[ignore = "kink"]
    fn a_text_with_no_sentence_decided_false_marks_no_row() {
        let (document, stderr) = baselines("model");
        let answer = &document[MEMBER];
        assert!(
            *answer == "none"
                || answer["decided_false"]
                    .as_array()
                    .is_some_and(Vec::is_empty),
            "{answer:#}"
        );
        assert_eq!(document[COUNTS_MEMBER]["decided_false"], 0, "{document:#}");
        for row in programs(&document) {
            assert!(row.get(ROW_MEMBER).is_none(), "{row:#}");
        }
        assert!(
            !stderr.contains("no model: every answer is vacuous"),
            "{stderr}"
        );
        // Undecided sentences alone (the prelude's) print no line.
        assert!(!stderr.contains("the definition's whole text"), "{stderr}");
    }

    /// Whole-text report memo reuse, invalidation, `--no-memo`, and `--verify`:
    /// 1. Cold run writes `memo/whole_text/<spec>.json` and prints the `reading the definition's
    ///    whole text` progress line.
    /// 2. Warm second run on the unchanged definition reuses the memo (skips the live read line
    ///    and produces the identical `definition_whole_text` and counts).
    /// 3. `--no-memo` ignores the memo and computes live.
    /// 4. Forging the stored memo causes `--verify` to detect the mismatch and fail without
    ///    overwriting the memo.
    /// 5. Editing the definition changes the spec digest, invalidates the old memo, and writes a
    ///    new memo record.
    #[test]
    #[ignore = "kink"]
    fn a_whole_text_report_is_cached_and_reused_on_unchanged_definition() {
        let manifest = fixture_named("model", "model-cache");
        let dir = manifest.parent().unwrap();
        let cache_dir = dir.join(kink_flow::results::CACHE_DIRECTORY);
        let whole_text_dir = cache_dir.join(kink_flow::memo::MEMO_DIRECTORY).join("whole_text");

        let run_cli = |extra: &[&str]| -> (Value, String, bool) {
            let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
                .arg("run")
                .arg(&manifest)
                .args(["--baselines-only", "--compile-workers", "1", "--progress"])
                .args(extra)
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
            let document: Value = serde_json::from_slice(&output.stdout)
                .unwrap_or_else(|e| panic!("{e}\nstderr: {stderr}"));
            (document, stderr, output.status.success())
        };

        // 1. Cold run: reads live and writes memo/whole_text/<spec>.json.
        let (cold, cold_err, cold_ok) = run_cli(&[]);
        assert!(cold_ok, "{cold:#}\n{cold_err}");
        assert!(
            cold_err.contains("reading the definition's whole text"),
            "expected cold run to read whole text live:\n{cold_err}"
        );
        let memo_files: Vec<PathBuf> = fs::read_dir(&whole_text_dir)
            .expect("memo/whole_text directory created")
            .map(|entry| entry.unwrap().path())
            .collect();
        assert_eq!(memo_files.len(), 1, "{memo_files:?}");
        let memo_path = memo_files[0].clone();

        // 2. Warm run on unchanged definition: hits memo, skips live read, identical report.
        let (warm, warm_err, warm_ok) = run_cli(&[]);
        assert!(warm_ok, "{warm:#}\n{warm_err}");
        assert!(
            !warm_err.contains("reading the definition's whole text"),
            "expected warm run to hit memo/whole_text without re-reading live:\n{warm_err}"
        );
        assert_eq!(warm[MEMBER], cold[MEMBER]);
        assert_eq!(warm[COUNTS_MEMBER], cold[COUNTS_MEMBER]);

        // 3. `--no-memo` bypasses the memo and reads live.
        let (no_memo, no_memo_err, no_memo_ok) = run_cli(&["--no-memo"]);
        assert!(no_memo_ok, "{no_memo:#}\n{no_memo_err}");
        assert!(
            no_memo_err.contains("reading the definition's whole text"),
            "expected --no-memo to recompute live:\n{no_memo_err}"
        );
        assert_eq!(no_memo[MEMBER], cold[MEMBER]);

        // 4. Forging the stored memo (preserving valid schema + record_sha256) is caught by
        //    `--verify` and not overwritten.
        let original_record = fs::read_to_string(&memo_path).unwrap();
        let record_json: Value = serde_json::from_str(&original_record).unwrap();
        let key = record_json["key"].clone();
        let forged_value = serde_json::json!({
            "decided_false": ["forged sentence"],
            "undecided": [],
        });
        let store = kink_corpus::Store::new(&cache_dir);
        let forged_wt = kink_flow::whole_text::WholeText::from_memo_value(&forged_value).unwrap();
        kink_flow::memo::write_whole_text(&store, &memo_path, &key, &forged_wt);
        let forged_bytes = fs::read_to_string(&memo_path).unwrap();

        let mutations_path = dir.join("EMPTY_MUTATIONS.toml");
        fs::write(&mutations_path, "mutation = []\n").unwrap();
        let verify_output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
            .arg("run")
            .arg(&manifest)
            .arg(&mutations_path)
            .args(["--verify", "--compile-workers", "1", "--progress"])
            .output()
            .unwrap();
        let verify_err = String::from_utf8_lossy(&verify_output.stderr).into_owned();
        let verified: Value = serde_json::from_slice(&verify_output.stdout)
            .unwrap_or_else(|e| panic!("{e}\nstderr: {verify_err}"));
        let verify_ok = verify_output.status.success();
        assert!(
            !verify_ok,
            "expected --verify to fail on forged whole_text memo:\n{verified:#}\n{verify_err}"
        );
        let mismatches = verified["mismatches"].as_array().unwrap();
        assert!(
            mismatches
                .iter()
                .any(|m| m["cached"].get("whole_text").is_some()),
            "expected whole_text mismatch in mismatches: {mismatches:#?}"
        );
        assert_eq!(
            fs::read_to_string(&memo_path).unwrap(),
            forged_bytes,
            "--verify must not overwrite memo"
        );
        // 4b. Narrowed `--verify --only <id>` still verifies any stored whole_text memo on disk,
        //     reports the mismatch, omits `definition_whole_text`, and does not overwrite it.
        let one_mutation_path = dir.join("ONE_MUTATION.toml");
        fs::write(
            &one_mutation_path,
            "[[mutation]]\nid = \"go-stays-go\"\nnote = \"narrowed verify probe\"\n\n  [[mutation.edit]]\n  find = \"go => done\"\n  replace = \"go => go\"\n",
        )
        .unwrap();
        let narrow_verify = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
            .arg("run")
            .arg(&manifest)
            .arg(&one_mutation_path)
            .args([
                "--verify",
                "--only",
                "go-stays-go",
                "--compile-workers",
                "1",
                "--progress",
            ])
            .output()
            .unwrap();
        let narrow_err = String::from_utf8_lossy(&narrow_verify.stderr).into_owned();
        let narrow_doc: Value = serde_json::from_slice(&narrow_verify.stdout)
            .unwrap_or_else(|e| panic!("{e}\nstderr: {narrow_err}"));
        assert!(
            !narrow_verify.status.success(),
            "expected narrowed --verify --only to fail on forged whole_text memo:\n{narrow_doc:#}\n{narrow_err}"
        );
        assert!(
            narrow_doc.get(MEMBER).is_none(),
            "narrowed document must still omit definition_whole_text: {narrow_doc:#}"
        );
        let narrow_mismatches = narrow_doc["mismatches"].as_array().unwrap();
        assert!(
            narrow_mismatches
                .iter()
                .any(|m| m["cached"].get("whole_text").is_some()),
            "expected whole_text mismatch in narrowed --verify: {narrow_mismatches:#?}"
        );
        assert_eq!(
            fs::read_to_string(&memo_path).unwrap(),
            forged_bytes,
            "narrowed --verify must not overwrite memo"
        );
        // Restore valid memo before edit test.
        fs::write(&memo_path, original_record).unwrap();

        // 5. Editing the definition changes the spec digest, invalidates the cache, and writes a
        //    second memo file under the new digest.
        let k_file = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .find(|p| p.extension().and_then(|e| e.to_str()) == Some("k"))
            .expect("fixture .k file");
        let mut src = fs::read_to_string(&k_file).unwrap();
        src.push_str("\n// comment edit to change spec digest\n");
        fs::write(&k_file, src).unwrap();

        let (edited, edited_err, edited_ok) = run_cli(&[]);
        assert!(edited_ok, "{edited:#}\n{edited_err}");
        assert!(
            edited_err.contains("reading the definition's whole text"),
            "expected edited definition to miss cache and recompute live:\n{edited_err}"
        );
        let memo_files_after: Vec<PathBuf> = fs::read_dir(&whole_text_dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        assert_eq!(memo_files_after.len(), 2, "{memo_files_after:?}");
    }
}
