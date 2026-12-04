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

/// A private copy of `whole-text/<name>`; its `FLOW.toml`.
fn fixture(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-whole-text-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&flow(&format!("whole-text/{name}")), &dir);
    dir.join("FLOW.toml")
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
}
