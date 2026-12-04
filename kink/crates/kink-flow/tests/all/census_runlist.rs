//! KINK-CENSUS-RUNLIST (fz26 P7-SIMPLE-KINK design, (a) stream cells): the definition-level census
//! reads only the open hooks k-rust evaluates without a run-level record; an open hook an execute
//! request cannot evaluate (a console operation, or one k-rust has no evaluator for) is judged per
//! run, through the run's `unsupportedHooks` list (kink-native `exclusion::RUN_LIST_HOOKS`). And a
//! program may not bind `$IO` on a definition with stream cells (`stream-mode`). The fixtures are
//! in `testdata/k/runlist`, outside the flow corpus that `tests/all/modality.rs` walks.

use kink_flow::{
    FlowManifest,
    admit::admit,
    cli::{EXIT_UNANSWERED, EXIT_YES, coverage},
    coverage::CoverageOptions,
    results::CACHE_DIRECTORY,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

/// A private copy of `testdata/k/runlist` for one test, and the path of its manifest `manifest`.
fn fixture(manifest: &str, test: &str) -> PathBuf {
    let from = kink_patch::repo::kink_root().join("testdata/k/runlist");
    let to = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-census-runlist-{}", std::process::id()))
        .join(test);
    let _ = fs::remove_dir_all(&to);
    fs::create_dir_all(&to).unwrap();
    for entry in fs::read_dir(&from).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() != CACHE_DIRECTORY && entry.file_type().unwrap().is_file() {
            fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
        }
    }
    to.join(manifest)
}

/// `kink-flow coverage` of `manifest`, its status checked: 3 when a program has no comparable
/// end (`unknown` or `timeout`), else 0.
#[track_caller]
fn classes(manifest: &Path) -> Value {
    let (document, status) = coverage(
        manifest,
        &CoverageOptions {
            verify: false,
            cache: None,
            ..CoverageOptions::default()
        },
    );
    let unanswered = document["programs"]
        .as_array()
        .unwrap()
        .iter()
        .any(|program| program["class"] == "unknown" || program["class"] == "timeout");
    let expected = if unanswered {
        EXIT_UNANSWERED
    } else {
        EXIT_YES
    };
    assert_eq!(status, expected, "{document:#}");
    document
}

/// `(id, class, cause)` of every program row.
fn rows(document: &Value) -> Vec<(String, String, String)> {
    document["programs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| {
            (
                p["id"].as_str().unwrap().to_owned(),
                p["class"].as_str().unwrap().to_owned(),
                p["cause"].as_str().unwrap_or_default().to_owned(),
            )
        })
        .collect()
}

/// Every row's id and class, and for each row whose class is not `comparable` that its cause
/// holds `reason` (for an exclusion, `excluded(name)`).
#[track_caller]
fn assert_rows(document: &Value, expected: &[(&str, &str, Option<&str>)]) {
    let rows = rows(document);
    assert_eq!(
        rows.iter()
            .map(|(id, class, _)| (id.as_str(), class.as_str()))
            .collect::<Vec<_>>(),
        expected
            .iter()
            .map(|(id, class, _)| (*id, *class))
            .collect::<Vec<_>>(),
        "{rows:#?}"
    );
    for ((id, _, cause), (_, _, reason)) in rows.iter().zip(expected) {
        match reason {
            Some(reason) => assert!(cause.contains(reason), "{id}: {cause}"),
            None => assert!(cause.is_empty(), "{id}: {cause}"),
        }
    }
}

/// The text a baseline row's cause holds when the run is excluded for `exclusion`.
fn excluded(exclusion: &str) -> String {
    format!("is no evidence: {exclusion})")
}

mod kink_tier {
    use super::*;

    /// Review R2-S1: in `iopw` (console operations, no bytes pair) the programs that apply
    /// `#write` and `#getc` are unknown for their run's `unsupported-hook`, and `n`, which applies
    /// neither, is comparable. Before, every program was `implementation-chosen-hook` (the census
    /// of `IO.write` and `IO.getc`). The full `iop` adds a rule applying the bytes pair. Until
    /// definition-exclusion v11 the pair was on the census and every program, `n` included, was
    /// `implementation-chosen-hook`. KCore's text settles the pair's map
    /// (kk:t461-bytes-string-char-map, latin1; a registry row `bytes-string-char-map` until
    /// T461ROWS) and k-rust evaluates exactly it, so `iop` is judged as
    /// `iopw` is, and `b`, whose run reads `Bytes2String(String2Bytes("ab"))`, the string "ab",
    /// is comparable.
    #[test]
    #[ignore = "kink"]
    fn console_operations_are_judged_per_run_and_the_bytes_pair_is_decided() {
        let document = classes(&fixture("FLOW-iopw.toml", "iopw"));
        assert_rows(
            &document,
            &[
                ("w", "unknown", Some(&excluded("unsupported-hook"))),
                ("g", "unknown", Some(&excluded("unsupported-hook"))),
                ("n", "comparable", None),
            ],
        );
        let document = classes(&fixture("FLOW-iop.toml", "iop"));
        assert_rows(
            &document,
            &[
                ("w", "unknown", Some(&excluded("unsupported-hook"))),
                ("g", "unknown", Some(&excluded("unsupported-hook"))),
                ("b", "comparable", None),
                ("n", "comparable", None),
            ],
        );
    }

    /// A left-hand-side map key whose match fails: with `#getc(0)` in it (`lhsio`) the run lists
    /// `IO.getc` on `unsupportedHooks` though no rule applies, so the program is unknown for its
    /// run (before: `implementation-chosen-hook`); with the bytes pair in it (`lhs`, review B1)
    /// the census excluded the definition, the hit and the miss alike, until definition-exclusion
    /// v11. The pair's map is settled (`latin1`, by KCore's text since T461ROWS, a registry row
    /// before) and k-rust evaluates exactly it, so the key
    /// `Bytes2String(String2Bytes(S))` is `S` for these strings, the run lists nothing, and both
    /// programs are comparable: the hit ends with 7 in `<r>`, the miss stuck at `go("ab")`.
    #[test]
    #[ignore = "kink"]
    fn a_failing_left_hand_side_is_judged_by_its_run() {
        let document = classes(&fixture("FLOW-lhsio.toml", "lhsio"));
        assert_rows(
            &document,
            &[("miss", "unknown", Some(&excluded("unsupported-hook")))],
        );
        let document = classes(&fixture("FLOW-lhs.toml", "lhs"));
        assert_rows(
            &document,
            &[("miss", "comparable", None), ("hit", "comparable", None)],
        );
    }

    /// Stock SIMPLE (untyped), unedited: the list-free programs, the empty one, `var x;`, and
    /// `var x; x = read();` on empty input and on `5\n`, are comparable. Before (with
    /// KINK-SC-DEFINED) each was `implementation-chosen-hook`: the prelude's stream rules, copied
    /// into its stream cells, apply `#getc`, `#write` and `Float2String`. Each end holds its
    /// stream cells, so it states the text printed and the input not yet read.
    ///
    /// `print(1);` and `var x = read(); print(x);` are comparable too since KINK-OVERLOAD-VALUE:
    /// the store keeps `main`'s body, which holds an irreducible overloaded list application
    /// (`1, .Vals`; `x = read(), .Exps`). With KINK-CENSUS-RUNLIST alone they were excluded by
    /// nothing but unknown ("a baseline declaration-scoped oracle gate rejected"): the walk
    /// admitted no overload application. It now admits one where k-rust's `is_data` holds.
    ///
    /// Moved (KMAINRED, `flow_support::OVERLOAD_UNCOVERED_STOP` names the cause): every one of
    /// the six baselines now stops at depth 1, at a step that separates SIMPLE's overloaded
    /// lists, taking no reading of `overload-uncovered-arguments`, so each is `unknown` for that
    /// stop and nothing else (no exclusion). A precision loss in k-rust: when it is won back each
    /// row returns to `comparable`, the expected move.
    #[test]
    #[ignore = "kink"]
    fn stock_simple_programs_are_comparable() {
        let manifest = fixture("FLOW-simple.toml", "simple");
        let document = classes(&manifest);
        let stop = Some(crate::flow_support::OVERLOAD_UNCOVERED_STOP);
        assert_rows(
            &document,
            &[
                ("empty", "unknown", stop),
                ("decl", "unknown", stop),
                ("read-empty", "unknown", stop),
                ("read-5", "unknown", stop),
                ("print", "unknown", stop),
                ("read-print", "unknown", stop),
            ],
        );
        assert!(
            rows(&document)
                .iter()
                .all(|(_, _, cause)| !cause.contains("is no evidence")),
            "{document:#}"
        );
    }

    /// A program that binds `$IO` on stock SIMPLE, a definition with stream cells, is refused at
    /// the inputs stage with reason `stream-mode`, whatever the value; binding `$STDIN` is
    /// admitted. Before, all three were admitted.
    #[test]
    #[ignore = "kink"]
    fn binding_io_on_a_stream_definition_is_refused() {
        let manifest = fixture("FLOW-simple-io.toml", "simple-io");
        let admission = admit(&FlowManifest::read(&manifest).unwrap());
        assert!(
            admission.record.refusal.is_none(),
            "{}",
            admission.record.text()
        );
        let outcomes = admission
            .programs
            .iter()
            .map(|p| {
                (
                    p.id.as_str(),
                    p.outcome
                        .as_ref()
                        .err()
                        .map(|r| (r.stage.as_str(), r.reason.as_str())),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            outcomes,
            [
                ("io-on", Some(("inputs", "stream-mode"))),
                ("io-off", Some(("inputs", "stream-mode"))),
                ("stdin", None),
            ]
        );
    }
}
