//! `[run] determinacy` (README "Determinacy kills"; kink `trust.md`, "What a determinacy kill
//! trusts"): a mutant whose run reaches a value the definition's decisions leave open, where the
//! baseline's run reaches none, is killed by its own slot, `determinacy`; without the key nothing
//! changes.
//!
//! Every run is on a private copy of `testdata/flow/determinacy`, driven through
//! `kink_flow::cli::run`. Its baseline shows an integer in base 10, which no run reads an open
//! value of; `tie` adds `Float2Int(I / 510)` to it first, so on `big` (255) its run rounds 0.5,
//! a tie whose integer the definition leaves open ("the nearest integer" names 0 and 1; k-rust
//! class `float-rounding`), and on `nine` it rounds 9 / 510, no tie, to 0, and agrees.
//!
//! Moved for k-rust's base2string-letter-case: the open value was `Base2String`'s letter case
//! (`hex` showed 255 in base 16, `"ff"`), now a decided open point and no mark.

use crate::flow_support;

use flow_support::{copy_dir, flow};
use kink_campaign::ScheduleMode;
use kink_flow::{
    cli::EXIT_UNASKED,
    search::{RunMode, RunOptions},
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-determinacy-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// A private copy of the fixture for `test`; its `FLOW.toml` without `[run]` unless `key`.
fn fixture(test: &str, key: bool) -> PathBuf {
    let dir = scratch(test).join("determinacy");
    copy_dir(&flow("determinacy"), &dir);
    let manifest = dir.join("FLOW.toml");
    if !key {
        let text = fs::read_to_string(&manifest).unwrap();
        let without = text.replace("[run]\ndeterminacy = true\n\n", "");
        assert_ne!(without, text);
        fs::write(&manifest, without).unwrap();
    }
    manifest
}

/// `kink-flow run` on `manifest` and its `MUTATIONS.toml` through the CLI's library entry.
fn run(manifest: &Path, options: &RunOptions) -> Value {
    let (document, status) = kink_flow::cli::run_mode(
        manifest,
        &manifest.with_file_name("MUTATIONS.toml"),
        options,
        RunMode::Search,
    );
    assert_ne!(status, EXIT_UNASKED, "{document:#}");
    document
}

fn serial() -> RunOptions {
    RunOptions {
        compile_workers: Some(1),
        ..RunOptions::default()
    }
}

fn row<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("no mutation {id}: {document:#}"))
}

/// `(id, status, killer, reason)` of every row, in order.
fn verdicts(document: &Value) -> Vec<(String, Value, Value, Value)> {
    document["mutations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["id"].as_str().unwrap().to_owned(),
                row["status"].clone(),
                row["killer"].clone(),
                row["reason"].clone(),
            )
        })
        .collect()
}

/// The executed entry of `program` in `row`.
fn entry<'r>(row: &'r Value, program: &str) -> &'r Value {
    row["executed"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["program"] == program)
        .unwrap_or_else(|| panic!("{program} not executed: {row:#}"))
}

/// The document without what differs between equal runs: its wall times.
fn timeless(value: &Value) -> Value {
    match value {
        Value::Object(map) => Value::Object(
            map.iter()
                .filter(|(key, _)| {
                    !matches!(key.as_str(), "call_wall_ms" | "wall_ms" | "baseline_ms")
                })
                .map(|(key, value)| (key.clone(), timeless(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(timeless).collect()),
        other => other.clone(),
    }
}

mod kink_tier {
    use super::*;

    /// With the key, `tie` is killed by `big` on its determinacy slot alone: its end slots are
    /// `unknown` (its run gave no side), the slot names its subjects, the kill has no ends
    /// difference, and `nine`, where `tie` reads no open value, agrees on every slot.
    /// `decimal-again` survives with the slot agreeing, and `off-by-one` is killed by its end with
    /// the slot agreeing. A second run serves every program from tier 1 with the same entries.
    #[test]
    #[ignore = "kink"]
    fn a_mutant_that_reaches_an_open_value_is_killed_by_the_determinacy_slot() {
        let manifest = fixture("killed", true);
        let document = run(&manifest, &serial());
        let tie = row(&document, "tie");
        assert_eq!(
            (tie["status"].as_str(), tie["killer"].as_str()),
            (Some("killed"), Some("big")),
            "{tie:#}"
        );
        let big = entry(tie, "big");
        assert_eq!(big["outcome"], "distinguish", "{big:#}");
        assert_eq!(
            big["slots"],
            serde_json::json!({
                "exit-stop": {"outcome": "unknown"},
                "whole-term": {"outcome": "unknown"},
                "determinacy": {
                    "outcome": "distinguish",
                    "subjects": {"baseline": "decided", "mutant": "open"},
                },
            }),
            "{big:#}"
        );
        assert_eq!(big["difference"], Value::Null, "{big:#}");
        assert_eq!(big["cause"], Value::Null, "{big:#}");
        // `nine`, where the run reads no open value, agrees on every slot where it ran before the
        // kill.
        if let Some(nine) = tie["executed"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["program"] == "nine")
        {
            assert_eq!(nine["outcome"], "agree", "{nine:#}");
            assert_eq!(nine["slots"]["determinacy"]["outcome"], "agree", "{nine:#}");
        }
        let survivor = row(&document, "decimal-again");
        assert_eq!(survivor["status"], "survived", "{survivor:#}");
        for program in ["nine", "big"] {
            assert_eq!(
                entry(survivor, program)["slots"]["determinacy"]["outcome"],
                "agree",
                "{survivor:#}"
            );
        }
        let off = row(&document, "off-by-one");
        assert_eq!(off["status"], "killed", "{off:#}");
        let killer = entry(off, off["killer"].as_str().unwrap());
        assert_eq!(
            killer["slots"]["whole-term"]["outcome"], "distinguish",
            "{killer:#}"
        );
        assert_eq!(
            killer["slots"]["determinacy"]["outcome"], "agree",
            "{killer:#}"
        );
        assert_ne!(killer["difference"], Value::Null, "{killer:#}");

        // Tier 1: the second run's entries are the first's, read from the store.
        let warm = run(&manifest, &serial());
        assert_eq!(verdicts(&warm), verdicts(&document));
        for id in ["tie", "decimal-again", "off-by-one"] {
            for (cold, warm) in row(&document, id)["executed"]
                .as_array()
                .unwrap()
                .iter()
                .zip(row(&warm, id)["executed"].as_array().unwrap())
            {
                assert_eq!(warm["cached"], true, "{id}: {warm:#}");
                assert_eq!(warm["outcome"], cold["outcome"], "{id}: {warm:#}");
                // An end slot's sides come from the record's difference on a cached entry; every
                // slot's outcome, and the determinacy slot whole, are the live entry's.
                let outcomes = |entry: &Value| {
                    entry["slots"]
                        .as_object()
                        .unwrap()
                        .iter()
                        .map(|(name, slot)| (name.clone(), slot["outcome"].clone()))
                        .collect::<Vec<_>>()
                };
                assert_eq!(outcomes(warm), outcomes(cold), "{id}: {warm:#}");
                assert_eq!(
                    warm["slots"]["determinacy"], cold["slots"]["determinacy"],
                    "{id}: {warm:#}"
                );
            }
        }
    }

    /// Without the key nothing changes: `tie` is `unknown` with reason
    /// `implementation-chosen-value`, as before the key existed, no entry has a determinacy slot,
    /// the tier-1 context does not name it, and the other rows keep their verdicts.
    #[test]
    #[ignore = "kink"]
    fn without_the_key_a_mutant_that_reaches_an_open_value_is_unknown() {
        let with = run(&fixture("with-key", true), &serial());
        let document = run(&fixture("without-key", false), &serial());
        let tie = row(&document, "tie");
        assert_eq!(
            (tie["status"].as_str(), tie["reason"].as_str()),
            (Some("unknown"), Some("implementation-chosen-value")),
            "{tie:#}"
        );
        assert_eq!(entry(tie, "big")["outcome"], "unknown", "{tie:#}");
        for row in document["mutations"].as_array().unwrap() {
            for entry in row["executed"].as_array().unwrap() {
                assert!(entry["slots"].get("determinacy").is_none(), "{entry:#}");
            }
        }
        assert_ne!(
            document["outcome_cache"]["context_sha256"],
            with["outcome_cache"]["context_sha256"]
        );
        let others = |document: &Value| {
            verdicts(document)
                .into_iter()
                .filter(|(id, ..)| id != "tie")
                .collect::<Vec<_>>()
        };
        assert_eq!(others(&document), others(&with));
    }

    /// A baseline that itself reads the open value keeps today's verdict with the key: the program
    /// is not comparable, and every row is as without the key. The baseline is the fixture's `tie`,
    /// whose run on `big` rounds the tie 0.5; its one mutation, `decimal`, shows the integer alone,
    /// which reads no open value.
    #[test]
    #[ignore = "kink"]
    fn a_baseline_that_reads_an_open_value_keeps_its_verdict() {
        let open = |test: &str, key: bool| {
            let manifest = fixture(test, key);
            let spec = manifest.with_file_name("determinacy.k");
            let text = fs::read_to_string(&spec).unwrap();
            let tie = text.replace(
                "str(Base2String(I, 10))",
                "str(Base2String(I +Int Float2Int(Int2Float(I, 53, 11) /Float 510.0), 10))",
            );
            assert_ne!(tie, text);
            fs::write(&spec, tie).unwrap();
            fs::write(
                manifest.with_file_name("MUTATIONS.toml"),
                r#"[[mutation]]
    id = "decimal"
    note = "shows the integer alone in base 10, which reads no open value"

      [[mutation.edit]]
      rule = "show"
      find = "Base2String(I +Int Float2Int(Int2Float(I, 53, 11) /Float 510.0), 10)"
      replace = "Base2String(I, 10)"
    "#,
            )
            .unwrap();
            run(&manifest, &serial())
        };
        let with = open("baseline-open-with-key", true);
        let without = open("baseline-open-without-key", false);
        assert_eq!(verdicts(&with), verdicts(&without), "{with:#}");
        let decimal = row(&with, "decimal");
        assert!(
            decimal["executed"]
                .as_array()
                .unwrap()
                .iter()
                .all(|entry| entry["program"] != "big"),
            "{decimal:#}"
        );
    }

    /// Two jobs give the serial run's document, and `--full` the first-kill run's verdicts, with
    /// `tie` killed by `big` alone (its run on `nine` agreeing on every slot) and `off-by-one` by
    /// both programs.
    #[test]
    #[ignore = "kink"]
    fn jobs_and_full_read_a_determinacy_kill_as_any_kill() {
        let serial_document = run(&fixture("serial", true), &serial());
        let jobs = run(
            &fixture("jobs", true),
            &RunOptions {
                jobs: std::num::NonZeroUsize::new(2),
                ..serial()
            },
        );
        assert_eq!(
            timeless(&jobs["mutations"]),
            timeless(&serial_document["mutations"])
        );
        let full = run(
            &fixture("full", true),
            &RunOptions {
                schedule: ScheduleMode::Full,
                ..serial()
            },
        );
        assert_eq!(verdicts(&full), verdicts(&serial_document));
        assert_eq!(row(&full, "tie")["killed_by"], serde_json::json!(["big"]));
        let nine = entry(row(&full, "tie"), "nine");
        assert_eq!(nine["outcome"], "agree", "{nine:#}");
        assert_eq!(nine["slots"]["determinacy"]["outcome"], "agree", "{nine:#}");
        assert_eq!(
            row(&full, "off-by-one")["killed_by"],
            serde_json::json!(["nine", "big"])
        );
    }

    /// A program judged by its ruling (`[ruled]`) is killed by the determinacy slot too
    /// (DEEPREVIEW Q3, a8's ruling of 2026-12-11; README "Programs judged by their ruling"):
    /// `big` is a case whose document states its baseline's end, listed in `RULED.toml`, and
    /// `tie`'s run on it reads an open value, so its end slots have no side and the document
    /// judges no answer, yet the run's answer rests on the host: a kill by `big`, under
    /// first-kill and `--full`, never `ruled_undecided`.
    #[test]
    #[ignore = "kink"]
    fn a_ruled_program_is_killed_by_the_determinacy_slot() {
        let manifest = fixture("ruled", true);
        let dir = manifest.parent().unwrap();
        let text = fs::read_to_string(&manifest).unwrap();
        let big = "\n[[program]]\nid = \"big\"\ntext = \"start(255)\"\n";
        assert!(text.contains(big));
        fs::write(
            &manifest,
            text.replace(big, "\n[[program]]\ncases = \"cases/*.toml\"\n")
                + "\n[ruled]\nprograms = \"RULED.toml\"\n",
        )
        .unwrap();
        fs::create_dir_all(dir.join("cases")).unwrap();
        fs::write(
            dir.join("cases/big.toml"),
            "[inputs]\nPGM = \"start(255)\"\n\n[expect]\nends = [\"<k> str(\\\"255\\\") </k>\"]\n",
        )
        .unwrap();
        fs::write(
            dir.join("RULED.toml"),
            "source = \"a unit test's ruling\"\nprograms = [\"cases/big.toml\"]\n",
        )
        .unwrap();
        let big = serde_json::json!("cases/big.toml");
        for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
            let document = run(
                &manifest,
                &RunOptions {
                    schedule,
                    ..serial()
                },
            );
            assert_eq!(document["ruled"]["ruled"], 1, "{document:#}");
            let tie = row(&document, "tie");
            assert_eq!(
                (&tie["status"], &tie["killer"]),
                (&serde_json::json!("killed"), &big),
                "{tie:#}"
            );
            assert!(tie.get("ruled_undecided").is_none(), "{tie:#}");
            assert_eq!(
                entry(tie, "cases/big.toml")["slots"]["determinacy"]["outcome"],
                "distinguish",
                "{tie:#}"
            );
            // `decimal-again` changes no answer: the ruled program agrees, and the row survives.
            assert_eq!(row(&document, "decimal-again")["status"], "survived");
        }
    }
}
