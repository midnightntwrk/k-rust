//! The committed example corpora under `kink/examples/`, followed as their READMEs walk them.
//!
//! `examples/vending/README.md` walks a K flow's newer features in command order (`check`,
//! `check --mutations`, `coverage`, `run --full`, `admit`, two edits of the manifest, then
//! `compare` and `accept` of another implementation). Each step of it is marked
//! `<!-- example: ACTION -->`, and this test performs every step on a fresh copy of the directory,
//! so that no cache or snapshot is written into the committed example and no output the README
//! shows can go stale:
//!
//! - `excerpt FILE`: the fenced block's text occurs, verbatim, in the example's FILE (a manifest
//!   line the README explains is the line the file has);
//! - `run [STATUS]`: each line of the block is one `kink-flow` command, run by the binary in the
//!   copy, which must exit STATUS (0 when absent) and print one JSON document, or, with
//!   `--output text`, text;
//! - `output POINTER`: the block is a JSON excerpt of the last command's document at the JSON
//!   pointer POINTER: every key of an excerpt object is in the document's object with a contained
//!   value, an excerpt array has the document's elements in order, all of them unless its last
//!   element is the string `"..."` (then a prefix), and scalars are equal;
//! - `printed`: the block is an excerpt of the last command's text: each of its lines is a line
//!   of the text, in the text's order (lines between them may be left out);
//! - `delete FILE`: the block's text, with its final newline, occurs once in the copy's FILE and
//!   is removed from it;
//! - `restore FILE` (no block): the copy's FILE is the committed one again.
//!
//! Every fenced block of the README follows a marker, so none is left unchecked.

use kink_flow::results::CACHE_DIRECTORY;
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-examples-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// The directory `accept` writes a flow's snapshots under, beside its manifest.
const SNAPSHOTS: &str = "snapshots";

/// `from` copied to `to`, without a cache directory a run in `from` may have left, nor (at the top,
/// where `from` is an example) the snapshots a walk's `accept` writes: the walk starts from the
/// committed files.
fn copy_dir(from: &Path, to: &Path, top: bool) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == CACHE_DIRECTORY || (top && name == SNAPSHOTS) {
            continue;
        }
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &to.join(&name), false);
        } else {
            fs::copy(entry.path(), to.join(&name)).unwrap();
        }
    }
}

/// `excerpt` is contained in `actual` (the module comment's rule).
fn contains(actual: &Value, excerpt: &Value) -> bool {
    match (actual, excerpt) {
        (Value::Object(actual), Value::Object(excerpt)) => excerpt
            .iter()
            .all(|(key, value)| actual.get(key).is_some_and(|a| contains(a, value))),
        (Value::Array(actual), Value::Array(excerpt)) => {
            let (excerpt, prefix) = match excerpt.split_last() {
                Some((Value::String(last), rest)) if last == "..." => (rest, true),
                _ => (excerpt.as_slice(), false),
            };
            let length = if prefix {
                actual.len() >= excerpt.len()
            } else {
                actual.len() == excerpt.len()
            };
            length && actual.iter().zip(excerpt).all(|(a, e)| contains(a, e))
        }
        _ => actual == excerpt,
    }
}

/// One step of a walkthrough: the action of its `<!-- example: ... -->` marker and the fenced
/// block after it (empty for `restore`).
struct Step {
    action: String,
    body: String,
}

/// The steps of a README, in order; every fenced block must follow a marker.
fn steps(readme: &Path) -> Vec<Step> {
    let text = fs::read_to_string(readme).unwrap();
    let mut steps = Vec::new();
    let mut lines = text.lines().enumerate();
    while let Some((number, line)) = lines.next() {
        assert!(
            !line.starts_with("```"),
            "README line {}: a fenced block with no `<!-- example: ... -->` marker before it",
            number + 1
        );
        let Some(action) = line
            .trim()
            .strip_prefix("<!-- example:")
            .and_then(|rest| rest.strip_suffix("-->"))
        else {
            continue;
        };
        let action = action.trim().to_owned();
        if action.starts_with("restore ") {
            steps.push(Step {
                action,
                body: String::new(),
            });
            continue;
        }
        let (_, fence) = lines.next().expect("a fenced block after the marker");
        assert!(fence.starts_with("```"), "{action}: {fence}");
        let body = lines
            .by_ref()
            .map(|(_, line)| line)
            .take_while(|line| *line != "```")
            .collect::<Vec<_>>()
            .join("\n");
        steps.push(Step { action, body });
    }
    steps
}

/// Every step of `name`'s README, performed on a fresh copy of the example; returns the verbs of
/// the commands run.
fn follow(name: &str) -> Vec<String> {
    let committed = example(name);
    let dir = scratch(name).join(name);
    copy_dir(&committed, &dir, true);
    let mut verbs = Vec::new();
    // The last command, its JSON document (`None` for `--output text`) and its stdout.
    let mut last: Option<(String, Option<Value>, String)> = None;
    for step in steps(&committed.join("README.md")) {
        let (kind, argument) = step
            .action
            .split_once(' ')
            .unwrap_or((step.action.as_str(), ""));
        match kind {
            "excerpt" => {
                let file = fs::read_to_string(committed.join(argument)).unwrap();
                assert!(
                    file.contains(&step.body),
                    "{argument} does not hold the README's excerpt:\n{}",
                    step.body
                );
            }
            "delete" => {
                let path = dir.join(argument);
                let file = fs::read_to_string(&path).unwrap();
                let text = format!("{}\n", step.body);
                assert_eq!(
                    file.matches(&text).count(),
                    1,
                    "{argument} holds the text to delete exactly once:\n{text}"
                );
                fs::write(&path, file.replacen(&text, "", 1)).unwrap();
            }
            "restore" => {
                fs::copy(committed.join(argument), dir.join(argument)).unwrap();
            }
            "run" => {
                let status = if argument.is_empty() {
                    0
                } else {
                    argument.parse().unwrap()
                };
                for command in step.body.lines().filter(|line| !line.trim().is_empty()) {
                    let words = command.split_whitespace().collect::<Vec<_>>();
                    assert_eq!(words[0], "kink-flow", "{command}");
                    verbs.push(words[1].to_owned());
                    let output = Command::new(env!("CARGO_BIN_EXE_kink-flow"))
                        .args(&words[1..])
                        .current_dir(&dir)
                        .output()
                        .unwrap();
                    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
                    assert_eq!(
                        output.status.code(),
                        Some(status),
                        "{command}: {stdout}\n{}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    let text = words.windows(2).any(|pair| pair == ["--output", "text"]);
                    let document = (!text).then(|| {
                        serde_json::from_str::<Value>(&stdout)
                            .unwrap_or_else(|e| panic!("{command}: {e}: {stdout}"))
                    });
                    last = Some((command.to_owned(), document, stdout));
                }
            }
            "printed" => {
                let (command, _, stdout) = last.as_ref().expect("a printed text follows a command");
                let mut lines = stdout.lines();
                for line in step.body.lines() {
                    assert!(
                        lines.any(|printed| printed == line),
                        "{command}: the text has no line {line:?} after the excerpt's previous \
                         one:\n{stdout}"
                    );
                }
            }
            "output" => {
                let (command, document, _) = last.as_ref().expect("an output follows a command");
                let document = document
                    .as_ref()
                    .unwrap_or_else(|| panic!("{command}: output {argument}: it printed text"));
                let excerpt: Value = serde_json::from_str(&step.body)
                    .unwrap_or_else(|e| panic!("output {argument}: {e}"));
                let actual = document
                    .pointer(argument)
                    .unwrap_or_else(|| panic!("{command}: output {argument}: no such value"));
                assert!(
                    contains(actual, &excerpt),
                    "{command}: output {argument}: {actual:#} does not contain {excerpt:#}"
                );
            }
            other => panic!("unknown example action {other:?}"),
        }
    }
    verbs
}

/// The steps' checks themselves: containment by an abridged object, an array listed whole or as a
/// prefix, and a scalar that differs.
#[test]
fn an_excerpt_is_contained_as_the_module_comment_says() {
    let actual: Value =
        serde_json::from_str(r#"{"a": [1, {"b": 2, "c": 3}, 4], "d": "e"}"#).unwrap();
    let holds = |excerpt: &str| contains(&actual, &serde_json::from_str(excerpt).unwrap());
    assert!(holds(r#"{"d": "e"}"#));
    assert!(holds(r#"{"a": [1, {"c": 3}, 4]}"#));
    assert!(holds(r#"{"a": [1, {"b": 2}, "..."]}"#));
    assert!(holds(r#"{"a": [1, {"b": 2}, 4, "..."]}"#));
    assert!(!holds(r#"{"a": [1, {"b": 2}]}"#));
    assert!(!holds(r#"{"a": [1, {"b": 2}, 4, 5, "..."]}"#));
    assert!(!holds(r#"{"d": "f"}"#));
    assert!(!holds(r#"{"g": null}"#));
}

mod kink_tier {
    use super::*;

    /// `examples/vending`: every output its README shows is the binary's, on the committed files,
    /// and the walkthrough runs each command it is written to show.
    #[test]
    #[ignore = "kink"]
    fn the_vending_walkthrough_works_as_written() {
        let verbs = follow("vending");
        for verb in ["check", "coverage", "run", "admit", "compare", "accept"] {
            assert!(
                verbs.iter().any(|v| v == verb),
                "the walkthrough runs no {verb}"
            );
        }
    }
}
