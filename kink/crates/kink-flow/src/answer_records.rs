//! Committed answer records of an implementation (`[[implementation]] answers = "<dir>"`,
//! kink-flow's README, "Committed answer records"): the answers `compare` keeps beside the flow,
//! so that a corpus whose implementation is expensive to run (a reference K run) is compared on a
//! host where it is not set up, and its review shows each answer that moved.
//!
//! A record is an answer of the result cache's format ([`IMPLEMENTATION_ANSWER_VERSION`]): its
//! key `{version, protocol, identity_sha256, command, request_sha256}` and its `answer`, the
//! implementation's stdout. Its name is the digest of its key, so several implementations share a
//! directory without two records ever colliding, and its bytes are a function of the key and the
//! answer alone (canonical JSON and one newline): an implementation that answers the same thing
//! writes the same file, and a record already there is never written again.
//!
//! `compare` reads the record of a request before the cache, and the cache before it runs the
//! implementation; each row names where its answer came from (`answer_source`). Without
//! `--locked` it writes the record of every answer that has none, whether a run or the cache gave
//! it, once the row's reading of the answer is complete: an answer the protocol, the front end and
//! the trace comparison read, or an `exhausted` one (the build's answer within its own budget).
//! A failure (`spawn`, `exit`, `malformed`, `timeout`, `unavailable`) is never written: it is no
//! answer, or a fact of the host. Under `--locked` nothing is written: an answer that would have
//! been is `missing`, a finding (status 1), so a check that passes `--locked` has every record it
//! needs. A record in the directory under the implementation's identity and command whose request
//! the run sent to no program is `stale`, listed and never deleted.

use crate::compare::{AnswerKey, EXHAUSTED, IMPLEMENTATION_ANSWER_VERSION};
use crate::manifest::ImplementationSection;
use kink_corpus::Store;
use kink_patch::canonical_json;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

/// What a run does with the records: `compare` writes them, `compare --locked` reports the
/// missing ones instead, and `accept`, which writes nothing under the flow but snapshots, only
/// reads them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RecordMode {
    Write,
    Locked,
    Read,
}

/// Where a row's answer came from: its record, the result cache, or a run of the implementation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AnswerSource {
    Record,
    Cache,
    Run,
}

impl AnswerSource {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Record => "record",
            Self::Cache => "cache",
            Self::Run => "run",
        }
    }
}

/// One implementation's record directory, and what the run did with it.
struct Directory {
    /// `answers` as written: the records' paths in the document are relative to the flow's
    /// directory, under it.
    written_as: String,
    path: PathBuf,
    identity: String,
    command: Value,
    /// The names of the records of every request this run sent.
    sent: BTreeSet<String>,
}

/// The record directories of the selected implementations that declare `answers`.
pub(crate) struct Records {
    mode: RecordMode,
    directories: BTreeMap<String, Directory>,
    written: Vec<Value>,
    missing: Vec<Value>,
    unwritten: Vec<Value>,
}

impl Records {
    /// The directories of `implementations` (each with its identity's digest where it declares
    /// one), relative to `root`, the flow's directory.
    pub(crate) fn new<'a>(
        mode: RecordMode,
        root: &Path,
        implementations: impl IntoIterator<Item = (&'a ImplementationSection, Option<&'a str>)>,
    ) -> Self {
        let directories = implementations
            .into_iter()
            .filter_map(|(implementation, identity)| {
                let answers = implementation.answers.as_ref()?;
                Some((
                    implementation.name.clone(),
                    Directory {
                        written_as: answers.trim_end_matches('/').to_owned(),
                        path: root.join(answers),
                        identity: identity?.to_owned(),
                        command: json!(implementation.command),
                        sent: BTreeSet::new(),
                    },
                ))
            })
            .collect();
        Self {
            mode,
            directories,
            written: Vec::new(),
            missing: Vec::new(),
            unwritten: Vec::new(),
        }
    }

    /// The answer `implementation`'s record of `key` holds, where it has one; the request is
    /// sent either way, so its record is not stale.
    pub(crate) fn read(&mut self, implementation: &str, key: &AnswerKey) -> Option<Vec<u8>> {
        let directory = self.directories.get_mut(implementation)?;
        directory.sent.insert(key.name.clone());
        read_record(&directory.path.join(file_name(key)), key)
    }

    /// Settle the record of `key` once `implementation`'s row of `program` is complete: `stdout`
    /// is the answer it holds where the protocol read it (or it is `exhausted`), `row` the row.
    /// An answer read from its record, or a row whose answer is a failure, writes nothing.
    pub(crate) fn settle(
        &mut self,
        implementation: &str,
        program: &str,
        key: &AnswerKey,
        source: AnswerSource,
        stdout: &[u8],
        row: &Value,
    ) {
        let Some(directory) = self.directories.get(implementation) else {
            return;
        };
        let failure = &row["failure"];
        if source == AnswerSource::Record || (failure.is_object() && failure["kind"] != EXHAUSTED) {
            return;
        }
        let Ok(answer) = std::str::from_utf8(stdout) else {
            return;
        };
        let record = format!("{}/{}", directory.written_as, file_name(key));
        let entry = json!({"implementation": implementation, "program": program, "record": record});
        match self.mode {
            RecordMode::Read => {}
            RecordMode::Locked => self.missing.push(entry),
            RecordMode::Write => {
                let path = directory.path.join(file_name(key));
                match Store::new(&directory.path).write_text(&path, &record_text(key, answer)) {
                    Ok(()) => self.written.push(entry),
                    Err(error) => {
                        let mut entry = entry;
                        entry["detail"] = json!(format!("{record} cannot be written: {error}"));
                        self.unwritten.push(entry);
                    }
                }
            }
        }
    }

    /// The document's `records`: `{written, missing, unwritten, stale}`, each entry naming the
    /// implementation and the record's path relative to the flow's directory (and, but in
    /// `stale`, the program); `None` where no selected implementation declares `answers`, or
    /// where the run only reads them.
    pub(crate) fn value(self) -> Option<Value> {
        if self.directories.is_empty() || self.mode == RecordMode::Read {
            return None;
        }
        let stale = self
            .directories
            .iter()
            .flat_map(|(implementation, directory)| {
                stale(directory)
                    .into_iter()
                    .map(move |record| json!({"implementation": implementation, "record": record}))
            })
            .collect::<Vec<_>>();
        Some(json!({
            "written": self.written,
            "missing": self.missing,
            "unwritten": self.unwritten,
            "stale": stale,
        }))
    }
}

fn file_name(key: &AnswerKey) -> String {
    format!("{}.json", key.name)
}

/// A record's bytes: canonical JSON of its key and its answer, and one newline.
fn record_text(key: &AnswerKey, answer: &str) -> String {
    let mut record = key.record.clone();
    record["answer"] = json!(answer);
    format!("{}\n", canonical_json(&record))
}

/// The answer the record at `path` holds, where it is the record of `key` written as kink writes
/// it; `None` otherwise (no file, another key, or another text), so the answer is asked again and
/// the record written over.
fn read_record(path: &Path, key: &AnswerKey) -> Option<Vec<u8>> {
    let text = std::fs::read_to_string(path).ok()?;
    let mut record: Value = serde_json::from_str(&text).ok()?;
    let answer = record.as_object_mut()?.remove("answer")?;
    let answer = answer.as_str()?;
    (record == key.record && text == record_text(key, answer)).then(|| answer.as_bytes().to_vec())
}

/// The records of `directory` under its implementation's identity and command, of any protocol,
/// whose request this run sent to no program, by path relative to the flow's directory, sorted.
fn stale(directory: &Directory) -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(&directory.path) else {
        return Vec::new();
    };
    let mut stale = entries
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            let name = path.file_name()?.to_str()?;
            let stem = name.strip_suffix(".json")?;
            let record: Value = serde_json::from_slice(&std::fs::read(&path).ok()?).ok()?;
            (record["version"] == IMPLEMENTATION_ANSWER_VERSION
                && record["identity_sha256"] == directory.identity.as_str()
                && record["command"] == directory.command
                && !directory.sent.contains(stem))
            .then(|| format!("{}/{name}", directory.written_as))
        })
        .collect::<Vec<_>>();
    stale.sort();
    stale
}

/// The status `records` decides: 1 where `--locked` found a record missing, 2 where one could
/// not be written, else 0.
pub(crate) fn status(document: &Value) -> u8 {
    let records = &document["records"];
    let listed = |member: &str| {
        records[member]
            .as_array()
            .is_some_and(|list| !list.is_empty())
    };
    if listed("unwritten") {
        crate::cli::EXIT_UNASKED
    } else if listed("missing") {
        crate::cli::EXIT_NO
    } else {
        crate::cli::EXIT_YES
    }
}

/// One stderr line per record `--locked` found missing or that could not be written.
#[must_use]
pub fn record_lines(document: &Value) -> Vec<String> {
    if document["schema"] != crate::compare::COMPARE_SCHEMA {
        return Vec::new();
    }
    let records = &document["records"];
    let entries = |member: &str| {
        records[member]
            .as_array()
            .cloned()
            .unwrap_or_default()
            .into_iter()
    };
    let missing = entries("missing").map(|entry| {
        format!(
            "{}: no record of {}'s answer to {} (--locked writes none: run compare without it \
             and commit the record)",
            entry["record"].as_str().unwrap_or("?"),
            entry["implementation"].as_str().unwrap_or("?"),
            entry["program"].as_str().unwrap_or("?"),
        )
    });
    let unwritten =
        entries("unwritten").map(|entry| entry["detail"].as_str().unwrap_or("?").to_owned());
    missing.chain(unwritten).collect()
}
