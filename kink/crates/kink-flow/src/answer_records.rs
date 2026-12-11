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
//! implementation; each row names where its answer came from (`answer_source`). A record is read
//! where its key members are its key's, whatever its spelling (an editor may have reformatted it).
//! Without `--locked` it writes the record of every answer whose key has no file, whether a run
//! or the cache gave it, once the row's reading of the answer is complete: an answer the
//! protocol, the front end and the trace comparison read, or an `exhausted` one (the build's
//! answer within its own budget). A failure (`spawn`, `exit`, `malformed`, `timeout`,
//! `unavailable`) is never written: it is no answer, or a fact of the host. No file is ever
//! written over: a record is expensive evidence, and a committed file kink rewrote by itself would
//! be a surprise. A file of the directory that is no record, or whose key is not its name's, is
//! `unreadable` (status 2: the user resolves it), its key answered as if it had none and the file
//! left as it is. Under `--locked` nothing is written: an answer that would have been is
//! `missing`, a finding (status 1), so a check that passes `--locked` has every record it needs.
//! A record in the directory under the implementation's identity and command whose request the
//! run sent to no program is `stale`, listed and never deleted; that is known only where every
//! program's request was built, so a run that built some program's request not (its baseline
//! stopped, its inputs unreadable) lists none, and names those programs (`stale_undecided`).
//!
//! An implementation that declares `calls` (`crate::compare::staged`) keeps other records in the
//! same directory, each `{key.., payload}` named by its key's digest as above: a *call record*
//! ([`IMPLEMENTATION_CALL_VERSION`], payload `raw`, the backend's reply to one call) and an *answer
//! note* ([`IMPLEMENTATION_CALLS_ANSWER_VERSION`], payload `answer`, the answer the protocol read
//! when the program's calls were recorded). They are its own by its calls identity alone, stale
//! where no program's sequence read them, and decided for stale only for a program whose sequence
//! ended in an answer. A note whose answer today differs is listed in `moved`, a member present
//! only where some implementation declares `calls`.

use crate::compare::{
    AnswerKey, CallKey, EXHAUSTED, IMPLEMENTATION_ANSWER_VERSION, IMPLEMENTATION_CALL_VERSION,
    IMPLEMENTATION_CALLS_ANSWER_VERSION,
};
use crate::manifest::ImplementationSection;
use kink_patch::{canonical_json, sha256};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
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
    /// An implementation whose backend calls are memoized (`calls`): its adapter answered, every
    /// call it made served by its record.
    Calls,
    /// Such an implementation's adapter made some call live (under `compare --fill`), and its
    /// record was written.
    Filled,
    /// Such an implementation's call has no record, and the compare runs no reference.
    Unrecorded,
    /// Such an implementation's adapter made some call live and kept no record of it (a
    /// candidate's call, `calls.misses` `live`).
    Live,
}

impl AnswerSource {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Record => "record",
            Self::Cache => "cache",
            Self::Run => "run",
            Self::Calls => "calls",
            Self::Filled => "fill",
            Self::Unrecorded => "unrecorded",
            Self::Live => "live",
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
    /// The programs whose request this run built.
    built: BTreeSet<String>,
    /// Where the implementation's backend calls are memoized: the digest of its `calls.identity`,
    /// which its call records and answer notes name.
    calls: Option<String>,
    /// Where its backend calls are memoized: the digests of the requests this run built for its
    /// programs, whose answer records (written before it declared `calls`) it reads no more.
    requests: BTreeSet<String>,
}

/// The record directories of the selected implementations that declare `answers`.
pub(crate) struct Records {
    mode: RecordMode,
    /// Every program of the flow (or the selected subset), in corpus order.
    programs: Vec<String>,
    /// True when the command runs a subset of the corpus's programs (`--program` /
    /// `--programs-from`), so unselected programs' committed records must not be flagged stale.
    partial_programs: bool,
    directories: BTreeMap<String, Directory>,
    written: Vec<Value>,
    missing: Vec<Value>,
    unwritten: Vec<Value>,
    moved: Vec<Value>,
}

impl Records {
    /// The directories of `implementations` (each with its identity's digest where it declares
    /// one), relative to `root`, the flow's directory, over the flow's `programs`.
    pub(crate) fn new<'a>(
        mode: RecordMode,
        root: &Path,
        programs: Vec<String>,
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
                        built: BTreeSet::new(),
                        calls: None,
                        requests: BTreeSet::new(),
                    },
                ))
            })
            .collect();
        Self {
            mode,
            programs,
            partial_programs: false,
            directories,
            written: Vec::new(),
            missing: Vec::new(),
            unwritten: Vec::new(),
            moved: Vec::new(),
        }
    }

    /// Mark whether this run covers only a subset of the corpus's programs: when `partial` is
    /// true, `stale` is left `null` so unselected programs' committed records are never reported
    /// stale.
    pub(crate) const fn with_partial_programs(mut self, partial: bool) -> Self {
        self.partial_programs = partial;
        self
    }

    /// Name `implementation`'s backend calls memoized (`calls`), `identity` the digest of its
    /// `calls.identity`: its call and answer-note records are then its own, listed stale where
    /// no program's call sequence reads them.
    pub(crate) fn staged(&mut self, implementation: &str, identity: &str) {
        if let Some(directory) = self.directories.get_mut(implementation) {
            directory.calls = Some(identity.to_owned());
        }
    }

    /// `implementation`'s answer to `program`, whose request's digest is `request_sha256`, was
    /// given (its call sequence ended in an answer document): its records are decided for stale.
    /// Called on no other path, so a program whose sequence stopped (an unrecorded call, a
    /// failed adapter, a replay that diverged) leaves stale undecided.
    pub(crate) fn asked(&mut self, implementation: &str, program: &str, request_sha256: &str) {
        if let Some(directory) = self.directories.get_mut(implementation) {
            directory.built.insert(program.to_owned());
            directory.requests.insert(request_sha256.to_owned());
        }
    }

    /// The payload (`raw` of a call record, `answer` of an answer note) of `implementation`'s
    /// record of `key`, where it has one that reads; the key is read either way, so its record
    /// is not stale.
    pub(crate) fn read_keyed(&mut self, implementation: &str, key: &CallKey) -> Option<Value> {
        self.read_by(implementation, &key.name);
        self.keyed_reader(implementation).read(key)
    }

    /// `implementation`'s record named `name` (a key's digest) was read, as [`Self::read_keyed`]
    /// reads it: its record is not stale. For a read a [`KeyedReader`] made off this thread.
    pub(crate) fn read_by(&mut self, implementation: &str, name: &str) {
        if let Some(directory) = self.directories.get_mut(implementation) {
            directory.sent.insert(name.to_owned());
        }
    }

    /// What reads `implementation`'s call records and notes without this value: on another
    /// thread, writing nothing and marking nothing read (the reads are given back with
    /// [`Self::read_by`]).
    pub(crate) fn keyed_reader(&self, implementation: &str) -> KeyedReader {
        KeyedReader {
            directory: self
                .directories
                .get(implementation)
                .map(|directory| (directory.path.clone(), directory.written_as.clone())),
            writes: self.mode == RecordMode::Write,
        }
    }

    /// Whether this run writes the records (`compare` without `--locked`, and `compare --fill`).
    pub(crate) fn writes(&self) -> bool {
        self.mode == RecordMode::Write
    }

    /// `implementation`'s record named `name` (a key's digest) was written for `program` off this
    /// thread ([`KeyedReader::write`]), or could not be (`Err`, why): listed as
    /// [`Self::write_keyed`] lists the write it makes, in `written` or `unwritten`.
    pub(crate) fn wrote(
        &mut self,
        implementation: &str,
        program: &str,
        name: &str,
        written: Result<(), String>,
    ) {
        let Some(directory) = self.directories.get(implementation) else {
            return;
        };
        let record = format!("{}/{name}.json", directory.written_as);
        let mut entry =
            json!({"implementation": implementation, "program": program, "record": record});
        match written {
            Ok(()) => self.written.push(entry),
            Err(error) => {
                entry["detail"] = json!(format!("{record} cannot be written: {error}"));
                self.unwritten.push(entry);
            }
        }
    }

    /// `implementation`'s call `call` (its place in `program`'s sequence) has no record of `key`,
    /// and none is made: listed with the missing records. The record's path, relative to the
    /// flow's directory.
    pub(crate) fn unrecorded(
        &mut self,
        implementation: &str,
        program: &str,
        call: usize,
        key: &CallKey,
    ) -> String {
        let record = self.keyed_reader(implementation).record(key);
        if self.directories.contains_key(implementation) && self.mode != RecordMode::Read {
            self.missing.push(json!({
                "implementation": implementation,
                "program": program,
                "record": record,
                "stage": "call",
                "call": call,
                "session_sha256": key.record["session_sha256"],
                "request_sha256": key.record["request_sha256"],
            }));
        }
        record
    }

    /// The answer `implementation` gives `program` today, `derived`, is not the one its answer
    /// note of `key` recorded, `recorded`: listed as moved, to judge.
    pub(crate) fn moved(
        &mut self,
        implementation: &str,
        program: &str,
        key: &CallKey,
        recorded: Value,
        derived: Value,
    ) {
        let Some(directory) = self.directories.get(implementation) else {
            return;
        };
        self.moved.push(json!({
            "implementation": implementation,
            "program": program,
            "record": format!("{}/{}.json", directory.written_as, key.name),
            "recorded": recorded,
            "derived": derived,
        }));
    }

    /// Write `implementation`'s record of `key` with its payload `value` (`raw` or `answer`, by
    /// the key's version). Only where no file is there, as every record.
    pub(crate) fn write_keyed(
        &mut self,
        implementation: &str,
        program: &str,
        key: &CallKey,
        value: &Value,
    ) {
        let Some(directory) = self.directories.get(implementation) else {
            return;
        };
        let name = format!("{}.json", key.name);
        let path = directory.path.join(&name);
        if path.symlink_metadata().is_ok() {
            return;
        }
        let record = format!("{}/{name}", directory.written_as);
        let entry = json!({"implementation": implementation, "program": program, "record": record});
        let text = keyed_text(key, value);
        match self.mode {
            RecordMode::Read => {}
            RecordMode::Locked => self.missing.push(entry),
            RecordMode::Write => match write_new(&directory.path, &path, &text) {
                Ok(true) => self.written.push(entry),
                Ok(false) => {}
                Err(error) => {
                    let mut entry = entry;
                    entry["detail"] = json!(format!("{record} cannot be written: {error}"));
                    self.unwritten.push(entry);
                }
            },
        }
    }

    /// The answer `implementation`'s record of `key`, the request built for `program`, holds,
    /// where it has one that reads; the request is sent either way, so its record is not stale.
    pub(crate) fn read(
        &mut self,
        implementation: &str,
        program: &str,
        key: &AnswerKey,
    ) -> Option<Vec<u8>> {
        let directory = self.directories.get_mut(implementation)?;
        directory.sent.insert(key.name.clone());
        directory.built.insert(program.to_owned());
        let path = directory.path.join(file_name(key));
        match read_record(&path, Some(&key.name)) {
            Ok(answer) => Some(answer.into_bytes()),
            Err(_) => None,
        }
    }

    /// Settle the record of `key` once `implementation`'s row of `program` is complete: `stdout`
    /// is the answer it holds where the protocol read it (or it is `exhausted`), `row` the row.
    /// An answer read from its record, a row whose answer is a failure, or a key whose file
    /// exists (an unreadable one, which `value` lists) writes nothing.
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
        let path = directory.path.join(file_name(key));
        if path.symlink_metadata().is_ok() {
            return;
        }
        let record = format!("{}/{}", directory.written_as, file_name(key));
        let entry = json!({"implementation": implementation, "program": program, "record": record});
        match self.mode {
            RecordMode::Read => {}
            RecordMode::Locked => self.missing.push(entry),
            RecordMode::Write => match write_new(&directory.path, &path, &record_text(key, answer))
            {
                Ok(true) => self.written.push(entry),
                // Another writer's file appeared since: it is left as it is.
                Ok(false) => {}
                Err(error) => {
                    let mut entry = entry;
                    entry["detail"] = json!(format!("{record} cannot be written: {error}"));
                    self.unwritten.push(entry);
                }
            },
        }
    }

    /// The document's `records`: `{written, missing, unwritten, unreadable, stale,
    /// stale_undecided}`. `written`, `missing` and `unwritten` name the implementation, the
    /// program and the record's path relative to the flow's directory (`unwritten` with its
    /// `detail`); `unreadable` each file of a directory that is no record of its name, `{record,
    /// detail}`; `stale` the records no request of the run reads, `{implementation, record}`, or
    /// null where some program's request was not built, which `stale_undecided` names,
    /// `{implementation, program}`. `None` where no selected implementation declares `answers`,
    /// or where the run only reads them.
    pub(crate) fn value(self) -> Option<Value> {
        if self.directories.is_empty() || self.mode == RecordMode::Read {
            return None;
        }
        let undecided = self
            .directories
            .iter()
            .flat_map(|(implementation, directory)| {
                self.programs
                    .iter()
                    .filter(|program| !directory.built.contains(*program))
                    .map(move |program| json!({"implementation": implementation, "program": program}))
            })
            .collect::<Vec<_>>();
        let stale = (!self.partial_programs && undecided.is_empty()).then(|| {
            self.directories
                .iter()
                .flat_map(|(implementation, directory)| {
                    stale(directory).into_iter().map(
                        move |record| json!({"implementation": implementation, "record": record}),
                    )
                })
                .collect::<Vec<_>>()
        });
        let mut seen = BTreeSet::new();
        let unreadable = self
            .directories
            .values()
            .filter(|directory| seen.insert(directory.path.clone()))
            .flat_map(unreadable)
            .collect::<Vec<_>>();
        let staged = self
            .directories
            .values()
            .any(|directory| directory.calls.is_some());
        let mut value = json!({
            "written": self.written,
            "missing": self.missing,
            "unwritten": self.unwritten,
            "unreadable": unreadable,
            "stale": stale,
            "stale_undecided": undecided,
        });
        // Only where some implementation is staged, so a document without one is as it was.
        if staged {
            value["moved"] = json!(self.moved);
        }
        Some(value)
    }
}

/// One implementation's call records and notes: where they are and how the document names them
/// ([`Records::keyed_reader`]), read off the command's thread, and written there by a record
/// pass ([`Self::write`]). A record is only ever added, whole (a temporary file linked at its
/// name), and never written over, so what a reader finds there is what the same read on the
/// command's thread finds then, or later.
#[derive(Clone)]
pub(crate) struct KeyedReader {
    /// The directory, and its `answers` as written; `None` where the implementation declares no
    /// `answers`, where no record is read.
    directory: Option<(PathBuf, String)>,
    /// Whether the run writes records ([`Records::writes`]).
    writes: bool,
}

impl KeyedReader {
    /// The file of the record named `name` (a key's digest), where a directory is declared.
    pub(crate) fn path(&self, name: &str) -> Option<PathBuf> {
        let (path, _) = self.directory.as_ref()?;
        Some(path.join(format!("{name}.json")))
    }

    /// Write the record of `key` with its payload `value` only where no file is there, as
    /// [`Records::write_keyed`] writes it, but listing nothing (the command's thread lists it
    /// with [`Records::wrote`]): `None` where no directory is declared or the run writes no
    /// record, else whether it was written (`Ok(false)`: a file was there, left as it is) or why
    /// not. The file is linked whole at its name, so two writers of one record, threads or
    /// processes, leave one of their files, whole, and the other writes nothing.
    pub(crate) fn write(&self, key: &CallKey, value: &Value) -> Option<std::io::Result<bool>> {
        let (directory, _) = self.directory.as_ref().filter(|_| self.writes)?;
        let path = directory.join(format!("{}.json", key.name));
        if path.symlink_metadata().is_ok() {
            return Some(Ok(false));
        }
        Some(write_new(directory, &path, &keyed_text(key, value)))
    }

    /// The payload of the record of `key`, where there is one that reads.
    pub(crate) fn read(&self, key: &CallKey) -> Option<Value> {
        let (path, _) = self.directory.as_ref()?;
        read_keyed_record(&path.join(format!("{}.json", key.name)), &key.name).ok()
    }

    /// The path of the record of `key` as the document names it, relative to the flow's
    /// directory (only its file name where no directory is declared).
    pub(crate) fn record(&self, key: &CallKey) -> String {
        match &self.directory {
            Some((_, written_as)) => format!("{written_as}/{}.json", key.name),
            None => format!("{}.json", key.name),
        }
    }
}

fn file_name(key: &AnswerKey) -> String {
    format!("{}.json", key.name)
}

/// A call record's or answer note's bytes: canonical JSON of its key with its payload `value`
/// ([`payload`]), and one newline.
fn keyed_text(key: &CallKey, value: &Value) -> String {
    let mut text = key.record.clone();
    text[payload(&key.record)] = value.clone();
    format!("{}\n", canonical_json(&text))
}

/// A record's bytes: canonical JSON of its key and its answer, and one newline.
fn record_text(key: &AnswerKey, answer: &str) -> String {
    let mut record = key.record.clone();
    record["answer"] = json!(answer);
    format!("{}\n", canonical_json(&record))
}

/// Write `text` at `path`, a file of `directory`, only where no file is there: to a temporary file
/// beside it, then linked at `path`, which fails where a file appeared meanwhile, so no file is
/// ever written over. `Ok(false)`: a file was there.
fn write_new(directory: &Path, path: &Path, text: &str) -> std::io::Result<bool> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    std::fs::create_dir_all(directory)?;
    let temporary = directory.join(format!(
        ".tmp-record-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let result = (|| {
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        file.write_all(text.as_bytes())?;
        file.sync_all()?;
        match std::fs::hard_link(&temporary, path) {
            Ok(()) => Ok(true),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => Ok(false),
            Err(error) => Err(error),
        }
    })();
    let _ = std::fs::remove_file(&temporary);
    result
}

/// The answer the file at `path` holds where it is a record whose key's digest is `name` (its
/// file name's stem); otherwise why it is none. A record's spelling is not read: an editor's
/// reformatting leaves it the record of its key.
fn read_record(path: &Path, name: Option<&str>) -> Result<String, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("cannot be read: {error}"))?;
    let mut record: Value = serde_json::from_slice(&bytes)
        .map_err(|error| format!("does not decode as JSON: {error}"))?;
    let members = record
        .as_object_mut()
        .ok_or_else(|| "is no JSON object".to_owned())?;
    let answer = match members.remove("answer") {
        Some(Value::String(answer)) => answer,
        _ => return Err("has no `answer` string".to_owned()),
    };
    if record["version"] != IMPLEMENTATION_ANSWER_VERSION {
        return Err(format!(
            "is no record of `{IMPLEMENTATION_ANSWER_VERSION}` (its `version` is {})",
            record["version"]
        ));
    }
    let digest = sha256(canonical_json(&record).as_bytes()).to_string();
    match name {
        Some(name) if name != digest => Err(format!(
            "its key's digest is {digest}, not its name's: the record of another key"
        )),
        _ => Ok(answer),
    }
}

/// Whether the file at `path` is a record of the name `stem`: an answer record, or a call record
/// or answer note (by its `version`); otherwise why it is none.
fn check_record(path: &Path, stem: &str) -> Result<(), String> {
    let bytes = std::fs::read(path).map_err(|error| format!("cannot be read: {error}"))?;
    let record: Value = serde_json::from_slice(&bytes)
        .map_err(|error| format!("does not decode as JSON: {error}"))?;
    if keyed(&record) {
        read_keyed_record(path, stem).map(|_| ())
    } else {
        read_record(path, Some(stem)).map(|_| ())
    }
}

/// Whether `record` is a call record or an answer note, by its `version`.
fn keyed(record: &Value) -> bool {
    record["version"] == IMPLEMENTATION_CALL_VERSION
        || record["version"] == IMPLEMENTATION_CALLS_ANSWER_VERSION
}

/// The payload member of a call record (`raw`) or of an answer note (`answer`), by its key's
/// `version`.
pub(crate) fn payload(key: &Value) -> &'static str {
    if key["version"] == IMPLEMENTATION_CALL_VERSION {
        "raw"
    } else {
        "answer"
    }
}

/// The payload the file at `path` holds where it is a call record or an answer note whose key's
/// digest is `name`; otherwise why it is none. Its spelling is not read.
fn read_keyed_record(path: &Path, name: &str) -> Result<Value, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("cannot be read: {error}"))?;
    let mut record: Value = serde_json::from_slice(&bytes)
        .map_err(|error| format!("does not decode as JSON: {error}"))?;
    if !keyed(&record) {
        return Err(format!(
            "is no record of `{IMPLEMENTATION_CALL_VERSION}` or \
             `{IMPLEMENTATION_CALLS_ANSWER_VERSION}` (its `version` is {})",
            record["version"]
        ));
    }
    let member = payload(&record);
    let value = record
        .as_object_mut()
        .ok_or_else(|| "is no JSON object".to_owned())?
        .remove(member)
        .ok_or_else(|| format!("has no `{member}` member"))?;
    let digest = sha256(canonical_json(&record).as_bytes()).to_string();
    if digest != name {
        return Err(format!(
            "its key's digest is {digest}, not its name's: the record of another key"
        ));
    }
    Ok(value)
}

/// The files of `directory` (`*.json`, not hidden) that are no record of their name, with why,
/// sorted by path.
fn unreadable(directory: &Directory) -> Vec<Value> {
    let Ok(entries) = std::fs::read_dir(&directory.path) else {
        return Vec::new();
    };
    let mut unreadable = entries
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            let name = path.file_name()?.to_str()?.to_owned();
            let stem = name.strip_suffix(".json")?;
            if name.starts_with('.') || path.is_dir() {
                return None;
            }
            let detail = check_record(&path, stem).err()?;
            let record = format!("{}/{name}", directory.written_as);
            Some(json!({"record": record, "detail": format!("{record} {detail}")}))
        })
        .collect::<Vec<_>>();
    unreadable.sort_by(|a, b| a["record"].as_str().cmp(&b["record"].as_str()));
    unreadable
}

/// The records of `directory` under its implementation's identity and command, of any protocol,
/// whose request this run sent to no program, by path relative to the flow's directory, sorted.
/// A record of another identity (an earlier build, or a flow sharing the directory) is not this
/// implementation's, and is not listed.
fn stale(directory: &Directory) -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(&directory.path) else {
        return Vec::new();
    };
    let mut stale = entries
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            let name = path.file_name()?.to_str()?;
            let stem = name.strip_suffix(".json")?;
            check_record(&path, stem).ok()?;
            let record: Value = serde_json::from_slice(&std::fs::read(&path).ok()?).ok()?;
            // A call record or answer note is the implementation's by its calls identity alone
            // (its key names no command); an answer record as it always was, and, where its calls
            // are memoized, one of its command whose request this run built for a program,
            // whatever identity it was written under (an earlier build's, before the leg declared
            // `calls`): the leg reads no answer record, so that program's is read no more. A
            // record of a request no program of this run sends is not listed under another
            // identity: it may be another flow's that shares the directory and the command.
            let answer_own = record["identity_sha256"] == directory.identity.as_str()
                && record["command"] == directory.command;
            let own = match &directory.calls {
                Some(identity) if keyed(&record) => record["identity_sha256"] == identity.as_str(),
                Some(_) => {
                    answer_own
                        || (record["command"] == directory.command
                            && record["request_sha256"]
                                .as_str()
                                .is_some_and(|request| directory.requests.contains(request)))
                }
                None => answer_own,
            };
            (own && !directory.sent.contains(stem))
                .then(|| format!("{}/{name}", directory.written_as))
        })
        .collect::<Vec<_>>();
    stale.sort();
    stale
}

/// The status `records` decides: 2 where a record could not be written or a file is unreadable,
/// 1 where `--locked` found a record missing, else 0.
pub(crate) fn status(document: &Value) -> u8 {
    let records = &document["records"];
    let listed = |member: &str| {
        records[member]
            .as_array()
            .is_some_and(|list| !list.is_empty())
    };
    if listed("unwritten") || listed("unreadable") {
        crate::cli::EXIT_UNASKED
    } else if listed("missing") {
        crate::cli::EXIT_NO
    } else {
        crate::cli::EXIT_YES
    }
}

/// One stderr line per record `--locked` found missing, that could not be written, or that is
/// unreadable.
#[must_use]
pub fn record_lines(document: &Value) -> Vec<String> {
    if document["schema"] != crate::compare::COMPARE_SCHEMA
        && document["schema"] != crate::compare::fill::FILL_SCHEMA
    {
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
        if entry["stage"] == "call" {
            return format!(
                "{}: no record of call {} of {}'s reference on {} (compare runs no reference: run \
                 compare --fill and commit the record)",
                entry["record"].as_str().unwrap_or("?"),
                entry["call"],
                entry["implementation"].as_str().unwrap_or("?"),
                entry["program"].as_str().unwrap_or("?"),
            );
        }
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
    let unreadable = entries("unreadable").map(|entry| {
        format!(
            "{}: its key is answered as if it had no record; resolve the file (kink writes over \
             none)",
            entry["detail"].as_str().unwrap_or("?")
        )
    });
    let moved = entries("moved").map(|entry| {
        format!(
            "{}: the answer {} gives {} from its recorded calls moved since this note was \
             written (to judge; to accept it, delete the note, and the next compare --fill \
             writes a new one)",
            entry["record"].as_str().unwrap_or("?"),
            entry["implementation"].as_str().unwrap_or("?"),
            entry["program"].as_str().unwrap_or("?"),
        )
    });
    missing
        .chain(unwritten)
        .chain(unreadable)
        .chain(moved)
        .collect()
}
