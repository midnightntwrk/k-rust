//! Staged implementations (`[[implementation]] run = { command, identity }`): a leg whose answer
//! is a reference backend's run, converted. The reference run is the expensive part, and what it
//! gives is a function of exactly what it is given; the conversion of its output into an answer is
//! cheap, and is a function of other code (a binding, a compiled definition) that changes more
//! often than the reference. So the two are kept apart:
//!
//! 1. *prepare*: the implementation's `command` is sent the request with `stage = "prepare"` and
//!    `prepared`, an empty directory kink made. It writes there the inputs the reference will be
//!    given, and answers `{"prepared": true}`; or it answers the request itself (an answer
//!    document of [`PROTOCOL`]), where no run is needed (it refuses the program before any backend
//!    is asked). kink digests the directory's files itself ([`prepared_digest`]).
//! 2. *run*: the run record ([`RunKey`]) of the prepared digest, the run stage's command and its
//!    identity is read from the implementation's `answers`. Only on a miss, and only under
//!    `compare --fill`, is the run stage's command started, sent `{protocol: RUN_PROTOCOL, stage:
//!    "run", prepared}` and nothing of the request, so that its output can rest on nothing the key
//!    does not name. It answers `{"raw": <any JSON>}`, which the record keeps, or `{"unavailable":
//!    <reason>}`, which is no run and is never kept. Without `--fill` a miss is `unrecorded`: no
//!    answer, listed with the missing records.
//! 3. *convert*: the implementation's `command` is sent the request with `stage = "convert"`,
//!    `prepared` and `raw`, and answers the protocol's answer document, which every compare derives
//!    again, so it is never cached under a key that omits what converts it. The answer derived when
//!    the record was written is kept beside its raw output; where today's differs, the record is
//!    listed as `moved` (a change to judge, which decides no status).

use super::*;
use crate::manifest::RunStageSection;
use std::sync::atomic::{AtomicU64, Ordering};

/// The protocol of a run stage's request and answer (module documentation); in every run
/// record's key, so a record of another is none of this one.
pub const RUN_PROTOCOL: &str = "kink-implementation-run/1";
/// The format of a run record: `{version, protocol, command, identity_sha256, prepared_sha256}`,
/// its key, whose digest names it, and `raw` (the run stage's output) and `answer` (the answer
/// converted from it when the record was written, or null), which are no part of the key.
pub const IMPLEMENTATION_RUN_VERSION: &str = "kink-flow/implementation-run/v1";
/// The failure kind of a staged implementation's program whose run has no record, under a
/// compare that runs no reference (no `--fill`).
pub const UNRECORDED: &str = "unrecorded";

/// The key of a run record: what the reference was given (the prepared files' digest), the run
/// stage's command, and the digest of the run stage's `identity` (its own code and the pinned
/// toolchain: what shapes the run besides the prepared bytes).
pub(crate) struct RunKey {
    pub(crate) record: Value,
    pub(crate) name: String,
}

impl RunKey {
    pub(super) fn new(run: &RunStageSection, identity: &str, prepared_sha256: &str) -> Self {
        let record = json!({
            "version": IMPLEMENTATION_RUN_VERSION,
            "protocol": RUN_PROTOCOL,
            "command": run.command,
            "identity_sha256": identity,
            "prepared_sha256": prepared_sha256,
        });
        let name = digest(canonical_json(&record).as_bytes());
        Self { record, name }
    }
}

/// A directory of prepared inputs, removed when dropped.
pub(super) struct Prepared {
    pub(super) directory: PathBuf,
    pub(super) sha256: String,
}

impl Drop for Prepared {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// What the prepare stage gave.
pub(super) enum Prepare {
    /// The inputs to run the reference on.
    Run(Prepared),
    /// The answer itself: no run is needed.
    Answer(Vec<u8>),
    Failed(Failure),
}

fn staged_request(request: &Value, stage: &str, prepared: &Path) -> Value {
    let mut request = request.clone();
    request["stage"] = json!(stage);
    request["prepared"] = json!(prepared.display().to_string());
    request
}

/// Prepare `request` for `implementation` (module documentation, step 1).
pub(super) fn prepare(
    implementation: &ImplementationSection,
    root: &Path,
    request: &Value,
    limit: Duration,
) -> Prepare {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let directory = std::env::temp_dir().join(format!(
        "kink-prepared-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&directory);
    if let Err(error) = std::fs::create_dir_all(&directory) {
        return Prepare::Failed(Failure::new(
            "spawn",
            format!("cannot make the prepared directory: {error}"),
        ));
    }
    let mut prepared = Prepared {
        directory,
        sha256: String::new(),
    };
    let bytes = canonical_json(&staged_request(request, "prepare", &prepared.directory));
    let stdout = match run_process(&implementation.command, root, bytes.into_bytes(), limit) {
        Ok(ran) => ran.stdout,
        Err(failure) => return Prepare::Failed(failure),
    };
    let malformed = |detail: String| Prepare::Failed(Failure::new("malformed", detail));
    let Ok(document) = serde_json::from_slice::<Value>(&stdout) else {
        return malformed("the prepare stage's stdout is not one JSON document".to_owned());
    };
    if document == json!({"prepared": true}) {
        match prepared_digest(&prepared.directory) {
            Ok(sha256) => {
                prepared.sha256 = sha256;
                Prepare::Run(prepared)
            }
            Err(detail) => malformed(detail),
        }
    } else if document.get("end").is_some() {
        Prepare::Answer(stdout)
    } else {
        malformed(
            "the prepare stage answers `{\"prepared\": true}` or an answer document".to_owned(),
        )
    }
}

/// The digest of a prepared directory: of the canonical JSON array of `[name, sha256]` of its
/// files, sorted by name. Only regular files directly in it are inputs: anything else is refused,
/// so no input escapes the digest.
pub(super) fn prepared_digest(directory: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    let entries = std::fs::read_dir(directory)
        .map_err(|error| format!("the prepared directory cannot be read: {error}"))?;
    for entry in entries {
        let entry = entry.map_err(|error| format!("the prepared directory: {error}"))?;
        let name = entry.file_name().into_string().map_err(|name| {
            format!("the prepared file {name:?} has a name that is not valid Unicode")
        })?;
        let kind = entry
            .file_type()
            .map_err(|error| format!("the prepared file `{name}`: {error}"))?;
        if !kind.is_file() {
            return Err(format!(
                "the prepared directory holds `{name}`, which is no regular file: the prepared \
                 inputs are the files directly in it"
            ));
        }
        let bytes = std::fs::read(entry.path())
            .map_err(|error| format!("the prepared file `{name}` cannot be read: {error}"))?;
        files.push((name, digest(&bytes)));
    }
    files.sort();
    Ok(digest(canonical_json(&json!(files)).as_bytes()))
}

/// The run stage's request: the prepared directory and nothing of the program's request.
pub(super) fn run_request(prepared: &Prepared) -> Vec<u8> {
    canonical_json(&json!({
        "protocol": RUN_PROTOCOL,
        "stage": "run",
        "prepared": prepared.directory.display().to_string(),
    }))
    .into_bytes()
}

/// The raw output a run stage's stdout states (module documentation, step 2).
///
/// # Errors
///
/// `unavailable` with its reason, or `malformed`.
pub(super) fn read_raw(stdout: &[u8]) -> Result<Value, Failure> {
    let document: Value = serde_json::from_slice(stdout).map_err(|error| {
        Failure::new(
            "malformed",
            format!("the run stage's stdout is not one JSON document: {error}"),
        )
    })?;
    match document {
        Value::Object(mut object) if object.len() == 1 => {
            if let Some(raw) = object.remove("raw") {
                return Ok(raw);
            }
            match object.remove("unavailable") {
                Some(Value::String(reason)) if !reason.trim().is_empty() => {
                    Err(Failure::new(UNAVAILABLE, reason))
                }
                _ => Err(Failure::new(
                    "malformed",
                    "the run stage answers `{\"raw\": ..}` or `{\"unavailable\": <reason>}`",
                )),
            }
        }
        _ => Err(Failure::new(
            "malformed",
            "the run stage answers `{\"raw\": ..}` or `{\"unavailable\": <reason>}`",
        )),
    }
}

/// The convert stage's stdout for `raw` (module documentation, step 3).
fn convert(
    implementation: &ImplementationSection,
    root: &Path,
    request: &Value,
    prepared: &Prepared,
    raw: &Value,
    limit: Duration,
) -> Result<Vec<u8>, Failure> {
    let mut request = staged_request(request, "convert", &prepared.directory);
    request["raw"] = raw.clone();
    run_process(
        &implementation.command,
        root,
        canonical_json(&request).into_bytes(),
        limit,
    )
    .map(|ran| ran.stdout)
}

/// An answer's value as a run record keeps it and the moved check compares it: its JSON, null
/// where the stage gave none.
fn answer_value(stdout: &Result<Vec<u8>, Failure>) -> Value {
    stdout
        .as_ref()
        .ok()
        .and_then(|stdout| serde_json::from_slice(stdout).ok())
        .unwrap_or(Value::Null)
}

/// A staged implementation's leg of one program.
pub(super) struct Stage<'a> {
    pub(super) implementation: &'a ImplementationSection,
    pub(super) run: &'a RunStageSection,
    /// The digest of `run.identity`.
    pub(super) identity: &'a str,
    pub(super) root: &'a Path,
    pub(super) limit: Duration,
    /// Under `compare --fill`: a run with no record is made, and its record written.
    pub(super) fill: bool,
}

/// The answer of `stage` to `request`, `program`'s, and where it came from: the prepare stage's
/// own, or the convert stage's of the recorded run, or of a run made now (under `--fill`). The
/// stdout is an answer document for [`read_answer`], or the failure.
pub(super) fn answer(
    stage: &Stage<'_>,
    records: &mut Records,
    program: &str,
    request: &Value,
    run: &mut dyn FnMut(Vec<u8>) -> Result<Ran, Failure>,
) -> (AnswerSource, Result<Vec<u8>, Failure>) {
    let name = stage.implementation.name.as_str();
    records.asked(name, program);
    let prepared = match prepare(stage.implementation, stage.root, request, stage.limit) {
        Prepare::Failed(failure) => return (AnswerSource::Prepared, Err(failure)),
        Prepare::Answer(stdout) => return (AnswerSource::Prepared, Ok(stdout)),
        Prepare::Run(prepared) => prepared,
    };
    let key = RunKey::new(stage.run, stage.identity, &prepared.sha256);
    let convert = |raw: &Value| {
        convert(
            stage.implementation,
            stage.root,
            request,
            &prepared,
            raw,
            stage.limit,
        )
    };
    if let Some((raw, recorded)) = records.read_run(name, program, &key) {
        let stdout = convert(&raw);
        let derived = answer_value(&stdout);
        if derived != recorded {
            records.moved(name, program, &key, recorded, derived);
        }
        return (AnswerSource::Record, stdout);
    }
    if !stage.fill {
        let record = records.unrecorded(name, program, &key);
        return (
            AnswerSource::Unrecorded,
            Err(Failure::new(
                UNRECORDED,
                format!(
                    "no run record of the prepared inputs ({record}): compare runs no reference; \
                     `compare --fill` runs it and writes the record"
                ),
            )),
        );
    }
    let raw = match run(run_request(&prepared)).and_then(|ran| read_raw(&ran.stdout)) {
        Ok(raw) => raw,
        Err(failure) => return (AnswerSource::Run, Err(failure)),
    };
    let stdout = convert(&raw);
    records.write_run(name, program, &key, &raw, &answer_value(&stdout));
    (AnswerSource::Run, stdout)
}
