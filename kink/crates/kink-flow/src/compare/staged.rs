//! Implementations whose backend calls are memoized (`[[implementation]] calls = { identity }`):
//! a leg whose answer is derived from a reference backend's replies. The reference's work is the
//! expensive part, and each of its replies is a function of exactly what it was given; the
//! adapter's work around it (reading the program, building each call from the replies before it,
//! converting the last replies into an answer) is cheap, and is a function of other code (a
//! binding, a compiled definition) that changes more often than the reference. So the two are
//! kept apart, call by call:
//!
//! - The adapter is started once per program and drives its whole sequence live on every compare.
//!   Its request is the program's request plus `calls = {protocol: CALLS_PROTOCOL, fill}`, sent as
//!   one line, and its stdin stays open. Each backend call it would make it first states as one
//!   stdout line, `{"call": {"session": <text>, "request": <text>}}`: `session` the bytes the
//!   backend session was started with (for an RPC server, the definition it loaded and how it was
//!   named), `request` the bytes the call sends. kink keys the call by the digests of the two and
//!   of the `calls.identity` ([`CallKey`]: the run-side code that shapes each call, and the
//!   toolchain's pin) and answers on stdin with one line:
//!   - `{"raw": <JSON>}`: the call's record holds that reply; no backend runs.
//!   - `{"run": true}` (only under `compare --fill`): no record; the adapter makes the call live
//!     and states its reply as its next line, `{"raw": <JSON>}`, which kink keeps as the call's
//!     record, or `{"unavailable": <reason>}`, which is no reply and is never kept.
//!   - `{"unrecorded": true}` (without `--fill`): no record, and compare runs no reference. kink
//!     closes the adapter's stdin and reads none of its output: the program is `unrecorded`, the
//!     call listed with the missing records.
//!
//!   Any other line starts the answer document, which runs to the end of stdout and is read as
//!   any implementation's answer.
//! - The answer is never cached under a key that omits what derives it: it is derived again on
//!   every compare. Where the protocol reads it, kink keeps it as an *answer note*, keyed by the
//!   program's request and the sequence's call keys in order; where today's answer of the same
//!   sequence differs from its note, the note is listed as `moved` (a change to judge, which
//!   decides no status).

use super::*;
use std::io::BufRead;

/// The protocol of the call conversation (module documentation); in every call record's key.
pub const CALLS_PROTOCOL: &str = "kink-implementation-calls/1";
/// The format of a call record: its key `{version, protocol, identity_sha256, session_sha256,
/// request_sha256}`, whose digest names it, and `raw`, the backend's reply, no part of the key.
pub const IMPLEMENTATION_CALL_VERSION: &str = "kink-flow/implementation-call/v1";
/// The format of an answer note: its key `{version, protocol, identity_sha256, request_sha256,
/// calls}` (`calls` the names of the sequence's call records, in order) and `answer`, the answer
/// the protocol read when it was written.
pub const IMPLEMENTATION_CALLS_ANSWER_VERSION: &str = "kink-flow/implementation-calls-answer/v1";
/// The failure kind of a program one of whose calls has no record, under a compare that runs no
/// reference (no `--fill`).
pub const UNRECORDED: &str = "unrecorded";

/// The key of a call record or an answer note, and its digest, which names the record's file.
pub(crate) struct CallKey {
    pub(crate) record: Value,
    pub(crate) name: String,
}

impl CallKey {
    fn of(record: Value) -> Self {
        let name = digest(canonical_json(&record).as_bytes());
        Self { record, name }
    }

    /// The key of a call: the bytes its session was started with, the bytes it sends, and the
    /// identity of the run side (`calls.identity`).
    fn call(identity: &str, session: &[u8], request: &[u8]) -> Self {
        Self::of(json!({
            "version": IMPLEMENTATION_CALL_VERSION,
            "protocol": CALLS_PROTOCOL,
            "identity_sha256": identity,
            "session_sha256": digest(session),
            "request_sha256": digest(request),
        }))
    }

    /// The key of a program's answer note: its request and the sequence of calls it made.
    fn answer(identity: &str, request_sha256: &str, calls: &[String]) -> Self {
        Self::of(json!({
            "version": IMPLEMENTATION_CALLS_ANSWER_VERSION,
            "protocol": CALLS_PROTOCOL,
            "identity_sha256": identity,
            "request_sha256": request_sha256,
            "calls": calls,
        }))
    }
}

/// An implementation's leg of one program.
pub(super) struct Stage<'a> {
    pub(super) implementation: &'a ImplementationSection,
    /// The digest of `calls.identity`.
    pub(super) identity: &'a str,
    pub(super) root: &'a Path,
    pub(super) limit: Duration,
    /// Under `compare --fill`: a call with no record is made, and its record written.
    pub(super) fill: bool,
}

/// What [`settle`] needs once the row has read the answer: the answer note's key, and what it
/// holds where it is there.
pub(super) struct Note {
    key: CallKey,
    recorded: Option<Value>,
}

/// A line of the adapter's stdout, as the conversation reads it.
enum Line {
    Call(Vec<u8>, Vec<u8>),
    /// The first line of the answer document.
    Answer(Vec<u8>),
}

type Lines = mpsc::Receiver<Option<std::io::Result<Vec<u8>>>>;

/// A running adapter: its stdin kept open, its stdout read line by line.
struct Conversation {
    child: std::process::Child,
    stdin: Option<std::process::ChildStdin>,
    lines: Lines,
    stderr: mpsc::Receiver<Vec<u8>>,
    deadline: Instant,
    limit: Duration,
}

impl Conversation {
    fn start(
        command: &[String],
        root: &Path,
        request: &[u8],
        limit: Duration,
    ) -> Result<Self, Failure> {
        let (program, arguments) = command.split_first().expect("a command has a first word");
        let mut child = Command::new(executable(program, root))
            .args(arguments)
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|error| Failure::new("spawn", format!("cannot start `{program}`: {error}")))?;
        let stdout = child.stdout.take().expect("stdout is piped");
        let mut stderr = child.stderr.take().expect("stderr is piped");
        let (send, lines) = mpsc::channel();
        std::thread::spawn(move || {
            let mut reader = std::io::BufReader::new(stdout);
            loop {
                let mut line = Vec::new();
                match reader.read_until(b'\n', &mut line) {
                    Ok(0) => {
                        let _ = send.send(None);
                        return;
                    }
                    Ok(_) => {
                        if send.send(Some(Ok(line))).is_err() {
                            return;
                        }
                    }
                    Err(error) => {
                        let _ = send.send(Some(Err(error)));
                        return;
                    }
                }
            }
        });
        let (send_err, err) = mpsc::channel();
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = stderr.read_to_end(&mut bytes);
            let _ = send_err.send(bytes);
        });
        let mut conversation = Self {
            stdin: child.stdin.take(),
            child,
            lines,
            stderr: err,
            deadline: Instant::now() + limit,
            limit,
        };
        conversation.send(request);
        Ok(conversation)
    }

    /// Write `line` to the adapter's stdin; a write it does not read is no failure here (its
    /// output says what it did).
    fn send(&mut self, line: &[u8]) {
        if let Some(stdin) = &mut self.stdin {
            let _ = stdin.write_all(line).and_then(|()| stdin.flush());
        }
    }

    fn reply(&mut self, reply: &Value) {
        let mut line = canonical_json(reply).into_bytes();
        line.push(b'\n');
        self.send(&line);
    }

    fn timeout(&mut self) -> Failure {
        let _ = self.child.kill();
        let _ = self.child.wait();
        Failure::new(
            "timeout",
            format!(
                "the clock cancelled the run after {} ms (time_ms) before it closed its output: \
                 it has no answer on this host",
                self.limit.as_millis()
            ),
        )
    }

    /// The next line of stdout, `None` at its end.
    fn line(&mut self) -> Result<Option<Vec<u8>>, Failure> {
        match self
            .lines
            .recv_timeout(self.deadline.saturating_duration_since(Instant::now()))
        {
            Ok(Some(Ok(line))) => Ok(Some(line)),
            Ok(Some(Err(error))) => Err(Failure::new(
                "malformed",
                format!("its stdout cannot be read: {error}"),
            )),
            Ok(None) | Err(mpsc::RecvTimeoutError::Disconnected) => Ok(None),
            Err(mpsc::RecvTimeoutError::Timeout) => Err(self.timeout()),
        }
    }

    /// The next call the adapter states, or the start of its answer.
    fn next(&mut self) -> Result<Line, Failure> {
        let Some(line) = self.line()? else {
            return Ok(Line::Answer(Vec::new()));
        };
        match serde_json::from_slice::<Value>(&line) {
            Ok(Value::Object(object)) if object.len() == 1 && object.contains_key("call") => {
                let call = &object["call"];
                match (&call["session"], &call["request"]) {
                    (Value::String(session), Value::String(request))
                        if call.as_object().is_some_and(|call| call.len() == 2) =>
                    {
                        Ok(Line::Call(
                            session.clone().into_bytes(),
                            request.clone().into_bytes(),
                        ))
                    }
                    _ => Err(Failure::new(
                        "malformed",
                        "a call is `{\"call\": {\"session\": <text>, \"request\": <text>}}`",
                    )),
                }
            }
            _ => Ok(Line::Answer(line)),
        }
    }

    /// The answer: `first` and the rest of stdout, once the adapter exited 0.
    fn finish(mut self, first: Vec<u8>) -> Result<Vec<u8>, Failure> {
        drop(self.stdin.take());
        let mut stdout = first;
        while let Some(line) = self.line()? {
            stdout.extend(line);
        }
        let status = self
            .child
            .wait()
            .map_err(|error| Failure::new("exit", format!("cannot wait for the run: {error}")))?;
        let stderr = self
            .stderr
            .recv_timeout(Duration::from_secs(1))
            .ok()
            .filter(|bytes| !bytes.is_empty())
            .map(|bytes| quoted_end(&bytes));
        if !status.success() {
            return Err(Failure {
                exit_code: status.code(),
                signal: signal(status),
                stderr,
                ..Failure::new(
                    "exit",
                    match status.code() {
                        Some(code) => format!("it exited with status {code}"),
                        None => "it was killed by a signal".to_owned(),
                    },
                )
            });
        }
        Ok(stdout)
    }

    /// Stop the adapter: its stdin closed, its output drained to the deadline, then killed.
    fn stop(mut self) {
        drop(self.stdin.take());
        while let Ok(Some(_)) = self.line() {}
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The reply a call made live states (module documentation): its raw reply, or why there is
/// none (`unavailable` with its reason, or `malformed`).
fn read_raw(line: Option<&[u8]>) -> Result<Value, Failure> {
    let shape = || {
        Failure::new(
            "malformed",
            "a call made live answers `{\"raw\": ..}` or `{\"unavailable\": <reason>}`",
        )
    };
    let document: Value = line
        .and_then(|line| serde_json::from_slice(line).ok())
        .ok_or_else(shape)?;
    match document {
        Value::Object(mut object) if object.len() == 1 => {
            if let Some(raw) = object.remove("raw") {
                return Ok(raw);
            }
            match object.remove("unavailable") {
                Some(Value::String(reason)) if !reason.trim().is_empty() => {
                    Err(Failure::new(UNAVAILABLE, reason))
                }
                _ => Err(shape()),
            }
        }
        _ => Err(shape()),
    }
}

/// The answer of `stage` to `request` (whose canonical bytes' digest is `request_sha256`),
/// `program`'s, and where it came from (module documentation), with the answer note [`settle`]
/// reads once the row has read the answer. The stdout is an answer document for
/// [`read_answer`], or the failure.
pub(super) fn answer(
    stage: &Stage<'_>,
    records: &mut Records,
    program: &str,
    request: &Value,
    request_sha256: &str,
) -> (AnswerSource, Result<Vec<u8>, Failure>, Option<Note>) {
    let name = stage.implementation.name.as_str();
    let mut request = request.clone();
    request["calls"] = json!({"protocol": CALLS_PROTOCOL, "fill": stage.fill});
    let mut line = canonical_json(&request).into_bytes();
    line.push(b'\n');
    let mut conversation =
        match Conversation::start(&stage.implementation.command, stage.root, &line, stage.limit) {
            Ok(conversation) => conversation,
            Err(failure) => return (AnswerSource::Calls, Err(failure), None),
        };
    let mut calls = Vec::new();
    let mut source = AnswerSource::Calls;
    let first = loop {
        let (session, sent) = match conversation.next() {
            Ok(Line::Answer(first)) => break first,
            Ok(Line::Call(session, sent)) => (session, sent),
            Err(failure) => {
                conversation.stop();
                return (source, Err(failure), None);
            }
        };
        let key = CallKey::call(stage.identity, &session, &sent);
        if let Some(raw) = records.read_keyed(name, &key) {
            conversation.reply(&json!({"raw": raw}));
        } else if stage.fill {
            conversation.reply(&json!({"run": true}));
            match conversation
                .line()
                .and_then(|line| read_raw(line.as_deref()))
            {
                Ok(raw) => {
                    records.write_keyed(name, program, &key, &raw);
                    source = AnswerSource::Filled;
                }
                Err(failure) => {
                    conversation.stop();
                    return (source, Err(failure), None);
                }
            }
        } else {
            conversation.reply(&json!({"unrecorded": true}));
            conversation.stop();
            let record = records.unrecorded(name, program, calls.len(), &key);
            return (
                AnswerSource::Unrecorded,
                Err(Failure::new(
                    UNRECORDED,
                    format!(
                        "call {} has no record ({record}): compare runs no reference; `compare \
                         --fill` makes the call and writes its record",
                        calls.len()
                    ),
                )),
                None,
            );
        }
        calls.push(key.name);
    };
    let stdout = conversation.finish(first);
    if stdout.is_err() {
        return (source, stdout, None);
    }
    // The sequence answered: this program's records are decided for stale.
    records.asked(name, program);
    let key = CallKey::answer(stage.identity, request_sha256, &calls);
    let recorded = records.read_keyed(name, &key);
    (source, stdout, Some(Note { key, recorded }))
}

/// Settle `note` once the row has read the answer: `readable` the answer where the protocol read
/// it. Where both the note and today's answer are there and differ, the note is moved; where only
/// today's is, under `--fill` it is written. Nothing is compared or written where either side has
/// no answer the protocol read.
pub(super) fn settle(
    records: &mut Records,
    implementation: &str,
    program: &str,
    note: Note,
    readable: Option<&[u8]>,
    fill: bool,
) {
    let Some(derived) = readable.and_then(|stdout| serde_json::from_slice::<Value>(stdout).ok())
    else {
        return;
    };
    match note.recorded {
        Some(recorded) if !recorded.is_null() && recorded != derived => {
            records.moved(implementation, program, &note.key, recorded, derived);
        }
        None if fill => records.write_keyed(implementation, program, &note.key, &derived),
        _ => {}
    }
}
