//! Implementations whose backend calls are memoized (`[[implementation]] calls = { identity }`):
//! a leg whose answer is derived from a reference backend's replies. The reference's work is the
//! expensive part, and each of its replies is a function of exactly what it was given; the
//! adapter's work around it (reading the program, building each call from the replies before it,
//! converting the last replies into an answer) is cheap, and is a function of other code (a
//! binding, a compiled definition) that changes more often than the reference. So the two are
//! kept apart, call by call:
//!
//! - The adapter is started once per program and drives its whole sequence live on every compare.
//!   Its request is the program's request plus `calls = {protocol: CALLS_PROTOCOL, misses}`, sent
//!   as one line, and its stdin stays open. `misses` says what a call with no record comes to
//!   ([`Miss`]): `"record"` (`compare --fill` on the flow's own programs: the call is made and its
//!   record written), `"live"` (candidates: the call is made and nothing is written) or `"stop"`
//!   (a plain compare: the program is `unrecorded`). Each backend call it would make it first
//!   states as one stdout line, `{"call": {"session": <text>, "request": <text>}}`: `session` the
//!   bytes the backend session was started with (for an RPC server, the definition it loaded and
//!   how it was named), `request` the bytes the call sends. The calls of one conversation whose
//!   `session` bytes are equal are one *session*: one backend started from those bytes, sent those
//!   requests in the order stated. kink keys each call by the digests of the session's bytes, of
//!   every request the session was sent before it (in order), of its own request, and of the
//!   `calls.identity` ([`CallKey`]: the run-side code that shapes each call, and the toolchain's
//!   pin), and answers on stdin with one line:
//!   - `{"raw": <JSON>}`: the call's record holds that reply; no backend runs.
//!   - `{"run": true}` (misses `record` or `live`): no record; the adapter makes the call live and
//!     states its reply as its next line, `{"raw": <JSON>}`, or `{"unavailable": <reason>}`,
//!     which is no reply. Under `record` kink keeps a `raw` as the call's record; under `live`
//!     (candidates, `admit --compare`) it keeps nothing, so a candidate never writes into the
//!     answers directory. The call is made to a backend in the state its key names: a backend
//!     that was not sent some of the session's earlier requests (one the adapter starts lazily,
//!     at the session's first call kink has it make, or one that missed the calls served from
//!     their records since its last live call) is first sent each of them, in order: a *replay*.
//!     The adapter compares no reply itself: after each replayed request it states the reply as
//!     one line, `{"replayed": <JSON>}` (or `{"unavailable": <reason>}`, no reply), and kink,
//!     which knows each earlier call's reply (its record, or the reply of its live call), answers
//!     `{"continue": true}` where the two are equal (by their canonical JSON's digest), and
//!     otherwise `{"stop": "replay-diverged"}`, after which it closes the adapter's stdin, the
//!     call is not made and the program fails with [`REPLAY_DIVERGED`], which names the session
//!     and the call: the backend replied otherwise to the same keyed inputs, evidence that it is
//!     not a function of them, so nothing of the program is recorded past it. kink counts the
//!     requests each session's live backend was sent (every request of a call it had made or
//!     replayed), so it expects exactly the missing ones, in order, before the call's reply; a
//!     `raw` too early, or a `replayed` too many, is `malformed`.
//!   - `{"unrecorded": true}` (misses `stop`: a compare of the corpus, without `--fill`): no
//!     record, and compare runs no reference. kink closes the adapter's stdin and reads none of
//!     its output: the program is `unrecorded`, the call listed with the missing records.
//!
//!   On stdin's end or a `stop` the adapter closes any backend it started and exits.
//!
//!   A backend's state is a function of the bytes it was started with and of the requests it was
//!   sent, in order, and of nothing it sent back: a reply is an output of that state, never an
//!   input to it. So a call's key names its session's start and every earlier request of the
//!   session, and no reply: an earlier reply that shapes a later call does so through that
//!   call's request bytes, which its key names. No call is assumed stateless (an RPC server's
//!   `add-module` changes what every later call answers), so a call whose earlier requests
//!   changed is another call, made again under `--fill`, even where its own bytes did not change.
//!
//!   Any other line starts the answer document, which runs to the end of stdout and is read as
//!   any implementation's answer.
//! - The answer is never cached under a key that omits what derives it: it is derived again on
//!   every compare. Where the protocol reads it, kink keeps it as an *answer note*, keyed by the
//!   program's request and the sequence's call keys in order; where today's answer of the same
//!   sequence differs from its note, the note is listed as `moved` (a change to judge, which
//!   decides no status).

use super::jobs::Runs;
use super::*;
use std::collections::BTreeMap;
use std::io::BufRead;

/// The protocol of the call conversation (module documentation); in every call record's key.
pub const CALLS_PROTOCOL: &str = "kink-implementation-calls/1";
/// The format of a call record: its key `{version, protocol, identity_sha256, session_sha256,
/// earlier_sha256, request_sha256}`, whose digest names it, and `raw`, the backend's reply, no
/// part of the key.
pub const IMPLEMENTATION_CALL_VERSION: &str = "kink-flow/implementation-call/v1";
/// The format of an answer note: its key `{version, protocol, identity_sha256, request_sha256,
/// calls}` (`calls` the names of the sequence's call records, in order) and `answer`, the answer
/// the protocol read when it was written.
pub const IMPLEMENTATION_CALLS_ANSWER_VERSION: &str = "kink-flow/implementation-calls-answer/v1";
/// The failure kind of a program one of whose calls has no record, under a compare that runs no
/// reference (no `--fill`).
pub const UNRECORDED: &str = "unrecorded";

/// The failure kind of a program a replayed request of whose session replied otherwise than the
/// call it replays (module documentation): never recorded, and no answer.
pub const REPLAY_DIVERGED: &str = "replay-diverged";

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

    /// The key of a call: the digest of the bytes its session was started with
    /// (`session_sha256`), of each request the session was sent before it, in order
    /// (`earlier_sha256`), and of the bytes it sends (`request_sha256`), and the identity of the
    /// run side (`calls.identity`).
    fn call(identity: &str, session_sha256: &str, earlier: &[String], request: &[u8]) -> Self {
        Self::of(json!({
            "version": IMPLEMENTATION_CALL_VERSION,
            "protocol": CALLS_PROTOCOL,
            "identity_sha256": identity,
            "session_sha256": session_sha256,
            "earlier_sha256": earlier,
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

/// What a call with no record comes to (module documentation), stated to the adapter as the
/// request's `calls.misses`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Miss {
    /// `"stop"`, a compare of the corpus: no reference runs; the program is `unrecorded`.
    Stop,
    /// `"record"`, `compare --fill`: the call is made, and its record written.
    Record,
    /// `"live"`, a compare of candidates: the call is made, and no record written.
    Live,
}

impl Miss {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Stop => "stop",
            Self::Record => "record",
            Self::Live => "live",
        }
    }
}

/// What a conversation knows of one session: per call, in order, its request's digest, its reply
/// (its record's, or its live call's) and its place in the program's sequence; and how many of
/// its requests the adapter's live backend of it was sent (none before kink has it make a call).
#[derive(Default)]
struct Session {
    earlier: Vec<String>,
    replies: Vec<Value>,
    places: Vec<usize>,
    live: usize,
}

/// A line the adapter states after a replayed request (`replay` of `of`, from 0): its reply, or
/// why there is none.
fn read_replayed(line: Option<&[u8]>, replay: usize, of: usize) -> Result<Value, Failure> {
    let shape = || {
        Failure::new(
            "malformed",
            format!(
                "a replay states `{{\"replayed\": ..}}` or `{{\"unavailable\": <reason>}}` for \
                 each of the session's earlier requests its backend was not sent ({of} here), \
                 before the call's reply; the line of replay {replay} is not one"
            ),
        )
    };
    let document: Value = line
        .and_then(|line| serde_json::from_slice(line).ok())
        .ok_or_else(shape)?;
    match document {
        Value::Object(mut object) if object.len() == 1 => {
            if let Some(reply) = object.remove("replayed") {
                return Ok(reply);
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

/// An implementation's leg of one program.
pub(super) struct Stage<'a> {
    pub(super) implementation: &'a ImplementationSection,
    /// The digest of `calls.identity`.
    pub(super) identity: &'a str,
    pub(super) root: &'a Path,
    pub(super) limit: Duration,
    pub(super) miss: Miss,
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

/// A running adapter: its stdin kept open, written by a thread of its own, and its stdout read
/// line by line. Neither a write the adapter does not read nor a line it does not print holds
/// kink past the clock: only [`Conversation::line`] waits, and only until the deadline.
struct Conversation {
    child: std::process::Child,
    /// The lines the writer thread writes to the adapter's stdin, in order; dropped, the thread
    /// ends and the stdin is closed.
    stdin: Option<mpsc::Sender<Vec<u8>>>,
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
        let mut stdin = child.stdin.take().expect("stdin is piped");
        // A write the adapter does not read (it never reads, or exited) blocks or fails here, on
        // this thread, never on the one that keeps the clock; it ends once the sender is dropped,
        // or at a failed write (the adapter killed at the deadline, say).
        let (send_in, writes) = mpsc::channel::<Vec<u8>>();
        std::thread::spawn(move || {
            for line in writes {
                if stdin.write_all(&line).and_then(|()| stdin.flush()).is_err() {
                    return;
                }
            }
        });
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
            stdin: Some(send_in),
            child,
            lines,
            stderr: err,
            deadline: Instant::now() + limit,
            limit,
        };
        conversation.send(request);
        Ok(conversation)
    }

    /// Have `line` written to the adapter's stdin; a write it does not read is no failure here
    /// (its output says what it did), and never waits.
    fn send(&mut self, line: &[u8]) {
        if let Some(stdin) = &self.stdin {
            let _ = stdin.send(line.to_vec());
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
        match self.exited()? {
            Some(failure) => Err(failure),
            None => Ok(stdout),
        }
    }

    /// The adapter's exit, once its stdout closed: `Some` failure where it did not exit 0.
    fn exited(&mut self) -> Result<Option<Failure>, Failure> {
        let status = self
            .child
            .wait()
            .map_err(|error| Failure::new("exit", format!("cannot wait for the run: {error}")))?;
        if status.success() {
            return Ok(None);
        }
        let stderr = self
            .stderr
            .recv_timeout(Duration::from_secs(1))
            .ok()
            .filter(|bytes| !bytes.is_empty())
            .map(|bytes| quoted_end(&bytes));
        Ok(Some(Failure {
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
        }))
    }

    /// The line kink awaits after it answered a call (a replayed reply, or the call's reply).
    /// Where the adapter closed its stdout instead, its exit says why: a failure of its own (a
    /// backend that did not start, say), never recorded; `None` where it exited 0.
    fn awaited(&mut self) -> Result<Option<Vec<u8>>, Failure> {
        match self.line()? {
            Some(line) => Ok(Some(line)),
            None => {
                drop(self.stdin.take());
                match self.exited()? {
                    Some(failure) => Err(failure),
                    None => Ok(None),
                }
            }
        }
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
/// [`read_answer`], or the failure. Where a call with no record may be made live (`stage.miss`
/// not [`Miss::Unrecorded`]), the conversation is admitted as a run of `runs` is (its leg's
/// `memory_mb` beside the runs in flight, `--jobs` and `--memory-reserve`), before the adapter
/// starts, so the wait is not charged to its clock.
pub(super) fn answer(
    stage: &Stage<'_>,
    records: &mut Records,
    runs: &Runs,
    program: &str,
    request: &Value,
    request_sha256: &str,
) -> (AnswerSource, Result<Vec<u8>, Failure>, Option<Note>) {
    let name = stage.implementation.name.as_str();
    let mut request = request.clone();
    request["calls"] = json!({"protocol": CALLS_PROTOCOL, "misses": stage.miss.as_str()});
    let mut line = canonical_json(&request).into_bytes();
    line.push(b'\n');
    let _permit = match stage.miss {
        Miss::Stop => None,
        Miss::Record | Miss::Live => runs.permit(stage.implementation.memory_mb),
    };
    let mut conversation = match Conversation::start(
        &stage.implementation.command,
        stage.root,
        &line,
        stage.limit,
    ) {
        Ok(conversation) => conversation,
        Err(failure) => return (AnswerSource::Calls, Err(failure), None),
    };
    let mut calls = Vec::new();
    // Per session, by its bytes' digest.
    let mut sessions: BTreeMap<String, Session> = BTreeMap::new();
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
        let session_sha256 = digest(&session);
        let state = sessions.entry(session_sha256.clone()).or_default();
        let key = CallKey::call(stage.identity, &session_sha256, &state.earlier, &sent);
        let place = state.earlier.len();
        let reply = if let Some(raw) = records.read_keyed(name, &key) {
            conversation.reply(&json!({"raw": raw}));
            raw
        } else if stage.miss == Miss::Stop {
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
        } else {
            conversation.reply(&json!({"run": true}));
            // The session's earlier requests its live backend was not sent, replayed in order,
            // each reply checked against the call's.
            let missing = place - state.live;
            for replay in state.live..place {
                let replayed = conversation
                    .awaited()
                    .and_then(|line| read_replayed(line.as_deref(), replay - state.live, missing));
                let replayed = match replayed {
                    Ok(replayed) => replayed,
                    Err(failure) => {
                        conversation.stop();
                        return (source, Err(failure), None);
                    }
                };
                let known = digest(canonical_json(&state.replies[replay]).as_bytes());
                let again = digest(canonical_json(&replayed).as_bytes());
                if known == again {
                    conversation.reply(&json!({"continue": true}));
                    continue;
                }
                conversation.reply(&json!({"stop": REPLAY_DIVERGED}));
                conversation.stop();
                return (
                    source,
                    Err(Failure::new(
                        REPLAY_DIVERGED,
                        format!(
                            "call {} (request {place} of session {session_sha256}) was to be made \
                             live, and its session's request {replay} (call {}), replayed first, \
                             replied otherwise than before (reply sha256 {known}, replayed \
                             {again}): the backend is not a function of its session's bytes and \
                             requests, so call {} was not made and nothing past it is recorded",
                            calls.len(),
                            state.places[replay],
                            calls.len(),
                        ),
                    )),
                    None,
                );
            }
            state.live = place + 1;
            match conversation
                .awaited()
                .and_then(|line| read_raw(line.as_deref()))
            {
                Ok(raw) => {
                    if stage.miss == Miss::Record {
                        records.write_keyed(name, program, &key, &raw);
                        source = AnswerSource::Filled;
                    } else {
                        // A candidate's call: made, and kept nowhere.
                        source = AnswerSource::Live;
                    }
                    raw
                }
                Err(failure) => {
                    conversation.stop();
                    return (source, Err(failure), None);
                }
            }
        };
        state.earlier.push(digest(&sent));
        state.replies.push(reply);
        state.places.push(calls.len());
        calls.push(key.name);
    };
    let stdout = conversation.finish(first);
    if stdout.is_err() {
        return (source, stdout, None);
    }
    // The sequence answered: this program's records are decided for stale.
    records.asked(name, program, request_sha256);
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

#[cfg(test)]
mod tests {
    use super::*;

    /// An adapter that never reads its stdin cannot hold kink past the leg's clock, however large
    /// the request and the replies written to it (each far more than a pipe holds): the writes
    /// wait on a thread of their own, and the clock cancels the adapter.
    #[test]
    fn an_adapter_that_never_reads_is_stopped_by_the_clock() {
        let request = vec![b'x'; 1 << 20];
        let started = Instant::now();
        let mut conversation = Conversation::start(
            &["sleep".to_owned(), "30".to_owned()],
            &std::env::temp_dir(),
            &request,
            Duration::from_millis(500),
        )
        .unwrap_or_else(|failure| panic!("{}", failure.value()));
        conversation.reply(&json!({"raw": "y".repeat(1 << 20)}));
        let failure = conversation
            .next()
            .err()
            .expect("the clock cancels the adapter");
        assert_eq!(failure.kind, "timeout", "{}", failure.value());
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
    }
}
