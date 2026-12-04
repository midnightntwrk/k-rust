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
//!
//! The schedule. With `--jobs` above one, compare's first pass ([`super::jobs`]) queues each such
//! leg's *walk* of each program ([`Walked`]): its conversation under misses `stop`, which starts
//! no backend, so it is made on a slot of the pool beside the other runs, admitted by memory as
//! they are (at the leg's `memory_mb`, which bounds the adapter: a walk starts no backend). A
//! walk writes nothing and lists nothing: it reads the records off the command's thread and keeps
//! what it did with them, which the row, in its turn, does to them in the order the walk did it.
//! The note is read in the row's turn, not by the walk. Whether a walk's outcome is the row's:
//!
//! - Under misses `stop` (a compare of the corpus) the walk is the row's conversation, made ahead
//!   ([`super::jobs`]: a run is a function of its command, directory, request and clock); with N
//!   one it is made in the row's turn, by the same code.
//! - Under `record` or `live`, a walk in which every call had a record stands. A record is only
//!   ever added, whole, and never written over (`crate::answer_records`), so every record the
//!   walk read is there, the same, in the row's turn: the conversation the row would make then
//!   is given the same replies at the same calls, makes no call live, and ends as the walk did.
//!   The adapter's `misses` word decides only what a call with no record comes to; the answer
//!   note, written under `record` and compared under `stop`, already rests on the answer not
//!   depending on it otherwise. A walk that failed before any call lacked a record (a malformed
//!   line, an exit, its clock) stands too: the row's conversation would have failed there, given
//!   the same replies, and making it again would cost a second clock.
//! - Under `live` (a candidate), a walk in which some call had no record (`unrecorded`) is
//!   dropped, with all it did, and the row makes its conversation in its turn, admitted by
//!   memory, as with N one.
//! - Under `record` (`compare --fill`, which writes the records), such a walk is followed on the
//!   pool by the row's *record conversation* ([`Claimed`]), queued by the walk's slot behind
//!   every run waiting, so that the programs with calls to make converse at once rather than one
//!   after another. What it does with the records is kept as a walk's is, and *attributed* in the
//!   row's turn ([`Walked::attribute`]).
//!
//! Why a record pass at once keeps what N one keeps (documents, records and notes):
//!
//! - *Each row's conversation is N one's.* The adapter states each call from the replies before
//!   it, so the calls a conversation states, where it ends and its answer are a function of the
//!   replies it is given. A call's key names everything its backend's reply is a function of
//!   (the session's bytes, its earlier requests, the run side), so for a backend that is a
//!   function of them (deterministic) a call's reply is one value whoever makes it, and a record
//!   holds it. A row's conversation is therefore given, call by call, the replies its turn at N
//!   one is given, whether the record was there, another row's conversation wrote it meanwhile,
//!   or the row made the call itself, and it ends as it ends at N one. Its record bytes are a
//!   function of the key and the reply (`crate::answer_records`), so they are N one's too.
//! - *A call in flight is awaited, never made twice.* The record conversations of one compare
//!   share [`Calls`]: a call whose record is missing is claimed by the first conversation to
//!   state it, which makes it, writes its record, and gives the claim back; another conversation
//!   that states it meanwhile waits for that, then reads the record. Where there is none after
//!   all (the maker's call was unavailable or timed out, or its record could not be written), the
//!   waiter makes the call itself, as N one's next row that states it does. A conversation holds
//!   one claim at most, and never waits while it holds one, so the waits end. The wait is kink's,
//!   not the adapter's: it moves the conversation's deadline as late (its clock stops meanwhile).
//!   So under a deterministic backend each call missing before the fill is made exactly once,
//!   as at N one.
//! - *Who made a call is decided in manifest order, not by who won.* At N one, row `r`'s turn
//!   finds the records there before the compare and those the rows before `r` wrote; a call it
//!   states that has none it makes, and writes (`records.written`, under `r`, in its call order,
//!   then its note), and its source is `fill`. In row `r`'s turn, [`Walked::attribute`] reads, of
//!   each call `r`'s conversation stated, in order, only two facts that no timing changes once
//!   `r`'s conversation has ended: whether this compare wrote its record (whichever conversation
//!   did), and whether an earlier row was given it. A call this compare wrote that no earlier row
//!   was given is one `r`'s turn at N one finds missing: it is listed as written under `r`, and
//!   given to `r`; a call an earlier row was given, or whose record was there before, is served.
//!   A call `r` made whose record was not written is listed as N one lists it (`unwritten`). So
//!   the rows' sources and `records.written`, `unwritten` and their order are N one's whichever
//!   conversation made each call; the notes are read and written in the row's turn, on the
//!   command's thread, as with N one. A walk that stood is attributed so too: it may have read a
//!   record a later row's record conversation wrote first, which N one's turn would not find.
//! - *Records are added, whole, and never written over*, by threads and processes alike: a
//!   record is written to a temporary file and linked at its name, which fails where a file is
//!   there ([`crate::answer_records`]), so of two writers of one record one links its whole file
//!   and the other writes nothing (and lists nothing, as N one lists nothing for a file that is
//!   there).
//!
//! Where a backend is not a function of the key (nondeterminism), N one and N above one may
//! differ, and the document then holds what this compare saw: the record holds the reply of the
//! one conversation that made the call (at N one, the earliest row's; here, any row's), listed
//! under the earliest row, and a conversation that makes a call live after being served earlier
//! calls of its session replays them first, so it may fail `replay-diverged` where at N one it
//! was served throughout. The clock is the other hazard. A conversation's `time_ms` bounds its
//! whole conversation, and on a loaded host, or making live calls an earlier row would make at
//! N one (with their replays), a conversation may time out where alone it would not. A timeout
//! writes no record of the call it cut (the calls before it keep theirs, as at N one), and is the
//! row's failure (`timeout`, exit 3), a fact of the host, never recorded: the next fill makes
//! the call again. The rest of the document is then what N one gives with that row timed out.
//!
//! Memory. A record conversation starts backends, which its adapter's `memory_mb` need not bound,
//! so it is admitted at `calls.memory_mb`, the declared peak of the adapter with every backend it
//! starts, beside every run in flight and the reserve, as any run is ([`super::jobs`],
//! [`record_peak`]); each backend keeps whatever guard of its own the adapter gives it. A leg
//! that declares no such peak has its record conversations made one at a time (*sole*), each
//! charged `memory_mb`, as they were before they ran at once: nothing then bounds two of them
//! together. The record conversation is admitted before its adapter starts, so the wait is not
//! charged to its clock.
//!
//! So a fill's program whose calls all have records costs only its adapter, on a slot, and the
//! programs with calls to make converse at once, as memory admits them; the documents, records
//! and notes are those N one gives. With N one, a fill makes each row's conversation under
//! `record` in its turn, with no walk and no pool, reading and writing [`Records`] directly: the
//! path it always took.

use super::jobs::{Runs, peak_kib};
use super::serve::{Next, Piped, Row, SERVE_LOST, Servers, Worker, row_end};
use super::*;
use crate::answer_records::KeyedReader;
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::sync::{Condvar, Mutex, PoisonError};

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
#[derive(Clone)]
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
    /// The compare's servers (`super::serve`), which a leg that declares `serve` converses with.
    pub(super) servers: &'a Arc<Servers>,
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

/// A running adapter: a run of the leg's `command`, or a server of its `serve` asked one row
/// (`super::serve`). Its stdin is written by a thread of its own and its stdout read line by
/// line; neither a write the adapter does not read nor a line it does not print holds kink past
/// the clock: only [`Conversation::line`] waits, and only until the deadline.
struct Conversation<'s> {
    adapter: Adapter<'s>,
    deadline: Instant,
    limit: Duration,
}

enum Adapter<'s> {
    /// A run of `command`: its stdout's end and its exit end the conversation.
    Run(Piped),
    /// A row of a server: its `{"row": ..}` line ends the conversation, its `stdout` read as the
    /// rest of a run's stdout and its `status` and `stderr` as a run's exit.
    Served(Served<'s>),
}

struct Served<'s> {
    servers: &'s Servers,
    /// `None` once killed.
    worker: Option<Worker>,
    /// The row's end, once read, and the lines of its `stdout` not yet read.
    row: Option<(Row, VecDeque<Vec<u8>>)>,
    /// kink ended the conversation (`unrecorded`, `stop`): the server answers the row anyway.
    halted: bool,
}

impl Served<'_> {
    fn kill(&mut self) {
        if let Some(mut worker) = self.worker.take() {
            worker.piped.kill();
        }
    }
}

impl Drop for Served<'_> {
    /// A server whose row ended, and not as its last, is ready for the next row; any other is
    /// killed (its row was cut, or it answered none).
    fn drop(&mut self) {
        match (self.worker.take(), &self.row) {
            (Some(worker), Some((row, _))) if !row.restart => self.servers.give_back(worker),
            (Some(mut worker), _) => worker.piped.kill(),
            (None, _) => {}
        }
    }
}

/// The failure of a row a server gave no answer to ([`SERVE_LOST`]): asked again of `command`.
fn lost(why: impl Into<String>) -> Failure {
    Failure::new(SERVE_LOST, why)
}

impl<'s> Conversation<'s> {
    /// A run of `command` in `root`, sent `request`.
    fn start(
        command: &[String],
        root: &Path,
        request: &[u8],
        limit: Duration,
    ) -> Result<Self, Failure> {
        let mut conversation = Self {
            adapter: Adapter::Run(Piped::spawn(command, root)?),
            deadline: Instant::now() + limit,
            limit,
        };
        conversation.send(request);
        Ok(conversation)
    }

    /// A row of a server of `serve` in `root`, sent `request` (one line); `None` where the leg
    /// has no server ([`Servers::take`]) or the request is no line: the row is a run of
    /// `command`. The clock starts when the request is sent.
    fn served(
        servers: &'s Servers,
        serve: &[String],
        root: &Path,
        request: &[u8],
        limit: Duration,
    ) -> Option<Self> {
        if request.iter().position(|byte| *byte == b'\n') != Some(request.len() - 1) {
            return None;
        }
        let worker = servers.take(serve, root, limit)?;
        let mut conversation = Self {
            adapter: Adapter::Served(Served {
                servers,
                worker: Some(worker),
                row: None,
                halted: false,
            }),
            deadline: Instant::now() + limit,
            limit,
        };
        conversation.send(request);
        Some(conversation)
    }

    /// Have `line` written to the adapter's stdin; a write it does not read is no failure here
    /// (its output says what it did), and never waits.
    fn send(&mut self, line: &[u8]) {
        match &self.adapter {
            Adapter::Run(piped) => piped.send(line.to_vec()),
            Adapter::Served(served) => {
                if let Some(worker) = &served.worker {
                    worker.piped.send(line.to_vec());
                }
            }
        }
    }

    fn reply(&mut self, reply: &Value) {
        let mut line = canonical_json(reply).into_bytes();
        line.push(b'\n');
        self.send(&line);
    }

    /// Close a run's stdin, which ends its conversation; a server's stays open for its next row.
    fn close(&mut self) {
        if let Adapter::Run(piped) = &mut self.adapter {
            piped.close();
        }
    }

    /// Move the deadline `waited` later: kink, not the adapter, held the conversation that long
    /// (it awaited another conversation's call, [`Claimed`]), so the wait is not charged to the
    /// adapter's clock.
    fn pause(&mut self, waited: Duration) {
        self.deadline += waited;
    }

    fn timeout(&mut self) -> Failure {
        match &mut self.adapter {
            Adapter::Run(piped) => {
                let _ = piped.child.kill();
                let _ = piped.child.wait();
            }
            Adapter::Served(served) => served.kill(),
        }
        timeout_failure(self.limit)
    }

    /// The next line of stdout, `None` at its end (a server's: once its row's `stdout` is read).
    fn line(&mut self) -> Result<Option<Vec<u8>>, Failure> {
        let next = match &mut self.adapter {
            Adapter::Run(piped) => piped.read(self.deadline),
            Adapter::Served(served) => {
                if let Some((_, rest)) = &mut served.row {
                    return Ok(rest.pop_front());
                }
                let Some(worker) = &served.worker else {
                    return Err(lost("the server was killed"));
                };
                match worker.piped.read(self.deadline) {
                    Next::Line(line) => match row_end(&line) {
                        None => return Ok(Some(line)),
                        Some(Ok(row)) if !row.oneshot => {
                            let mut rest = row.lines();
                            let first = rest.pop_front();
                            served.row = Some((row, rest));
                            return Ok(first);
                        }
                        Some(Ok(_)) => {
                            served.kill();
                            return Err(lost("the server answered the row `oneshot`"));
                        }
                        Some(Err(why)) => {
                            served.kill();
                            return Err(lost(why));
                        }
                    },
                    Next::Timeout => Next::Timeout,
                    Next::End | Next::Error(_) => {
                        served.kill();
                        return Err(lost("the server ended before the row's end"));
                    }
                }
            }
        };
        match next {
            Next::Line(line) => Ok(Some(line)),
            Next::Error(error) => Err(Failure::new(
                "malformed",
                format!("its stdout cannot be read: {error}"),
            )),
            Next::End => Ok(None),
            Next::Timeout => Err(self.timeout()),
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
        self.close();
        let mut stdout = first;
        while let Some(line) = self.line()? {
            stdout.extend(line);
        }
        match self.exited()? {
            Some(failure) => Err(failure),
            None => Ok(stdout),
        }
    }

    /// The adapter's exit, once its stdout closed (a server's row: its `status` and `stderr`):
    /// `Some` failure where it did not exit 0.
    fn exited(&mut self) -> Result<Option<Failure>, Failure> {
        let piped = match &mut self.adapter {
            Adapter::Run(piped) => piped,
            Adapter::Served(served) => {
                return match &served.row {
                    Some((row, _)) => Ok(row.failure()),
                    None => Err(lost("the server ended before the row's end")),
                };
            }
        };
        let status = piped
            .child
            .wait()
            .map_err(|error| Failure::new("exit", format!("cannot wait for the run: {error}")))?;
        if status.success() {
            return Ok(None);
        }
        let stderr = piped
            .stderr
            .recv_timeout(Duration::from_secs(1))
            .ok()
            .filter(|bytes| !bytes.is_empty())
            .map(|bytes| quoted_end(&bytes));
        Ok(Some(exit_failure(status.code(), signal(status), stderr)))
    }

    /// The line kink awaits after it answered a call (a replayed reply, or the call's reply).
    /// Where the adapter closed its stdout instead, its exit says why: a failure of its own (a
    /// backend that did not start, say), never recorded; `None` where it exited 0.
    fn awaited(&mut self) -> Result<Option<Vec<u8>>, Failure> {
        match self.line()? {
            Some(line) => Ok(Some(line)),
            None => {
                self.close();
                match self.exited()? {
                    Some(failure) => Err(failure),
                    None => Ok(None),
                }
            }
        }
    }

    /// Send `reply`, which ends the conversation (`unrecorded`, `stop`), and [`Self::stop`]: a
    /// server answers the row with no answer, and is ready for the next.
    fn halt(mut self, reply: &Value) {
        self.reply(reply);
        if let Adapter::Served(served) = &mut self.adapter {
            served.halted = true;
        }
        self.stop();
    }

    /// Stop the adapter. A run: its stdin closed, its output drained to the deadline, then
    /// killed. A server: where its row ended or kink halted it, its output drained to the row's
    /// end (to the deadline) and the server kept; else (kink stopped reading mid-conversation, so
    /// the server's state is not known) killed.
    fn stop(mut self) {
        let drain = match &mut self.adapter {
            Adapter::Run(piped) => {
                piped.close();
                true
            }
            Adapter::Served(served) => {
                if served.row.is_none() && !served.halted {
                    served.kill();
                }
                served.worker.is_some()
            }
        };
        if drain {
            while let Ok(Some(_)) = self.line() {}
        }
        if let Adapter::Run(piped) = &mut self.adapter {
            let _ = piped.child.kill();
            let _ = piped.child.wait();
        }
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

/// What a conversation does with the call records: read a call's record, list a call with none
/// as unrecorded, and write a call's record. [`Records`] does each at once; a walk's [`Logged`]
/// reads off the command's thread and keeps the rest for [`Walked::apply`].
trait CallStore {
    /// The payload of `implementation`'s record of `key`, where there is one; where there is
    /// none under misses `record` the call is the caller's to make ([`Claimed`]).
    fn read(&mut self, implementation: &str, key: &CallKey) -> Option<Value>;
    /// How long the last [`Self::read`] waited for another conversation's call ([`Claimed`]).
    fn waited(&mut self) -> Duration {
        Duration::ZERO
    }
    /// The call [`Self::read`] left to the caller was not made, or its reply not kept: another
    /// conversation may make it ([`Claimed`]).
    fn release(&mut self) {}
    fn unrecorded(
        &mut self,
        implementation: &str,
        program: &str,
        call: usize,
        key: &CallKey,
    ) -> String;
    fn write(&mut self, implementation: &str, program: &str, key: &CallKey, raw: &Value);
    /// Where what the store keeps of a conversation stands now, for [`Self::rewind`].
    fn mark(&self) -> usize {
        0
    }
    /// Forget what the store kept of a conversation since `mark`: a server's row that gave no
    /// answer, conversed again ([`converse`]). [`Records`] keeps nothing to forget: a read is a
    /// set's, and a record written stays, served to the conversation that follows.
    fn rewind(&mut self, mark: usize) {
        let _ = mark;
    }
}

impl CallStore for Records {
    fn read(&mut self, implementation: &str, key: &CallKey) -> Option<Value> {
        self.read_keyed(implementation, key)
    }

    fn unrecorded(
        &mut self,
        implementation: &str,
        program: &str,
        call: usize,
        key: &CallKey,
    ) -> String {
        Records::unrecorded(self, implementation, program, call, key)
    }

    fn write(&mut self, implementation: &str, program: &str, key: &CallKey, raw: &Value) {
        self.write_keyed(implementation, program, key, raw);
    }
}

/// What a walk or a record conversation off the command's thread did with the records, to be
/// done to [`Records`] in the row's turn.
enum Entry {
    /// The record of the key of this name was read, and was there (`found`) or not.
    Read { name: String, found: bool },
    /// Call `call` of the program has no record of `key`.
    Unrecorded { call: usize, key: CallKey },
    /// The call of the key of this name was made (a record conversation), and its record
    /// written (`Ok(true)`), found there (`Ok(false)`: another writer's), or not written (`Err`,
    /// why); `None` where no record is written (no directory).
    Made {
        name: String,
        written: Option<Result<bool, String>>,
    },
}

/// A walk's store: the records read through a [`KeyedReader`], and what was done kept in order.
struct Logged {
    reader: KeyedReader,
    log: Vec<Entry>,
}

impl CallStore for Logged {
    fn read(&mut self, _: &str, key: &CallKey) -> Option<Value> {
        let found = self.reader.read(key);
        self.log.push(Entry::Read {
            name: key.name.clone(),
            found: found.is_some(),
        });
        found
    }

    fn unrecorded(&mut self, _: &str, _: &str, call: usize, key: &CallKey) -> String {
        self.log.push(Entry::Unrecorded {
            call,
            key: key.clone(),
        });
        self.reader.record(key)
    }

    fn write(&mut self, _: &str, _: &str, _: &CallKey, _: &Value) {
        unreachable!("a walk's misses are `stop`: it makes no call, so it writes no record")
    }

    fn mark(&self) -> usize {
        self.log.len()
    }

    fn rewind(&mut self, mark: usize) {
        self.log.truncate(mark);
    }
}

/// The calls of one compare's record conversations ([`Claimed`]), by their record's file: those
/// some conversation is making now (`in_flight`), those whose record one of them wrote
/// (`written`), and those whose record the rows judged so far have taken as written by a row
/// (`attributed`, [`Walked::attribute`]).
#[derive(Default)]
pub(super) struct Calls {
    state: Mutex<CallState>,
    /// Notified when a call in flight ends.
    ended: Condvar,
}

#[derive(Default)]
struct CallState {
    in_flight: HashSet<PathBuf>,
    written: HashSet<PathBuf>,
    attributed: HashSet<PathBuf>,
}

impl Calls {
    fn state(&self) -> std::sync::MutexGuard<'_, CallState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// A record conversation's store, off the command's thread: a call whose record is there is
/// served from it; a call another conversation is making now is awaited, then served from the
/// record it wrote; a call neither is the conversation's own to make, held in flight until its
/// record is written or the call fails. What was done is kept ([`Entry`]) for the row's turn
/// ([`Walked::attribute`]).
struct Claimed<'c> {
    reader: KeyedReader,
    calls: &'c Calls,
    /// The file of the call this conversation holds in flight.
    held: Option<PathBuf>,
    /// How long the last read waited.
    waited: Duration,
    log: Vec<Entry>,
}

impl CallStore for Claimed<'_> {
    fn read(&mut self, _: &str, key: &CallKey) -> Option<Value> {
        let name = key.name.clone();
        // No directory: no record is read or written, so there is nothing to await.
        let Some(path) = self.reader.path(&name) else {
            self.log.push(Entry::Read { name, found: false });
            return None;
        };
        let mut state = self.calls.state();
        while state.in_flight.contains(&path) {
            let asked = Instant::now();
            state = self
                .calls
                .ended
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
            self.waited += asked.elapsed();
        }
        // Read under the lock: no other conversation of this compare writes it meanwhile.
        let found = self.reader.read(key);
        if found.is_none() {
            state.in_flight.insert(path.clone());
            self.held = Some(path);
        }
        self.log.push(Entry::Read {
            name,
            found: found.is_some(),
        });
        found
    }

    fn waited(&mut self) -> Duration {
        std::mem::take(&mut self.waited)
    }

    fn release(&mut self) {
        if let Some(path) = self.held.take() {
            let mut state = self.calls.state();
            state.in_flight.remove(&path);
            self.calls.ended.notify_all();
        }
    }

    fn unrecorded(&mut self, _: &str, _: &str, _: usize, _: &CallKey) -> String {
        unreachable!("a record conversation's misses are `record`: no call is left unrecorded")
    }

    fn write(&mut self, _: &str, _: &str, key: &CallKey, raw: &Value) {
        let written = self
            .reader
            .write(key, raw)
            .map(|written| written.map_err(|error| error.to_string()));
        if let Some(path) = self.held.take() {
            let mut state = self.calls.state();
            if matches!(written, Some(Ok(true))) {
                state.written.insert(path.clone());
            }
            state.in_flight.remove(&path);
            self.calls.ended.notify_all();
        }
        self.log.push(Entry::Made {
            name: key.name.clone(),
            written,
        });
    }

    fn mark(&self) -> usize {
        self.log.len()
    }

    /// A record the lost row wrote stays in `Calls::written`, so the conversation that follows,
    /// which reads it, is attributed it as the row's ([`Walked::attribute`]).
    fn rewind(&mut self, mark: usize) {
        self.release();
        self.log.truncate(mark);
    }
}

impl Drop for Claimed<'_> {
    fn drop(&mut self) {
        self.release();
    }
}

/// The peak a record conversation of `implementation` is admitted at, in KiB, and whether it is
/// sole (`super::jobs`): its declared `calls.memory_mb`, the adapter with every backend it
/// starts; undeclared, its `memory_mb`, one such conversation at a time (module documentation,
/// "The schedule").
pub(super) fn record_peak(implementation: &ImplementationSection) -> (u64, bool) {
    match implementation
        .calls
        .as_ref()
        .and_then(|calls| calls.memory_mb)
    {
        Some(memory_mb) => (peak_kib(Some(memory_mb)), false),
        None => (peak_kib(implementation.memory_mb), true),
    }
}

/// `stage`'s record conversation of `program` under misses `record`, off the command's thread
/// ([`Claimed`]), its calls awaited and claimed through `calls`.
fn recorded(
    stage: &Stage<'_>,
    reader: KeyedReader,
    calls: &Calls,
    program: &str,
    request: &Value,
    request_sha256: String,
) -> Walked {
    let mut store = Claimed {
        reader,
        calls,
        held: None,
        waited: Duration::ZERO,
        log: Vec::new(),
    };
    let conversed = converse(stage, Miss::Record, &mut store, None, program, request);
    store.release();
    Walked {
        request_sha256,
        conversed,
        log: std::mem::take(&mut store.log),
    }
}

/// What a conversation gave: where the answer came from, the stdout or the failure, and, where
/// the sequence ended in an answer the adapter exited 0 on, the names of its calls' records in
/// order.
pub(super) struct Conversed {
    source: AnswerSource,
    stdout: Result<Vec<u8>, Failure>,
    calls: Option<Vec<String>>,
}

/// A program's *walk*: its conversation under misses `stop`, which serves every call from its
/// record and makes none, so that it starts no backend and may run on a slot of the pool, beside
/// other walks and runs, ahead of its row. It writes nothing: what it did with the records is
/// kept ([`Entry`]) and done to them in the row's turn ([`Walked::apply`]).
pub(super) struct Walked {
    /// The digest of the request it was made for.
    pub(super) request_sha256: String,
    conversed: Conversed,
    log: Vec<Entry>,
}

impl Walked {
    /// Whether the walk's outcome is the row's under `miss`: always under `stop`, whose
    /// conversation the walk is; otherwise where no call lacked a record (module documentation,
    /// "The schedule"). A record conversation's always stands under `record`.
    pub(super) fn stands(&self, miss: Miss) -> bool {
        miss == Miss::Stop || self.conversed.source != AnswerSource::Unrecorded
    }

    /// Do to `records` what the walk did, in the order it did it, as the conversation on the
    /// command's thread does it.
    fn apply(&self, records: &mut Records, implementation: &str, program: &str) {
        for entry in &self.log {
            match entry {
                Entry::Read { name, .. } => records.read_by(implementation, name),
                Entry::Unrecorded { call, key } => {
                    records.unrecorded(implementation, program, *call, key);
                }
                Entry::Made { .. } => {
                    unreachable!("a walk makes no call; a record conversation is attributed")
                }
            }
        }
    }

    /// Do to `records`, in the row's turn, what the conversation `--jobs 1` makes in that turn
    /// does to them, given what this walk or record conversation did (module documentation,
    /// "The schedule"), and give the row's answer source. A call whose record an earlier row
    /// was given (`attributed`) is served at N one: nothing is listed. Any other call whose
    /// record this compare wrote, whoever made it, the row's turn at N one finds without a
    /// record: the row makes it, and its record is listed as the row's (`written`), now taken
    /// as the row's. A call the row made whose record was not written lists why (`unwritten`),
    /// and the next row makes it again, as at N one. A call whose record was there before the
    /// compare is served. Each read is a read.
    fn attribute(
        &self,
        records: &mut Records,
        calls: &Calls,
        implementation: &str,
        program: &str,
    ) -> AnswerSource {
        let reader = records.keyed_reader(implementation);
        let mut source = AnswerSource::Calls;
        let mut state = calls.state();
        for entry in &self.log {
            match entry {
                Entry::Read { name, found } => {
                    records.read_by(implementation, name);
                    if *found
                        && let Some(path) = reader.path(name)
                        && state.written.contains(&path)
                        && state.attributed.insert(path)
                    {
                        records.wrote(implementation, program, name, Ok(()));
                        source = AnswerSource::Filled;
                    }
                }
                Entry::Unrecorded { call, key } => {
                    records.unrecorded(implementation, program, *call, key);
                }
                Entry::Made { name, written } => {
                    let path = reader.path(name);
                    if path
                        .as_ref()
                        .is_some_and(|path| state.attributed.contains(path))
                    {
                        continue;
                    }
                    source = AnswerSource::Filled;
                    match written {
                        Some(Ok(true)) => {
                            state.attributed.extend(path);
                            records.wrote(implementation, program, name, Ok(()));
                        }
                        Some(Err(error)) => {
                            records.wrote(implementation, program, name, Err(error.clone()));
                        }
                        Some(Ok(false)) | None => {}
                    }
                }
            }
        }
        source
    }
}

/// A walk ([`Walked`]) to make on a slot of the pool: what it needs, owned.
pub(super) struct Walk {
    implementation: ImplementationSection,
    identity: String,
    root: PathBuf,
    limit: Duration,
    servers: Arc<Servers>,
    reader: KeyedReader,
    program: String,
    request: Value,
    request_sha256: String,
    /// Whether the row's conversation is made under `record` with records written: a walk with
    /// a call that had no record is then followed by [`Self::record`] on the pool.
    records: bool,
}

impl Walk {
    /// The walk of `stage`'s leg of `program`, whose request is `request` (its digest
    /// `request_sha256`), reading the records `records` holds.
    pub(super) fn of(
        stage: &Stage<'_>,
        records: &Records,
        program: &str,
        request: &Value,
        request_sha256: &str,
    ) -> Self {
        Self {
            implementation: stage.implementation.clone(),
            identity: stage.identity.to_owned(),
            root: stage.root.to_path_buf(),
            limit: stage.limit,
            servers: Arc::clone(stage.servers),
            reader: records.keyed_reader(&stage.implementation.name),
            program: program.to_owned(),
            request: request.clone(),
            request_sha256: request_sha256.to_owned(),
            records: stage.miss == Miss::Record && records.writes(),
        }
    }

    /// The digest of the request the walk is made for.
    pub(super) fn request_sha256(&self) -> &str {
        &self.request_sha256
    }

    /// Whether a walk with a call that had no record is followed by the row's record
    /// conversation on the pool ([`Self::record`]).
    pub(super) const fn records(&self) -> bool {
        self.records
    }

    /// The peak the row's record conversation is admitted at, and whether it is sole
    /// ([`record_peak`]).
    pub(super) fn record_peak(&self) -> (u64, bool) {
        record_peak(&self.implementation)
    }

    fn stage(&self, miss: Miss) -> Stage<'_> {
        Stage {
            implementation: &self.implementation,
            identity: &self.identity,
            root: &self.root,
            limit: self.limit,
            miss,
            servers: &self.servers,
        }
    }

    pub(super) fn walk(&self) -> Walked {
        walked(
            &self.stage(Miss::Stop),
            self.reader.clone(),
            &self.program,
            &self.request,
            self.request_sha256.clone(),
        )
    }

    /// The row's record conversation, off the command's thread ([`recorded`]).
    pub(super) fn record(&self, calls: &Calls) -> Walked {
        recorded(
            &self.stage(Miss::Record),
            self.reader.clone(),
            calls,
            &self.program,
            &self.request,
            self.request_sha256.clone(),
        )
    }
}

/// `stage`'s walk of `program` ([`Walked`]), its misses `stop` whatever `stage.miss` says.
fn walked(
    stage: &Stage<'_>,
    reader: KeyedReader,
    program: &str,
    request: &Value,
    request_sha256: String,
) -> Walked {
    let mut store = Logged {
        reader,
        log: Vec::new(),
    };
    let conversed = converse(stage, Miss::Stop, &mut store, None, program, request);
    Walked {
        request_sha256,
        conversed,
        log: store.log,
    }
}

/// The answer of `stage` to `request` (whose canonical bytes' digest is `request_sha256`),
/// `program`'s, and where it came from (module documentation), with the answer note [`settle`]
/// reads once the row has read the answer. The stdout is an answer document for
/// [`read_answer`], or the failure.
///
/// `walked` is the program's walk made ahead of its row, where one was ([`Runs::walked`]). Its
/// outcome is taken where it stands ([`Walked::stands`]), and what it did with the records done
/// to them now; else, under misses `stop`, the walk is made now, and otherwise the conversation
/// is made now under `stage.miss`. A conversation that may make a call live (misses `record` or
/// `live`) is admitted as a run of `runs` is (its leg's `memory_mb` beside the runs in flight,
/// `--jobs` and `--memory-reserve`) before the adapter starts, so the wait is not charged to its
/// clock.
pub(super) fn answer(
    stage: &Stage<'_>,
    records: &mut Records,
    runs: &Runs,
    program: &str,
    request: &Value,
    request_sha256: &str,
    walked: Option<Walked>,
) -> (AnswerSource, Result<Vec<u8>, Failure>, Option<Note>) {
    let name = stage.implementation.name.as_str();
    if stage.miss == Miss::Record && runs.ahead() && records.writes() {
        // The record pass at N above one (module documentation, "The schedule"): the walk that
        // stood or the record conversation made on the pool, else the record conversation made
        // now (admitted as on the pool), attributed in this row's turn.
        let walked = walked
            .filter(|walked| walked.request_sha256 == request_sha256 && walked.stands(Miss::Record))
            .unwrap_or_else(|| {
                let (peak_kib, sole) = record_peak(stage.implementation);
                let _permit = runs.permit_of(peak_kib, sole);
                recorded(
                    stage,
                    records.keyed_reader(name),
                    runs.calls(),
                    program,
                    request,
                    request_sha256.to_owned(),
                )
            });
        let source = walked.attribute(records, runs.calls(), name, program);
        let Conversed { stdout, calls, .. } = walked.conversed;
        return noted(
            stage,
            records,
            program,
            request_sha256,
            source,
            stdout,
            calls,
        );
    }
    let walked = walked
        .filter(|walked| walked.request_sha256 == request_sha256)
        .or_else(|| {
            (stage.miss == Miss::Stop).then(|| {
                self::walked(
                    stage,
                    records.keyed_reader(name),
                    program,
                    request,
                    request_sha256.to_owned(),
                )
            })
        });
    let Conversed {
        source,
        stdout,
        calls,
    } = match walked {
        Some(walked) if walked.stands(stage.miss) => {
            walked.apply(records, name, program);
            walked.conversed
        }
        _ => converse(stage, stage.miss, records, Some(runs), program, request),
    };
    noted(
        stage,
        records,
        program,
        request_sha256,
        source,
        stdout,
        calls,
    )
}

/// [`answer`]'s answer once its conversation is the row's: where the sequence answered, its
/// records decided for stale and its answer note read.
fn noted(
    stage: &Stage<'_>,
    records: &mut Records,
    program: &str,
    request_sha256: &str,
    source: AnswerSource,
    stdout: Result<Vec<u8>, Failure>,
    calls: Option<Vec<String>>,
) -> (AnswerSource, Result<Vec<u8>, Failure>, Option<Note>) {
    let name = stage.implementation.name.as_str();
    let Some(calls) = calls else {
        return (source, stdout, None);
    };
    // The sequence answered: this program's records are decided for stale.
    records.asked(name, program, request_sha256);
    // Read in the row's turn, never by a walk: an earlier program whose request is this one may
    // have written the note since.
    let key = CallKey::answer(stage.identity, request_sha256, &calls);
    let recorded = records.read_keyed(name, &key);
    (source, stdout, Some(Note { key, recorded }))
}

/// The conversation of `stage`'s adapter on `program`'s `request` under `miss`, reading and
/// writing the call records through `store`; where `miss` lets a call be made live, admitted by
/// `runs` first ([`answer`]).
///
/// Where the leg declares `serve`, the conversation is a row of one of its servers
/// (`super::serve`). A row the server gave no answer to ([`SERVE_LOST`]: it ended, broke the
/// framing, or marked the row `oneshot`) is conversed again with a run of `command`, as if the
/// server's had not been: what the store kept of it is rewound ([`CallStore::rewind`]), and the
/// run is given each call's reply from the record or by making it, as the conversation that
/// follows another row's at N one is. A call the lost row made and recorded is then served from
/// its record, so the row's source is `fill` still where the lost row filled it.
fn converse(
    stage: &Stage<'_>,
    miss: Miss,
    store: &mut impl CallStore,
    runs: Option<&Runs>,
    program: &str,
    request: &Value,
) -> Conversed {
    let Some(serve) = stage.implementation.serve.as_deref() else {
        return conversed(stage, miss, store, runs, program, request, None);
    };
    let mark = store.mark();
    let served = conversed(
        stage,
        miss,
        store,
        runs,
        program,
        request,
        Some((&**stage.servers, serve)),
    );
    if !matches!(&served.stdout, Err(failure) if failure.kind == SERVE_LOST) {
        return served;
    }
    store.rewind(mark);
    let mut run = conversed(stage, miss, store, runs, program, request, None);
    if served.source == AnswerSource::Filled && run.source == AnswerSource::Calls {
        run.source = AnswerSource::Filled;
    }
    run
}

/// [`converse`]'s conversation, a row of a server of `serve` where given and the leg has one
/// ([`Conversation::served`]), else a run of the leg's `command`.
fn conversed(
    stage: &Stage<'_>,
    miss: Miss,
    store: &mut impl CallStore,
    runs: Option<&Runs>,
    program: &str,
    request: &Value,
    serve: Option<(&Servers, &[String])>,
) -> Conversed {
    let name = stage.implementation.name.as_str();
    let mut request = request.clone();
    request["calls"] = json!({"protocol": CALLS_PROTOCOL, "misses": miss.as_str()});
    let mut line = canonical_json(&request).into_bytes();
    line.push(b'\n');
    let failed = |source, failure| Conversed {
        source,
        stdout: Err(failure),
        calls: None,
    };
    let _permit = match miss {
        Miss::Stop => None,
        Miss::Record | Miss::Live => {
            runs.and_then(|runs| runs.permit(stage.implementation.memory_mb))
        }
    };
    let served = serve.and_then(|(servers, serve)| {
        Conversation::served(servers, serve, stage.root, &line, stage.limit)
    });
    let mut conversation = match served.map_or_else(
        || {
            Conversation::start(
                &stage.implementation.command,
                stage.root,
                &line,
                stage.limit,
            )
        },
        Ok,
    ) {
        Ok(conversation) => conversation,
        Err(failure) => return failed(AnswerSource::Calls, failure),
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
                return failed(source, failure);
            }
        };
        let session_sha256 = digest(&session);
        let state = sessions.entry(session_sha256.clone()).or_default();
        let key = CallKey::call(stage.identity, &session_sha256, &state.earlier, &sent);
        let place = state.earlier.len();
        let read = store.read(name, &key);
        conversation.pause(store.waited());
        let reply = if let Some(raw) = read {
            conversation.reply(&json!({"raw": raw}));
            raw
        } else if miss == Miss::Stop {
            conversation.halt(&json!({"unrecorded": true}));
            let record = store.unrecorded(name, program, calls.len(), &key);
            return failed(
                AnswerSource::Unrecorded,
                Failure::new(
                    UNRECORDED,
                    format!(
                        "call {} has no record ({record}): compare runs no reference; `compare \
                         --fill` makes the call and writes its record",
                        calls.len()
                    ),
                ),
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
                        store.release();
                        conversation.stop();
                        return failed(source, failure);
                    }
                };
                let known = digest(canonical_json(&state.replies[replay]).as_bytes());
                let again = digest(canonical_json(&replayed).as_bytes());
                if known == again {
                    conversation.reply(&json!({"continue": true}));
                    continue;
                }
                store.release();
                conversation.halt(&json!({"stop": REPLAY_DIVERGED}));
                return failed(
                    source,
                    Failure::new(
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
                    ),
                );
            }
            state.live = place + 1;
            match conversation
                .awaited()
                .and_then(|line| read_raw(line.as_deref()))
            {
                Ok(raw) => {
                    if miss == Miss::Record {
                        store.write(name, program, &key, &raw);
                        source = AnswerSource::Filled;
                    } else {
                        // A candidate's call: made, and kept nowhere.
                        source = AnswerSource::Live;
                    }
                    raw
                }
                Err(failure) => {
                    store.release();
                    conversation.stop();
                    return failed(source, failure);
                }
            }
        };
        state.earlier.push(digest(&sent));
        state.replies.push(reply);
        state.places.push(calls.len());
        calls.push(key.name);
    };
    let stdout = conversation.finish(first);
    let calls = stdout.is_ok().then_some(calls);
    Conversed {
        source,
        stdout,
        calls,
    }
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
