//! An implementation's run: its failure, its answer read by the protocol, its identity.

use super::*;

/// A failure of an implementation's run: no answer to compare.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Failure {
    /// `spawn` (the command cannot be started), `exit` (it exited other than with status 0, or
    /// was killed by a signal), `malformed` (its stdout is no answer the protocol reads),
    /// `unavailable` (its answer says that it is not set up on this host, [`Protocol::V4`]; the
    /// detail is its `reason`), `exhausted` (its answer says that the run spent a deterministic
    /// budget of its own before it ended, [`Protocol::V5`]; the detail is its `reason`), or
    /// `timeout` (the clock cancelled it).
    pub kind: &'static str,
    pub detail: String,
    /// The exit status, when it exited with one.
    pub exit_code: Option<i32>,
    /// The signal that ended it, when one did: the crash's value under a snapshot of an
    /// `accepts` projection ([`crate::snapshot::crashed`]); no member of the row's `failure`.
    pub signal: Option<i32>,
    /// The end of its stderr, when it wrote some.
    pub stderr: Option<String>,
}

impl Failure {
    pub(crate) fn new(kind: &'static str, detail: impl Into<String>) -> Self {
        Self {
            kind,
            detail: detail.into(),
            exit_code: None,
            signal: None,
            stderr: None,
        }
    }

    /// The failure's member of its row.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "kind": self.kind,
            "detail": self.detail,
            "exit_code": self.exit_code,
            "stderr": self.stderr,
        })
    }

    /// The status of an implementation with a required view whose run failed so: the clock's
    /// cancellation and a spent budget of the implementation's own ([`EXHAUSTED`]) are no answer
    /// ([`EXIT_UNANSWERED`]: another clock or budget may answer), any other failure leaves the
    /// question unasked ([`EXIT_UNASKED`]: fix the implementation or its declaration).
    #[must_use]
    pub fn status(&self) -> u8 {
        if self.kind == "timeout" || self.kind == EXHAUSTED {
            EXIT_UNANSWERED
        } else {
            EXIT_UNASKED
        }
    }
}

/// An implementation's answer for one program, read ([`read_answer`]).
#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    /// It ended, so: its word and its end's cells.
    Ended { end: EndWord, cells: Value },
    /// It could not apply the program as given, for this reason.
    CouldNotApply { reason: String },
}

/// Read an answer document ([`PROTOCOL`]): a JSON object of `end`, `cells` (for `stopped` and
/// `final`) and `reason` (for `could-not-apply`, a nonempty string), and no other key.
///
/// # Errors
///
/// Why the bytes are no answer.
pub fn read_answer(bytes: &[u8]) -> Result<Answer, String> {
    let document: Value = serde_json::from_slice(bytes)
        .map_err(|error| format!("stdout is not one JSON document: {error}"))?;
    let Value::Object(object) = document else {
        return Err("the answer is not a JSON object".to_owned());
    };
    if let Some(key) = object
        .keys()
        .find(|key| !matches!(key.as_str(), "end" | "cells" | "reason"))
    {
        return Err(format!(
            "the answer has the key `{key}`; an answer holds `end`, `cells` and `reason` only \
             ({PROTOCOL})"
        ));
    }
    let end = object
        .get("end")
        .and_then(Value::as_str)
        .ok_or("the answer has no `end` string (`stopped`, `final` or `could-not-apply`)")?;
    let word = match end {
        "stopped" => EndWord::Stopped,
        "final" => EndWord::Final,
        "could-not-apply" => {
            if object.contains_key("cells") {
                return Err("a `could-not-apply` answer states no `cells`".to_owned());
            }
            let reason = object
                .get("reason")
                .and_then(Value::as_str)
                .filter(|reason| !reason.trim().is_empty())
                .ok_or("a `could-not-apply` answer gives its `reason`, a nonempty string")?;
            return Ok(Answer::CouldNotApply {
                reason: reason.to_owned(),
            });
        }
        other => {
            return Err(format!(
                "`end` is `{other}`, not `stopped`, `final` or `could-not-apply`"
            ));
        }
    };
    if object.contains_key("reason") {
        return Err(format!("a `{end}` answer gives no `reason`"));
    }
    match object.get("cells") {
        Some(cells @ Value::Object(_)) => Ok(Answer::Ended {
            end: word,
            cells: cells.clone(),
        }),
        Some(_) => Err("`cells` is not a JSON object".to_owned()),
        None => Err(format!("a `{end}` answer states its end's `cells`")),
    }
}

/// How an answer of either protocol says the run ended.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StatedEnd {
    /// `stopped` or `final`.
    Ended(EndWord),
    /// `horizon` ([`Protocol::V2`]): it stated the positions asked and has not ended.
    Horizon,
    /// `could-not-apply`, with its reason.
    CouldNotApply(String),
    /// `rejected` ([`Protocol::V3`]): the implementation rejects the program. `message` is its
    /// own text, reported and never compared; `refused` the definition's declared refused end
    /// it names (`{end, reason}`, as written), compared with the definition's where both state
    /// a part ([`Vocabulary::judge_refusal`]).
    Rejected {
        message: Option<String>,
        refused: Option<Value>,
    },
}

/// An answer of either protocol, read ([`read_answer`], [`read_answer_2`]).
#[derive(Clone, Debug, PartialEq)]
pub struct Stated {
    pub end: StatedEnd,
    /// Its end's cells, where it states them.
    pub cells: Option<Value>,
    /// Its `observations` ([`Protocol::V2`]), where the request asked for them.
    pub observations: Option<Value>,
    /// Its `metrics` ([`Protocol::V3`]), where it states them: each a count of its run
    /// ([`crate::metric`]).
    pub metrics: Option<Map<String, Value>>,
}

impl From<Answer> for Stated {
    fn from(answer: Answer) -> Self {
        match answer {
            Answer::Ended { end, cells } => Self {
                end: StatedEnd::Ended(end),
                cells: Some(cells),
                observations: None,
                metrics: None,
            },
            Answer::CouldNotApply { reason } => Self {
                end: StatedEnd::CouldNotApply(reason),
                cells: None,
                observations: None,
                metrics: None,
            },
        }
    }
}

impl Stated {
    /// The answer's `end`, as the protocol writes it.
    #[must_use]
    pub const fn word(&self) -> &'static str {
        match &self.end {
            StatedEnd::Ended(end) => end.as_str(),
            StatedEnd::Horizon => "horizon",
            StatedEnd::CouldNotApply(_) => "could-not-apply",
            StatedEnd::Rejected { .. } => "rejected",
        }
    }

    /// The answer's member of its row: `{end, reason}` (its cells and its observations are
    /// compared, not shown), and its `metrics` where it states them (reported).
    pub(super) fn value(&self) -> Value {
        let mut value = match &self.end {
            StatedEnd::CouldNotApply(reason) => json!({"end": self.word(), "reason": reason}),
            StatedEnd::Rejected { message, refused } => {
                json!({"end": self.word(), "reason": null, "message": message, "refused": refused})
            }
            _ => json!({"end": self.word(), "reason": null}),
        };
        if let Some(metrics) = &self.metrics {
            value["metrics"] = Value::Object(metrics.clone());
        }
        value
    }
}

/// What a request asked that decides which members its answer holds ([`read_answer_2`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Asked {
    /// The request has `observe`.
    pub observe: bool,
    /// The implementation declares an end view, which compares its end's `cells`.
    pub end_view: bool,
}

/// Read an answer document of [`Protocol::V2`]: a JSON object of `end`, `cells`, `reason` and
/// `observations`, and no other key. `end` is `stopped`, `final`, `horizon` (only to a request
/// with `observe`, and with no `cells`: it has no end) or `could-not-apply` (with a `reason`, a
/// nonempty string, and neither `cells` nor `observations`). A `stopped` or `final` answer
/// states its end's `cells` where the implementation declares an end view, and may state them
/// otherwise. `observations`, an object, is there exactly when the request has `observe` and
/// the answer is not `could-not-apply`: an answer that leaves a requested trace out is no answer
/// to the request, and one that states a trace nobody asked for is of another request.
///
/// # Errors
///
/// Why the bytes are no answer.
pub fn read_answer_2(bytes: &[u8], asked: Asked) -> Result<Stated, String> {
    read_answer_of(Protocol::V2, bytes, asked).map(AnswerRead::stated)
}

/// Read an answer document of [`Protocol::V3`]: one of [`Protocol::V2`] ([`read_answer_2`]), or
/// `end: "rejected"`, with an optional `message` (a string) and an optional `refused` (an
/// object of `end`, a nonempty string, and optionally `reason`), no `cells` and no `reason`, and
/// `observations` exactly as a `stopped` or `final` answer has them. `message` and `refused`
/// belong to a `rejected` answer only. Any answer but `could-not-apply` may also state `metrics`,
/// an object of metric names to counts of its run ([`crate::metric::read_metrics`]).
///
/// # Errors
///
/// Why the bytes are no answer.
pub fn read_answer_3(bytes: &[u8], asked: Asked) -> Result<Stated, String> {
    read_answer_of(Protocol::V3, bytes, asked).map(AnswerRead::stated)
}

/// The failure kind of an answer of [`Protocol::V4`] that says the implementation is not set up
/// on the host ([`read_answer_4`]).
pub const UNAVAILABLE: &str = "unavailable";

/// Read an answer document of [`Protocol::V4`]: one of [`Protocol::V3`] ([`read_answer_3`]), or
/// `end: "unavailable"` with a `reason` (a nonempty string) and no other key: the implementation
/// is not set up on the host it ran on (a toolchain or an input it needs is missing there).
///
/// # Errors
///
/// The failure of the run where the answer is none to compare: `unavailable`, its detail the
/// answer's `reason`, which says nothing of the program, so it is no verdict and, like every
/// failure, never cached; `malformed`, with why the bytes are no answer.
pub fn read_answer_4(bytes: &[u8], asked: Asked) -> Result<Stated, Failure> {
    match read_answer_of(Protocol::V4, bytes, asked) {
        Ok(AnswerRead::Answer(stated)) => Ok(stated),
        Ok(AnswerRead::Unavailable(reason)) => Err(Failure::new(UNAVAILABLE, reason)),
        Ok(AnswerRead::Exhausted(_)) => {
            unreachable!("only a protocol with exhaustion reads `exhausted`")
        }
        Err(detail) => Err(Failure::new("malformed", detail)),
    }
}

/// The failure kind of an answer of [`Protocol::V5`] that says the run spent a deterministic
/// budget of the implementation's own before it ended ([`read_answer_5`]).
pub const EXHAUSTED: &str = "exhausted";

/// Read an answer document of [`Protocol::V5`]: one of [`Protocol::V4`] ([`read_answer_4`]), or
/// `end: "exhausted"` with a `reason` (a nonempty string) and no other key: the run spent a
/// budget of the implementation's own (fuel, steps) before it ended, so it has no answer within
/// that budget. That is neither a disagreement with the definition nor a fact of the host: the
/// budget is the implementation's, fixed by its command and its build, so the answer is a
/// function of the request and the build, as every answer is.
///
/// # Errors
///
/// The failure of the run where the answer is none to compare: `unavailable` as
/// [`read_answer_4`]; `exhausted`, its detail the answer's `reason`, which gives no verdict on
/// any view (status [`EXIT_UNANSWERED`] for a required one) and, unlike every other failure, is
/// cached under its key as the answer it is; `malformed`, with why the bytes are no answer.
pub fn read_answer_5(bytes: &[u8], asked: Asked) -> Result<Stated, Failure> {
    match read_answer_of(Protocol::V5, bytes, asked) {
        Ok(AnswerRead::Answer(stated)) => Ok(stated),
        Ok(AnswerRead::Unavailable(reason)) => Err(Failure::new(UNAVAILABLE, reason)),
        Ok(AnswerRead::Exhausted(reason)) => Err(Failure::new(EXHAUSTED, reason)),
        Err(detail) => Err(Failure::new("malformed", detail)),
    }
}

/// An answer document as [`read_answer_of`] reads it: an answer about the program, the
/// implementation's word that it is not set up on the host ([`Protocol::V4`]), which is none, or
/// its word that the run spent its own budget ([`Protocol::V5`]), which is no answer within it.
enum AnswerRead {
    Answer(Stated),
    Unavailable(String),
    Exhausted(String),
}

impl AnswerRead {
    /// The answer of a protocol without unavailability, which reads none.
    fn stated(self) -> Stated {
        match self {
            Self::Answer(stated) => stated,
            Self::Unavailable(_) | Self::Exhausted(_) => {
                unreachable!("only a protocol with unavailability reads `unavailable`")
            }
        }
    }
}

/// Read an answer of `protocol`, [`Protocol::V2`] or a later one ([`read_answer_2`],
/// [`read_answer_3`], [`read_answer_4`], [`read_answer_5`]).
fn read_answer_of(protocol: Protocol, bytes: &[u8], asked: Asked) -> Result<AnswerRead, String> {
    let rejections = protocol.has_rejections();
    let metrics = protocol.has_metrics();
    let unavailability = protocol.has_unavailability();
    let exhaustion = protocol.has_exhaustion();
    let protocol = protocol.as_str();
    let document: Value = serde_json::from_slice(bytes)
        .map_err(|error| format!("stdout is not one JSON document: {error}"))?;
    let Value::Object(mut object) = document else {
        return Err("the answer is not a JSON object".to_owned());
    };
    if let Some(key) = object.keys().find(|key| {
        !matches!(key.as_str(), "end" | "cells" | "reason" | "observations")
            && !(rejections && matches!(key.as_str(), "message" | "refused"))
            && !(metrics && key.as_str() == "metrics")
    }) {
        return Err(if rejections {
            format!(
                "the answer has the key `{key}`; an answer holds `end`, `cells`, `reason`, \
                 `observations`, `message`, `refused` and `metrics` only ({protocol})"
            )
        } else {
            format!(
                "the answer has the key `{key}`; an answer holds `end`, `cells`, `reason` and \
                 `observations` only ({protocol})"
            )
        });
    }
    let words = if exhaustion {
        "`stopped`, `final`, `horizon`, `rejected`, `could-not-apply`, `unavailable` or \
         `exhausted`"
    } else if unavailability {
        "`stopped`, `final`, `horizon`, `rejected`, `could-not-apply` or `unavailable`"
    } else if rejections {
        "`stopped`, `final`, `horizon`, `rejected` or `could-not-apply`"
    } else {
        "`stopped`, `final`, `horizon` or `could-not-apply`"
    };
    let end = object
        .get("end")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("the answer has no `end` string ({words})"))?;
    if end != "rejected" {
        let article = if matches!(end, "unavailable" | "exhausted") {
            "an"
        } else {
            "a"
        };
        for key in ["message", "refused"] {
            if object.contains_key(key) {
                return Err(format!(
                    "{article} `{end}` answer states no `{key}`: only a `rejected` answer does"
                ));
            }
        }
    }
    let end = match end {
        "stopped" => StatedEnd::Ended(EndWord::Stopped),
        "final" => StatedEnd::Ended(EndWord::Final),
        "horizon" => StatedEnd::Horizon,
        "rejected" if rejections => {
            let message = match object.remove("message") {
                None => None,
                Some(Value::String(message)) => Some(message),
                Some(_) => return Err("`message` is not a string".to_owned()),
            };
            let refused = match object.remove("refused") {
                None => None,
                Some(Value::Object(refused)) => {
                    if let Some(key) = refused
                        .keys()
                        .find(|key| !matches!(key.as_str(), "end" | "reason"))
                    {
                        return Err(format!(
                            "`refused` has the key `{key}`; it holds `end` (a declared refused \
                             end's item) and `reason` only"
                        ));
                    }
                    if !refused
                        .get("end")
                        .and_then(Value::as_str)
                        .is_some_and(|end| !end.trim().is_empty())
                    {
                        return Err("`refused` names its `end`, a declared refused end's item, \
                                    as a nonempty string"
                            .to_owned());
                    }
                    Some(Value::Object(refused))
                }
                Some(_) => return Err("`refused` is not a JSON object".to_owned()),
            };
            StatedEnd::Rejected { message, refused }
        }
        "could-not-apply" => {
            for key in ["cells", "observations", "metrics"] {
                if object.contains_key(key) {
                    return Err(format!("a `could-not-apply` answer states no `{key}`"));
                }
            }
            let reason = object
                .get("reason")
                .and_then(Value::as_str)
                .filter(|reason| !reason.trim().is_empty())
                .ok_or("a `could-not-apply` answer gives its `reason`, a nonempty string")?;
            return Ok(AnswerRead::Answer(Stated {
                end: StatedEnd::CouldNotApply(reason.to_owned()),
                cells: None,
                observations: None,
                metrics: None,
            }));
        }
        // No answer about the program: it states nothing of a run, so nothing but its reason.
        "unavailable" if unavailability => {
            for key in ["cells", "observations", "metrics"] {
                if object.contains_key(key) {
                    return Err(format!("an `unavailable` answer states no `{key}`"));
                }
            }
            let reason = object
                .get("reason")
                .and_then(Value::as_str)
                .filter(|reason| !reason.trim().is_empty())
                .ok_or("an `unavailable` answer gives its `reason`, a nonempty string")?;
            return Ok(AnswerRead::Unavailable(reason.to_owned()));
        }
        // No answer within the implementation's own budget: nothing of a run but its reason.
        "exhausted" if exhaustion => {
            for key in ["cells", "observations", "metrics"] {
                if object.contains_key(key) {
                    return Err(format!("an `exhausted` answer states no `{key}`"));
                }
            }
            let reason = object
                .get("reason")
                .and_then(Value::as_str)
                .filter(|reason| !reason.trim().is_empty())
                .ok_or("an `exhausted` answer gives its `reason`, a nonempty string")?;
            return Ok(AnswerRead::Exhausted(reason.to_owned()));
        }
        other => {
            return Err(format!("`end` is `{other}`, not {words}"));
        }
    };
    let word = match &end {
        StatedEnd::Ended(end) => end.as_str(),
        StatedEnd::Rejected { .. } => "rejected",
        _ => "horizon",
    };
    if object.contains_key("reason") {
        return Err(format!("a `{word}` answer gives no `reason`"));
    }
    let cells = match (object.remove("cells"), &end) {
        (Some(_), StatedEnd::Horizon) => {
            return Err(
                "a `horizon` answer states no `cells`: the run has not ended, so it has no end"
                    .to_owned(),
            );
        }
        (Some(_), StatedEnd::Rejected { .. }) => {
            return Err(
                "a `rejected` answer states no `cells`: its rejection is what it observes"
                    .to_owned(),
            );
        }
        (Some(cells @ Value::Object(_)), _) => Some(cells),
        (Some(_), _) => return Err("`cells` is not a JSON object".to_owned()),
        (None, StatedEnd::Ended(_)) if asked.end_view => {
            return Err(format!("a `{word}` answer states its end's `cells`"));
        }
        (None, _) => None,
    };
    let observations = match (object.remove("observations"), asked.observe) {
        (Some(observations @ Value::Object(_)), true) => Some(observations),
        (Some(_), true) => return Err("`observations` is not a JSON object".to_owned()),
        (Some(_), false) => {
            return Err(
                "the answer states `observations`, and the request has no `observe`".to_owned(),
            );
        }
        (None, true) => {
            return Err(format!(
                "a `{word}` answer to a request with `observe` states its `observations`"
            ));
        }
        (None, false) => None,
    };
    if end == StatedEnd::Horizon && !asked.observe {
        return Err(
            "`end` is `horizon`, and the request has no `observe`: it asked for no positions"
                .to_owned(),
        );
    }
    let metrics = object
        .remove("metrics")
        .map(crate::metric::read_metrics)
        .transpose()?;
    Ok(AnswerRead::Answer(Stated {
        end,
        cells,
        observations,
        metrics,
    }))
}

/// Check that an answer's `observations` names the channels the request asked for: an object
/// whose `channels` is an array of objects, each with a `name`, the names being exactly the
/// request's, once each. What each channel holds is the front end's to read
/// ([`Vocabulary::judge_trace`]).
///
/// # Errors
///
/// Why it does not, naming the channel: a requested channel the answer leaves out is no answer
/// about that channel, so the answer is malformed, never a comparison of fewer channels.
pub fn stated_channels(observations: &Value, asked: &[AskedChannel]) -> Result<(), String> {
    let channels = observations["channels"]
        .as_array()
        .ok_or("`channels` is not an array")?;
    let mut names = Vec::new();
    for (index, channel) in channels.iter().enumerate() {
        let name = channel
            .as_object()
            .and_then(|channel| channel.get("name"))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("`channels[{index}]` is no object with a `name` string"))?;
        if !asked.iter().any(|asked| asked.name == name) {
            return Err(format!(
                "`channels[{index}]` is `{name}`, a channel the request did not ask for"
            ));
        }
        if names.contains(&name) {
            return Err(format!("`channels[{index}]`: `{name}` is stated twice"));
        }
        names.push(name);
    }
    match asked
        .iter()
        .find(|asked| !names.contains(&asked.name.as_str()))
    {
        Some(missing) => Err(format!(
            "no channel `{}`, which the request asked for",
            missing.name
        )),
        None => Ok(()),
    }
}

/// What a run of an implementation printed, once it exited with status 0.
pub(super) struct Ran {
    pub(super) stdout: Vec<u8>,
    pub(super) wall_ms: u64,
}

/// Run `command` (its first word resolved by [`executable`]) in `directory` with `request` on
/// its stdin, cancelled after `limit`: its stdout once it exited 0, else the failure. The answer
/// is complete when the process has closed its stdout and stderr, and kink then waits for it to
/// exit; the clock cancels it (and kills it) only when it has not closed them by `limit`, so the
/// clock never decides an answer, only that there is none.
pub(super) fn run_process(
    command: &[String],
    directory: &Path,
    request: Vec<u8>,
    limit: Duration,
) -> Result<Ran, Failure> {
    enum Stream {
        Out(std::io::Result<Vec<u8>>),
        Err(std::io::Result<Vec<u8>>),
    }
    let started = Instant::now();
    let (program, arguments) = command.split_first().expect("a command has a first word");
    let mut child = Command::new(executable(program, directory))
        .args(arguments)
        .current_dir(directory)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| Failure::new("spawn", format!("cannot start `{program}`: {error}")))?;
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let mut stdout = child.stdout.take().expect("stdout is piped");
    let mut stderr = child.stderr.take().expect("stderr is piped");
    // An implementation may answer without reading its request (or exit first): the write then
    // fails, which is no failure of the run.
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(&request);
    });
    let (sender, receiver) = mpsc::channel();
    let out = sender.clone();
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let read = stdout.read_to_end(&mut bytes).map(|_| bytes);
        let _ = out.send(Stream::Out(read));
    });
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let read = stderr.read_to_end(&mut bytes).map(|_| bytes);
        let _ = sender.send(Stream::Err(read));
    });
    let deadline = started + limit;
    let (mut out, mut err) = (None, None);
    while out.is_none() || err.is_none() {
        match receiver.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
            Ok(Stream::Out(read)) => out = Some(read),
            Ok(Stream::Err(read)) => err = Some(read),
            Err(_) => {
                // The readers are left to end with the pipes: a process the implementation
                // started may hold them open past its own end.
                let _ = child.kill();
                let _ = child.wait();
                return Err(Failure::new(
                    "timeout",
                    format!(
                        "the clock cancelled the run after {} ms (time_ms) before it closed its \
                         output: it has no answer on this host",
                        limit.as_millis()
                    ),
                ));
            }
        }
    }
    let status = child
        .wait()
        .map_err(|error| Failure::new("exit", format!("cannot wait for the run: {error}")))?;
    let _ = writer.join();
    let wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let stderr = match err {
        Some(Ok(bytes)) if !bytes.is_empty() => Some(quoted_end(&bytes)),
        _ => None,
    };
    let stdout = match out {
        Some(Ok(bytes)) => bytes,
        _ => {
            return Err(Failure {
                stderr,
                ..Failure::new("malformed", "its stdout cannot be read")
            });
        }
    };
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
    Ok(Ran { stdout, wall_ms })
}

/// The signal that ended a run, where the platform says.
fn signal(status: std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    {
        std::os::unix::process::ExitStatusExt::signal(&status)
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

/// The last [`STDERR_QUOTED`] bytes of `bytes`, as text.
fn quoted_end(bytes: &[u8]) -> String {
    let start = bytes.len().saturating_sub(STDERR_QUOTED);
    String::from_utf8_lossy(&bytes[start..]).into_owned()
}

/// The executable a command's first word names: a path with a `/` relative to `directory`, the
/// manifest's directory; a bare name as the system looks it up on `PATH`.
fn executable(word: &str, directory: &Path) -> PathBuf {
    if word.contains('/') {
        directory.join(word)
    } else {
        PathBuf::from(word)
    }
}

/// The digest of a request or a file, as documents name it.
pub(super) fn digest(bytes: &[u8]) -> String {
    sha256(bytes).to_string()
}

/// The digest of `implementation`'s `identity` under `root` ([`identity_digest`]), `None` where it
/// declares none; the error is the detail of compare's refusal (stage `implementation`, reason
/// `identity`).
pub(super) fn identity_of(
    root: &Path,
    implementation: &ImplementationSection,
) -> Result<Option<String>, String> {
    implementation
        .identity
        .as_ref()
        .map(|identity| {
            identity_digest(root, identity)
                .map_err(|detail| format!("implementation `{}`: {detail}", implementation.name))
        })
        .transpose()
}

/// What refuses `compare` of every implementation of `manifest` with the front end's
/// `vocabulary` and reads no more than the declarations' own files, so that a caller asks it
/// before any program runs (`admit --compare`, [`crate::candidates`]): a front end that cannot
/// compare an implementation ([`front_end_compares`], the first in the order written, as
/// `compare` names it), then an `identity` that cannot be read ([`identity_of`]), or a manifest
/// directory that is unavailable. The refusal's `(reason, detail)` is compare's; every other
/// check of a declaration is compare's run's own. `None`: none of these refuses it.
pub(crate) fn declared_refusal(
    manifest: &FlowManifest,
    vocabulary: Option<&dyn Vocabulary>,
) -> Option<(&'static str, String)> {
    if let Some(refusal) = manifest
        .implementations
        .iter()
        .find_map(|implementation| front_end_compares(manifest, implementation, vocabulary).err())
    {
        return Some((refusal.reason, refusal.detail));
    }
    let Ok(root) = std::fs::canonicalize(&manifest.directory) else {
        return Some((
            "manifest-directory",
            "the manifest's directory is unavailable".to_owned(),
        ));
    };
    manifest
        .implementations
        .iter()
        .find_map(|implementation| identity_of(&root, implementation).err())
        .map(|detail| ("identity", detail))
}

/// The digest of an implementation's `identity`, its files relative to `root`: for `{ file }` the
/// digest of the file's bytes; for `{ files }` the digest of the canonical JSON array of the
/// files' digests, in the order written, so the build is renamed by a change of any file or of
/// their order, and never by a file's name.
///
/// # Errors
///
/// Why a file cannot be read, naming it as the key does.
fn identity_digest(root: &Path, identity: &IdentitySection) -> Result<String, String> {
    let read = |key: &str, file: &str| {
        std::fs::read(root.join(file))
            .map(|bytes| digest(&bytes))
            .map_err(|error| format!("{key} `{file}` cannot be read: {error}"))
    };
    match identity {
        IdentitySection::File(file) => read("identity.file", file),
        IdentitySection::Files(files) => {
            let digests = files
                .iter()
                .enumerate()
                .map(|(index, file)| read(&format!("identity.files[{index}]"), file))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(digest(canonical_json(&json!(digests)).as_bytes()))
        }
    }
}
