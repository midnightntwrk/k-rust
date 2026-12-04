//! An implementation's run: its failure, its answer read by the protocol, its identity.

use super::*;

/// A failure of an implementation's run: no answer to compare.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Failure {
    /// `spawn` (the command cannot be started), `exit` (it exited other than with status 0, or
    /// was killed by a signal), `malformed` (its stdout is no answer the protocol reads),
    /// `unavailable` (its answer says that it is not set up on this host; the
    /// detail is its `reason`), `exhausted` (its answer says that the run spent a deterministic
    /// budget of its own before it ended; the detail is its `reason`), or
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
        // A call with no record (`super::staged`) is no answer yet: a fill gives one.
        if self.kind == "timeout" || self.kind == EXHAUSTED || self.kind == super::UNRECORDED {
            EXIT_UNANSWERED
        } else {
            EXIT_UNASKED
        }
    }
}

/// How an answer says the run ended.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StatedEnd {
    /// `stopped` or `final`.
    Ended(EndWord),
    /// `horizon`: it stated the positions asked and has not ended.
    Horizon,
    /// `could-not-apply`, with its reason.
    CouldNotApply(String),
    /// `rejected`: the implementation rejects the program. `message` is its
    /// own text, reported and never compared; `refused` the definition's declared refused end
    /// it names (`{end, reason}`, as written), compared with the definition's where both state
    /// a part ([`Vocabulary::judge_refusal`]).
    Rejected {
        message: Option<String>,
        refused: Option<Value>,
    },
}

/// An answer, read ([`read_answer`]).
#[derive(Clone, Debug, PartialEq)]
pub struct Stated {
    pub end: StatedEnd,
    /// Its end's cells, where it states them.
    pub cells: Option<Value>,
    /// Its `observations`, where the request asked for them.
    pub observations: Option<Value>,
    /// Its `metrics`, where it states them: each a count of its run
    /// ([`crate::metric`]).
    pub metrics: Option<Map<String, Value>>,
    /// Its `readings` ([`read_readings`]): the ids of the readings its run took, each once,
    /// sorted; empty where it took none. No comparison reads them, and neither does the row's
    /// `answer` ([`Self::value`]) nor a snapshot: the answer is the same value whatever its run
    /// says it rested on. A difference of two subjects whose lists differ carries both
    /// ([`with_readings`]).
    pub readings: BTreeSet<String>,
    /// Its `picks` ([`read_picks`]): the registry rows at which its run picked a value of its own
    /// where the definition names none, each with the reading it picked, each once, sorted; empty
    /// where it states none. Like `readings`, no comparison reads them, nor the row's `answer`
    /// nor a snapshot; a view row annotates them where the definition gives the program no value
    /// or the answer differs from it ([`with_registry`]).
    pub picks: BTreeSet<Pick>,
    /// Its `assumes` ([`read_assumes`]): the names of the hypotheses its adapter adopted to make
    /// the run possible, each once, sorted; empty where it states none. Evidence of what the
    /// answer rests on, like `readings`: no comparison reads them, nor the row's `answer` nor a
    /// snapshot. The document's row states them beside its `answer` ([`with_answer`]), and the
    /// lock's verdict rows record them ([`super::verdict_rows`]).
    pub assumes: BTreeSet<String>,
    /// Its `class` ([`read_class`]): the one word a `could-not-apply` answer's adapter states for
    /// what kind of could-not-apply it is; `None` where it states none, and in every answer of
    /// another end. Evidence, like `assumes`: no comparison reads it, nor the row's `answer` nor a
    /// snapshot. The document's row states it beside its `answer` ([`with_answer`]), and the
    /// lock's verdict rows record it ([`super::verdict_rows`]).
    pub class: Option<String>,
}

/// One entry of an answer's `picks` ([`read_picks`]): at the registry row `row`, where the
/// definition names no value, the implementation's run took its own reading `pick`.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Pick {
    pub row: String,
    pub pick: String,
}

impl Pick {
    /// The pick as a view row's `registry` lists it: `{row, pick}`.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({"row": self.row, "pick": self.pick})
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

/// What a request asked that decides which members its answer holds ([`read_answer`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Asked {
    /// The request has `observe`.
    pub observe: bool,
    /// The implementation declares an end view, which compares its end's `cells`.
    pub end_view: bool,
}

/// The failure kind of an answer that says the implementation is not set up on the host
/// ([`read_answer`]).
pub const UNAVAILABLE: &str = "unavailable";

/// The failure kind of an answer that says the run spent a deterministic budget of the
/// implementation's own before it ended ([`read_answer`]).
pub const EXHAUSTED: &str = "exhausted";

/// Read an answer document ([`crate::compare::PROTOCOL`]): a JSON object of `end`, `readings`,
/// `picks`, `assumes`, `class`, `cells`, `reason`, `observations`, `message`, `refused` and
/// `metrics`, and no other key. `readings` is required in every answer, whatever its `end`
/// ([`read_readings`]); `picks` and `assumes` are optional in every answer, their absence none
/// ([`read_picks`], [`read_assumes`]); `class` is optional in a `could-not-apply` answer, its
/// absence none, and belongs to no other ([`read_class`]). `end` is:
/// - `stopped` or `final`: the answer states its end's `cells` where the implementation declares
///   an end view, and may state them otherwise;
/// - `horizon`: only to a request with `observe`, with no `cells`: it has no end;
/// - `rejected`: the implementation rejects the program, with an optional `message` (a string)
///   and an optional `refused` (an object of `end`, a nonempty string, and optionally `reason`),
///   no `cells` and no `reason`; `message` and `refused` belong to a `rejected` answer only;
/// - `could-not-apply`, with a `reason` (a nonempty string), optionally a `class` (one word,
///   [`read_class`]), and neither `cells` nor `observations`;
/// - `unavailable`, with a `reason` and no other key: the implementation is not set up on the
///   host it ran on (a toolchain or an input it needs is missing there);
/// - `exhausted`, with a `reason` and no other key: the run spent a budget of the
///   implementation's own (fuel, steps) before it ended. The budget is the implementation's,
///   fixed by its command and its build, so the answer is a function of the request and the
///   build, as every answer is.
///
/// `observations`, an object, is there exactly when the request has `observe` and the answer
/// ends or rejects: an answer that leaves a requested trace out is no answer to the request, and
/// one that states a trace nobody asked for is of another request. Any answer but
/// `could-not-apply`, `unavailable` and `exhausted` may state `metrics`, an object of metric
/// names to counts of its run ([`crate::metric::read_metrics`]).
///
/// An answer without `readings`, the answer of an adapter of `kink-implementation/5`, is
/// `malformed`: the request names the protocol, so an adapter that answers it without the member
/// answers another protocol than the one asked.
///
/// # Errors
///
/// The failure of the run where the answer is none to compare: `unavailable`, its detail the
/// answer's `reason`, which says nothing of the program, so it is no verdict and, like every
/// failure, never cached; `exhausted`, its detail the answer's `reason`, which gives no verdict
/// on any view (status [`EXIT_UNANSWERED`] for a required one) and, unlike every other failure,
/// is cached under its key as the answer it is; `malformed`, with why the bytes are no answer.
pub fn read_answer(bytes: &[u8], asked: Asked) -> Result<Stated, Failure> {
    match read_answer_of(bytes, asked) {
        Ok(AnswerRead::Answer(stated)) => Ok(*stated),
        Ok(AnswerRead::Unavailable(reason)) => Err(Failure::new(UNAVAILABLE, reason)),
        Ok(AnswerRead::Exhausted(reason)) => Err(Failure::new(EXHAUSTED, reason)),
        Err(detail) => Err(Failure::new("malformed", detail)),
    }
}

/// An answer document as [`read_answer_of`] reads it: an answer about the program, the
/// implementation's word that it is not set up on the host, which is none, or its word that the
/// run spent its own budget, which is no answer within it.
enum AnswerRead {
    Answer(Box<Stated>),
    Unavailable(String),
    Exhausted(String),
}

/// Read an answer ([`read_answer`]).
fn read_answer_of(bytes: &[u8], asked: Asked) -> Result<AnswerRead, String> {
    let document: Value = serde_json::from_slice(bytes)
        .map_err(|error| format!("stdout is not one JSON document: {error}"))?;
    let Value::Object(mut object) = document else {
        return Err("the answer is not a JSON object".to_owned());
    };
    if let Some(key) = object.keys().find(|key| {
        !matches!(
            key.as_str(),
            "end"
                | "readings"
                | "cells"
                | "reason"
                | "observations"
                | "message"
                | "refused"
                | "metrics"
                | "picks"
                | "assumes"
                | "class"
        )
    }) {
        return Err(format!(
            "the answer has the key `{key}`; an answer holds `end`, `readings`, `picks`, \
             `assumes`, `class`, `cells`, `reason`, `observations`, `message`, `refused` and \
             `metrics` only ({PROTOCOL})"
        ));
    }
    // Read before `end`, so that every end word, the ones that return early below included,
    // requires it.
    let readings = read_readings(object.remove("readings"))?;
    // Read beside `readings`, so that a malformed `picks` is refused whatever the end word.
    let picks = read_picks(object.remove("picks"))?;
    // And `assumes` alike: a malformed one is refused whatever the end word, and an `unavailable`
    // or `exhausted` answer, which is a failure and no answer, drops it as it drops `readings`.
    let assumes = read_assumes(object.remove("assumes"))?;
    let words = "`stopped`, `final`, `horizon`, `rejected`, `could-not-apply`, `unavailable` or \
                 `exhausted`";
    let end = object
        .get("end")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("the answer has no `end` string ({words})"))?;
    let article = if matches!(end, "unavailable" | "exhausted") {
        "an"
    } else {
        "a"
    };
    // `class` says what kind of could-not-apply an answer is, so it means nothing beside another
    // end word, the ones that return early below included.
    if end != "could-not-apply" && object.contains_key("class") {
        return Err(format!(
            "{article} `{end}` answer states no `class`: only a `could-not-apply` answer does"
        ));
    }
    if end != "rejected" {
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
        "rejected" => {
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
            let class = read_class(object.remove("class"))?;
            let reason = object
                .get("reason")
                .and_then(Value::as_str)
                .filter(|reason| !reason.trim().is_empty())
                .ok_or("a `could-not-apply` answer gives its `reason`, a nonempty string")?;
            return Ok(AnswerRead::Answer(Box::new(Stated {
                end: StatedEnd::CouldNotApply(reason.to_owned()),
                cells: None,
                observations: None,
                metrics: None,
                readings,
                picks,
                assumes,
                class,
            })));
        }
        // No answer about the program: it states nothing of a run, so nothing but its reason.
        "unavailable" => {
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
        "exhausted" => {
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
    Ok(AnswerRead::Answer(Box::new(Stated {
        end,
        cells,
        observations,
        metrics,
        readings,
        picks,
        assumes,
        class: None,
    })))
}

/// Read an answer's `readings` (`member`, the value of the key where the answer has it): a JSON
/// array of distinct strings, each the id of a reading the run took, `kk:<entry dir>#<reading>`:
/// `kk:` and the catalogue entry's directory name, its full id as a waiver cites one under
/// `[citations] form = "kk"` ([`crate::manifest::is_catalogue_id`]), then `#` and the `name` of
/// one of the entry's `[[reading]]` tables in its `entry.toml`, a nonblank name
/// (`kk:t440-hookless-token-dv#distinct-elements`). A reading of one point of an entry of several
/// open points (KCore's registry row carries `point`) is `kk:<entry dir>/<point>#<reading>`, the
/// point lower-case words and digits joined by hyphens, since the reading's name alone need not
/// say which of the entry's points it answers. An input-level hypothesis the request's
/// document rests on is listed alike. `[]` says the run took none. kink checks the form, never
/// that the catalogue holds the entry or the reading: the catalogue is the implementation's
/// front end's, and no comparison reads the ids.
///
/// Every answer states the member, whatever its `end`, because each says what the answer rests on
/// and only the adapter knows it:
/// - `stopped`, `final`, `horizon`, `rejected`: the observed run, whose every step may have taken
///   a reading;
/// - `could-not-apply`: the adapter's judgement that the request is outside what it implements,
///   which a reading can decide (an input it reads one way only);
/// - `exhausted`: the run up to its budget, which is cached as the build's answer, so what it rests
///   on is kept with it;
/// - `unavailable`: no run, so normally `[]`; it is required all the same, so that an answer
///   without the member is always the answer of an adapter of another protocol, whatever its end,
///   and an adapter has no end word for which it may leave the member out.
///
/// The ids are kept as a set: their order in the answer says nothing.
///
/// # Errors
///
/// Why the member is no such list, naming the element: the answer is then `malformed`.
pub fn read_readings(member: Option<Value>) -> Result<BTreeSet<String>, String> {
    let Some(member) = member else {
        return Err(format!(
            "the answer has no `readings`: under {PROTOCOL} every answer lists the ids of the \
             readings its run took (`[]` for none)"
        ));
    };
    let Value::Array(elements) = member else {
        return Err("`readings` is not a JSON array".to_owned());
    };
    let mut readings = BTreeSet::new();
    for (index, element) in elements.into_iter().enumerate() {
        let Value::String(id) = element else {
            return Err(format!("`readings[{index}]` is not a string"));
        };
        let well_formed = id.split_once('#').is_some_and(|(entry, reading)| {
            let entry = match entry.split_once('/') {
                None => Some(entry),
                Some((entry, point)) => is_point_name(point).then_some(entry),
            };
            entry.is_some_and(crate::manifest::is_catalogue_id) && !reading.trim().is_empty()
        });
        if !well_formed {
            return Err(format!(
                "`readings[{index}]` is `{id}`, no reading's id: `kk:t<n>-<name>#<reading>` (or \
                 `kk:c<n>-...`), a catalogue entry's full id, `#` and a nonblank reading; or \
                 `kk:t<n>-<name>/<point>#<reading>` for a point of an entry of several"
            ));
        }
        if readings.contains(&id) {
            return Err(format!("`readings[{index}]`: `{id}` is listed twice"));
        }
        readings.insert(id);
    }
    Ok(readings)
}

/// Read an answer's `picks` (`member`, the value of the key where the answer has it): a JSON
/// array of `{row, pick}` objects, each `row` the name of a row of KCore's registry and each
/// `pick` the name of the reading the run took there, both nonblank strings, no other key, and no
/// entry twice. A registry row whose point the definition decides `rest` names no value there: an
/// implementation that answers such a program picks one of its own, and says which by this
/// member. So a pick is never a reading of the definition's text, and an entry by itself says the
/// definition names no value at that row. kink checks the form, never that the registry holds the
/// row or the reading: the registry is the implementation's front end's.
///
/// The member is optional, in every answer whatever its `end`: absent, the answer states no pick,
/// which is what an adapter that never picks (or was written before the member) means, so such an
/// answer reads as it did. `[]` says the same. The picks are kept as a set: their order in the
/// answer says nothing.
///
/// # Errors
///
/// Why the member is no such list, naming the element: the answer is then `malformed`, as for a
/// malformed `readings`.
pub fn read_picks(member: Option<Value>) -> Result<BTreeSet<Pick>, String> {
    let Some(member) = member else {
        return Ok(BTreeSet::new());
    };
    let Value::Array(elements) = member else {
        return Err("`picks` is not a JSON array".to_owned());
    };
    let mut picks = BTreeSet::new();
    for (index, element) in elements.into_iter().enumerate() {
        let Value::Object(entry) = element else {
            return Err(format!("`picks[{index}]` is not a JSON object"));
        };
        if let Some(key) = entry
            .keys()
            .find(|key| !matches!(key.as_str(), "row" | "pick"))
        {
            return Err(format!(
                "`picks[{index}]` has the key `{key}`; an entry holds `row` (a registry row) and \
                 `pick` (the reading the run took there) only"
            ));
        }
        let name = |key: &str| {
            entry
                .get(key)
                .and_then(Value::as_str)
                .filter(|name| !name.trim().is_empty())
                .map(str::to_owned)
                .ok_or_else(|| format!("`picks[{index}].{key}` is not a nonblank string"))
        };
        let pick = Pick {
            row: name("row")?,
            pick: name("pick")?,
        };
        if picks.contains(&pick) {
            return Err(format!(
                "`picks[{index}]`: `{}` at `{}` is listed twice",
                pick.pick, pick.row
            ));
        }
        picks.insert(pick);
    }
    Ok(picks)
}

/// Read an answer's `assumes` (`member`, the value of the key where the answer has it): a JSON
/// array of nonblank strings, each the name of a hypothesis the implementation's adapter adopted
/// to make the run possible, and no name twice (the one in use is `free-constructors`: every
/// symbol that is not a function is read as a free constructor). The answer is the run's under
/// those hypotheses, and this member says which they were. It names hypotheses only, never a
/// rewrite or any other part of the run. kink keeps no vocabulary of the names and checks the
/// form only: the corpus owns them.
///
/// The member is optional, in every answer whatever its `end`, as `picks` is: absent, the answer
/// states no hypothesis, which is what an adapter that adopts none (or was written before the
/// member) means, so such an answer reads as it did; `[]` says the same. An adapter states it
/// wherever its answer rests on a hypothesis, a `could-not-apply` included, since what an adapter
/// declines can rest on one too. The names are kept as a set: their order in the answer says
/// nothing. No comparison reads them: they are evidence, beside every verdict, key and count.
///
/// # Errors
///
/// Why the member is no such list, naming the element: the answer is then `malformed`, as for a
/// malformed `readings`.
pub fn read_assumes(member: Option<Value>) -> Result<BTreeSet<String>, String> {
    let Some(member) = member else {
        return Ok(BTreeSet::new());
    };
    let Value::Array(elements) = member else {
        return Err("`assumes` is not a JSON array".to_owned());
    };
    let mut assumes = BTreeSet::new();
    for (index, element) in elements.into_iter().enumerate() {
        let Value::String(name) = element else {
            return Err(format!("`assumes[{index}]` is not a string"));
        };
        if name.trim().is_empty() {
            return Err(format!(
                "`assumes[{index}]` is blank: each names a hypothesis the run rests on"
            ));
        }
        if assumes.contains(&name) {
            return Err(format!("`assumes[{index}]`: `{name}` is listed twice"));
        }
        assumes.insert(name);
    }
    Ok(assumes)
}

/// The member of a document's row, and of a lock's verdict row, that lists an answer's
/// hypotheses ([`read_assumes`]).
pub const ASSUMES: &str = "assumes";

/// Read a `could-not-apply` answer's `class` (`member`, the value of the key where the answer has
/// it): a nonblank JSON string with no whitespace, the one word its adapter states for what kind
/// of could-not-apply the answer is (the words in use: `backend-refused`, `aborted` (a signal
/// death or abort on the input, site not claimed), `backend-internal-error` (an abort at a site
/// known to lie in the backend's own logic), `adapter-cannot-hold-constrained-final`,
/// `adapter-refused`). It is a stable word, not prose: the answer's `reason` says in its own
/// words why, and may change with no change of meaning, while the class names the kind. kink
/// keeps no vocabulary of the words and checks the form only: the corpus owns them. kink never
/// derives a class from the `reason`: the adapter states it, or the answer has none.
///
/// The member is optional and belongs to a `could-not-apply` answer only ([`read_answer`]
/// refuses it beside any other end word): absent, the answer states no class, which is what an
/// adapter written before the member means, so such an answer reads as it did. No comparison
/// reads it: it is evidence, beside every verdict, key and count.
///
/// # Errors
///
/// Why the member is no such word: the answer is then `malformed`.
pub fn read_class(member: Option<Value>) -> Result<Option<String>, String> {
    let Some(member) = member else {
        return Ok(None);
    };
    let Value::String(word) = member else {
        return Err("`class` is not a string".to_owned());
    };
    if word.trim().is_empty() {
        return Err("`class` is blank: it names the kind of could-not-apply".to_owned());
    }
    if word.chars().any(char::is_whitespace) {
        return Err(format!(
            "`class` is `{word}`, which holds whitespace: it is one word, not prose"
        ));
    }
    Ok(Some(word))
}

/// The member of a document's row, and of a lock's verdict row, that states a `could-not-apply`
/// answer's class ([`read_class`]).
pub const CLASS: &str = "class";

/// Set `row`'s `answer` to `stated`'s ([`Stated::value`]) and, where it states hypotheses, its
/// `assumes` beside it, sorted ([`ASSUMES`]), and where it states a class, its `class`
/// ([`CLASS`]); a row whose answer states neither has neither member, so its bytes are what they
/// were before the members.
pub(super) fn with_answer(row: &mut Value, stated: &Stated) {
    row["answer"] = stated.value();
    if !stated.assumes.is_empty() {
        row[ASSUMES] = json!(stated.assumes);
    }
    if let Some(class) = &stated.class {
        row[CLASS] = json!(class);
    }
}

/// The member of a view row or a check row that lists an answer's picks ([`with_registry`]).
pub const REGISTRY: &str = "registry";

/// The clause a gap row's `detail` gains for one pick ([`with_registry`]).
#[must_use]
pub fn pick_clause(pick: &Pick) -> String {
    format!(
        "the definition names no value; the answer picks {} ({})",
        pick.pick, pick.row
    )
}

/// `views`, the rows of an answer judged against the definition's side, each annotated with the
/// answer's picks (`stated.picks`, [`read_picks`]) where they bear on it, as `registry: [{row,
/// pick}, ...]`, sorted:
/// - a gap the definition leaves ([`super::INCOMPLETE_VERDICT`], its `incomplete` naming the
///   definition and not the implementation): the definition gives the program no value, and the
///   answer gives one, picked where the definition names none. The row's `detail` also says so,
///   one clause per pick ([`pick_clause`]).
/// - a `different` row: the answer rests in part on values the definition does not name, which
///   may or may not be why it differs; the annotation says no more, so the detail is unchanged.
///
/// Nothing else moves: the verdict, the status, the difference and an explanation are what they
/// were, since a pick decides none of them. A row's `registry` is beside its `difference`, so a
/// lock, which records named members of a row ([`super::verdict_rows`]), never records it. A row
/// of any other verdict, and every row of an answer without picks, is left as it is.
pub fn with_registry(views: &mut [Value], stated: &Stated) {
    if stated.picks.is_empty() {
        return;
    }
    let registry = Value::Array(stated.picks.iter().map(Pick::value).collect());
    for row in views.iter_mut() {
        let gap = row["verdict"] == super::INCOMPLETE_VERDICT
            && row["incomplete"].get("definition").is_some()
            && row["incomplete"].get("implementation").is_none();
        if gap {
            let clauses = stated
                .picks
                .iter()
                .map(pick_clause)
                .collect::<Vec<_>>()
                .join("; ");
            row["detail"] = match row["detail"].as_str() {
                Some(detail) => json!(format!("{detail}; {clauses}")),
                None => json!(clauses),
            };
        } else if row["verdict"] != "different" {
            continue;
        }
        row[REGISTRY] = registry.clone();
    }
}

/// Whether `point` is a point's name as KCore's registry writes one: lower-case words and digits
/// joined by single hyphens, nonempty.
fn is_point_name(point: &str) -> bool {
    point.split('-').all(|part| {
        !part.is_empty()
            && part
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
    })
}

/// `difference`, a difference document of two subjects' answers, with both subjects' readings
/// where their lists differ: `readings: {<first>: [...], <second>: [...]}`, `names` the members
/// the difference names its subjects by (`["definition", "implementation"]` for a view's,
/// `["first", "second"]` for a `kink-answers/1` difference of two implementations a check
/// compares), each list sorted. Where the lists are equal, nothing is
/// added: both answers rest on the same readings, so the readings do not tell them apart. The
/// readings decide no verdict; they say what each side's answer rests on, so a reader can tell
/// whether the two answers may differ because they rest on different readings. For the same
/// reason a lock records a difference without them ([`super::verdict_rows`]), so readings alone
/// never make `--locked` stale. A difference that is no JSON object is left as it is.
pub fn with_readings(difference: &mut Value, names: [&str; 2], readings: [&BTreeSet<String>; 2]) {
    if readings[0] == readings[1] {
        return;
    }
    if let Value::Object(object) = difference {
        let mut sides = Map::new();
        for (name, readings) in names.into_iter().zip(readings) {
            sides.insert(name.to_owned(), json!(readings));
        }
        object.insert("readings".to_owned(), Value::Object(sides));
    }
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
                return Err(timeout_failure(limit));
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
        return Err(exit_failure(status.code(), signal(status), stderr));
    }
    Ok(Ran { stdout, wall_ms })
}

/// The failure of a run that exited other than with status 0: with `code` where it exited with
/// one, else killed by `signal` (where the platform says), with `stderr` its quoted end
/// ([`quoted_end`]) where it wrote some. A run of the command and a row of its server
/// (`super::serve`) both fail by it, so the two give the same failure for the same exit.
pub(super) fn exit_failure(
    code: Option<i32>,
    signal: Option<i32>,
    stderr: Option<String>,
) -> Failure {
    Failure {
        exit_code: code,
        signal,
        stderr,
        ..Failure::new(
            "exit",
            match code {
                Some(code) => format!("it exited with status {code}"),
                None => "it was killed by a signal".to_owned(),
            },
        )
    }
}

/// The failure of a run the clock cancelled after `limit` (`time_ms`), whether a run of the
/// command, a conversation or a row of a server (`super::serve`).
pub(super) fn timeout_failure(limit: Duration) -> Failure {
    Failure::new(
        "timeout",
        format!(
            "the clock cancelled the run after {} ms (time_ms) before it closed its output: it \
             has no answer on this host",
            limit.as_millis()
        ),
    )
}

/// The signal that ended a run, where the platform says.
pub(super) fn signal(status: std::process::ExitStatus) -> Option<i32> {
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

/// `bytes` as text where it is at most twice [`STDERR_QUOTED`] bytes; else its first and its last
/// [`STDERR_QUOTED`] bytes, and between them how many bytes are left out. Both ends are quoted
/// because a failure names itself at either: a JVM or Scala exception writes its class first and
/// its stack after it, and a process that logs as it goes writes its last word at the end.
pub(super) fn quoted_end(bytes: &[u8]) -> String {
    if bytes.len() <= 2 * STDERR_QUOTED {
        return String::from_utf8_lossy(bytes).into_owned();
    }
    let tail = bytes.len() - STDERR_QUOTED;
    format!(
        "{}\n[.. {} bytes left out ..]\n{}",
        String::from_utf8_lossy(&bytes[..STDERR_QUOTED]),
        tail - STDERR_QUOTED,
        String::from_utf8_lossy(&bytes[tail..])
    )
}

/// The executable a command's first word names: a path with a `/` relative to `directory`, the
/// manifest's directory; a bare name as the system looks it up on `PATH`.
pub(super) fn executable(word: &str, directory: &Path) -> PathBuf {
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
/// declares none: the `identity_sha256` its answer records and kink.lock's rows name. `root` is the
/// manifest's directory, canonicalized as `compare` takes it.
///
/// # Errors
///
/// The detail of compare's refusal (stage `implementation`, reason `identity`): a file or variable
/// of the identity that cannot be read.
pub fn identity_of(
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

/// The digest of `implementation`'s `calls.identity` under `root` ([`identity_digest`]), `None`
/// where it declares no `calls`: every call record's key names it (`super::staged`).
///
/// # Errors
///
/// As [`identity_of`], the detail naming `run.identity`.
pub fn calls_identity_of(
    root: &Path,
    implementation: &ImplementationSection,
) -> Result<Option<String>, String> {
    implementation
        .calls
        .as_ref()
        .map(|calls| {
            identity_digest(root, &calls.identity).map_err(|detail| {
                format!("implementation `{}`: calls.{detail}", implementation.name)
            })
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
        .find_map(|implementation| {
            identity_of(&root, implementation)
                .and_then(|_| calls_identity_of(&root, implementation))
                .err()
        })
        .map(|detail| ("identity", detail))
}

/// The digest of an implementation's `identity`, its files relative to `root`: for `{ file }` the
/// digest of the file's bytes; for `{ files }` the digest of the canonical JSON array of the
/// files' digests, in the order written, so the build is renamed by a change of any file or of
/// their order, and never by a file's name. With `env`, the digest of the canonical JSON object
/// `{files, env}`: `files` that digest, `env` the array of the digests of the files the variables
/// name, in the order written ([`IdentitySection::env`]); without it the digest is the files'
/// alone, as it was before `env` existed.
///
/// # Errors
///
/// Why a file cannot be read, naming it as the key does; for a variable, also that it is unset,
/// empty or not valid Unicode, or names a relative path (an adapter runs in the manifest's
/// directory, kink in its own, so a relative path could name two files).
fn identity_digest(root: &Path, identity: &IdentitySection) -> Result<String, String> {
    identity_digest_in(root, identity, &|name| std::env::var(name))
}

/// [`identity_digest`] with the environment `var` (`std::env::var` in a command).
fn identity_digest_in(
    root: &Path,
    identity: &IdentitySection,
    var: &dyn Fn(&str) -> Result<String, std::env::VarError>,
) -> Result<String, String> {
    let read = |key: &str, file: &Path, named: &str| {
        std::fs::read(file)
            .map(|bytes| digest(&bytes))
            .map_err(|error| format!("{key} `{named}` cannot be read: {error}"))
    };
    let files = match &identity.files {
        IdentityFiles::File(file) => read("identity.file", &root.join(file), file)?,
        IdentityFiles::Files(files) => {
            let digests = files
                .iter()
                .enumerate()
                .map(|(index, file)| {
                    read(&format!("identity.files[{index}]"), &root.join(file), file)
                })
                .collect::<Result<Vec<_>, _>>()?;
            digest(canonical_json(&json!(digests)).as_bytes())
        }
    };
    if identity.env.is_empty() {
        return Ok(files);
    }
    let env = identity
        .env
        .iter()
        .enumerate()
        .map(|(index, name)| {
            let key = format!("identity.env[{index}]");
            let path = match var(name) {
                Ok(path) if !path.is_empty() => PathBuf::from(path),
                Ok(_) => return Err(format!("{key} `{name}` is empty: it names no file")),
                Err(std::env::VarError::NotPresent) => {
                    return Err(format!("{key} `{name}` is unset: it names no file"));
                }
                Err(std::env::VarError::NotUnicode(_)) => {
                    return Err(format!("{key} `{name}` is not valid Unicode"));
                }
            };
            if !path.is_absolute() {
                return Err(format!(
                    "{key} `{name}` names the relative path `{}`: an adapter runs in the \
                     manifest's directory, so the variable must name an absolute path",
                    path.display()
                ));
            }
            read(
                &format!("{key} `{name}`"),
                &path,
                &path.display().to_string(),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(digest(
        canonical_json(&json!({"files": files, "env": env})).as_bytes(),
    ))
}

#[cfg(test)]
mod identity_tests {
    use super::{IdentityFiles, IdentitySection, identity_digest_in};
    use std::env::VarError;

    /// An identity with `env` digests the files the variables name, by their bytes: the digest
    /// moves with the named file's bytes and not with its path; an identity without `env` keeps
    /// the files' digest; an unset, empty or relative variable refuses the identity.
    #[test]
    fn an_identity_digests_the_files_its_variables_name() {
        let dir = std::env::temp_dir().join(format!("kink-identity-env-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("flow")).unwrap();
        let root = dir.join("flow");
        std::fs::write(root.join("adapter.mts"), b"adapter").unwrap();
        for (name, bytes) in [
            ("one.node", "build 1"),
            ("two.node", "build 1"),
            ("three.node", "build 2"),
        ] {
            std::fs::write(dir.join(name), bytes).unwrap();
        }
        let files = IdentityFiles::File("adapter.mts".to_owned());
        let plain = IdentitySection {
            files: files.clone(),
            env: Vec::new(),
        };
        let with_env = IdentitySection {
            files,
            env: vec!["BINDING".to_owned()],
        };
        let at = |path: std::path::PathBuf| {
            move |name: &str| {
                assert_eq!(name, "BINDING");
                Ok(path.display().to_string())
            }
        };
        let unset = |_: &str| Err(VarError::NotPresent);
        let without = identity_digest_in(&root, &plain, &unset).unwrap();
        assert_eq!(
            without,
            super::digest(b"adapter"),
            "an identity without env is the file's digest"
        );
        let one = identity_digest_in(&root, &with_env, &at(dir.join("one.node"))).unwrap();
        let two = identity_digest_in(&root, &with_env, &at(dir.join("two.node"))).unwrap();
        let three = identity_digest_in(&root, &with_env, &at(dir.join("three.node"))).unwrap();
        assert_eq!(
            one, two,
            "the same bytes at another path are the same build"
        );
        assert_ne!(one, three, "other bytes are another build");
        assert_ne!(one, without, "the named file is in the digest");
        for (var, expected) in [
            (
                Box::new(unset) as Box<dyn Fn(&str) -> Result<String, VarError>>,
                "identity.env[0] `BINDING` is unset",
            ),
            (
                Box::new(|_: &str| Ok(String::new())),
                "identity.env[0] `BINDING` is empty",
            ),
            (
                Box::new(|_: &str| Ok("one.node".to_owned())),
                "identity.env[0] `BINDING` names the relative path `one.node`",
            ),
            (
                Box::new(move |_: &str| Ok("/nonexistent/kink-identity.node".to_owned())),
                "identity.env[0] `BINDING` `/nonexistent/kink-identity.node` cannot be read",
            ),
        ] {
            let error = identity_digest_in(&root, &with_env, &*var).unwrap_err();
            assert!(error.starts_with(expected), "{error}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
