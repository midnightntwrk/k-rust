//! `[[implementation]]`: another implementation of the corpus's system, which `compare` runs on
//! every program and compares with the definition under each of its views ([`crate::compare`]).
//!
//! kink-flow reads the declaration's shape and its own keys (`name`, `command`,
//! `given`, `omits`, `identity`, `answers`, `calls`, `time_ms`, `memory_mb`, `serve`, each view's `name`,
//! `required` and `channels`); a
//! view's `compare`, `views` and `observer` are the front end's, which only a front end that
//! reads the definition's values resolves (`crate::compare::Vocabulary::check`). An
//! implementation is no input of the definition's runs, so the declaration is in no digest or
//! cache key of them.
//!
//! A view is an *end view*, which compares the implementation's end with the definition's, a
//! *trace view* (`channels`), which compares the elements the implementation states for
//! channels of the flow's `[observe]` with the definition's, or an *acceptance view*
//! (`kind = "accepts"`), which compares whether each subject accepts the program. Every
//! implementation speaks the one protocol ([`crate::compare::PROTOCOL`]): it may be asked for a
//! trace, and its answer may say that it rejects a program, that it is not set up on the host, or
//! that it spent its own budget (`exhausted`).
//!
//! A view written inline is an anonymous projection. A view may instead name one of the flow's
//! projections, `{ projection = NAME, required = BOOL }` ([`super::ProjectionSection`]): its
//! name is the projection's, and decoding resolves it to a view with the projection's keys
//! ([`ViewSection::projection`]). A projection that compares both an end and channels is no view
//! (a view is an end, a trace or an acceptance view). A projection without `compare` compares
//! every observable cell, where an inline view without `compare` compares every cell the
//! implementation states; the front end that resolves views tells them apart by
//! [`ViewSection::projection`].
//!
//! What makes a declaration no declaration of any flow (a key of the wrong shape, a view with
//! both a trace view's key and an end view's) fails decoding, as every key of the manifest does.
//! What depends on the rest of the flow, or leaves the flow's other commands their meaning (a
//! trace view `[observe]` does not support), is [`ImplementationSection::declaration`]'s, which only `compare` asks: an
//! implementation is no input of `check`, `run` or `coverage`.

use super::{
    ManifestError, ObserveSection, ProjectionKind, ProjectionSection, front_end_key, join,
    known_keys, missing, names, optional_string, required_string, table,
};
use std::collections::BTreeMap;
use toml::{Table, Value};

/// One `[[implementation]]`, as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImplementationSection {
    /// `name`: unique among the manifest's implementations.
    pub name: String,
    /// `command`: the argv that runs the implementation on one program, its first word an
    /// executable: a path with a `/` relative to the manifest's directory, else a name the
    /// system looks up on `PATH`.
    pub command: Vec<String>,
    /// `given`: what each request gives the implementation besides the program's inputs.
    pub given: Given,
    /// `auxiliary`: names of case-level `[auxiliary]` entries to resolve and forward in
    /// `request["auxiliary"]`; empty: no auxiliary inputs are resolved or sent.
    pub auxiliary: Vec<String>,
    /// `answer_space`: what vocabulary the implementation's answer `cells` are written in
    /// ([`AnswerSpace::Cells`] by default; [`AnswerSpace::Projected`] to answer directly at
    /// each viewed cell's codomain sort without stating uncompared internal cells).
    pub answer_space: AnswerSpace,
    /// `omits`: the cells the implementation does not state, by the front end's cell names;
    /// every other cell a view compares must be in its answer.
    pub omits: Vec<String>,
    /// `identity = { file = .. }` or `identity = { files = [..] }`, either with `env = [..]`: the
    /// files whose digest names the implementation's build, under which its answers are cached (`crate::compare`); `None`:
    /// it runs on every command.
    pub identity: Option<IdentitySection>,
    /// `answers = "<dir>"`: the directory, relative to the manifest's, of the implementation's
    /// committed answer records (`crate::answer_records`), read before the cache and written by
    /// `compare` for every answer that has none; `None`: no record is read or written. Decoding
    /// requires `identity`, since a record is keyed by the build's digest.
    pub answers: Option<String>,
    /// `calls = { identity = { .. } }`: the implementation's backend calls are memoized
    /// (`crate::compare::staged`): its command states each call it would make, and kink serves it
    /// from its record, keyed by the call's bytes, its session's bytes, the session's earlier
    /// requests and this identity (the run-side code and the toolchain's pin), or has it made
    /// under `compare --fill` (or, kept nowhere, for a candidate). `None`: the
    /// command answers by itself, as it always did. Decoding requires `answers`, where the call
    /// records are kept.
    pub calls: Option<CallsSection>,
    /// `time_ms`: the wall clock that cancels one run of the implementation; `None`: the
    /// manifest's `budget.time_ms`. It decides no verdict.
    pub time_ms: Option<u64>,
    /// `memory_mb`: the declared peak memory of one run of the implementation, in MiB, which
    /// `compare --jobs` reserves for each run in flight before it starts another
    /// (`crate::compare`, "Runs at once"); `None`: undeclared, which counts as 0, so such a run
    /// is admitted on the reserve alone. It decides no verdict and is in no digest or key.
    pub memory_mb: Option<u64>,
    /// `serve`: the argv of the implementation's *serve mode* (`crate::compare::serve`): one
    /// process that answers many rows, each exactly as a run of `command` answers it, so that
    /// `compare` keeps a pool of such servers per implementation and asks each row of one instead
    /// of starting `command` per row. Its first word an executable, as `command`'s. `None`: every
    /// row is a run of `command`. A transport, never an answer: it is in no key, digest, record or
    /// the declaration's value, and a record made by a server answers a run of `command` and the
    /// reverse.
    pub serve: Option<Vec<String>>,
    /// `views`: the views it is compared under, in the order written; at least one.
    pub views: Vec<ViewSection>,
    /// The flow's `[[waiver]]`s of `check = "view"` naming the implementation: the programs on
    /// which it is declared to differ from the definition under one of its views, each with its
    /// citation and reason ([`DifferenceSection`]), in the order written; empty: none.
    pub differences: Vec<DifferenceSection>,
}

/// One `[[waiver]]` of `check = "view"`: the implementation's answer on `program` is declared to
/// differ from the definition under the view `view`, for `reason`. Its `different` verdict there
/// is waived (status 0), and its `equal` verdict a finding, the waiver `lapsed` (`crate::compare`,
/// "Waived views").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DifferenceSection {
    /// `program`: the id of a program of the flow.
    pub program: String,
    /// `view`: the name of a view of the implementation.
    pub view: String,
    /// `reason`: why the difference is waived, as written; reported, never compared.
    pub reason: String,
    /// `cites`: what the waiver rests on, as written (under `[citations] form = "kk"`, a
    /// catalogue entry's full id).
    pub cites: String,
    /// `ticket`: the work that would make the waiver lapse, one whole name kink never parses,
    /// or `None`.
    pub ticket: Option<String>,
}

impl DifferenceSection {
    /// The waiver as documents name it: `{program, view, cites, reason, ticket}`.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        serde_json::json!({
            "program": self.program,
            "view": self.view,
            "cites": self.cites,
            "reason": self.reason,
            "ticket": self.ticket,
        })
    }
}

/// `calls` ([`ImplementationSection::calls`]): the identity of what shapes each backend call
/// besides its own bytes and its session's (the run-side code and the reference toolchain's pin).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallsSection {
    pub identity: IdentitySection,
    /// `memory_mb`: the declared peak memory, in MiB, of one conversation that may make calls
    /// live (`compare --fill`): the adapter's whole process tree with every backend it starts,
    /// which `compare --fill --jobs` charges each such conversation in flight instead of the
    /// implementation's `memory_mb` (`crate::compare::staged`, "The schedule"). `None`:
    /// undeclared, and such conversations are made one at a time, each charged `memory_mb`. As
    /// `memory_mb`, a declaration, never measured by kink, in no key, digest or record: it
    /// changes when a conversation starts, never what it gives.
    pub memory_mb: Option<u64>,
}

impl CallsSection {
    /// The section as documents name it: `{identity}`, with `memory_mb` where declared.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        let mut value = serde_json::json!({"identity": self.identity.value()});
        // Absent where undeclared, so a declaration without it has the value it had.
        if let Some(memory_mb) = self.memory_mb {
            value["memory_mb"] = serde_json::json!(memory_mb);
        }
        value
    }
}

/// `given`: what the implementation starts from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Given {
    /// `"start"`: the definition's start configuration for the program, in the definition's
    /// cell vocabulary, besides the inputs.
    Start,
    /// `"inputs"`: the program's inputs alone.
    Inputs,
}

impl Given {
    /// The value as written.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Start => "start",
            Self::Inputs => "inputs",
        }
    }
}

/// `answer_space`: what vocabulary an implementation's answer `cells` are written in.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum AnswerSpace {
    /// `"cells"` (the default): raw configuration cells at their declared sorts; any `views`
    /// function is applied to both sides before comparison.
    #[default]
    Cells,
    /// `"projected"`: each viewed cell is answered directly at its view function's codomain
    /// sort (and only cells compared by the implementation's end views need to be stated); the
    /// view function is applied only to raw-cell sides (the specification, or peers in
    /// `"cells"`), never double-applied to this implementation's answer.
    Projected,
}

impl AnswerSpace {
    /// The value as written.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cells => "cells",
            Self::Projected => "projected",
        }
    }
}

/// `identity`: what names the implementation's build: files relative to the manifest's
/// directory ([`IdentityFiles`]) and, with `env`, files outside the flow that the environment
/// names. Its digest (`crate::compare`) is the `sha256` of the document's `identity`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IdentitySection {
    /// `file` or `files`.
    pub files: IdentityFiles,
    /// `env = [..]`: environment variables, each naming by an absolute path a file the
    /// implementation's answers depend on and the flow does not hold (a native module an adapter
    /// loads, rebuilt outside the flow), in the order written, each once; empty when absent. The
    /// digest covers each named file's bytes, read when the command starts, so a rebuild of the
    /// file names another build by itself; documents name the variables, never their paths, so
    /// the key is the same on every host that holds the same bytes. An adapter inherits kink's
    /// environment, so the file kink reads is the file the adapter is given.
    pub env: Vec<String>,
}

/// The flow's own files of an [`IdentitySection`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IdentityFiles {
    /// `{ file = .. }`: the digest of the file's bytes.
    File(String),
    /// `{ files = [..] }`: the digest of the files' digests, in the order written (an adapter
    /// and a pin file naming the build it runs, for instance); a nonempty list, each file once.
    Files(Vec<String>),
}

impl IdentitySection {
    /// The flow's files whose bytes name the build, in the order written.
    #[must_use]
    pub fn files(&self) -> &[String] {
        match &self.files {
            IdentityFiles::File(file) => std::slice::from_ref(file),
            IdentityFiles::Files(files) => files,
        }
    }

    /// The key as documents name it: `{file}` or `{files}`, as written, with `env` (the
    /// variables' names) when it names any, so an identity without `env` keeps its value.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        let mut value = match &self.files {
            IdentityFiles::File(file) => serde_json::json!({ "file": file }),
            IdentityFiles::Files(files) => serde_json::json!({ "files": files }),
        };
        if !self.env.is_empty() {
            value["env"] = serde_json::json!(self.env);
        }
        value
    }
}

/// One entry of an implementation's `views`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ViewSection {
    /// `name`: unique among the implementation's views.
    pub name: String,
    /// `required`: only a required view decides `compare`'s exit status; default false, a view
    /// that is reported only.
    pub required: bool,
    /// `channels`: the channels of the flow's `[observe]` a trace view compares, as written
    /// (without repeats); `None` for an end view. An empty array decodes, and is
    /// [`ImplementationSection::declaration`]'s refusal.
    pub channels: Option<Vec<String>>,
    /// `kind = "accepts"`: an acceptance view, which compares whether each side accepts the
    /// program (`crate::compare`), and has no other key but `name` and `required`.
    pub accepts: bool,
    /// The front end's keys of an end view, as JSON (`compare`, an array of cell names; `views`,
    /// a function by cell; `observer`): which cells are compared, and through which functions of
    /// their values. Empty: every cell the implementation states, as values (for a view naming a
    /// projection: every observable cell); and empty for a trace view, which has none of them.
    pub front_end: serde_json::Map<String, serde_json::Value>,
    /// `projection`: the flow's projection the view names, whose name is the view's and whose
    /// keys decoding copied into the view; `None` for a view written inline.
    pub projection: Option<String>,
}

impl ImplementationSection {
    /// The declaration as documents name it: `{name, command, given, omits, identity, time_ms,
    /// views: [{name, required, ..front end keys}]}`, with `answers` where it is declared and a
    /// trace view's `channels`. The value is a function of what is declared: every trace view's
    /// channels are in it, so a changed declaration has another.
    ///
    /// `waivers` are in the value only where they are declared, so a declaration without them
    /// has the value it had before they existed.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        let mut value = self.declared_keys();
        // Absent where undeclared, so a declaration without records has the value it had.
        if let Some(answers) = &self.answers {
            value["answers"] = serde_json::json!(answers);
        }
        // Absent where undeclared, so a declaration without auxiliary inputs has the value it had.
        if !self.auxiliary.is_empty() {
            value["auxiliary"] = serde_json::json!(self.auxiliary);
        }
        // Absent for the default `"cells"`, so existing declarations keep their value.
        if self.answer_space != AnswerSpace::Cells {
            value["answer_space"] = serde_json::json!(self.answer_space.as_str());
        }
        // Absent where undeclared, so a declaration without it has the value it had.
        if let Some(memory_mb) = self.memory_mb {
            value["memory_mb"] = serde_json::json!(memory_mb);
        }
        // Absent where undeclared, so an implementation without stages has the value it had.
        if let Some(calls) = &self.calls {
            value["calls"] = calls.value();
        }
        if !self.differences.is_empty() {
            value["waivers"] = self
                .differences
                .iter()
                .map(DifferenceSection::value)
                .collect();
        }
        value
    }

    fn declared_keys(&self) -> serde_json::Value {
        serde_json::json!({
            "name": self.name,
            "command": self.command,
            "given": self.given.as_str(),
            "omits": self.omits,
            "identity": self.identity.as_ref().map(IdentitySection::value),
            "time_ms": self.time_ms,
            "views": self.views.iter().map(ViewSection::value).collect::<Vec<_>>(),
        })
    }

    /// The view named `name`.
    #[must_use]
    pub fn view(&self, name: &str) -> Option<&ViewSection> {
        self.views.iter().find(|view| view.name == name)
    }

    /// The trace views, in the order written.
    pub fn trace_views(&self) -> impl Iterator<Item = &ViewSection> {
        self.views.iter().filter(|view| view.is_trace())
    }

    /// Whether some view compares the implementation's end's cells (an end view), so that an
    /// answer that ends states them.
    #[must_use]
    pub fn has_end_view(&self) -> bool {
        self.views.iter().any(ViewSection::is_end)
    }

    /// Whether some view is an acceptance view.
    #[must_use]
    pub fn has_accepts_view(&self) -> bool {
        self.views.iter().any(|view| view.accepts)
    }

    /// Check what of the declaration depends on the flow it is written in, `observe` being the
    /// flow's `[observe]` (module documentation). `compare` refuses the command on an `Err`,
    /// stage `implementation`, reason `declaration`, its detail naming the key.
    ///
    /// # Errors
    ///
    /// Why the declaration is none of this flow: a trace view in a flow with no `[observe]`,
    /// with no channel, or naming a channel `[observe]` does not declare.
    pub fn declaration(&self, observe: Option<&ObserveSection>) -> Result<(), String> {
        for (index, view) in self.views.iter().enumerate() {
            let Some(channels) = &view.channels else {
                continue;
            };
            let key = format!("views[{index}].channels");
            let Some(observe) = observe else {
                return Err(format!(
                    "{key}: the view `{}` compares channels of [observe], and the flow declares \
                     none: declare [[observe.point]] or [[observe.log]]",
                    view.name
                ));
            };
            if channels.is_empty() {
                return Err(format!(
                    "{key}: names no channel: a trace view compares the channels of [observe] \
                     it names"
                ));
            }
            let declared = observe.channel_names().collect::<Vec<_>>();
            if let Some((position, channel)) = channels
                .iter()
                .enumerate()
                .find(|(_, channel)| !declared.contains(&channel.as_str()))
            {
                return Err(format!(
                    "{key}[{position}]: `{channel}` is no channel of [observe] (its channels: {})",
                    declared
                        .iter()
                        .map(|name| format!("`{name}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
        }
        Ok(())
    }

    /// Whether some view of the implementation is required.
    #[must_use]
    pub fn has_required_view(&self) -> bool {
        self.views.iter().any(|view| view.required)
    }
}

impl ViewSection {
    /// Whether the view is a trace view: it names `channels`.
    #[must_use]
    pub const fn is_trace(&self) -> bool {
        self.channels.is_some()
    }

    /// Whether the view is an end view: neither a trace view nor an acceptance view.
    #[must_use]
    pub const fn is_end(&self) -> bool {
        self.channels.is_none() && !self.accepts
    }

    /// The view as documents name it: its name, `required`, and an end view's front-end keys or
    /// a trace view's `channels`, with `projection` for a view naming one (a view written inline
    /// has the value it had before projections existed).
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        let mut value = self.front_end.clone();
        if let Some(channels) = &self.channels {
            value.insert("channels".into(), serde_json::json!(channels));
        }
        if self.accepts {
            value.insert("kind".into(), serde_json::json!("accepts"));
        }
        if let Some(projection) = &self.projection {
            value.insert("projection".into(), serde_json::json!(projection));
        }
        value.insert("name".into(), serde_json::json!(self.name));
        value.insert("required".into(), serde_json::json!(self.required));
        serde_json::Value::Object(value)
    }
}

/// The front end's keys of a view ([`ViewSection::front_end`]).
const VIEW_FRONT_END_KEYS: [&str; 3] = ["compare", "views", "observer"];

/// `[[implementation]]`: an array of tables, each name unique.
pub(super) fn implementations(value: &Value) -> Result<Vec<ImplementationSection>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new(
            "implementation",
            "expected [[implementation]] tables",
        ));
    };
    let mut implementations = Vec::<ImplementationSection>::new();
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("implementation[{index}]");
        let implementation = implementation(table(entry, &prefix)?, &prefix)?;
        if let Some(first) = implementations
            .iter()
            .position(|other| other.name == implementation.name)
        {
            return Err(ManifestError::new(
                join(&prefix, "name"),
                format!(
                    "`{}` is declared twice (implementation[{first}] declares it first)",
                    implementation.name
                ),
            ));
        }
        implementations.push(implementation);
    }
    Ok(implementations)
}

fn implementation(entry: &Table, prefix: &str) -> Result<ImplementationSection, ManifestError> {
    known_keys(
        entry,
        prefix,
        &[
            "name",
            "command",
            "given",
            "auxiliary",
            "answer_space",
            "omits",
            "identity",
            "answers",
            "time_ms",
            "memory_mb",
            "serve",
            "views",
            "calls",
        ],
    )?;
    let name = nonblank(entry, prefix, "name")?;
    // A subject's name means one thing in every flow, with or without a `[[check]]`.
    if name == super::SPECIFICATION {
        return Err(ManifestError::new(
            join(prefix, "name"),
            "`specification` names the flow's specification wherever a subject is named: give \
             the implementation another name",
        ));
    }
    let command_key = join(prefix, "command");
    if !entry.contains_key("command") {
        return Err(missing(&command_key));
    }
    let command = command_words(entry.get("command"), &command_key)?;
    let serve = match entry.get("serve") {
        None => None,
        words => Some(command_words(words, &join(prefix, "serve"))?),
    };
    let given = match required_string(entry, prefix, "given")?.as_str() {
        "start" => Given::Start,
        "inputs" => Given::Inputs,
        other => {
            return Err(ManifestError::new(
                join(prefix, "given"),
                format!(
                    "`{other}` is no given: `start` (the definition's start configuration, \
                     besides the inputs) or `inputs` (the program's inputs alone)"
                ),
            ));
        }
    };
    let auxiliary = names(entry, prefix, "auxiliary", "auxiliary input names")?;
    let answer_space = match optional_string(entry, prefix, "answer_space")?.as_deref() {
        None | Some("cells") => AnswerSpace::Cells,
        Some("projected") => AnswerSpace::Projected,
        Some(other) => {
            return Err(ManifestError::new(
                join(prefix, "answer_space"),
                format!(
                    "`{other}` is no answer space: `cells` (the default: raw configuration \
                     cells) or `projected` (viewed cells answered directly at their view \
                     codomain sorts)"
                ),
            ));
        }
    };
    let omits = names(entry, prefix, "omits", "cell names")?;
    let identity = match entry.get("identity") {
        None => None,
        Some(value) => Some(identity_section(value, &join(prefix, "identity"))?),
    };
    let answers = optional_string(entry, prefix, "answers")?;
    if let Some(answers) = &answers {
        let key = join(prefix, "answers");
        if std::path::Path::new(answers).is_absolute() {
            return Err(ManifestError::new(
                key,
                "expected a directory relative to the manifest's: the committed answer records \
                 live beside the flow",
            ));
        }
        if identity.is_none() {
            return Err(ManifestError::new(
                key,
                "a record is keyed by the build that answered, which `identity` names: declare \
                 `identity` beside `answers`",
            ));
        }
    }
    let time_ms = match entry.get("time_ms") {
        None => None,
        Some(Value::Integer(value)) if *value > 0 => Some(u64::try_from(*value).expect("positive")),
        Some(Value::Integer(_)) => {
            return Err(ManifestError::new(
                join(prefix, "time_ms"),
                "must be positive",
            ));
        }
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "time_ms"),
                "expected an integer",
            ));
        }
    };
    let memory_mb = match entry.get("memory_mb") {
        None => None,
        Some(Value::Integer(value)) if *value > 0 => Some(u64::try_from(*value).expect("positive")),
        Some(Value::Integer(_)) => {
            return Err(ManifestError::new(
                join(prefix, "memory_mb"),
                "must be positive: the peak memory of one run, in MiB (leave it out where \
                 unknown)",
            ));
        }
        Some(_) => {
            return Err(ManifestError::new(
                join(prefix, "memory_mb"),
                "expected an integer, the peak memory of one run in MiB",
            ));
        }
    };
    let views_key = join(prefix, "views");
    let entries = match entry.get("views") {
        None => return Err(missing(&views_key)),
        Some(Value::Array(entries)) if !entries.is_empty() => entries,
        Some(Value::Array(_)) => {
            return Err(ManifestError::new(
                views_key,
                "names no view: an implementation is compared under the views it declares; \
                 `views = [{ name = \"end\", required = true }]` compares every cell it states",
            ));
        }
        Some(_) => {
            return Err(ManifestError::new(
                views_key,
                "expected an array of tables, each a view",
            ));
        }
    };
    let mut views = Vec::<ViewSection>::new();
    for (index, view) in entries.iter().enumerate() {
        let key = format!("{views_key}[{index}]");
        let view = view_entry(table(view, &key)?, &key)?;
        if let Some(first) = views.iter().position(|other| other.name == view.name) {
            return Err(ManifestError::new(
                join(&key, "name"),
                format!(
                    "`{}` is declared twice ({views_key}[{first}] declares it first)",
                    view.name
                ),
            ));
        }
        views.push(view);
    }
    let calls = match entry.get("calls") {
        None => None,
        Some(value) => Some(calls_section(value, &join(prefix, "calls"))?),
    };
    if calls.is_some() && answers.is_none() {
        return Err(ManifestError::new(
            join(prefix, "calls"),
            "memoized calls are kept as records: declare `answers` beside `calls`",
        ));
    }
    Ok(ImplementationSection {
        name,
        command,
        given,
        auxiliary,
        answer_space,
        omits,
        identity,
        answers,
        calls,
        time_ms,
        memory_mb,
        serve,
        views,
        differences: Vec::new(),
    })
}

/// An `identity` table ([`IdentitySection`]) at `key`.
fn identity_section(value: &Value, key: &str) -> Result<IdentitySection, ManifestError> {
    let key = key.to_owned();
    let identity = table(value, &key)?;
    known_keys(identity, &key, &["file", "files", "env"])?;
    let env = identity_env(identity, &key)?;
    let files = if identity.contains_key("files") {
        if identity.contains_key("file") {
            return Err(ManifestError::new(
                key,
                "names the build by `file` or by `files`, not both",
            ));
        }
        let files = names(identity, &key, "files", "files")?;
        if files.is_empty() {
            return Err(ManifestError::new(
                join(&key, "files"),
                "names no file: the build is named by the files listed",
            ));
        }
        IdentityFiles::Files(files)
    } else {
        IdentityFiles::File(required_string(identity, &key, "file")?)
    };
    Ok(IdentitySection { files, env })
}

/// A command's argv at `key`: a nonempty array of nonempty strings.
fn command_words(words: Option<&Value>, key: &str) -> Result<Vec<String>, ManifestError> {
    Ok(match words {
        Some(Value::Array(words)) if !words.is_empty() => words
            .iter()
            .enumerate()
            .map(|(index, word)| match word {
                Value::String(word) if !word.is_empty() => Ok(word.clone()),
                _ => Err(ManifestError::new(
                    format!("{key}[{index}]"),
                    "expected a nonempty string, one word of the command",
                )),
            })
            .collect::<Result<Vec<_>, _>>()?,
        _ => {
            return Err(ManifestError::new(
                key,
                "expected a nonempty array of strings: the executable, then its arguments",
            ));
        }
    })
}

/// `calls` at `key` ([`CallsSection`]): its `identity`, required, and its `memory_mb`, a positive
/// integer where written.
fn calls_section(value: &Value, key: &str) -> Result<CallsSection, ManifestError> {
    let section = table(value, key)?;
    known_keys(section, key, &["identity", "memory_mb"])?;
    let identity = match section.get("identity") {
        None => return Err(missing(&join(key, "identity"))),
        Some(value) => identity_section(value, &join(key, "identity"))?,
    };
    let memory_mb = match section.get("memory_mb") {
        None => None,
        Some(Value::Integer(value)) if *value > 0 => Some(u64::try_from(*value).expect("positive")),
        Some(Value::Integer(_)) => {
            return Err(ManifestError::new(
                join(key, "memory_mb"),
                "must be positive: the peak memory of one conversation that makes calls, its \
                 backends included, in MiB (leave it out where unknown)",
            ));
        }
        Some(_) => {
            return Err(ManifestError::new(
                join(key, "memory_mb"),
                "expected an integer, the peak memory of one conversation that makes calls in MiB",
            ));
        }
    };
    Ok(CallsSection {
        identity,
        memory_mb,
    })
}

/// `identity.env`: the variables, as [`IdentitySection::env`] reads them; empty when absent. A
/// present list names at least one variable, and each is a name a process environment can hold
/// (no `=`, no NUL). Whether a variable is set is the command's to ask, when it reads the files.
fn identity_env(identity: &Table, key: &str) -> Result<Vec<String>, ManifestError> {
    let env = names(identity, key, "env", "environment variables")?;
    let env_key = join(key, "env");
    if identity.contains_key("env") && env.is_empty() {
        return Err(ManifestError::new(
            env_key,
            "names no variable: drop `env`, or name the variables whose files the build depends on",
        ));
    }
    if let Some(name) = env.iter().find(|name| name.contains(['=', '\0'])) {
        return Err(ManifestError::new(
            env_key,
            format!("`{name}` is no environment variable name: it holds `=` or NUL"),
        ));
    }
    Ok(env)
}

fn view_entry(entry: &Table, key: &str) -> Result<ViewSection, ManifestError> {
    let required = match entry.get("required") {
        None => false,
        Some(Value::Boolean(required)) => *required,
        Some(_) => {
            return Err(ManifestError::new(
                join(key, "required"),
                "expected a boolean",
            ));
        }
    };
    if entry.contains_key("projection") {
        if let Some(other) = entry
            .keys()
            .find(|other| !["projection", "required"].contains(&other.as_str()))
        {
            return Err(ManifestError::new(
                join(key, other),
                "a view naming a projection (`projection = NAME`) has `projection` and \
                 `required` only: its name and what it compares are the projection's",
            ));
        }
        let projection = nonblank(entry, key, "projection")?;
        // Resolved against the flow's projections once they are decoded ([`resolve_views`]).
        return Ok(ViewSection {
            name: projection.clone(),
            required,
            channels: None,
            accepts: false,
            front_end: serde_json::Map::new(),
            projection: Some(projection),
        });
    }
    known_keys(
        entry,
        key,
        &[
            "name", "required", "kind", "channels", "compare", "views", "observer",
        ],
    )?;
    let name = nonblank(entry, key, "name")?;
    let accepts = match entry.get("kind") {
        None => false,
        Some(Value::String(kind)) if kind == "accepts" => true,
        Some(_) => {
            return Err(ManifestError::new(
                join(key, "kind"),
                "expected \"accepts\" (an acceptance view); an end view and a trace view have no \
                 `kind`",
            ));
        }
    };
    if accepts
        && let Some(other) = ["channels"]
            .into_iter()
            .chain(VIEW_FRONT_END_KEYS)
            .find(|other| entry.contains_key(*other))
    {
        return Err(ManifestError::new(
            join(key, other),
            "an acceptance view (`kind = \"accepts\"`) compares whether each side accepts the \
             program, and has `name` and `required` only",
        ));
    }
    let channels = if entry.contains_key("channels") {
        // The two kinds of view share no key but `name` and `required`: `compare`, `views` and
        // `observer` say how two ends are compared, and a trace view compares no end.
        if let Some(other) = VIEW_FRONT_END_KEYS
            .into_iter()
            .find(|other| entry.contains_key(*other))
        {
            return Err(ManifestError::new(
                join(key, "channels"),
                format!(
                    "a view with `channels` is a trace view, which compares the channels' \
                     elements; `{other}` is an end view's, which compares cells of the end: \
                     declare two views"
                ),
            ));
        }
        Some(names(entry, key, "channels", "channel names")?)
    } else {
        None
    };
    let mut front_end = serde_json::Map::new();
    if entry.contains_key("compare") {
        let cells = names(entry, key, "compare", "cell names")?;
        if cells.is_empty() {
            return Err(ManifestError::new(
                join(key, "compare"),
                "names no cell: leave `compare` out to compare every cell the implementation \
                 states",
            ));
        }
        front_end.insert("compare".into(), serde_json::json!(cells));
    }
    for name in VIEW_FRONT_END_KEYS.into_iter().skip(1) {
        if let Some(value) = front_end_key(entry, key, name)? {
            front_end.insert(name.into(), value);
        }
    }
    Ok(ViewSection {
        name,
        required,
        channels,
        accepts,
        front_end,
        projection: None,
    })
}

/// Each view of `implementations` that names a projection, given the keys of the projection of
/// that name among `projections` (the flow's, the implicit `default` included).
///
/// # Errors
///
/// A view naming no projection of the flow, or one that compares an end and channels.
pub(super) fn resolve_views(
    implementations: &mut [ImplementationSection],
    projections: &[ProjectionSection],
) -> Result<(), ManifestError> {
    // The implementation that first names each snapshot projection: its snapshots
    // (`snapshots/<projection>/<case id>`) name no implementation, so one produces them.
    let mut snapshot_producers = BTreeMap::<String, usize>::new();
    for (index, implementation) in implementations.iter_mut().enumerate() {
        for (position, view) in implementation.views.iter_mut().enumerate() {
            let Some(name) = view.projection.clone() else {
                continue;
            };
            let key = format!("implementation[{index}].views[{position}].projection");
            let Some(projection) = projections
                .iter()
                .find(|projection| projection.name == name)
            else {
                return Err(ManifestError::new(
                    key,
                    format!(
                        "`{name}` is no projection of the flow (its projections: {})",
                        projections
                            .iter()
                            .map(|projection| format!("`{}`", projection.name))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                ));
            };
            // A definition-sourced metric counts the definition's run: nothing an implementation
            // answers is measured by it.
            if projection.is_definition_metric() {
                return Err(ManifestError::new(
                    key,
                    format!(
                        "the projection `{name}` counts the definition's run (`source = \
                         \"definition\"`), which measures nothing of the implementation: `run` \
                         judges mutants under it and `check` judges its values against their \
                         accepted baselines; a view names a projection of what the \
                         implementation answers"
                    ),
                ));
            }
            if projection.is_snapshot()
                && let Some(first) = snapshot_producers.get(&name).copied()
                && first != index
            {
                return Err(ManifestError::new(
                    key,
                    format!(
                        "the projection `{name}` is a snapshot, and implementation[{first}] \
                         names it first: its snapshots (`snapshots/{name}/<case id>`) hold one \
                         implementation's values, so each snapshot projection is named by one \
                         implementation"
                    ),
                ));
            }
            if projection.is_snapshot() {
                snapshot_producers.insert(name.clone(), index);
            }
            if projection.is_peers() && view.required {
                return Err(ManifestError::new(
                    format!("implementation[{index}].views[{position}].required"),
                    format!(
                        "the projection `{name}` has `relation = \"peers\"`, which is compared \
                         between implementations by `[[check]]` rather than against the \
                         definition: gate it on the `[[check]]` with `required = true` and leave \
                         `required` out of the implementation's view"
                    ),
                ));
            }
            // A host-dependent value is each run's alone, so no answer of such an implementation
            // is ever recorded: its records would be missing on every `--locked`.
            if projection.is_host_dependent() && implementation.answers.is_some() {
                return Err(ManifestError::new(
                    format!("implementation[{index}].answers"),
                    format!(
                        "the view `{name}` measures a host-dependent metric, whose value is this \
                         run's alone, so no answer of the implementation is recorded: leave \
                         `answers` out, or measure the metric under another implementation"
                    ),
                ));
            }
            // Only a gate makes a metric's regression a finding, so a required view without one
            // would decide nothing.
            if let Some(metric) = &projection.metric
                && metric.max_regression.is_none()
                && view.required
            {
                return Err(ManifestError::new(
                    format!("implementation[{index}].views[{position}].required"),
                    if metric.host_dependent {
                        format!(
                            "the projection `{name}` measures a host-dependent metric, which is \
                             reported only and decides no exit status: leave `required` out"
                        )
                    } else {
                        format!(
                            "the projection `{name}` measures a metric without \
                             `max_regression`, so no case of it is a finding: declare \
                             `max_regression` on the projection to gate it, or leave \
                             `required` out"
                        )
                    },
                ));
            }
            match projection.kind {
                ProjectionKind::Accepts => view.accepts = true,
                ProjectionKind::Trace => view.channels.clone_from(&projection.channels),
                // A metric view compares no cell and no channel: kink-flow judges it alone
                // (`crate::compare`), by the projection it names.
                ProjectionKind::Metric => {}
                ProjectionKind::End => {
                    if projection.channels.is_some() {
                        return Err(ManifestError::new(
                            key,
                            format!(
                                "the projection `{name}` compares the end's cells and channels, \
                                 and a view compares one of them: name an `end` projection \
                                 without `channels`, a `trace` projection or an `accepts` \
                                 projection"
                            ),
                        ));
                    }
                    view.front_end.clone_from(&projection.front_end);
                    if let Some(compare) = &projection.compare {
                        view.front_end
                            .insert("compare".into(), serde_json::json!(compare));
                    }
                }
            }
        }
    }
    Ok(())
}

/// A required string that is not blank.
fn nonblank(entry: &Table, prefix: &str, name: &str) -> Result<String, ManifestError> {
    let value = required_string(entry, prefix, name)?;
    if value.trim().is_empty() {
        return Err(ManifestError::new(join(prefix, name), "is blank"));
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::{IdentityFiles, IdentitySection, ImplementationSection};
    use crate::admit::InputFiles;
    use crate::compare::{
        CompareOptions, Judged, Question, TraceAnswer, TraceQuestion, Vocabulary, command,
    };
    use crate::manifest::{FlowManifest, Program};
    use k_rust::kore::ast::Pattern;
    use serde_json::{Value, json};
    use std::path::Path;

    const HEAD: &str = "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n";

    const OBSERVE: &str = "[[observe.point]]\nname = \"ticks\"\nbefore = [\"CALC.tick\"]\nstutter \
                           = \"count\"\ncells = [\"n\"]\n\n[[observe.log]]\nname = \
                           \"writes\"\ncell = \"bus\"\nat = [\"ticks\"]\n\n";

    /// A declaration as one was written before `protocol` and `channels` existed, with every
    /// key it could have.
    const V1: &str = "name = \"cpu\"\ncommand = [\"bin/cpu\", \"--kink\"]\ngiven = \
                      \"start\"\nomits = [\"k\"]\nidentity = { file = \"bin/cpu\" }\ntime_ms = \
                      5\nviews = [{ name = \"writes\", views = { bus = \"WritesView\" }, observer \
                      = \"p:views\", required = true }, { name = \"all\", compare = [\"pc\"] }]\n";

    /// The bytes of [`V1`]'s value as the build before `protocol` and `channels` wrote them
    /// (taken from that build): every document and lock that names the declaration holds them.
    const V1_VALUE: &str = r#"{"command":["bin/cpu","--kink"],"given":"start","identity":{"file":"bin/cpu"},"name":"cpu","omits":["k"],"time_ms":5,"views":[{"name":"writes","observer":"p:views","required":true,"views":{"bus":"WritesView"}},{"compare":["pc"],"name":"all","required":false}]}"#;

    fn decoded(text: &str) -> Result<FlowManifest, crate::ManifestError> {
        FlowManifest::decode(&format!("{HEAD}{text}"), Path::new("."))
    }

    fn one(text: &str) -> ImplementationSection {
        decoded(text).unwrap().implementations.remove(0)
    }

    /// An implementation `x` with `keys` before its `views`.
    fn x(keys: &str, views: &str) -> String {
        format!(
            "[[implementation]]\nname = \"x\"\n{keys}command = [\"x\"]\ngiven = \
             \"inputs\"\nviews = [{views}]\n"
        )
    }

    /// No key: every implementation speaks the one protocol.
    const V2: &str = "";

    #[test]
    fn a_declaration_without_a_trace_view_has_the_value_it_had() {
        let declared = one(&format!("[[implementation]]\n{V1}"));
        assert_eq!(serde_json::to_string(&declared.value()).unwrap(), V1_VALUE);
        assert!(declared.views.iter().all(|view| !view.is_trace()));
        assert_eq!(declared.declaration(None), Ok(()));
    }

    /// `memory_mb` is a positive integer, in the declared value as written and absent from it
    /// where undeclared, so a declaration without it has the value it had.
    #[test]
    fn memory_mb_is_a_positive_integer_in_the_value_where_written() {
        let end = "{ name = \"end\" }";
        let absent = one(&x(V2, end));
        assert_eq!(absent.memory_mb, None);
        assert!(absent.value().get("memory_mb").is_none());
        let set = one(&x("memory_mb = 16384\n", end));
        assert_eq!(set.memory_mb, Some(16384));
        assert_eq!(set.value()["memory_mb"], json!(16384));
        let mut without = set.value();
        without.as_object_mut().unwrap().remove("memory_mb");
        assert_eq!(without, absent.value());
        for (keys, refusal) in [
            (
                "memory_mb = 0\n",
                "implementation[0].memory_mb: must be positive: the peak memory of one run, in \
                 MiB (leave it out where unknown)",
            ),
            (
                "memory_mb = -1\n",
                "implementation[0].memory_mb: must be positive: the peak memory of one run, in \
                 MiB (leave it out where unknown)",
            ),
            (
                "memory_mb = 1.5\n",
                "implementation[0].memory_mb: expected an integer, the peak memory of one run \
                 in MiB",
            ),
            (
                "memory_mb = \"16G\"\n",
                "implementation[0].memory_mb: expected an integer, the peak memory of one run \
                 in MiB",
            ),
        ] {
            assert_eq!(
                decoded(&x(keys, end)).unwrap_err().to_string(),
                refusal,
                "{keys}"
            );
        }
    }

    /// `serve` is an argv as `command` is, and in no value: a declaration with it has the value
    /// it has without it, so adding it moves no document or lock.
    #[test]
    fn serve_is_an_argv_in_no_value() {
        let end = "{ name = \"end\" }";
        let absent = one(&x(V2, end));
        assert_eq!(absent.serve, None);
        let set = one(&x("serve = [\"bin/x\", \"--serve\"]\n", end));
        assert_eq!(
            set.serve,
            Some(vec!["bin/x".to_owned(), "--serve".to_owned()])
        );
        assert_eq!(set.value(), absent.value());
        for (keys, refusal) in [
            (
                "serve = []\n",
                "implementation[0].serve: expected a nonempty array of strings: the executable, \
                 then its arguments",
            ),
            (
                "serve = \"bin/x --serve\"\n",
                "implementation[0].serve: expected a nonempty array of strings: the executable, \
                 then its arguments",
            ),
            (
                "serve = [\"bin/x\", \"\"]\n",
                "implementation[0].serve[1]: expected a nonempty string, one word of the command",
            ),
        ] {
            assert_eq!(
                decoded(&x(keys, end)).unwrap_err().to_string(),
                refusal,
                "{keys}"
            );
        }
    }

    /// `calls.memory_mb` is a positive integer, in the declared `calls` value as written and
    /// absent from it where undeclared, so a declaration without it has the value it had.
    #[test]
    fn calls_memory_mb_is_a_positive_integer_in_the_value_where_written() {
        let end = "{ name = \"end\" }";
        let calls = |extra: &str| {
            format!(
                "identity = {{ file = \"x\" }}\nanswers = \"a\"\ncalls = {{ identity = {{ file = \
                 \"p\" }}{extra} }}\n"
            )
        };
        let absent = one(&x(&calls(""), end));
        assert_eq!(absent.calls.as_ref().unwrap().memory_mb, None);
        assert!(absent.value()["calls"].get("memory_mb").is_none());
        let set = one(&x(&calls(", memory_mb = 2048"), end));
        assert_eq!(set.calls.as_ref().unwrap().memory_mb, Some(2048));
        assert_eq!(set.value()["calls"]["memory_mb"], json!(2048));
        for (extra, refusal) in [
            (
                ", memory_mb = 0",
                "implementation[0].calls.memory_mb: must be positive: the peak memory of one \
                 conversation that makes calls, its backends included, in MiB (leave it out \
                 where unknown)",
            ),
            (
                ", memory_mb = \"2G\"",
                "implementation[0].calls.memory_mb: expected an integer, the peak memory of one \
                 conversation that makes calls in MiB",
            ),
        ] {
            assert_eq!(
                decoded(&x(&calls(extra), end)).unwrap_err().to_string(),
                refusal,
                "{extra}"
            );
        }
    }

    #[test]
    fn the_protocol_key_is_refused_naming_the_one_protocol() {
        let error = decoded(&x(
            "protocol = \"kink-implementation/6\"\n",
            "{ name = \"end\" }",
        ))
        .unwrap_err()
        .to_string();
        assert_eq!(
            error,
            "implementation[0].protocol: removed: kink speaks one protocol, \
             `kink-implementation/6`; remove the key"
        );
    }

    #[test]
    fn a_trace_view_is_in_the_declared_value() {
        let end = "{ name = \"end\", required = true }";
        let trace = "{ name = \"t\", channels = [\"writes\", \"ticks\"], required = true }";
        let traced = one(&format!("{OBSERVE}{}", x(V2, &format!("{end}, {trace}"))));
        assert_eq!(
            traced.declaration(decoded(OBSERVE).unwrap().observe.as_ref()),
            Ok(())
        );
        assert_eq!(
            traced.views[1].channels.as_deref(),
            Some(&["writes".to_owned(), "ticks".to_owned()][..])
        );
        assert!(traced.views[1].is_trace() && !traced.views[0].is_trace());
        assert_eq!(traced.trace_views().count(), 1);
        assert_eq!(
            traced.views[1].value(),
            json!({"name": "t", "required": true, "channels": ["writes", "ticks"]})
        );
        // A changed list of channels is another declaration.
        let other = one(&format!(
            "{OBSERVE}{}",
            x(
                V2,
                "{ name = \"t\", channels = [\"ticks\"], required = true }"
            )
        ));
        assert_ne!(other.views[0].value(), traced.views[1].value());
    }

    /// `answers` (kc3 R15) is a directory relative to the manifest's, in the declared value as
    /// written and absent from it where undeclared; it needs `identity`, which keys its records,
    /// and no view of a host-dependent metric, whose answers are never recorded.
    #[test]
    fn answers_name_a_directory_beside_the_flow_under_an_identity() {
        let end = "{ name = \"end\" }";
        let identity = "identity = { file = \"pin\" }\n";
        let recorded = one(&x(&format!("{identity}answers = \"answers\"\n"), end));
        assert_eq!(recorded.answers.as_deref(), Some("answers"));
        assert_eq!(recorded.value()["answers"], json!("answers"));
        let unrecorded = one(&x(identity, end));
        assert_eq!(unrecorded.answers, None);
        assert!(unrecorded.value().get("answers").is_none());
        for (keys, expected) in [
            (
                "answers = \"answers\"\n".to_owned(),
                "implementation[0].answers: a record is keyed by the build that answered",
            ),
            (
                format!("{identity}answers = \"/abs\"\n"),
                "implementation[0].answers: expected a directory relative",
            ),
            (
                format!("{identity}answers = \"\"\n"),
                "implementation[0].answers: must not be empty",
            ),
            (
                format!("{identity}answers = 3\n"),
                "implementation[0].answers",
            ),
        ] {
            let error = decoded(&x(&keys, end)).unwrap_err().to_string();
            assert!(error.starts_with(expected), "{keys}\n{error}");
        }
        let host = "[[projection]]\nname = \"wall\"\nkind = \"metric\"\nmetric = \"wall_ms\"\n\
                    direction = \"lower\"\nhost_dependent = true\n\n";
        let error = decoded(&format!(
            "{host}{}",
            x(
                &format!("{identity}answers = \"answers\"\n"),
                "{ projection = \"wall\" }"
            )
        ))
        .unwrap_err()
        .to_string();
        assert!(
            error.starts_with(
                "implementation[0].answers: the view `wall` measures a host-dependent"
            ),
            "{error}"
        );
        // Without `answers` the same view decodes.
        assert!(
            decoded(&format!(
                "{host}{}",
                x(identity, "{ projection = \"wall\" }")
            ))
            .is_ok()
        );
    }

    /// An identity of several files is its own form, in the declared value as written; one file
    /// is still `{ file }`, whose value is as it was.
    #[test]
    fn an_identity_names_one_file_or_several() {
        let end = "{ name = \"end\" }";
        let files = one(&x(
            "identity = { files = [\"adapter.sh\", \"pin.txt\"] }\n",
            end,
        ));
        assert_eq!(
            files.identity,
            Some(IdentitySection {
                files: IdentityFiles::Files(vec!["adapter.sh".to_owned(), "pin.txt".to_owned()]),
                env: Vec::new(),
            })
        );
        assert_eq!(
            files.value()["identity"],
            json!({"files": ["adapter.sh", "pin.txt"]})
        );
        let file = one(&x("identity = { file = \"adapter.sh\" }\n", end));
        assert_eq!(file.value()["identity"], json!({"file": "adapter.sh"}));
        let env = one(&x(
            "identity = { file = \"adapter.sh\", env = [\"BINDING\", \"OTHER\"] }\n",
            end,
        ));
        assert_eq!(env.identity.as_ref().unwrap().env, ["BINDING", "OTHER"]);
        assert_eq!(
            env.value()["identity"],
            json!({"file": "adapter.sh", "env": ["BINDING", "OTHER"]})
        );
        for (identity, expected) in [
            (
                "identity = { file = \"a\", files = [\"b\"] }\n",
                "implementation[0].identity: names the build by `file` or by `files`, not both",
            ),
            (
                "identity = { files = [] }\n",
                "implementation[0].identity.files: names no file",
            ),
            (
                "identity = { files = [\"a\", \"a\"] }\n",
                "implementation[0].identity.files: names `a` twice",
            ),
            (
                "identity = { files = \"a\" }\n",
                "implementation[0].identity.files: expected an array of files",
            ),
            (
                "identity = { file = \"a\", env = [] }\n",
                "implementation[0].identity.env: names no variable",
            ),
            (
                "identity = { file = \"a\", env = [\"B\", \"B\"] }\n",
                "implementation[0].identity.env: names `B` twice",
            ),
            (
                "identity = { file = \"a\", env = [\"A=B\"] }\n",
                "implementation[0].identity.env: `A=B` is no environment variable name",
            ),
            (
                "identity = { env = [\"B\"] }\n",
                "implementation[0].identity.file",
            ),
            (
                "identity = { digest = \"a\" }\n",
                "implementation[0].identity",
            ),
        ] {
            let error = decoded(&x(identity, end)).unwrap_err().to_string();
            assert!(error.starts_with(expected), "{identity}\n{error}");
        }
    }

    #[test]
    fn a_view_of_the_wrong_shape_does_not_decode() {
        for (views, expected) in [
            (
                "{ name = \"t\", channels = [\"ticks\"], compare = [\"pc\"] }",
                "implementation[0].views[0].channels: a view with `channels` is a trace view, \
                 which compares the channels' elements; `compare` is an end view's",
            ),
            (
                "{ name = \"t\", channels = [\"ticks\"], views = { bus = \"W\" } }",
                "implementation[0].views[0].channels: a view with `channels` is a trace view, \
                 which compares the channels' elements; `views` is an end view's",
            ),
            (
                "{ name = \"t\", channels = [\"ticks\"], observer = \"p:d\" }",
                "implementation[0].views[0].channels: a view with `channels` is a trace view, \
                 which compares the channels' elements; `observer` is an end view's",
            ),
            (
                "{ name = \"t\", channels = \"ticks\" }",
                "implementation[0].views[0].channels: expected an array of channel names",
            ),
            (
                "{ name = \"t\", channels = [1] }",
                "implementation[0].views[0].channels[0]: expected a nonempty string",
            ),
            (
                "{ name = \"t\", channels = [\"ticks\", \"ticks\"] }",
                "implementation[0].views[0].channels: names `ticks` twice",
            ),
        ] {
            let error = decoded(&format!("{OBSERVE}{}", x(V2, views)))
                .unwrap_err()
                .to_string();
            assert!(error.starts_with(expected), "{views}\n{error}");
        }
    }

    /// A front end that accepts every declaration and is asked nothing else: a refusal of the
    /// declaration comes before any run.
    struct Accepts;

    impl Vocabulary for Accepts {
        fn check(&self, _: &ImplementationSection) -> Result<(), String> {
            Ok(())
        }
        fn start(&self, _: &Pattern) -> Result<Value, String> {
            unreachable!("no run")
        }
        fn inputs(&self, _: &Program, _: &mut dyn InputFiles) -> Result<Value, String> {
            unreachable!("no run")
        }
        fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
            unreachable!("no run")
        }
        fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
            unreachable!("no run")
        }
        fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
            unreachable!("no run")
        }
        fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
            unreachable!("no run")
        }
    }

    #[test]
    fn compare_refuses_a_declaration_that_is_none_of_the_flow() {
        let trace = "{ name = \"t\", channels = [\"ticks\"] }";
        for (text, expected) in [
            (
                x(V2, trace),
                "implementation `x`: views[0].channels: the view `t` compares channels of \
                 [observe], and the flow declares none",
            ),
            (
                format!(
                    "{OBSERVE}{}",
                    x(
                        V2,
                        "{ name = \"end\" }, { name = \"t\", channels = [\"ticks\", \"tocks\"] }"
                    )
                ),
                "implementation `x`: views[1].channels[1]: `tocks` is no channel of [observe] \
                 (its channels: `ticks`, `writes`)",
            ),
            (
                format!("{OBSERVE}{}", x(V2, "{ name = \"t\", channels = [] }")),
                "implementation `x`: views[0].channels: names no channel",
            ),
        ] {
            let manifest = decoded(&text).unwrap();
            let document = command(&manifest, &CompareOptions::default(), Some(&Accepts));
            let refusal = &document["refusal"];
            assert_eq!(refusal["stage"], "implementation", "{text}\n{document}");
            assert_eq!(refusal["reason"], "declaration", "{text}\n{document}");
            let detail = refusal["detail"].as_str().unwrap();
            assert!(detail.starts_with(expected), "{text}\n{detail}");
            assert!(document["rows"].as_array().unwrap().is_empty());
        }
    }

    /// A view may name a projection of the flow, `{ projection = NAME, required = BOOL }`
    /// (projections package, PJ-10): its name is the projection's, and decoding gives it the
    /// projection's keys, so compare reads it as it reads a view written inline.
    #[test]
    fn a_view_naming_a_projection_is_resolved_to_its_keys() {
        let projections = "[[projection]]\nname = \"regs\"\ncompare = [\"regs\"]\nviews = { regs \
                           = \"RegsView\" }\nobserver = \"p:views\"\n\n[[projection]]\nname = \
                           \"a\"\nkind = \"accepts\"\n\n[[projection]]\nname = \"t\"\nkind = \
                           \"trace\"\nchannels = [\"ticks\"]\n\n[[projection]]\nname = \
                           \"all\"\n\n";
        let manifest = decoded(&format!(
            "{OBSERVE}{projections}{}",
            x(
                V2,
                "{ projection = \"regs\", required = true }, { projection = \"a\" }, \
                 { projection = \"t\", required = true }, { projection = \"all\" }, \
                 { name = \"end\" }"
            )
        ))
        .unwrap();
        let views = &manifest.implementations[0].views;
        let names = views
            .iter()
            .map(|view| view.name.as_str())
            .collect::<Vec<_>>();
        assert_eq!(names, ["regs", "a", "t", "all", "end"]);
        assert!(views[0].is_end() && views[0].required);
        assert_eq!(
            views[0].value(),
            json!({
                "name": "regs", "required": true, "projection": "regs", "compare": ["regs"],
                "views": {"regs": "RegsView"}, "observer": "p:views",
            })
        );
        assert!(views[1].accepts && !views[1].required);
        assert_eq!(
            views[1].value(),
            json!({"name": "a", "required": false, "projection": "a", "kind": "accepts"})
        );
        assert!(views[2].is_trace());
        assert_eq!(views[2].channels, Some(vec!["ticks".to_owned()]));
        // A projection without `compare` compares every observable cell; the view says which
        // projection it is, unlike a view written inline, which compares every cell stated.
        assert!(views[3].is_end() && views[3].front_end.is_empty());
        assert_eq!(views[3].projection.as_deref(), Some("all"));
        assert_eq!(views[4].projection, None);
        assert_eq!(views[4].value(), json!({"name": "end", "required": false}));
        assert_eq!(
            manifest.implementations[0].declaration(manifest.observe.as_ref()),
            Ok(())
        );
        // The implicit `default` of a flow without projections and without `[observe]` is an
        // end view of every observable cell.
        let default = one(&x("", "{ projection = \"default\", required = true }"));
        assert!(default.views[0].is_end() && default.views[0].front_end.is_empty());
        assert_eq!(default.views[0].name, "default");
    }

    #[test]
    fn a_view_naming_no_projection_of_one_view_kind_does_not_decode() {
        let end_and_channels =
            "[[projection]]\nname = \"both\"\ncompare = [\"pc\"]\nchannels = [\"ticks\"]\n\n";
        for (text, expected) in [
            (
                x("", "{ projection = \"nope\" }"),
                "implementation[0].views[0].projection: `nope` is no projection of the flow (its \
                 projections: `default`)",
            ),
            (
                x("", "{ projection = \"default\", name = \"d\" }"),
                "implementation[0].views[0].name: a view naming a projection",
            ),
            (
                x("", "{ projection = \"default\", compare = [\"pc\"] }"),
                "implementation[0].views[0].compare: a view naming a projection",
            ),
            (
                x("", "{ projection = \"default\" }, { name = \"default\" }"),
                "implementation[0].views[1].name: `default` is declared twice",
            ),
            (
                format!(
                    "{OBSERVE}{end_and_channels}{}",
                    x(V2, "{ projection = \"both\" }")
                ),
                "implementation[0].views[0].projection: the projection `both` compares the end's \
                 cells and channels",
            ),
            // With `[observe]`, the implicit default compares the end and every channel.
            (
                format!("{OBSERVE}{}", x(V2, "{ projection = \"default\" }")),
                "implementation[0].views[0].projection: the projection `default` compares the \
                 end's cells and channels",
            ),
        ] {
            let error = decoded(&text).unwrap_err().to_string();
            assert!(error.starts_with(expected), "{text}\n{error}");
        }
    }

    /// An acceptance view (`kind = "accepts"`) has `name` and `required` only, and is no longer
    /// refused before any run over a definition that declares no `finished` end (projections
    /// PJ-02, RTB-1): its programs are judged where the definition's ends decide acceptance.
    #[test]
    fn an_acceptance_view_is_declared_and_not_refused_without_a_finished_end() {
        let manifest = decoded(&x(
            "",
            "{ name = \"a\", kind = \"accepts\", required = true }",
        ))
        .unwrap();
        let view = &manifest.implementations[0].views[0];
        assert!(view.accepts && !view.is_end() && !view.is_trace());
        assert_eq!(
            view.value(),
            json!({"name": "a", "required": true, "kind": "accepts"})
        );
        for (views, expected) in [
            (
                "{ name = \"a\", kind = \"accepts\", compare = [\"n\"] }",
                "implementation[0].views[0].compare: an acceptance view",
            ),
            (
                "{ name = \"a\", kind = \"accepts\", channels = [\"ticks\"] }",
                "implementation[0].views[0].channels: an acceptance view",
            ),
            (
                "{ name = \"a\", kind = \"end\" }",
                "implementation[0].views[0].kind: expected \"accepts\"",
            ),
        ] {
            let error = decoded(&x("", views)).unwrap_err().to_string();
            assert!(error.starts_with(expected), "{views}\n{error}");
        }
        let document = command(&manifest, &CompareOptions::default(), Some(&Accepts));
        // RTB-1: the definition's missing `finished` end refuses nothing before the runs, where
        // ends at the stop and declared refusals still decide acceptance; the command goes on
        // to the specification (which this manifest names no file of).
        assert!(document["refusal"].is_null(), "{document}");
        assert_eq!(document["spec"]["stage"], "load", "{document}");
    }
}
