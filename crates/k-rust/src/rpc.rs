//! The KORE JSON-RPC 2.0 server: JSON framing, the FIFO of in-flight requests, fault and log vocabularies, and Booster-compatible response shaping. Every backend operation goes through `Backend`.
//!
//! ```toml algorithm
//! id = "rpc.json.decode"
//! name = "JSON-RPC request decoding"
//! sites = ["read_json_message", "decode_params"]
//! variable = "B = request bytes; N = KORE pattern nodes"
//! no_counter = "request decoding has no dedicated input counter"
//! span = "per call"
//! invariant = "parameter decoding preserves the KORE JSON v1 pattern and rejects malformed input"
//!
//! [[cost]]
//! mode = "request decode"
//! bound = "O(B + N) to frame and parse the JSON envelope and decode its KORE parameters"
//! ```
//!
//! ```toml algorithm
//! id = "rpc.json.encode"
//! name = "JSON-RPC response encoding"
//! sites = ["encode_kore_source", "encode_kore_source_raw", "encode_substitution_source",
//!     "RpcValue::to_json_string"]
//! variable = "N = expanded KORE pattern nodes; B = response bytes"
//! counters = ["RpcJsonNodesWritten", "RpcJsonDistinctNodes", "RpcJsonBytesWritten"]
//! span = "per call"
//! invariant = "the response serializes the same KORE JSON v1 values counted at the pattern source"
//!
//! [[cost]]
//! mode = "response encode"
//! bound = "O(N + B) to write KORE JSON from PatternSource and serialize the response"
//! ```

use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    io::{self, BufWriter, Read, Write},
    net::{TcpListener, TcpStream, ToSocketAddrs},
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

#[cfg(test)]
use k_rust::backend::BackendOptions;
use k_rust::backend::{
    Backend, BackendError, OpenPointNames, OpenPointsKindOutput, execution as backend_execution,
    implication as backend_implication,
    simplification::{self as backend_simplification, request_literals},
};
use k_rust::kore::{
    ast::Pattern as KorePattern, codec as kore_codec, json as kore_json, parser::parse_module,
    validity::Violation,
};
use k_rust::names::WellKnownSymbol;
use k_rust_backend::{
    definition::{BackendDefinition, DefinitionError, PatternOrPredicate},
    evaluation::{EvaluationMode, EvaluationScope},
    externalize,
    fresh::RequestNames,
    implication::{
        Bindings, ImplicationError, ImplicationRequestError, ImplicationStatus, ImplicationVerdict,
        Side, SpecialConsequent, bottom_antecedent, check_negated_consequent,
        grade_bottom_consequent, special_consequent, validate_request,
    },
    matching::SortGraph,
    model::model_of,
    nesting,
    rewrite::{
        AppliedRule, ExecutionBranchMode, ExecutionMode, ExecutionOptions, HaltReason,
        IndeterminateReason, Pattern, TraceKind, UndecidedStep, substitute_predicates,
    },
    rule::{Predicate, RulePatternError, SentenceKey},
    session::{SessionError, module_id},
    simplify::{DEFAULT_MAX_SIMPLIFICATION_ITERATIONS, SimplificationError, SimplificationOptions},
    smt::{ModelResult, SmtError, SmtSolver},
    stop::{self, Stop, StopCause, Stoppable},
    substitution::{Substitution, extract_substitution, substitute},
    term::{
        Name as BackendName, Sort as BackendSort, Term, Variable,
        names::{
            FreshMarker, VariableProvenance, encode_variable_name, split_marker, with_fresh_marker,
        },
    },
};
#[cfg(feature = "measure")]
use k_rust_kore::measure::{self, Algorithm, Counter};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json, value::RawValue};

#[cfg(test)]
use k_rust_backend::session::BackendSession;

mod framing;

use framing::{Frame, Outcome, RequestMembers, Scanner};

const JSON_RPC_VERSION: &str = "2.0";
const CONNECTION_STACK_SIZE: usize = 64 * 1024 * 1024;

#[cfg(all(feature = "measure", unix))]
static SHUTDOWN_REQUESTED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

#[cfg(all(feature = "measure", unix))]
extern "C" fn request_shutdown(_: libc::c_int) {
    SHUTDOWN_REQUESTED.store(true, std::sync::atomic::Ordering::Relaxed);
}
/// A connection's session ends when its reader stops (end of stream or a read error); its
/// requests are then cancelled. A peer that vanishes without closing (crash, lost network)
/// produces neither until the operating system gives up on it, so accepted sockets carry two
/// bounds on how long the OS keeps a silent peer:
/// - TCP keepalive, which only probes a connection with nothing in flight: after
///   `KEEPALIVE_IDLE` without traffic the OS sends a probe every `KEEPALIVE_INTERVAL`, and after
///   `KEEPALIVE_RETRIES` unanswered probes the pending read fails, at most
///   `KEEPALIVE_IDLE + KEEPALIVE_RETRIES * KEEPALIVE_INTERVAL` = 25 s after the peer's last segment.
/// - `TCP_USER_TIMEOUT` = `UNACKNOWLEDGED_DATA_TIMEOUT` (Linux and Android), which covers the case
///   keepalive skips: while response bytes sent to the peer stay unacknowledged the OS retransmits
///   instead of probing, and the connection fails once data has stayed unacknowledged for 25 s,
///   rather than when retransmission gives up (about 15 minutes with the Linux default
///   `tcp_retries2`). It also fails a live client whose receive window has stayed full for 25 s,
///   i.e. one that stopped reading a response larger than the socket buffers.
///
/// The two timers do not overlap: `TCP_USER_TIMEOUT` counts from the first transmission of the
/// oldest unacknowledged segment, and keepalive stops probing once data is in flight. On those
/// systems a silent vanished peer is therefore detected about 25 s after the later of its last
/// segment and the first transmission of a response segment it has not acknowledged. Such a
/// response can only be sent before keepalive has failed the connection, so the worst case is
/// under 50 s after the peer falls silent (a response sent 20 s after it: about 45 s). Elsewhere
/// the in-flight case waits for the OS retransmission limit.
/// A live idle client costs one empty segment each way per `KEEPALIVE_IDLE`.
const KEEPALIVE_IDLE: Duration = Duration::from_secs(10);
const KEEPALIVE_INTERVAL: Duration = Duration::from_secs(5);
const KEEPALIVE_RETRIES: u32 = 3;
#[cfg(any(target_os = "linux", target_os = "android"))]
const UNACKNOWLEDGED_DATA_TIMEOUT: Duration = Duration::from_secs(
    KEEPALIVE_IDLE.as_secs() + KEEPALIVE_RETRIES as u64 * KEEPALIVE_INTERVAL.as_secs(),
);

pub(super) struct RpcService {
    backend: Backend,
    /// The definitions (by address) whose load-time warnings were printed: each module's
    /// definition is internalized once per session and warned about once
    /// (`backend::execution::value_claim_warnings`).
    warned: BTreeSet<usize>,
    /// The answer of the text of each definition (by address) a request whose answer presumes a
    /// model ran over, read once per definition (`backend::execution::TextAnswer`,
    /// [`Self::text_answer`]).
    text_answers: BTreeMap<usize, k_rust::backend::execution::TextAnswer>,
    /// What the theory of each definition (by address) answers in each reading mode before any
    /// request's own work, read once per definition and mode ([`Self::theory_answer`]).
    theory_answers: std::collections::HashMap<
        (usize, k_rust::k_rust_backend::open_point::ReadingMode),
        Option<k_rust::direct_answer::DirectRecord>,
    >,
    /// The floor of the reading mode of an `execute` request: the server's `--strict-readings`
    /// makes every request strict, whatever its `reading-mode` names.
    reading_mode: k_rust::backend::ReadingModeArg,
}

#[derive(Debug)]
enum RpcValue {
    Plain(Value),
    Raw(String),
    Array(Vec<Self>),
    Object(BTreeMap<String, Self>),
}

impl From<Value> for RpcValue {
    fn from(value: Value) -> Self {
        Self::Plain(value)
    }
}

impl RpcValue {
    fn object<K: Into<String>, I: IntoIterator<Item = (K, Self)>>(fields: I) -> Self {
        Self::Object(
            fields
                .into_iter()
                .map(|(key, value)| (key.into(), value))
                .collect(),
        )
    }

    #[cfg(test)]
    fn into_value(self) -> Value {
        serde_json::from_str(&self.to_json_string()).unwrap()
    }

    /// The compact JSON text of this value, written with an explicit work stack: a response
    /// carries KORE of any depth, also as plain JSON values, whose own serialization recurses.
    /// The text is what `serde_json` writes for the same values.
    fn to_json_string(&self) -> String {
        enum Task<'a> {
            Value(&'a RpcValue),
            Json(&'a Value),
            Text(&'static [u8]),
            Key(&'a str),
        }

        let mut output = Vec::new();
        let mut stack = vec![Task::Value(self)];
        while let Some(task) = stack.pop() {
            match task {
                Task::Text(text) => output.extend_from_slice(text),
                Task::Key(key) => {
                    serde_json::to_writer(&mut output, key).expect("writing to a Vec cannot fail");
                }
                Task::Value(Self::Plain(value)) | Task::Json(value) => match value {
                    Value::Array(values) => {
                        stack.push(Task::Text(b"]"));
                        for (index, value) in values.iter().enumerate().rev() {
                            stack.push(Task::Json(value));
                            if index != 0 {
                                stack.push(Task::Text(b","));
                            }
                        }
                        stack.push(Task::Text(b"["));
                    }
                    Value::Object(fields) => {
                        stack.push(Task::Text(b"}"));
                        for (index, (key, value)) in fields.iter().enumerate().rev() {
                            stack.push(Task::Json(value));
                            stack.push(Task::Text(b":"));
                            stack.push(Task::Key(key));
                            if index != 0 {
                                stack.push(Task::Text(b","));
                            }
                        }
                        stack.push(Task::Text(b"{"));
                    }
                    Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {
                        serde_json::to_writer(&mut output, value)
                            .expect("JSON-RPC responses are serializable");
                    }
                },
                Task::Value(Self::Raw(json)) => output.extend_from_slice(json.as_bytes()),
                Task::Value(Self::Array(values)) => {
                    stack.push(Task::Text(b"]"));
                    for (index, value) in values.iter().enumerate().rev() {
                        stack.push(Task::Value(value));
                        if index != 0 {
                            stack.push(Task::Text(b","));
                        }
                    }
                    stack.push(Task::Text(b"["));
                }
                Task::Value(Self::Object(fields)) => {
                    stack.push(Task::Text(b"}"));
                    for (index, (key, value)) in fields.iter().enumerate().rev() {
                        stack.push(Task::Value(value));
                        stack.push(Task::Text(b":"));
                        stack.push(Task::Key(key));
                        if index != 0 {
                            stack.push(Task::Text(b","));
                        }
                    }
                    stack.push(Task::Text(b"{"));
                }
            }
        }
        String::from_utf8(output).expect("JSON serialization emits UTF-8")
    }

    /// Drop this value with an explicit work stack: dropping a plain JSON value recurses once
    /// per level of it.
    fn release(self) {
        enum Part {
            Value(RpcValue),
            Json(Value),
        }

        let mut stack = vec![Part::Value(self)];
        // Each pop moves the children of the popped value onto the stack and drops it without
        // them, so every drop is shallow and the loop ends when every part has been dropped.
        while let Some(part) = stack.pop() {
            match part {
                Part::Value(Self::Plain(value)) | Part::Json(value) => match value {
                    Value::Array(values) => stack.extend(values.into_iter().map(Part::Json)),
                    Value::Object(fields) => {
                        stack.extend(fields.into_iter().map(|(_, value)| Part::Json(value)));
                    }
                    Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
                },
                Part::Value(Self::Raw(_)) => {}
                Part::Value(Self::Array(values)) => {
                    stack.extend(values.into_iter().map(Part::Value));
                }
                Part::Value(Self::Object(fields)) => {
                    stack.extend(fields.into_values().map(Part::Value));
                }
            }
        }
    }
}

#[derive(Debug)]
struct RpcFault {
    code: i64,
    message: String,
    data: Option<RpcValue>,
}

/// `Kore.JsonRpc.Error.JsonRpcBackendError`; the discriminant is the wire code.
#[derive(Clone, Copy, Debug)]
#[repr(i64)]
#[allow(dead_code)]
enum BackendErrorKind {
    CouldNotParsePattern = 1,
    CouldNotVerifyPattern = 2,
    CouldNotFindModule = 3,
    ImplicationCheckError = 4,
    SmtSolverError = 5,
    Aborted = 6,
    MultipleStates = 7,
    InvalidModule = 8,
    DuplicateModuleName = 9,
}

impl BackendErrorKind {
    fn message(self) -> &'static str {
        match self {
            Self::CouldNotParsePattern => "Could not parse pattern",
            Self::CouldNotVerifyPattern => "Could not verify pattern",
            Self::CouldNotFindModule => "Could not find module",
            Self::ImplicationCheckError => "Implication check error",
            Self::SmtSolverError => "Smt solver error",
            Self::Aborted => "Aborted",
            Self::MultipleStates => "Multiple states",
            Self::InvalidModule => "Invalid module",
            Self::DuplicateModuleName => "Duplicate module name",
        }
    }
}

/// The shipped server's error detail object, with unavailable context omitted.
#[derive(Debug, Serialize)]
struct ErrorDetail {
    error: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    context: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    term: Option<Value>,
}

impl ErrorDetail {
    fn message(error: impl Into<String>) -> Self {
        Self {
            error: error.into(),
            context: None,
            term: None,
        }
    }
}

#[derive(Debug)]
struct KoreJson(KorePattern);

impl<'de> Deserialize<'de> for KoreJson {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        k_rust::backend::deserialize_kore_pattern(deserializer).map(Self)
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct ExecuteParams {
    state: KoreJson,
    #[serde(default)]
    max_depth: Option<u64>,
    /// k-rust extension to the upstream kore-rpc execute parameters.
    #[serde(default)]
    max_simplification_iterations: Option<usize>,
    #[serde(default)]
    module: Option<String>,
    #[serde(default)]
    cut_point_rules: Vec<String>,
    #[serde(default)]
    terminal_rules: Vec<String>,
    /// k-rust extension: the arrival at a stop of `cut-point-rules` or `terminal-rules` at which
    /// the run ends (absent: its first), as `ExecuteRequest::stop_count`; the answer then
    /// reports the arrivals the run counted as `stops`.
    #[serde(default)]
    stop_count: Option<std::num::NonZeroU64>,
    #[serde(default)]
    moving_average_step_timeout: bool,
    #[serde(default)]
    step_timeout: Option<u64>,
    #[serde(default)]
    assume_state_defined: bool,
    #[serde(default)]
    log_successful_rewrites: bool,
    #[serde(default)]
    log_failed_rewrites: bool,
    #[serde(default)]
    booster_only: bool,
    #[serde(default)]
    haskell_logging: Vec<String>,
    /// k-rust extension: `"proof"` (the default) or `"execution"`. `execute` is the step
    /// primitive of external provers, which decide a claim with `implies` on the states it
    /// returns, so by default it computes only consequences of the definition: `keys_list`,
    /// `values` and `Set2List` of two or more items stay unevaluated. `"execution"` runs a
    /// program, listing them in k-rust's documented order; its states must not feed a proof.
    #[serde(default)]
    evaluation_mode: EvaluationModeParam,
    /// k-rust extension: `"default"` (when absent) or `"strict"`, how the run reads the
    /// parameters of KCore's registry (`k_rust::backend::ReadingModeArg`). A server started
    /// with `kore-rpc --strict-readings` answers every request strictly, whatever this names. In
    /// default mode the answer lists the readings the run took as `readings` (and each next
    /// state those of its own work); in strict mode the run stops at a step depending on one,
    /// taking no reading of it (`aborted` with the extension field `open-point`).
    #[serde(default)]
    reading_mode: Option<k_rust::backend::ReadingModeArg>,
    /// k-rust extension: the readings of KCore's registry the state rests on, each
    /// `{parameter, reading}` as the registry names it (`k_rust::backend::StartReadingArg`):
    /// the `readings` a configure step returned beside the start it built
    /// (`k_rust::kompile::program_start`, the napi binding's `kompiledStart`), passed along
    /// unchanged. The run takes them at its start (`ExecutionOptions::start_readings`): in
    /// default mode every result records them; in strict mode the state stops at the start at
    /// the first one's point, taking no reading of it. Absent, the state is as written and rests
    /// on no reading. A pair naming no reading of a registry parameter is refused before the run
    /// (`k_rust::backend::request_start_readings`).
    #[serde(default)]
    start_readings: Vec<k_rust::backend::StartReadingArg>,
}

/// The `evaluation-mode` of an `execute` request (`k_rust_backend::evaluation::EvaluationMode`).
#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum EvaluationModeParam {
    #[default]
    Proof,
    Execution,
}

impl From<EvaluationModeParam> for EvaluationMode {
    fn from(mode: EvaluationModeParam) -> Self {
        match mode {
            EvaluationModeParam::Proof => Self::Proof,
            EvaluationModeParam::Execution => Self::Execution,
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct SimplifyParams {
    // Standalone simplify deliberately remains unbounded for Kore fallback parity.
    state: KoreJson,
    #[serde(default)]
    module: Option<String>,
    #[serde(default)]
    booster_only: bool,
    #[serde(default)]
    haskell_logging: Vec<String>,
    /// k-rust extension: the reading mode, as for `execute` ([`ExecuteParams`]).
    #[serde(default)]
    reading_mode: Option<k_rust::backend::ReadingModeArg>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct ImpliesParams {
    antecedent: KoreJson,
    consequent: KoreJson,
    #[serde(default)]
    module: Option<String>,
    #[serde(default)]
    assume_defined: bool,
    #[serde(default)]
    booster_only: bool,
    #[serde(default)]
    haskell_logging: Vec<String>,
    /// k-rust extension: the reading mode, as for `execute` ([`ExecuteParams`]).
    #[serde(default)]
    reading_mode: Option<k_rust::backend::ReadingModeArg>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct AddModuleParams {
    module: String,
    #[serde(default)]
    name_as_id: bool,
    #[serde(default)]
    haskell_logging: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct GetModelParams {
    state: KoreJson,
    #[serde(default)]
    module: Option<String>,
    #[serde(default)]
    booster_only: bool,
    #[serde(default)]
    haskell_logging: Vec<String>,
}

impl RpcFault {
    fn cancelled() -> Self {
        Self {
            code: -32000,
            message: "Request cancelled".into(),
            data: Some(Value::Null.into()),
        }
    }

    fn cancel_not_supported() -> Self {
        Self {
            code: -32601,
            message: "Cancel not supported".into(),
            data: None,
        }
    }

    fn invalid_request(data: Option<RpcValue>) -> Self {
        Self {
            code: -32600,
            message: "Invalid request".into(),
            data,
        }
    }

    fn invalid_params(data: Option<RpcValue>) -> Self {
        Self {
            code: -32602,
            message: "Invalid params".into(),
            data,
        }
    }

    fn backend_error(kind: BackendErrorKind, data: Value) -> Self {
        Self {
            code: kind as i64,
            message: kind.message().into(),
            data: Some(data.into()),
        }
    }

    fn verify(details: Vec<ErrorDetail>) -> Self {
        Self::backend_error(
            BackendErrorKind::CouldNotVerifyPattern,
            serde_json::to_value(details).expect("error details are serializable"),
        )
    }

    fn invalid_module(detail: ErrorDetail) -> Self {
        Self::backend_error(
            BackendErrorKind::InvalidModule,
            serde_json::to_value(detail).expect("error details are serializable"),
        )
    }

    fn aborted(error: impl Into<String>) -> Self {
        Self::backend_error(BackendErrorKind::Aborted, Value::String(error.into()))
    }

    fn runtime(error: impl Into<String>, term: Option<&Term>) -> Self {
        let mut data = Map::from_iter([("error".into(), Value::String(error.into()))]);
        if let Some(term) = term {
            let term = kore_json::to_value(&externalize::term(term)).unwrap_or_else(|error| {
                json!({ "encoding-error": format!("could not encode runtime-error term: {error}") })
            });
            data.insert("term".into(), term);
        }
        Self {
            code: -32002,
            message: "Runtime error".into(),
            data: Some(Value::Object(data).into()),
        }
    }

    fn implication(error: impl Into<String>, context: Vec<String>) -> Self {
        let detail = ErrorDetail {
            error: error.into(),
            context: Some(context),
            term: None,
        };
        Self::backend_error(
            BackendErrorKind::ImplicationCheckError,
            serde_json::to_value(detail).expect("error details are serializable"),
        )
    }

    fn module(module: &str, _error: impl ToString) -> Self {
        Self::backend_error(
            BackendErrorKind::CouldNotFindModule,
            Value::String(module.into()),
        )
    }

    fn duplicate_module_name(module: String) -> Self {
        Self::backend_error(BackendErrorKind::DuplicateModuleName, Value::String(module))
    }

    fn into_response(self, id: RpcValue) -> RpcValue {
        let mut error = vec![
            ("code", RpcValue::Plain(Value::from(self.code))),
            ("message", RpcValue::Plain(Value::String(self.message))),
        ];
        if let Some(data) = self.data {
            error.push(("data", data));
        }
        RpcValue::object([
            ("error", RpcValue::object(error)),
            ("id", id),
            (
                "jsonrpc",
                RpcValue::Plain(Value::String(JSON_RPC_VERSION.into())),
            ),
        ])
    }

    #[cfg(test)]
    fn data_value(self) -> Option<Value> {
        self.data.map(RpcValue::into_value)
    }
}

impl From<BackendError> for RpcFault {
    fn from(error: BackendError) -> Self {
        Self::runtime(error.to_string(), None)
    }
}

/// The fault of a request whose work stopped before producing its answer, for every method and
/// for the operation boundary (`Backend::with_solver`): a cancelled request is the cancelled
/// fault; an exhausted stack, a hook module's exhausted resource and a failed solver prelude are
/// runtime errors with the cause's text. The stack fault ends this request only: the thread unwound to the request's entry, so
/// the connection keeps serving. A step deadline is armed only by `execute`'s and proofs' steps,
/// which publish it in-band ([`execute_stop_reason`]), so reaching a fault with one is a runtime
/// error that names it.
impl From<StopCause> for RpcFault {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn from(cause: StopCause) -> Self {
        match cause {
            StopCause::Cancelled => Self::cancelled(),
            StopCause::StackExhausted(_)
            | StopCause::HookExhausted { .. }
            | StopCause::SolverPrelude(_)
            | StopCause::Deadline(_)
            | StopCause::PollBound(_) => Self::runtime(cause.to_string(), None),
        }
    }
}

impl RpcService {
    #[cfg(test)]
    pub(super) fn new(session: BackendSession) -> Self {
        Self::with_backend(
            Backend::from_session(session, BackendOptions::DEFAULT, None)
                .expect("test backend should initialize"),
        )
    }

    pub(super) fn with_backend(backend: Backend) -> Self {
        Self {
            backend,
            warned: BTreeSet::new(),
            text_answers: BTreeMap::new(),
            theory_answers: std::collections::HashMap::new(),
            reading_mode: k_rust::backend::ReadingModeArg::Default,
        }
    }

    /// The service whose `execute` requests read the parameters of KCore's registry in `mode`
    /// unless a request names its own `reading-mode`.
    pub(super) fn with_reading_mode(mut self, mode: k_rust::backend::ReadingModeArg) -> Self {
        self.reading_mode = mode;
        self
    }

    /// The definition of `module`, selected and loaded; the first selection of each definition
    /// prints its value-claim warnings.
    fn ensure_module(&mut self, module: Option<&str>) -> Result<Arc<BackendDefinition>, RpcFault> {
        let requested = module.unwrap_or(self.backend.default_module()).to_owned();
        let definition = self
            .backend
            .select_definition(module)
            .map_err(|error| RpcFault::module(&requested, error))?;
        if self.warned.insert(Arc::as_ptr(&definition).addr()) {
            for warning in k_rust::backend::execution::value_claim_warnings(&definition) {
                eprintln!("{warning}");
            }
        }
        Ok(definition)
    }

    /// The answer of the text of `definition`, the definition of `module` [`Self::ensure_module`]
    /// selected, to a request whose answer presumes a model: "no model" by the sentences of the
    /// theory's own krust decides false of every model, and the refusal at the first it does not
    /// decide whose form refuses (`Backend::text_sentences`), read the first time such a request
    /// runs over the definition and kept for the session, answered in the request's reading mode
    /// `mode` (`TextAnswer::in_mode`): a strict request stops where the text's answer rests on a
    /// reading it does not take. The protocol names no readings, so none is granted. The kept
    /// answer is the mode-free one, since each request names its own mode. The readings the
    /// answer takes in default mode are listed on it (`TextAnswer::readings`), for the response.
    ///
    /// A request that runs from a state, `start` (`execute`), has the text read with it, as
    /// krun and kore-exec read their start (`Backend::text_sentences_from`): the start states
    /// that its pattern denotes the run's first state, so a symbol it applies is applied as an
    /// axiom applies it, toward a no-junk bound before the run and as t396's applier
    /// (`whole_text::read_sentences_from`). That answer depends on the state, so it is read for
    /// each such request and not kept (a8, RPCSTART ruling 1: a cache keyed by the symbols the
    /// start applies is a later performance step). A request with no start (`implies`,
    /// `get-model`) reads the text alone, kept per definition.
    fn text_answer(
        &mut self,
        module: Option<&str>,
        definition: &Arc<BackendDefinition>,
        mode: k_rust::k_rust_backend::open_point::ReadingMode,
        start: Option<&KorePattern>,
    ) -> Result<k_rust::backend::execution::TextAnswer, RpcFault> {
        let address = Arc::as_ptr(definition).addr();
        let found = match (start, self.text_answers.get(&address)) {
            (Some(start), _) => k_rust::backend::execution::TextAnswer::of(
                self.backend
                    .text_sentences_from(module, Some(start))
                    .map_err(|error| RpcFault::runtime(error.to_string(), None))?,
            ),
            (None, Some(found)) => found.clone(),
            (None, None) => {
                let found = k_rust::backend::execution::TextAnswer::of(
                    self.backend
                        .text_sentences(module)
                        .map_err(|error| RpcFault::runtime(error.to_string(), None))?,
                );
                self.text_answers.insert(address, found.clone());
                found
            }
        };
        Ok(found.in_mode(
            mode,
            &k_rust::k_rust_backend::open_point::NamedReadings::default(),
        ))
    }

    /// What the theory of `definition` (the definition of `module` [`Self::ensure_module`]
    /// selected) answers in the request's reading mode `mode` before any work of the request's
    /// own (`Backend::theory_no_model`), read once per definition and mode. The protocol names
    /// no readings, so none is granted.
    fn theory_answer(
        &mut self,
        module: Option<&str>,
        definition: &Arc<BackendDefinition>,
        mode: k_rust::k_rust_backend::open_point::ReadingMode,
    ) -> Result<Option<k_rust::direct_answer::DirectRecord>, RpcFault> {
        let key = (Arc::as_ptr(definition).addr(), mode);
        if let Some(found) = self.theory_answers.get(&key) {
            return Ok(found.clone());
        }
        let found = self
            .backend
            .theory_no_model(
                module,
                mode,
                &k_rust::k_rust_backend::open_point::NamedReadings::default(),
            )
            .map_err(|error| RpcFault::runtime(error.to_string(), None))?;
        self.theory_answers.insert(key, found.clone());
        Ok(found)
    }

    /// The answer of a request over `definition` in the reading mode `mode` by the theory, before
    /// the request's own work and whatever that work would answer, as `krun`'s run answers it
    /// (`execution::TextAnswer::over_theory`): where the theory's no model rests on a reading
    /// ([`Self::theory_answer`]) every claim holds vacuously and no model exists, so an
    /// `execute` state, an `invalid` implication or a `Sat` model there is a wrong value, and a
    /// `valid` implication or an `Unsat` predicate loses the record of the readings that no model
    /// rests on (k-rust-a8, THEORYROUTES, 2026-12-05). The protocol has no answer that says "no
    /// model", so the response is the runtime error a text's no model has in `execute`, and a
    /// strict request's is the stop's. `text` is the text's answer in `mode` as the request reads
    /// it (`execute`'s with its start, [`Self::text_answer`]); `None` for a request with no
    /// start, whose text is then read alone, and only where it is needed.
    ///
    /// Where `decided_false` holds, a sentence of the text's own decided false of every model
    /// answers "no model" first, whatever the theory answers and whatever the request's work
    /// would answer (`TextAnswer::decided_no_model`): `implies` answers it so over a `valid`
    /// verdict, which holds vacuously there (k-rust-a8, THEORYROUTES-2 ruling 1, 2026-12-05).
    /// `get-model` does not: its `Unsat` is the right and complete answer where the no model
    /// rests on no reading (ruling 2), and `execute` answers that no model after its run,
    /// joining the run's own records (`execution::withheld`).
    fn over_theory(
        &mut self,
        module: Option<&str>,
        definition: &Arc<BackendDefinition>,
        mode: k_rust::k_rust_backend::open_point::ReadingMode,
        (text, decided_false): (Option<&k_rust::backend::execution::TextAnswer>, bool),
    ) -> Result<(), RpcFault> {
        let theory = self.theory_answer(module, definition, mode)?;
        if theory.is_none() && !decided_false {
            return Ok(());
        }
        let read;
        let text = match text {
            Some(text) => text,
            None => {
                read = self.text_answer(module, definition, mode, None)?;
                &read
            }
        };
        if decided_false {
            text.decided_no_model()
                .map_err(|answer| RpcFault::runtime(answer.to_string(), None))?;
        }
        text.over_theory(theory)
            .map_err(|answer| RpcFault::runtime(answer.to_string(), None))
    }

    /// Handle one complete JSON-RPC message. Notifications intentionally produce no response.
    #[cfg(test)]
    pub(super) fn handle_line(&mut self, line: &str) -> Option<String> {
        self.handle_parsed(Frame::parse(line).as_ref())
    }

    /// Answers one framed message, `None` when it was not valid JSON.
    ///
    /// The message is never built into a JSON value: the envelope members the server reads are
    /// taken as raw text, `params` is decoded into the method's typed parameters, and a request
    /// echoed in an error is copied as text. So a message of any depth is answered or rejected
    /// without native recursion over the client's input.
    fn handle_parsed(&mut self, message: Option<&Frame>) -> Option<String> {
        let Some(message) = message else {
            let error = RpcFault {
                code: -32700,
                message: "Parse error".into(),
                data: None,
            };
            return Some(error.into_response(Value::Null.into()).to_json_string());
        };
        let response = match json_elements(message.value()) {
            Some(requests) if requests.is_empty() => Some(
                RpcFault::invalid_request(Some(RpcValue::Raw("[]".into())))
                    .into_response(Value::Null.into()),
            ),
            Some(requests) => {
                let responses = requests
                    .iter()
                    .filter_map(|request| {
                        with_request_members(request.get(), |members| {
                            self.handle_request(request.get(), members)
                        })
                    })
                    .collect::<Vec<_>>();
                (!responses.is_empty()).then_some(RpcValue::Array(responses))
            }
            None => self.handle_request(message.value(), message.members()),
        };
        response.map(|response| {
            #[cfg(feature = "measure")]
            let _span = measure::algorithm_span(Algorithm::RpcJsonEncode);
            let text = response.to_json_string();
            response.release();
            text
        })
    }

    /// Answers one request, given as its JSON text and its members (`None` when it is not an
    /// object or one of its member names does not decode).
    fn handle_request(
        &mut self,
        request: &str,
        members: Option<RequestMembers<'_>>,
    ) -> Option<RpcValue> {
        let invalid = || {
            Some(RpcFault::invalid_request(Some(echo(request))).into_response(Value::Null.into()))
        };
        let Some(RequestMembers {
            jsonrpc,
            method,
            id,
            params,
            haskell_logging,
        }) = members
        else {
            return invalid();
        };
        let id_present = id.is_some();
        let id = match id {
            None => Some(Value::Null),
            Some(id) => request_id(id),
        };
        let method = method.and_then(json_string);
        let (Some(id), Some(method)) = (id, method) else {
            return invalid();
        };
        if jsonrpc.and_then(json_string).as_deref() != Some(JSON_RPC_VERSION) {
            return invalid();
        }
        let result = self.dispatch(&method, params, haskell_logging);
        if !id_present {
            match result {
                Ok(result) => result.release(),
                Err(error) => error.data.into_iter().for_each(RpcValue::release),
            }
            return None;
        }
        Some(match result {
            Ok(result) => RpcValue::object([
                ("id", RpcValue::Plain(id)),
                (
                    "jsonrpc",
                    RpcValue::Plain(Value::String(JSON_RPC_VERSION.into())),
                ),
                ("result", result),
            ]),
            Err(error) => error.into_response(id.into()),
        })
    }

    /// Runs one method on its parameters' JSON text; `haskell_logging` is the `haskell-logging`
    /// member of the parameters.
    fn dispatch(
        &mut self,
        method: &str,
        params: Option<&str>,
        haskell_logging: Option<&str>,
    ) -> Result<RpcValue, RpcFault> {
        // A request stopped before it starts does not run. Once it runs, each method reports a
        // stop of its work as the stop's own fault, never by reinterpreting its result.
        stop::check().map_err(stopped_request)?;
        let requested_logs = haskell_logging
            .and_then(json_elements)
            .into_iter()
            .flatten()
            .filter_map(|entry| json_string(entry.get()))
            .collect::<Vec<_>>();
        let result = match method {
            "execute" => self.execute(decode_params(params)?),
            // The proof routes evaluate only consequences of the definition
            // (`k_rust_backend::evaluation`); `execute` takes its mode from its request.
            "simplify" => {
                let _proof = EvaluationScope::enter(EvaluationMode::Proof);
                self.simplify(decode_params(params)?)
            }
            "implies" => {
                let _proof = EvaluationScope::enter(EvaluationMode::Proof);
                self.implies(decode_params(params)?)
            }
            "add-module" => self.add_module(decode_params(params)?).map(Into::into),
            "get-model" => {
                let _proof = EvaluationScope::enter(EvaluationMode::Proof);
                self.get_model(decode_params(params)?).map(Into::into)
            }
            "cancel" => Err(RpcFault::cancel_not_supported()),
            _ => Err(RpcFault {
                code: -32601,
                message: "Method not found".into(),
                data: Some(Value::String(method.into()).into()),
            }),
        };
        result.map(|mut result| {
            attach_legacy_log_entries(method, &requested_logs, &mut result);
            result
        })
    }

    fn execute(&mut self, params: ExecuteParams) -> Result<RpcValue, RpcFault> {
        let ExecuteParams {
            state,
            max_depth,
            max_simplification_iterations,
            module,
            cut_point_rules,
            terminal_rules,
            stop_count,
            moving_average_step_timeout,
            step_timeout,
            assume_state_defined,
            log_successful_rewrites,
            log_failed_rewrites,
            booster_only,
            haskell_logging,
            evaluation_mode,
            reading_mode,
            start_readings,
        } = params;
        // The readings the state rests on are refused, naming the pair, before any work: a pair
        // naming no reading of a registry parameter is a malformed request.
        let start_readings =
            k_rust::backend::request_start_readings(&start_readings).map_err(|error| {
                RpcFault::invalid_params(Some(RpcValue::Plain(Value::String(format!(
                    "start-readings: {error}"
                )))))
            })?;
        // The server's mode is a floor: a server started with `--strict-readings` answers every
        // request strictly, whatever it names; a default server takes the request's.
        let reading_mode = match self.reading_mode {
            k_rust::backend::ReadingModeArg::Strict => k_rust::backend::ReadingModeArg::Strict,
            k_rust::backend::ReadingModeArg::Default => reading_mode.unwrap_or_default(),
        };
        let _booster_only = booster_only;
        let selected = self.ensure_module(module.as_deref())?;
        let syntax = state.0;
        // The text read with the request's state as the run's start, as received.
        let text = self.text_answer(
            module.as_deref(),
            &selected,
            reading_mode.into(),
            Some(&syntax),
        )?;
        // The theory's no model that rests on a reading answers before the run, whatever the
        // state holds ([`Self::over_theory`]); a sentence of the text decided false stands over
        // it, read from this request's text, its start included.
        self.over_theory(
            module.as_deref(),
            &selected,
            reading_mode.into(),
            (Some(&text), false),
        )?;
        // The run validates and internalizes the state with its builtin collections associated
        // and is sized for that form; a fault locates its pattern in the state as received.
        let associated = selected.associated_collections(&syntax);
        self.backend
            .with_solver_over(module.as_deref(), &[&associated], |definition, solver| {
                definition
                    .validate_executable_pattern(&associated)
                    .map_err(|error| pattern_fault(error, &syntax))?;
                // The run answers for a machine-integer literal its width cannot hold: in default
                // reading mode it takes the residue and records the reading (`readings`); in
                // strict mode the state stops, taking no reading of it.
                let evaluation: EvaluationMode = evaluation_mode.into();
                let literals = k_rust_backend::definition::RequestLiterals::new();
                let initial = definition
                    .admit_unverified(&associated, &[])
                    .for_execution(&literals)
                    .internalize_pattern()
                    .map_err(|error| pattern_fault(error, &syntax))?;
                let configuration_variables = pattern_variables(&initial);
                // RPC deliberately has no execution IO state. Console hooks stay unsupported until a
                // protocol owns branch-local input and structured transcripts.
                // Every state the run visits is watched for a coverage it meets (NJCOV-3,
                // `execution::TextAnswer::watching`).
                let (result, text) = text.watching(|| {
                    backend_execution::run(
                        definition,
                        initial,
                        ExecutionOptions {
                            max_depth: max_depth.unwrap_or(u64::MAX),
                            max_simplification_iterations: max_simplification_iterations
                                .unwrap_or(DEFAULT_MAX_SIMPLIFICATION_ITERATIONS),
                            mode: ExecutionMode::All,
                            branch_mode: ExecutionBranchMode::StopAtBranch,
                            cut_point_rules: cut_point_rules.into_iter().collect(),
                            terminal_rules: terminal_rules.into_iter().collect(),
                            stop_count: stop_count.unwrap_or(std::num::NonZeroU64::MIN),
                            step_timeout: step_timeout.map(Duration::from_millis),
                            moving_average_timeout: moving_average_step_timeout,
                            assume_initial_defined: assume_state_defined,
                            // The state as received: an executable state applies no alias, but every
                            // path names its request the same way.
                            request_names: RequestNames::of_received(&[&syntax]),
                            evaluation,
                            request_literals: literals.to_vec(),
                            reading_mode: reading_mode.into(),
                            start_readings,
                            ..ExecutionOptions::default()
                        },
                        solver,
                    )
                });
                // A contradicted claim on the run's path withholds its finals
                // (`execution::NoModel`): a ground `total` record leaves the definition no model,
                // a ground ceil axiom's record is a sentence of the text decided false (below),
                // and a non-ground record may leave the path no model, undecided. Either way
                // the request has no answer of the protocol's to give. Every `reason` names a
                // state the run stands at (`vacuous` asserts that state denotes nothing in a
                // model), which is no answer here, so the response is the runtime error an
                // answer the backend cannot give has, as an unsupported hook's is, its `error`
                // naming the answer's ticket and each claim of its kind and its `term` the first
                // of those claims' applications.
                //
                // A text that states a sentence of its own krust decides false of every model
                // has no model whatever the run reached, and its `error` names the sentence and
                // its entry beside any claim of the run that answers "no model". A text that
                // states one krust does not decide is refused at the text whatever the run
                // reached: only a decided "no model" stands before it, the answer under every
                // reading of the sentence. Its `error` names the refusal's ticket and the
                // sentence (`execution::withheld`). The `term` is the first application of the
                // run's claims of the answer's kind; a sentence of the text has none.
                //
                // A no-junk bound that bears on a symbol only where the run meets it refuses
                // where a leaf holds an application of it (NJONE-9 (2), `execution::met_in`),
                // a leaf that is a state the run met (`execution::met_at_halt`).
                let text = k_rust::backend::execution::met_in(
                    &text,
                    result
                        .leaves
                        .iter()
                        .filter(|leaf| k_rust::backend::execution::met_at_halt(&leaf.halt_reason))
                        .map(|leaf| &leaf.pattern),
                );
                if let Some(withheld) =
                    k_rust::backend::execution::withheld(&result.contradicted_claims, &text)
                {
                    let application = withheld
                        .downcast_ref::<k_rust::backend::execution::NoModel>()
                        .filter(|no_model| !no_model.claims.is_empty())
                        .and_then(|no_model| {
                            result.contradicted_claims.iter().find(|claim| {
                                k_rust::backend::execution::claim_answer(claim)
                                    == Some(no_model.answer)
                                    && k_rust::whole_text::refuted_ceil_axiom(claim).is_none()
                            })
                        })
                        .and_then(|claim| {
                            claim
                                .total()
                                .map(|total| &total.application)
                                .or_else(|| claim.ceil_equation().map(|ceil| &ceil.application))
                        });
                    return Err(RpcFault::runtime(withheld.to_string(), application));
                }
                // Stopping at branches follows one path. The only other leaves are pushed when a
                // step on that path is taken, so the path's own leaf is the last one: the
                // `Trivial` leaves of instances the step left without a defined successor, which
                // the protocol answers with one state cannot express, and the undecided leaves of
                // an open alternative beside the step's candidates (further successors of the
                // same instances the step does not name), which the answer lists.
                let mut leaves = result.leaves;
                let leaf = leaves
                    .pop()
                    .ok_or_else(|| RpcFault::runtime("execution produced no result", None))?;
                // k-rust extension: each open alternative a step on the path left beside the
                // candidate it went on with, as the state it stands at with the answer an
                // `aborted` leaf gives (`open-point`, `rule-id`, `readings`). Its presence says
                // the path is not every path from the state: the answer claims no complete
                // successor set.
                let open_alternatives = leaves
                    .iter()
                    .filter_map(|side| {
                        let undecided = match &side.halt_reason {
                            HaltReason::Indeterminate(reason) => {
                                UndecidedStep::Indeterminate(reason.clone())
                            }
                            HaltReason::Simplification(error) => {
                                UndecidedStep::Simplification(error.clone())
                            }
                            _ => return None,
                        };
                        Some(
                            execute_state(definition, &side.pattern, &configuration_variables).map(
                                |state| {
                                    with_undecided_answer(state, &undecided, &side.readings(), true)
                                },
                            ),
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let mut output = BTreeMap::new();
                let (reason, next_states, rule) = match &leaf.halt_reason {
                    HaltReason::Stopped(cause) => (execute_stop_reason(cause)?, None, None),
                    HaltReason::Stuck => ("stuck", None, None),
                    HaltReason::Trivial { .. } | HaltReason::Vacuous { .. } => {
                        ("vacuous", None, None)
                    }
                    // The user's limit, an open point its state's claim rests on included (named
                    // below as `open-point`).
                    HaltReason::DepthBound { .. } => ("depth-bound", None, None),
                    // An RPC request sets no work budget; a budget-stopped run is incomplete as
                    // a breadth-bound one is.
                    HaltReason::BreadthBound | HaltReason::WorkBound => ("aborted", None, None),
                    HaltReason::Simplification(
                        error @ SimplificationError::UnsupportedHook { term, .. },
                    ) => return Err(RpcFault::runtime(error.to_string(), Some(term))),
                    HaltReason::Indeterminate(_) | HaltReason::Simplification(_) => {
                        ("aborted", None, None)
                    }
                    // The stop at the branch, an open point its state's claim rests on included
                    // (named below as `open-point`).
                    HaltReason::Branch {
                        branches,
                        remainder,
                        ..
                    } => {
                        let mut next_states = branches
                            .iter()
                            .map(|applied| {
                                execute_applied_state(definition, applied, &configuration_variables)
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        if let Some(remainder) = remainder {
                            let state = execute_state(
                                definition,
                                &remainder.pattern,
                                &configuration_variables,
                            )?;
                            // k-rust extension: a remainder whose successors the step left
                            // undecided carries that answer, as an `aborted` leaf does.
                            next_states.push(match &remainder.indeterminate {
                                Some(undecided) => with_undecided_answer(
                                    state,
                                    undecided,
                                    &k_rust_backend::diagnostic::parameter_readings(
                                        &remainder.diagnostics,
                                    ),
                                    false,
                                ),
                                None => state,
                            });
                        }
                        ("branching", Some(next_states), None)
                    }
                    // The user's stop, an open point its state's claim rests on included (named
                    // below as `open-point`).
                    HaltReason::CutPointRule {
                        rule, next_states, ..
                    } => (
                        "cut-point-rule",
                        Some(
                            next_states
                                .iter()
                                .map(|applied| {
                                    execute_state(
                                        definition,
                                        &applied.pattern,
                                        &configuration_variables,
                                    )
                                })
                                .collect::<Result<Vec<_>, _>>()?,
                        ),
                        Some(rule.clone()),
                    ),
                    // The user's stop, an open point its state's claim rests on included (named
                    // below as `open-point`).
                    HaltReason::TerminalRule { rule, .. } => {
                        ("terminal-rule", None, Some(rule.clone()))
                    }
                    // Only an in-process request with a stop condition has it.
                    HaltReason::StopUndecided { .. } => {
                        unreachable!("an RPC request has no stop condition")
                    }
                    // Only an in-process request with a probe has them, and a mark's halt is
                    // never a leaf's.
                    HaltReason::ProbeDifference { .. }
                    | HaltReason::ProbeDone { .. }
                    | HaltReason::ProbeMark { .. } => {
                        unreachable!("an RPC request has no probe")
                    }
                };
                output.insert("reason".into(), Value::String(reason.into()).into());
                // k-rust extension: the parameter P of an `aborted` leaf that stopped at a step
                // depending on P, taking no reading of it (`open-point`), or the parameters of
                // one open at several together (`open-points`, `OpenPointNames`): no larger
                // budget passes that step. A `depth-bound`, `terminal-rule`, `cut-point-rule` or
                // `branching` leaf names the points its state's claim stopped at the same way:
                // the stop is the user's, the claim open there. Where the stop stands at an end,
                // not a step (`OpenPointAt::End`: the state is reached and reported, only its
                // claim to be reached rests on the points), `open-point-at` is `end`; a step's
                // stop has none.
                let open_points = match &leaf.halt_reason {
                    HaltReason::Indeterminate(
                        k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                            points, at, ..
                        },
                    )
                    | HaltReason::DepthBound {
                        open:
                            Some(k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                                points,
                                at,
                                ..
                            }),
                    }
                    | HaltReason::TerminalRule {
                        open:
                            Some(k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                                points,
                                at,
                                ..
                            }),
                        ..
                    }
                    | HaltReason::CutPointRule {
                        open:
                            Some(k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                                points,
                                at,
                                ..
                            }),
                        ..
                    }
                    | HaltReason::Branch {
                        open:
                            Some(k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                                points,
                                at,
                                ..
                            }),
                        ..
                    } => Some((*points, *at)),
                    HaltReason::Simplification(SimplificationError::OpenPoint {
                        points, ..
                    }) => Some((*points, k_rust_backend::rewrite::OpenPointAt::Step)),
                    _ => None,
                };
                if let Some((points, at)) = open_points {
                    let (key, value) =
                        OpenPointNames::of(points).member("open-point", "open-points");
                    output.insert(key.into(), value.into());
                    if let Some((key, value)) = OpenPointsKindOutput::member(points) {
                        output.insert(key.into(), value.into());
                    }
                    if at == k_rust_backend::rewrite::OpenPointAt::End {
                        output.insert("open-point-at".into(), Value::String("end".into()).into());
                    }
                }
                output.insert("depth".into(), Value::from(leaf.depth).into());
                if stop_count.is_some() {
                    output.insert("stops".into(), Value::from(leaf.stops).into());
                }
                if let Some(rule) = rule {
                    output.insert("rule".into(), Value::String(rule).into());
                }
                // k-rust extension: the readings of open parameters the run's steps took in
                // default mode, each `{parameter, reading}`, and krust's picks among them, each
                // `{row, pick}`; each absent when none. The readings the text's answer took
                // (`TextAnswer::readings`) are listed after the run's: the state is reported as
                // one of a model, which rests on them as on the run's own.
                let mut readings = leaf.readings();
                for reading in &text.readings {
                    if !readings.contains(reading) {
                        readings.push(*reading);
                    }
                }
                for (key, value) in readings_members(&readings) {
                    output.insert(key.into(), value.into());
                }
                output.insert(
                    "state".into(),
                    execute_state(definition, &leaf.pattern, &configuration_variables)?,
                );
                if let Some(next_states) = next_states {
                    output.insert("next-states".into(), RpcValue::Array(next_states));
                }
                if !open_alternatives.is_empty() {
                    output.insert(
                        "open-alternatives".into(),
                        RpcValue::Array(open_alternatives),
                    );
                }
                if log_successful_rewrites || log_failed_rewrites {
                    let mut logs = leaf
                        .trace
                        .iter()
                        .filter(|entry| entry.kind == TraceKind::Rewrite)
                        .map(|entry| {
                            json!({
                                "tag": "rewrite",
                                "origin": "booster",
                                "result": {
                                    "tag": "success",
                                    "rule-id": entry.unique_id,
                                },
                            })
                        })
                        .collect::<Vec<_>>();
                    if log_failed_rewrites {
                        logs.extend(execute_failed_rewrite_logs(&leaf.halt_reason));
                    }
                    if !logs.is_empty() {
                        output.insert("logs".into(), Value::Array(logs).into());
                    }
                }
                if !haskell_logging.is_empty() {
                    output.insert(
                        "haskell-log-entries".into(),
                        Value::Array(legacy_execution_log_entries(
                            &haskell_logging,
                            &leaf.trace,
                            &leaf.halt_reason,
                        ))
                        .into(),
                    );
                }
                Ok(RpcValue::Object(output))
            })
    }

    /// The reading mode of a request that names `requested`: the server's mode is a floor, so a
    /// server started with `--strict-readings` answers every request strictly, whatever it
    /// names, and a default server takes the request's.
    fn request_reading_mode(
        &self,
        requested: Option<k_rust::backend::ReadingModeArg>,
    ) -> k_rust::k_rust_backend::open_point::ReadingMode {
        match self.reading_mode {
            k_rust::backend::ReadingModeArg::Strict => k_rust::backend::ReadingModeArg::Strict,
            k_rust::backend::ReadingModeArg::Default => requested.unwrap_or_default(),
        }
        .into()
    }

    fn simplify(&mut self, params: SimplifyParams) -> Result<RpcValue, RpcFault> {
        let _booster_only = params.booster_only;
        let _haskell_logging = params.haskell_logging;
        let mode = self.request_reading_mode(params.reading_mode);
        let selected = self.ensure_module(params.module.as_deref())?;
        // The whole text answers before the simplification, as it answers `implies`
        // ([`Self::over_theory`], then the text's refusal): a step a sentence of the text
        // supports stays a consequence of the theory where more sentences hold, but a step
        // taken because no sentence is read that says otherwise (t396's apartness, "no equation
        // covers so no value", an overload's clean side) is not, and the simplifier does not say
        // which steps it took. So a sentence not read, or a no-junk hazard, refuses the request
        // whatever it would simplify to (k-rust-a8's ruling (B) of 2026-12-05, lane FACADEWATCH,
        // the minimal form; keeping the monotonic steps and withholding only the absence-based
        // ones is left for later).
        let text = self.text_answer(params.module.as_deref(), &selected, mode, None)?;
        self.over_theory(
            params.module.as_deref(),
            &selected,
            mode,
            (Some(&text), true),
        )?;
        text.presuming_a_model()
            .map_err(|withheld| RpcFault::runtime(withheld.to_string(), None))?;
        let syntax = params.state.0;
        // Simplified with its builtin collections associated, the form the stack is sized for;
        // a fault locates its pattern in the state as received.
        let associated = selected.associated_collections(&syntax);
        self.backend.with_solver_over(
            params.module.as_deref(),
            &[&associated],
            |definition, solver| {
                let literals = request_literals(definition, &[&associated], &[]);
                read_request_answer(mode, definition, &literals, || {
                    simplify_admitted(definition, &associated, &syntax, solver)
                })
            },
        )
    }
}

/// The answer of a request that is no run, `work` in reading mode `mode` over `definition` and a
/// request holding `literals` (`open_point::read_request`): `work`'s object with, in default
/// mode, the readings it took as `readings` (a k-rust extension, absent when none), those
/// `definition`'s load rests on included; or, where the request takes no reading of a point it
/// meets (strict mode), the object `{"open-point": <parameter>}` in place of an answer only one
/// reading gives, whatever `work` answered (`{"open-points": [<parameter>, …],
/// "open-points-kind": <kind>}` where the request is open at several points, `OpenPointNames`,
/// `OpenPointsKindOutput`).
fn read_request_answer(
    mode: k_rust::k_rust_backend::open_point::ReadingMode,
    definition: &k_rust::k_rust_backend::definition::BackendDefinition,
    literals: &[std::sync::Arc<str>],
    work: impl FnOnce() -> Result<RpcValue, RpcFault>,
) -> Result<RpcValue, RpcFault> {
    request_answer_output(
        k_rust_backend::open_point::read_request(mode, definition, literals, work),
        &[],
    )
}

/// The output of `answer`, a request's answer as [`read_request_answer`] reads it, the readings
/// `also` listed after the work's own where it answered (the text's, `TextAnswer::readings`,
/// where its answer presumed a model).
fn request_answer_output(
    answer: k_rust_backend::open_point::RequestAnswer<Result<RpcValue, RpcFault>>,
    also: &[k_rust_backend::open_point::ParameterReading],
) -> Result<RpcValue, RpcFault> {
    match answer {
        k_rust_backend::open_point::RequestAnswer::Open(points) => {
            let (key, value) = OpenPointNames::of(points).member("open-point", "open-points");
            Ok(RpcValue::object(
                std::iter::once((key, value))
                    .chain(OpenPointsKindOutput::member(points))
                    .map(|(key, value)| (key, RpcValue::from(value))),
            ))
        }
        k_rust_backend::open_point::RequestAnswer::Answered {
            value,
            mut readings,
        } => {
            let mut value = value?;
            for reading in also {
                if !readings.contains(reading) {
                    readings.push(*reading);
                }
            }
            for (key, member) in readings_members(&readings) {
                match &mut value {
                    RpcValue::Object(object) => {
                        object.insert(key.into(), member.into());
                    }
                    RpcValue::Plain(Value::Object(object)) => {
                        object.insert(key.into(), member);
                    }
                    _ => {}
                }
            }
            Ok(value)
        }
    }
}

/// The `simplify` answer of `associated`, the request's state with its builtin collections
/// associated (`syntax` as received, which a fault locates).
fn simplify_admitted(
    definition: &k_rust::k_rust_backend::definition::BackendDefinition,
    associated: &KorePattern,
    syntax: &KorePattern,
    solver: &dyn k_rust_backend::smt::SmtSolver,
) -> Result<RpcValue, RpcFault> {
    match definition
        .admit_unverified(associated, &[])
        .internalize_pattern_or_predicate()
        .map_err(|error| pattern_fault(error, syntax))?
    {
        PatternOrPredicate::Term(pattern) => {
            let simplified = backend_simplification::simplify_pattern(
                definition,
                &pattern,
                SimplificationOptions::unbounded(),
                solver,
            )
            .map_err(stopped_request)?
            .map_err(|error| simplify_fault(error, &pattern.term.sort()))?;
            let printable = externalize::Printable::pattern(&simplified);
            Ok(RpcValue::object([(
                "state",
                encode_kore_source_raw(externalize::External::Constrained(printable.source()))?,
            )]))
        }
        PatternOrPredicate::Predicate(predicate, result_sort) => {
            let simplified = backend_simplification::simplify_predicate(
                definition,
                &predicate,
                SimplificationOptions::unbounded(),
                solver,
            )
            .map_err(stopped_request)?
            .map_err(|error| simplify_fault(error, &result_sort))?;
            let printable = externalize::Printable::predicate(&simplified);
            Ok(RpcValue::object([(
                "state",
                encode_kore_source_raw(externalize::External::Predicate {
                    predicate: printable.source(),
                    sort: externalize::ResultSort::Given(&result_sort),
                    // A Boolean term is printed as the predicate it stands for, `true = t`.
                    preserve_terms: false,
                })?,
            )]))
        }
    }
}

impl RpcService {
    fn add_module(&mut self, params: AddModuleParams) -> Result<Value, RpcFault> {
        let _haskell_logging = params.haskell_logging;
        let module = parse_module(&params.module)
            .map_err(|error| RpcFault::invalid_module(ErrorDetail::message(error.to_string())))?;
        // Loading the module provides the stack for its own passes; locating and encoding the
        // pattern an error names recurses over the module's patterns too.
        let depth = nesting::module_depth(&module);
        nesting::with_stack(depth, || {
            self.add_parsed_module(params.module, module, params.name_as_id)
        })
        .map_err(|error| RpcFault::invalid_module(ErrorDetail::message(error.to_string())))?
    }

    fn add_parsed_module(
        &mut self,
        source: String,
        module: k_rust::kore::ast::Module,
        name_as_id: bool,
    ) -> Result<Value, RpcFault> {
        let mut error_module = module.clone();
        error_module.name = module_id(&source);
        let id = self
            .backend
            .add_parsed_module(&source, module, name_as_id)
            .map_err(|error| match error {
                SessionError::Definition(error) => added_module_fault(&error, None, &error_module),
                SessionError::InvalidText { error, violation } => {
                    added_module_fault(&error, Some(&violation), &error_module)
                }
                SessionError::DuplicateModuleName(module) => {
                    RpcFault::duplicate_module_name(module)
                }
                SessionError::IntroducesSorts(sorts) => {
                    RpcFault::invalid_module(ErrorDetail::message(format!(
                        "Module introduces new sorts: {}",
                        sorts.join(", ")
                    )))
                }
                SessionError::IntroducesSymbols(symbols) => {
                    RpcFault::invalid_module(ErrorDetail::message(format!(
                        "Module introduces new symbols: {}",
                        symbols.join(", ")
                    )))
                }
            })?;
        Ok(json!({ "module": id }))
    }

    fn get_model(&mut self, params: GetModelParams) -> Result<Value, RpcFault> {
        let _booster_only = params.booster_only;
        let _haskell_logging = params.haskell_logging;
        let selected = self.ensure_module(params.module.as_deref())?;
        // `get-model` names no reading mode of its own, so it is answered in the server's: a
        // server started with `--strict-readings` answers it strictly, as every request. The
        // theory's no model that rests on a reading answers before the search, whatever its
        // answer would be ([`Self::over_theory`]); a sentence decided false does not, so `Unsat`
        // stands over it (k-rust-a8, THEORYROUTES-2 ruling 2).
        let mode = self.request_reading_mode(None);
        self.over_theory(params.module.as_deref(), &selected, mode, (None, false))?;
        let syntax = params.state.0;
        // Internalized with its builtin collections associated, the form the stack is sized
        // for; a fault locates its pattern in the state as received.
        let associated = selected.associated_collections(&syntax);
        let answer = self.backend.with_solver_over::<Value, RpcFault>(
            params.module.as_deref(),
            &[&associated],
            |definition, solver| {
                let Some((predicate, result_sort)) = definition
                    .admit_unverified(&associated, &[])
                    .internalize_model_predicate()
                    .map_err(|error| pattern_fault(error, &syntax))?
                else {
                    return Ok(json!({ "satisfiable": "Unknown" }));
                };
                match model_of(definition, &predicate, solver)
                    .map_err(stopped_request)?
                    .map_err(|failure| RpcFault::from(BackendError::from(failure)))?
                {
                    ModelResult::Sat(substitution) => {
                        let mut result = json!({ "satisfiable": "Sat" });
                        if let Some(substitution) =
                            backend_simplification::model_substitution(&substitution, &result_sort)
                        {
                            result["substitution"] = encode_kore(&substitution)?;
                        }
                        Ok(result)
                    }
                    ModelResult::Unsat => Ok(json!({ "satisfiable": "Unsat" })),
                    ModelResult::Unknown(_) => Ok(json!({ "satisfiable": "Unknown" })),
                }
            },
        )?;
        // A `Sat` answer claims a model of the text in which the predicate holds: the text's
        // "no model" or its refusal withholds it (`execution::TextAnswer`), with the runtime
        // error `execute` gives them. `Unsat` and `Unknown` presume no model, and stand over a
        // sentence decided false: the protocol's `Unsat` is the right and complete answer where
        // the no model rests on no reading (k-rust-a8, THEORYROUTES-2 ruling 2, 2026-12-05).
        // The model rests on the readings the text's answer took (`readings`, as `execute` lists
        // them; absent when none).
        let mut answer = answer;
        if answer.get("satisfiable").and_then(Value::as_str) == Some("Sat") {
            let text = self.text_answer(params.module.as_deref(), &selected, mode, None)?;
            text.presuming_a_model()
                .map_err(|withheld| RpcFault::runtime(withheld.to_string(), None))?;
            if let Value::Object(object) = &mut answer {
                for (key, member) in readings_members(&text.readings) {
                    object.insert(key.into(), member);
                }
            }
        }
        Ok(answer)
    }

    fn implies(&mut self, params: ImpliesParams) -> Result<RpcValue, RpcFault> {
        let _booster_only = params.booster_only;
        // The reference proxy uses `assume-defined` as a backend-routing hint. The unified Rust
        // backend already runs the in-process implication path it selects.
        let _assume_defined = params.assume_defined;
        let _haskell_logging = params.haskell_logging;
        let mode = self.request_reading_mode(params.reading_mode);
        let selected = self.ensure_module(params.module.as_deref())?;
        // A sentence of the text's own decided false, then the theory's no model that rests on a
        // reading, answer before the check, whatever its verdict would be
        // ([`Self::over_theory`]).
        self.over_theory(params.module.as_deref(), &selected, mode, (None, true))?;
        let antecedent = params.antecedent.0;
        let consequent = params.consequent.0;
        // The backend's passes (the request's validation, admission and internalization) read
        // the two patterns with their builtin collections associated, the form the stack is
        // sized for; the response echoes the patterns as received, and a fault locates its
        // pattern there. Association rewrites no root these read, no variable and no sort.
        let associated_antecedent = selected.associated_collections(&antecedent);
        let associated_consequent = selected.associated_collections(&consequent);
        // Whether the verdict is `invalid`, which claims a countermodel.
        let mut invalid = false;
        let answer = self.backend.with_solver_over(
            params.module.as_deref(),
            &[&associated_antecedent, &associated_consequent],
            |definition, solver| {
                let literal_sort_variables = antecedent
                    .sort_variables()
                    .into_iter()
                    .chain(consequent.sort_variables())
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .map(BackendName::from)
                    .collect::<Vec<_>>();
                let literals = request_literals(
                    definition,
                    &[&associated_antecedent, &associated_consequent],
                    &literal_sort_variables,
                );
                Ok::<_, RpcFault>(k_rust_backend::open_point::read_request(
                    mode,
                    definition,
                    &literals,
                    || {
                        implies_admitted(
                            &antecedent,
                            &consequent,
                            &associated_antecedent,
                            &associated_consequent,
                            definition,
                            solver,
                            &mut invalid,
                        )
                        .map(RpcValue::from)
                    },
                ))
            },
        )?;
        // An `invalid` verdict claims an instance of the antecedent outside the consequent in a
        // model of the text: the text's refusal withholds it (`execution::TextAnswer`), with the
        // runtime error `execute` gives it (a sentence decided false has answered above), and
        // otherwise the countermodel rests on the readings the text's answer took, listed with
        // the request's own. A valid implication holds in every model, vacuously where there is
        // none, and an indeterminate one claims nothing: both stand over the refusal.
        let mut text_readings = Vec::new();
        if invalid {
            let text = self.text_answer(params.module.as_deref(), &selected, mode, None)?;
            text.presuming_a_model()
                .map_err(|withheld| RpcFault::runtime(withheld.to_string(), None))?;
            text_readings = text.readings;
        }
        request_answer_output(answer, &text_readings)
    }
}

/// The `implies` answer of `antecedent` and `consequent` as received, read with their builtin
/// collections associated (`associated_antecedent`, `associated_consequent`). `invalid` is set
/// where the verdict is `invalid`.
#[expect(
    clippy::needless_borrow,
    reason = "The body is the handler's, which owned the patterns; it borrows them as it did."
)]
#[expect(
    clippy::too_many_lines,
    reason = "The handler's body, moved unchanged."
)]
fn implies_admitted(
    antecedent: &KorePattern,
    consequent: &KorePattern,
    associated_antecedent: &KorePattern,
    associated_consequent: &KorePattern,
    definition: &k_rust::k_rust_backend::definition::BackendDefinition,
    solver: &dyn k_rust_backend::smt::SmtSolver,
    invalid: &mut bool,
) -> Result<Value, RpcFault> {
    {
        if let Err(request_error) =
            validate_request(definition, &associated_antecedent, &associated_consequent)
        {
            return Err(match request_error {
                ImplicationRequestError::MacroOrAlias { side, name } => {
                    let pattern = match side {
                        Side::Antecedent => &antecedent,
                        Side::Consequent => &consequent,
                    };
                    implication_pattern_fault(
                        DefinitionError::MacroOrAliasInImplication(name),
                        pattern,
                    )
                }
                ImplicationRequestError::NonFunctionLikeAntecedent => RpcFault::implication(
                    "The check implication step expects the antecedent term to be function-like.",
                    vec![antecedent.strip_exists().to_string()],
                ),
                ImplicationRequestError::NonSingletonConsequent => RpcFault::implication(
                    "Term does not simplify to a singleton pattern",
                    vec![format!("RHS: {}", consequent.strip_exists())],
                ),
                ImplicationRequestError::ExistentialCapture {
                    captured,
                    existentials,
                } => {
                    let consequent_body = consequent.strip_exists();
                    RpcFault::implication(
                        format!(
                            "Existentials capture free variables of the antecedent: {}",
                            captured.join(", ")
                        ),
                        implication_pattern_context(&antecedent, consequent_body, &existentials),
                    )
                }
                ImplicationRequestError::SortMismatch {
                    antecedent,
                    consequent,
                } => RpcFault::implication(
                    "Antecedent and consequent must have the same sort.",
                    vec![
                        format!("LHS sort: {antecedent}"),
                        format!("RHS sort: {consequent}"),
                    ],
                ),
            });
        }
        let sort_variables = antecedent
            .sort_variables()
            .into_iter()
            .chain(consequent.sort_variables())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(BackendName::from)
            .collect::<Vec<_>>();
        if let Some(verdict) = bottom_antecedent(&antecedent) {
            let (_, result_sort) = definition
                .admit_unverified(&associated_antecedent, &sort_variables)
                .internalize_predicate()
                .map_err(|error| pattern_fault(error, &antecedent))?;
            if matches!(
                consequent.strip_exists(),
                KorePattern::Top { .. } | KorePattern::Bottom { .. }
            ) {
                return implication_result(&antecedent, &consequent, &result_sort, verdict);
            }
            let (consequent_pattern, _) = definition
                .admit_unverified(&associated_consequent, &sort_variables)
                .internalize_implication_pattern()
                .map_err(|error| pattern_fault(error, &consequent))?;
            let consequent = simplified_implication_response_syntax(
                definition,
                &consequent,
                &consequent_pattern,
                solver,
            )?;
            return implication_result(&antecedent, &consequent, &result_sort, verdict);
        }
        let (antecedent_pattern, antecedent_existentials) = definition
            .admit_unverified(&associated_antecedent, &sort_variables)
            .internalize_implication_pattern()
            .map_err(|error| pattern_fault(error, &antecedent))?;
        let result_sort = antecedent_pattern.term.sort();
        let special = match special_consequent(&consequent) {
            Some(SpecialConsequent::Not) => {
                let verdict = check_negated_consequent(
                    definition,
                    &antecedent_pattern,
                    &antecedent_existentials,
                    definition.admit_unverified(&associated_consequent, &sort_variables),
                    solver,
                )
                .map_err(stopped_request)?
                .map_err(|error| pattern_fault(error, &consequent))?;
                let antecedent = simplified_implication_response_syntax(
                    definition,
                    &antecedent,
                    &antecedent_pattern,
                    solver,
                )?;
                let consequent = simplified_not_consequent_response_syntax(
                    definition,
                    &consequent,
                    &associated_consequent,
                    &sort_variables,
                    solver,
                )?;
                return implication_result(&antecedent, &consequent, &result_sort, verdict);
            }
            Some(SpecialConsequent::Top) => Some(ImplicationVerdict::Valid(Bindings::default())),
            Some(SpecialConsequent::Bottom) => Some(
                grade_bottom_consequent(definition, &antecedent_pattern, solver)
                    .map_err(stopped_request)?,
            ),
            None => None,
        };
        if let Some(verdict) = special {
            let antecedent = simplified_implication_response_syntax(
                definition,
                &antecedent,
                &antecedent_pattern,
                solver,
            )?;
            return implication_result(&antecedent, &consequent, &result_sort, verdict);
        }
        let (consequent_pattern, consequent_existentials) = definition
            .admit_unverified(&associated_consequent, &sort_variables)
            .internalize_implication_pattern()
            .map_err(|error| pattern_fault(error, &consequent))?;
        if result_sort != consequent_pattern.term.sort() {
            return Err(RpcFault::verify(vec![ErrorDetail::message(
                "antecedent and consequent sorts differ",
            )]));
        }
        let verdict = implication_check_result(backend_implication::check(
            definition,
            &antecedent_pattern,
            &antecedent_existentials,
            &consequent_pattern,
            &consequent_existentials,
            solver,
        ))?;
        *invalid = matches!(verdict, ImplicationVerdict::Invalid { .. });
        let vacuous_antecedent = matches!(verdict, ImplicationVerdict::VacuouslyValid);
        if vacuous_antecedent {
            return implication_result(&antecedent, &consequent, &result_sort, verdict);
        }
        let antecedent = simplified_implication_response_syntax(
            definition,
            &antecedent,
            &antecedent_pattern,
            solver,
        )?;
        let consequent = simplified_implication_response_syntax(
            definition,
            &consequent,
            &consequent_pattern,
            solver,
        )?;
        implication_result(&antecedent, &consequent, &result_sort, verdict)
    }
}

/// The `execute` reason of a leaf whose state stopped. A passed step deadline is the `timeout`
/// reason the protocol has for it; every other cause leaves the request without an answer, so it
/// is the request's fault (`From<StopCause> for RpcFault`).
#[deny(clippy::wildcard_enum_match_arm)]
fn execute_stop_reason(cause: &StopCause) -> Result<&'static str, RpcFault> {
    match cause {
        StopCause::Deadline(_) => Ok("timeout"),
        // RPC sets no bound of polls, so a poll-bound leaf is no outcome of its requests.
        StopCause::Cancelled
        | StopCause::PollBound(_)
        | StopCause::StackExhausted(_)
        | StopCause::HookExhausted { .. }
        | StopCause::SolverPrelude(_) => Err(RpcFault::from(cause.clone())),
    }
}

/// The fault of a request whose work stopped before producing its answer
/// (`From<StopCause> for RpcFault`).
fn stopped_request(stop: Stop) -> RpcFault {
    RpcFault::from(stop.into_cause())
}

#[deny(clippy::wildcard_enum_match_arm)]
fn simplify_fault(error: SimplificationError, result_sort: &BackendSort) -> RpcFault {
    if let SimplificationError::UnsupportedHook { term, .. } = &error {
        return RpcFault::runtime(error.to_string(), Some(term));
    }
    let SimplificationError::SmtPredicate { predicate, error } = error else {
        return RpcFault::aborted(error.to_string());
    };
    let term = externalize::ml_pattern(&predicate, result_sort);
    let reason = match error {
        SmtError::Unknown(reason)
            if reason == "timeout" && contains_integer_power_application(&term) =>
        {
            "(incomplete (theory arithmetic))".into()
        }
        SmtError::Unknown(reason) => reason,
        error @ SmtError::Translation(_)
        | error @ SmtError::Unavailable
        | error @ SmtError::InconsistentGroundTruth
        | error @ SmtError::SolverFault(_)
        | error @ SmtError::MalformedScript { .. }
        | error @ SmtError::MissingModel
        | error @ SmtError::MissingModelValue(_)
        | error @ SmtError::InvalidModelValue { .. } => error.to_string(),
    };
    let Ok(term) = encode_kore(&term) else {
        return RpcFault::runtime("could not encode the predicate rejected by SMT", None);
    };
    RpcFault::backend_error(
        BackendErrorKind::SmtSolverError,
        json!({ "term": term, "error": reason }),
    )
}

fn contains_integer_power_application(pattern: &KorePattern) -> bool {
    pattern
        .find_application(|symbol, _| symbol.name == "Lbl'UndsXor-'Int'Unds'")
        .is_some()
}

fn implication_pattern_fault(error: DefinitionError, pattern: &KorePattern) -> RpcFault {
    let DefinitionError::MacroOrAliasInImplication(name) = &error else {
        return pattern_fault(error, pattern);
    };
    RpcFault::verify(vec![ErrorDetail {
        error: "A symbol cannot be an alias or a macro".into(),
        context: Some(vec![format!("symbol or alias '{name}'")]),
        term: None,
    }])
}

fn pattern_fault(error: DefinitionError, pattern: &KorePattern) -> RpcFault {
    RpcFault::verify(vec![verification_detail(&error, pattern)])
}

fn verification_detail(error: &DefinitionError, pattern: &KorePattern) -> ErrorDetail {
    let (message, term) = match error {
        DefinitionError::UnknownSymbol(symbol) => (
            format!("Unknown symbol '{symbol}'"),
            locate_application(pattern, symbol, None, None, None).map(|(term, _)| term),
        ),
        DefinitionError::WrongSymbolArity {
            symbol,
            expected,
            actual,
        } => (
            format!(
                "Inconsistent pattern. Symbol '{symbol}' expected {expected} arguments but got {actual}"
            ),
            locate_application(pattern, symbol, Some(*actual), None, None).map(|(term, _)| term),
        ),
        DefinitionError::IncorrectArgumentSort {
            symbol,
            index,
            expected,
            actual,
        } => {
            let actual_sort = actual.to_string();
            let term = locate_application(
                pattern,
                symbol,
                None,
                Some((*index, actual_sort.as_str())),
                None,
            )
            .and_then(|(_, arguments)| arguments.get(*index));
            (
                format!("Incorrect sort: expected {expected} but got {actual_sort}"),
                term,
            )
        }
        DefinitionError::NotSubsort { source, target } => {
            let source = source.to_string();
            let target = target.to_string();
            (
                format!("{source} is not a subsort of {target}"),
                locate_application(
                    pattern,
                    WellKnownSymbol::Inj.as_str(),
                    Some(1),
                    None,
                    Some((source.as_str(), target.as_str())),
                )
                .map(|(term, _)| term),
            )
        }
        DefinitionError::UnlicensedInjection { source, target, .. } => {
            // Report the first application of the refused inj{source,target} pair in this
            // sentence. It is an unlicensed instance in the refused axiom, but may be a
            // matched occurrence rather than the written one.
            let source = source.to_string();
            let target = target.to_string();
            (
                error.to_string(),
                locate_application(
                    pattern,
                    WellKnownSymbol::Inj.as_str(),
                    Some(1),
                    None,
                    Some((source.as_str(), target.as_str())),
                )
                .map(|(term, _)| term),
            )
        }
        DefinitionError::ExpectedTerm(_) => ("Pattern not supported".into(), Some(pattern)),
        _ => (error.to_string(), None),
    };
    ErrorDetail {
        error: message,
        context: None,
        term: term.and_then(|term| encode_kore(term).ok()),
    }
}

/// The `Invalid module` fault of an `add-module` whose load failed with `error`: the protocol's
/// code, message and detail (`error`, and `term` where the error is located in `module`), which
/// are the executor's contract and stay as they are whether or not the extended text is valid.
/// Where it is not, the detail also carries the k-rust extension member `validity`, the `entry`
/// and `citation` of the first condition the text breaks (`violation`), which a whole-text load
/// would refuse it with; a valid text's detail has no such member. A module refused before the
/// load (one that does not parse, or declares sorts or symbols, or repeats a name) is refused
/// before the extended text exists, and its detail carries no entry.
fn added_module_fault(
    error: &DefinitionError,
    violation: Option<&Violation>,
    module: &k_rust::kore::ast::Module,
) -> RpcFault {
    let detail = match error {
        DefinitionError::NoSuchModule(missing) => {
            ErrorDetail::message(format!("Module {missing} not found."))
        }
        error => module_verification_detail(error, module),
    };
    let mut data = serde_json::to_value(detail).expect("error details are serializable");
    if let (Some(violation), Value::Object(members)) = (violation, &mut data) {
        members.insert(
            "validity".into(),
            json!({
                "entry": violation.condition.entry(),
                "citation": violation.condition.citation(),
            }),
        );
    }
    RpcFault::backend_error(BackendErrorKind::InvalidModule, data)
}

#[deny(clippy::wildcard_enum_match_arm)]
fn module_verification_detail(
    error: &DefinitionError,
    module: &k_rust::kore::ast::Module,
) -> ErrorDetail {
    fn sentence_pattern(sentence: &k_rust::kore::ast::Sentence) -> Option<&KorePattern> {
        match sentence {
            k_rust::kore::ast::Sentence::AliasDeclaration { right, .. }
            | k_rust::kore::ast::Sentence::Axiom { pattern: right, .. }
            | k_rust::kore::ast::Sentence::Claim { pattern: right, .. } => Some(right.as_ref()),
            k_rust::kore::ast::Sentence::Import { .. }
            | k_rust::kore::ast::Sentence::SortDeclaration { .. }
            | k_rust::kore::ast::Sentence::SymbolDeclaration { .. } => None,
        }
    }
    let located = located_sentence(error);
    let pattern = if let Some(sentence) = located {
        (sentence.0.as_ref() == module.name)
            .then(|| module.sentences.get(sentence.1).and_then(sentence_pattern))
            .flatten()
    } else {
        module.sentences.iter().find_map(sentence_pattern)
    };
    match (error, pattern) {
        // A refusal of what an axiom's predicates state points at that axiom.
        (
            DefinitionError::AxiomReadsTermAsPredicate { .. } | DefinitionError::RulePattern(_),
            Some(pattern),
        ) if located.is_some() => ErrorDetail {
            error: error.to_string(),
            context: None,
            term: encode_kore(pattern).ok(),
        },
        (DefinitionError::Verification(verification), Some(pattern))
            if verification
                .message
                .strip_prefix("Head '")
                .and_then(|message| message.strip_suffix("' not defined."))
                .is_some() =>
        {
            let symbol = verification
                .message
                .strip_prefix("Head '")
                .and_then(|message| message.strip_suffix("' not defined."))
                .expect("guarded above");
            ErrorDetail {
                error: format!("Unknown symbol '{symbol}'"),
                context: None,
                term: locate_application(pattern, symbol, None, None, None)
                    .and_then(|(term, _)| encode_kore(term).ok()),
            }
        }
        (_, Some(pattern)) => verification_detail(error, pattern),
        (_, None) => ErrorDetail::message(error.to_string()),
    }
}

/// The sentence of the added module that an error about one of its axioms names: an unlicensed
/// injection, the refusals of the predicate reading, and a rewrite rule's unbound set variable.
fn located_sentence(error: &DefinitionError) -> Option<&SentenceKey> {
    match error {
        DefinitionError::UnlicensedInjection { sentence, .. }
        | DefinitionError::AxiomReadsTermAsPredicate { sentence, .. }
        | DefinitionError::RulePattern(
            RulePatternError::NegatedConfiguration { sentence, .. }
            | RulePatternError::UnboundSetVariable { sentence, .. }
            | RulePatternError::TermConnectiveInConjunction {
                sentence: Some(sentence),
                ..
            }
            | RulePatternError::NonBoolTermAsPredicate {
                sentence: Some(sentence),
                ..
            }
            | RulePatternError::UnhookedBoolTermWithoutTrue {
                sentence: Some(sentence),
                ..
            },
        ) => Some(sentence),
        _ => None,
    }
}

fn locate_application<'a>(
    pattern: &'a KorePattern,
    symbol_name: &str,
    actual_arity: Option<usize>,
    argument_sort: Option<(usize, &str)>,
    sort_parameters: Option<(&str, &str)>,
) -> Option<(&'a KorePattern, &'a [KorePattern])> {
    let pattern = pattern.find_application(|symbol, arguments| {
        if symbol.name != symbol_name || actual_arity.is_some_and(|arity| arguments.len() != arity)
        {
            return false;
        }
        if let Some((source, target)) = sort_parameters
            && !matches!(
                symbol.sort_parameters.as_slice(),
                [actual_source, actual_target]
                    if actual_source.to_string() == source && actual_target.to_string() == target
            )
        {
            return false;
        }
        if let Some((index, expected_sort)) = argument_sort
            && arguments
                .get(index)
                .and_then(KorePattern::syntactic_sort)
                .is_some_and(|sort| sort.to_string() != expected_sort)
        {
            return false;
        }
        true
    })?;
    let KorePattern::Application { arguments, .. } = pattern else {
        unreachable!("find_application only returns application patterns");
    };
    Some((pattern, arguments))
}

fn normalized_implication_syntax(original: &KorePattern, pattern: &Pattern) -> KorePattern {
    /// Term leaves are the non-predicate conjuncts of the request pattern; they are kept in
    /// the caller's syntax while the predicate conjuncts are replaced by the simplified
    /// constraints.
    fn is_term_leaf(pattern: &KorePattern) -> bool {
        matches!(
            pattern,
            KorePattern::Application { .. }
                | KorePattern::AssociativeApplication { .. }
                | KorePattern::Variable(_)
                | KorePattern::DomainValue { .. }
                | KorePattern::String(_)
        )
    }

    fn take_term_leaves(pattern: &KorePattern) -> Option<KorePattern> {
        match pattern {
            KorePattern::And { sort, arguments } => {
                let mut arguments = arguments
                    .iter()
                    .filter_map(take_term_leaves)
                    .collect::<Vec<_>>();
                match arguments.len() {
                    0 => None,
                    1 => arguments.pop(),
                    _ => Some(KorePattern::And {
                        sort: sort.clone(),
                        arguments,
                    }),
                }
            }
            _ if is_term_leaf(pattern) => Some(pattern.clone()),
            _ => None,
        }
    }

    fn normalize_body(original: &KorePattern, pattern: &Pattern) -> KorePattern {
        let result_sort = pattern.term.sort();
        let Some(term) = take_term_leaves(original) else {
            return externalize::constrained_pattern(pattern);
        };
        let mut constraints = pattern.constraints.iter().collect::<Vec<_>>();
        constraints.sort();
        let constraints = constraints
            .into_iter()
            .map(|predicate| externalize::predicate_pattern(predicate, &result_sort))
            .collect::<Vec<_>>();
        if constraints.is_empty() {
            return term;
        }
        let sort = externalize::sort(&result_sort);
        let predicate =
            externalize::conjunction(&sort, constraints, externalize::ConjunctionShape::Balanced)
                .expect("the empty constraint case returned above");
        KorePattern::And {
            sort,
            arguments: vec![term, predicate],
        }
    }

    match original {
        KorePattern::Exists {
            sort,
            variable,
            body,
        } => KorePattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(normalized_implication_syntax(body, pattern)),
        },
        _ => normalize_body(original, pattern),
    }
}

fn simplified_implication_response_syntax(
    definition: &BackendDefinition,
    original: &KorePattern,
    unsimplified: &Pattern,
    solver: &dyn SmtSolver,
) -> Result<KorePattern, RpcFault> {
    // The verdict is already decided; rendering runs the same simplifier the `simplify`
    // method exposes, so its failures are reported through the same fault instead of
    // echoing an unsimplified pattern next to a verdict that was computed from the
    // simplified one.
    let simplified = backend_simplification::simplify_pattern(
        definition,
        unsimplified,
        SimplificationOptions::default(),
        solver,
    )
    .map_err(stopped_request)?
    .map_err(|error| simplify_fault(error, &unsimplified.term.sort()))?;
    if unsimplified.term == simplified.term {
        return Ok(normalized_implication_syntax(original, &simplified));
    }

    let mut result = externalize::constrained_pattern(&simplified);
    let mut binders = Vec::new();
    let mut body = original;
    while let KorePattern::Exists {
        sort,
        variable,
        body: next,
    } = body
    {
        binders.push((sort.clone(), variable.clone()));
        body = next;
    }
    for (sort, variable) in binders.into_iter().rev() {
        result = KorePattern::Exists {
            sort,
            variable,
            body: Box::new(result),
        };
    }
    Ok(result)
}

/// The response syntax of a `\not` consequent `original`, whose associated form
/// (`BackendDefinition::associated_collections`) is `associated`: the negated pattern is
/// internalized from `associated`, the form the operation's stack is sized for, and echoed from
/// `original`. Association rewrites applications only, so the two have the same `\exists` and
/// `\not` prefix.
fn simplified_not_consequent_response_syntax(
    definition: &BackendDefinition,
    original: &KorePattern,
    associated: &KorePattern,
    sort_variables: &[BackendName],
    solver: &dyn SmtSolver,
) -> Result<KorePattern, RpcFault> {
    Ok(match (original, associated) {
        (
            KorePattern::Exists {
                sort,
                variable,
                body,
            },
            KorePattern::Exists {
                body: associated_body,
                ..
            },
        ) => KorePattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(simplified_not_consequent_response_syntax(
                definition,
                body,
                associated_body,
                sort_variables,
                solver,
            )?),
        },
        (
            KorePattern::Not { sort, argument },
            KorePattern::Not {
                argument: associated_argument,
                ..
            },
        ) => {
            let (pattern, _) = definition
                .admit_unverified(associated_argument, sort_variables)
                .internalize_implication_pattern()
                .map_err(|error| pattern_fault(error, argument))?;
            KorePattern::Not {
                sort: sort.clone(),
                argument: Box::new(simplified_implication_response_syntax(
                    definition, argument, &pattern, solver,
                )?),
            }
        }
        _ => original.clone(),
    })
}

/// The verdict of an implication check, or its fault. A stop is not a failure of the check: the
/// request's work stopped, so it is the request's fault ([`stopped_request`]); only a failure of
/// the
/// check itself is an implication-check error ([`implication_backend_fault`]).
fn implication_check_result(
    checked: Stoppable<Result<ImplicationVerdict, ImplicationError>>,
) -> Result<ImplicationVerdict, RpcFault> {
    checked
        .map_err(stopped_request)?
        .map_err(implication_backend_fault)
}

/// The fault of an implication check that failed.
fn implication_backend_fault(error: ImplicationError) -> RpcFault {
    RpcFault::backend_error(
        BackendErrorKind::ImplicationCheckError,
        serde_json::to_value(ErrorDetail::message(format!(
            "implication check failed: {error}"
        )))
        .expect("error details are serializable"),
    )
}

fn implication_pattern_context(
    antecedent: &KorePattern,
    consequent: &KorePattern,
    existentials: &[String],
) -> Vec<String> {
    vec![
        format!("LHS: {}", antecedent.strip_exists()),
        format!("RHS: {consequent}"),
        format!("existentials: [{}]", existentials.join(", ")),
    ]
}

#[deny(clippy::wildcard_enum_match_arm)]
fn failed_rewrite_log(reason: &HaltReason) -> Option<Value> {
    let (reason, rule_id) = match reason {
        HaltReason::Stuck => ("No applicable rules found", None),
        HaltReason::Indeterminate(indeterminate) => match indeterminate {
            k_rust_backend::rewrite::IndeterminateReason::SurvivingMacroOrAlias { .. } => {
                ("Invalid executable macro or alias symbol", None)
            }
            k_rust_backend::rewrite::IndeterminateReason::Match { rule_id, .. } => {
                ("Uncertain about unification of rule", Some(rule_id))
            }
            k_rust_backend::rewrite::IndeterminateReason::Instantiation { rule_id, .. } => {
                ("Unable to instantiate semantic rule", Some(rule_id))
            }
            k_rust_backend::rewrite::IndeterminateReason::Requires { rule_id, .. }
            | k_rust_backend::rewrite::IndeterminateReason::Smt { rule_id, .. } => {
                ("Uncertain about a condition in rule", Some(rule_id))
            }
            k_rust_backend::rewrite::IndeterminateReason::Remainder { rule_ids, .. } => (
                "Uncertain about the remainder after applying a rule",
                rule_ids.first(),
            ),
            k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                rule_id,
                at: k_rust_backend::rewrite::OpenPointAt::End,
                ..
            } => (
                "A reached state's claim to be reached rests on a parameter, taking no reading of it",
                Some(rule_id),
            ),
            k_rust_backend::rewrite::IndeterminateReason::OpenPoint { rule_id, .. } => (
                "A rule stopped at a step depending on a parameter, taking no reading of it",
                Some(rule_id),
            ),
            k_rust_backend::rewrite::IndeterminateReason::UnstatedFact { rule_id, .. } => (
                "A rule's match needs a fact of a symbol that no sentence states",
                Some(rule_id),
            ),
        },
        // A stop at an open point met while normalising the state is no internal error: it is
        // the open answer of a rule's stop above, met outside any rule's attempt, so no rule is
        // named.
        HaltReason::Simplification(SimplificationError::OpenPoint { .. }) => (
            "A state's normalisation stopped at a step depending on a parameter, taking no reading of it",
            None,
        ),
        HaltReason::Simplification(_) => ("Internal match error", None),
        // A stop arrival whose condition is undecided ends the path at a stop, as `Stopped`
        // does, and a probe's answer at a point where the probe stopped it: no rewrite failed
        // there.
        HaltReason::Stopped(_)
        | HaltReason::StopUndecided { .. }
        | HaltReason::ProbeDifference { .. }
        | HaltReason::ProbeDone { .. }
        | HaltReason::ProbeMark { .. }
        | HaltReason::Trivial { .. }
        | HaltReason::Vacuous { .. }
        | HaltReason::Branch { .. }
        | HaltReason::CutPointRule { .. }
        | HaltReason::TerminalRule { .. }
        | HaltReason::DepthBound { .. }
        | HaltReason::BreadthBound
        | HaltReason::WorkBound => return None,
    };
    let mut result = Map::from_iter([
        ("tag".into(), Value::String("failure".into())),
        ("reason".into(), Value::String(reason.into())),
    ]);
    if let Some(rule_id) = rule_id {
        result.insert("rule-id".into(), Value::String(rule_id.clone()));
    }
    Some(json!({
        "tag": "rewrite",
        "origin": "booster",
        "result": result,
    }))
}

fn execute_failed_rewrite_logs(reason: &HaltReason) -> Vec<Value> {
    let Some(failure) = failed_rewrite_log(reason) else {
        return Vec::new();
    };
    // The RPC failed-rewrite log of a stuck or match-undecided step carries two failure entries:
    // one for the attempt on the term as received and one for the retry after simplification.
    // The Rust executor simplifies before its single attempt, so it emits both entries here
    // without repeating the backend work.
    if matches!(
        reason,
        HaltReason::Stuck
            | HaltReason::Indeterminate(k_rust_backend::rewrite::IndeterminateReason::Match { .. })
    ) {
        vec![failure.clone(), failure]
    } else {
        vec![failure]
    }
}

fn attach_legacy_log_entries(method: &str, requested: &[String], result: &mut RpcValue) {
    if let RpcValue::Plain(value) = result {
        return attach_legacy_log_entries_plain(method, requested, value);
    }
    let RpcValue::Object(result) = result else {
        return;
    };
    if requested.is_empty() {
        return;
    }
    let (method_name, method_context) = match method {
        "execute" => ("Execute", "execute"),
        "simplify" => ("Simplify", "simplify"),
        _ => return,
    };
    let mut entries = Vec::new();
    if legacy_log_selected(requested, &["Proxy", method_name]) {
        entries.push(json!({
            "context": ["proxy", method_context],
            "message": if method == "execute" {
                "Starting execute request".to_owned()
            } else {
                format!("{method_context} request")
            },
        }));
    }
    if let Some(RpcValue::Plain(Value::Array(existing))) = result.remove("haskell-log-entries") {
        entries.extend(existing);
    }
    result.insert(
        "haskell-log-entries".into(),
        RpcValue::Plain(Value::Array(entries)),
    );
}

fn attach_legacy_log_entries_plain(method: &str, requested: &[String], result: &mut Value) {
    if requested.is_empty() {
        return;
    }
    let Some(result) = result.as_object_mut() else {
        return;
    };
    let (method_name, method_context) = match method {
        "execute" => ("Execute", "execute"),
        "simplify" => ("Simplify", "simplify"),
        "implies" => ("Implies", "implies"),
        "add-module" => ("AddModule", "add-module"),
        "get-model" => ("GetModel", "get-model"),
        _ => return,
    };
    let mut entries = Vec::new();
    if legacy_log_selected(requested, &["Proxy", method_name]) {
        entries.push(json!({
            "context": ["proxy", method_context],
            "message": if method == "execute" {
                "Starting execute request".to_owned()
            } else {
                format!("{method_context} request")
            },
        }));
    }
    if let Some(Value::Array(existing)) = result.remove("haskell-log-entries") {
        entries.extend(existing);
    }
    result.insert("haskell-log-entries".into(), Value::Array(entries));
}

fn legacy_execution_log_entries(
    requested: &[String],
    trace: &[k_rust_backend::rewrite::TraceEntry],
    halt_reason: &HaltReason,
) -> Vec<Value> {
    let mut entries = trace
        .iter()
        .filter_map(|entry| {
            let (name, context) = match entry.kind {
                TraceKind::Rewrite | TraceKind::Claim => {
                    ("Rewrite", json!({ "rewrite": entry.unique_id }))
                }
                TraceKind::Simplification => (
                    "Simplification",
                    json!({ "simplification": entry.unique_id }),
                ),
                TraceKind::Remainder => ("Remainder", Value::String("remainder".into())),
            };
            legacy_log_selected(requested, &["Booster", "Execute", name, "Success"]).then(|| {
                json!({
                    "context": ["booster", "execute", context, "success"],
                    "message": {
                        "tag": "success",
                        "rule-id": entry.unique_id,
                    },
                })
            })
        })
        .collect::<Vec<_>>();
    if let Some(failure) = failed_rewrite_log(halt_reason) {
        // A stop at an open point met while normalising the state is indeterminate as one met
        // in a rule's attempt is (`failed_rewrite_log`).
        let indeterminate = matches!(
            halt_reason,
            HaltReason::Indeterminate(_)
                | HaltReason::Simplification(SimplificationError::OpenPoint { .. })
        );
        let names = if indeterminate {
            &["Booster", "Execute", "Failure", "Indeterminate", "Abort"][..]
        } else {
            &["Booster", "Execute", "Failure"][..]
        };
        if legacy_log_selected(requested, names) {
            let result = failure["result"].clone();
            let mut context = vec![json!("booster"), json!("execute")];
            if let Some(rule_id) = result.get("rule-id") {
                context.push(json!({ "rewrite": rule_id }));
            }
            context.push(json!("failure"));
            if indeterminate {
                context.push(json!("indeterminate"));
                context.push(json!("abort"));
            }
            entries.push(json!({ "context": context, "message": result }));
        }
    }
    entries
}

fn legacy_log_selected(requested: &[String], contexts: &[&str]) -> bool {
    contexts
        .iter()
        .any(|context| requested.iter().any(|requested| requested == context))
}

/// Decodes a method's typed parameters from their JSON text, with serde's recursion limit on:
/// KORE fields are decoded iteratively by [`KoreJson`], and no other parameter nests.
/// An absent `params` decodes as `null`.
fn decode_params<T: for<'de> Deserialize<'de>>(params: Option<&str>) -> Result<T, RpcFault> {
    #[cfg(feature = "measure")]
    let _span = measure::algorithm_span(Algorithm::RpcJsonDecode);
    let text = params.unwrap_or("null");
    serde_json::from_str(text).map_err(|_| {
        RpcFault::invalid_params((text != "null").then(|| RpcValue::Raw(compact_json(text))))
    })
}

/// The first byte of a JSON text, which names its kind: `{`, `[`, `"`, a digit or `-`, or the
/// first letter of `true`, `false`, or `null`.
fn json_kind(json: &str) -> Option<u8> {
    json.trim_start().bytes().next()
}

/// The elements of a JSON array as raw text, or `None` when `json` is not an array. The
/// elements are scanned with an explicit stack and never built into JSON values.
fn json_elements(json: &str) -> Option<Vec<Box<RawValue>>> {
    (json_kind(json) == Some(b'['))
        .then(|| serde_json::from_str(json).ok())
        .flatten()
}

/// The value of a JSON string, or `None` when `json` is not a string.
fn json_string(json: &str) -> Option<String> {
    (json_kind(json) == Some(b'"'))
        .then(|| serde_json::from_str(json).ok())
        .flatten()
}

/// A request id that JSON-RPC permits (null, a number, or a string), or `None` for any other
/// JSON value.
fn request_id(id: &str) -> Option<Value> {
    matches!(json_kind(id), Some(b'n' | b'"' | b'-' | b'0'..=b'9'))
        .then(|| serde_json::from_str(id).ok())
        .flatten()
}

/// The raw text of the named members of a JSON object, or `None` when `json` is not an object.
/// Other members are skipped by serde_json's explicit-stack scanner, and a repeated member keeps
/// its last occurrence, as it does in a JSON object value.
fn object_members<const N: usize>(
    json: &str,
    names: [&str; N],
) -> Option<[Option<Box<RawValue>>; N]> {
    use serde::de::{DeserializeSeed, IgnoredAny, MapAccess, Visitor};

    struct Members<'a, const N: usize>(&'a [&'a str; N]);

    impl<'de, const N: usize> DeserializeSeed<'de> for Members<'_, N> {
        type Value = [Option<Box<RawValue>>; N];

        fn deserialize<D: serde::Deserializer<'de>>(
            self,
            deserializer: D,
        ) -> Result<Self::Value, D::Error> {
            deserializer.deserialize_map(self)
        }
    }

    impl<'de, const N: usize> Visitor<'de> for Members<'_, N> {
        type Value = [Option<Box<RawValue>>; N];

        fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
            formatter.write_str("a JSON object")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
            let mut members = std::array::from_fn(|_| None);
            while let Some(key) = map.next_key::<String>()? {
                match self.0.iter().position(|name| *name == key) {
                    Some(index) => members[index] = Some(map.next_value()?),
                    None => {
                        map.next_value::<IgnoredAny>()?;
                    }
                }
            }
            Ok(members)
        }
    }

    if json_kind(json) != Some(b'{') {
        return None;
    }
    let mut deserializer = serde_json::Deserializer::from_str(json);
    let members = Members(&names).deserialize(&mut deserializer).ok()?;
    deserializer.end().ok()?;
    Some(members)
}

/// A client's JSON echoed in a response, as its text without the whitespace between tokens.
fn echo(json: &str) -> RpcValue {
    RpcValue::Raw(compact_json(json))
}

/// The members of the request object `request` (an element of a batch), read by
/// [`object_members`], given to `answer`.
fn with_request_members<T>(
    request: &str,
    answer: impl FnOnce(Option<RequestMembers<'_>>) -> T,
) -> T {
    let members = object_members(request, ["jsonrpc", "method", "id", "params"]);
    let haskell_logging = members
        .as_ref()
        .and_then(|[_, _, _, params]| params.as_deref())
        .and_then(|params| object_members(params.get(), ["haskell-logging"]))
        .and_then(|[logs]| logs);
    answer(
        members
            .as_ref()
            .map(|[jsonrpc, method, id, params]| RequestMembers {
                jsonrpc: jsonrpc.as_deref().map(RawValue::get),
                method: method.as_deref().map(RawValue::get),
                id: id.as_deref().map(RawValue::get),
                params: params.as_deref().map(RawValue::get),
                haskell_logging: haskell_logging.as_deref().map(RawValue::get),
            }),
    )
}

/// Valid JSON text without the whitespace between its tokens, so an echoed message cannot break
/// the newline framing of responses: JSON whitespace is space, tab, line feed, and carriage
/// return, and JSON strings cannot contain any of them unescaped except space.
fn compact_json(json: &str) -> String {
    let mut output = String::with_capacity(json.len());
    let (mut in_string, mut escaped) = (false, false);
    for character in json.chars() {
        if in_string {
            output.push(character);
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == '"' {
                in_string = false;
            }
        } else if !matches!(character, ' ' | '\t' | '\n' | '\r') {
            in_string = character == '"';
            output.push(character);
        }
    }
    output
}

fn encode_kore_source<'a, S: k_rust_kore::kore::node::PatternSource<'a>>(
    pattern: &KorePattern,
    source: S,
) -> Result<Value, RpcFault> {
    #[cfg(feature = "measure")]
    let _span = measure::algorithm_span(Algorithm::RpcJsonEncode);
    #[cfg(feature = "measure")]
    if measure::output_counting_enabled() {
        let (nodes, distinct) = k_rust_kore::kore::node::measure_nodes(source);
        measure::add(Counter::RpcJsonNodesWritten, nodes);
        measure::add(Counter::RpcJsonDistinctNodes, distinct);
    }
    #[cfg(not(feature = "measure"))]
    let _ = source;
    kore_codec::to_value(pattern)
        .map_err(|error| RpcFault::runtime(format!("could not encode KORE JSON: {error}"), None))
}

fn encode_kore_source_raw<'a, S: k_rust_kore::kore::node::PatternSource<'a>>(
    source: S,
) -> Result<RpcValue, RpcFault> {
    #[cfg(feature = "measure")]
    let _span = measure::algorithm_span(Algorithm::RpcJsonEncode);
    #[cfg(feature = "measure")]
    if measure::output_counting_enabled() {
        let (nodes, distinct) = k_rust_kore::kore::node::measure_nodes(source.clone());
        measure::add(Counter::RpcJsonNodesWritten, nodes);
        measure::add(Counter::RpcJsonDistinctNodes, distinct);
    }
    Ok(RpcValue::Raw(kore_json::source_to_string(source)))
}

fn encode_kore(pattern: &KorePattern) -> Result<Value, RpcFault> {
    encode_kore_source(pattern, pattern)
}

fn encode_substitution_source(
    substitution: &Substitution,
    result_sort: &BackendSort,
    shape: externalize::ConjunctionShape,
) -> Result<Option<RpcValue>, RpcFault> {
    let sort = externalize::sort(result_sort);
    let operands = externalize::ordered_bindings(substitution, externalize::BindingOrder::Natural)
        .into_iter()
        .map(|(variable, value)| externalize::External::Binding {
            variable,
            value,
            sort: result_sort,
        })
        .collect::<Vec<_>>();
    externalize::connective_source(&sort, &operands, shape, true)
        .map(encode_kore_source_raw)
        .transpose()
}

fn execute_state(
    definition: &BackendDefinition,
    pattern: &Pattern,
    configuration_variables: &BTreeSet<Variable>,
) -> Result<RpcValue, RpcFault> {
    let mut state = BTreeMap::new();
    let (predicates, substitution) = split_constraints(
        &pattern.constraints,
        configuration_variables,
        definition.sort_graph(),
    );
    let term = substitute(&pattern.term, &substitution);
    state.insert(
        "term".into(),
        encode_kore_source_raw(externalize::External::Term(&term))?,
    );
    #[expect(
        clippy::disallowed_methods,
        reason = "rendering a state: its own equalities applied to its remaining constraints, as normalize_pattern_substitution does"
    )]
    let predicates = substitute_predicates(&predicates, &substitution);
    let mut ordered_predicates = predicates
        .iter()
        .filter(|predicate| !matches!(predicate, Predicate::True))
        .collect::<Vec<_>>();
    ordered_predicates.sort_by(|left, right| {
        left.free_variables()
            .cmp(&right.free_variables())
            .then_with(|| left.cmp(right))
    });
    if let Some(predicate) = externalize::conjunction(
        &externalize::sort(&pattern.term.sort()),
        ordered_predicates
            .into_iter()
            .map(|predicate| {
                externalize::booster_predicate_pattern(definition, predicate, &pattern.term.sort())
            })
            .collect(),
        externalize::ConjunctionShape::Flat,
    ) {
        state.insert("predicate".into(), encode_kore_source_raw(&predicate)?);
    }
    if let Some(value) = encode_substitution_source(
        &substitution,
        &pattern.term.sort(),
        externalize::ConjunctionShape::Flat,
    )? {
        state.insert("substitution".into(), value);
    }
    // k-rust extension: the first collection value the state holds that has no writing in the
    // text's symbols, `{sort, role, entry}` (`k_rust::backend::UnwritableOutput`); absent when
    // every value it holds has one. A symbol plays a collection role only by the role's hook
    // (kk:t794-collection-sort-keys), so where no symbol plays a role the value needs, `term`
    // writes it with the plain symbol the sort's key names, which states another value: the
    // mark says `term` is not the state's writing.
    if let Some(value) = definition.unwritable_value(pattern) {
        let mark = k_rust::backend::UnwritableOutput::from(&value);
        state.insert(
            "unwritable".into(),
            serde_json::to_value(mark)
                .expect("an unwritable mark is plain JSON")
                .into(),
        );
    }
    Ok(RpcValue::Object(state))
}

/// k-rust extension: the members an answer lists `readings` by: `readings`, each
/// `{parameter, reading}`, and beside it `picks`, each `{row, pick}`, the distinct ones among
/// them that are krust's own picks at a row whose choice gives `rest`
/// (`k_rust::backend::picks_output`); none when there are no readings, so that both keys are
/// absent, and no `picks` when none is a pick.
fn readings_members(
    readings: &[k_rust_backend::open_point::ParameterReading],
) -> Vec<(&'static str, Value)> {
    if readings.is_empty() {
        return Vec::new();
    }
    let listed = readings
        .iter()
        .map(|reading| {
            serde_json::json!({
                "parameter": reading.parameter,
                "reading": reading.reading,
            })
        })
        .collect();
    let mut members = vec![("readings", Value::Array(listed))];
    let picks = k_rust::backend::picks_output(readings.iter().copied());
    if !picks.is_empty() {
        members.push((
            "picks",
            serde_json::to_value(picks).expect("a pick is plain JSON"),
        ));
    }
    members
}

/// `state`, an `execute` state object, with the answer of a state whose successors a step left
/// undecided (`undecided`), as an `aborted` leaf of `execute` gives it (k-rust extensions):
/// `reason` `aborted`; at an open point, its parameter (`open-point`; at several open together,
/// their parameters, `open-points`, `OpenPointNames`) and, when `with_rule`, the
/// rule whose attempt met it (`rule-id`); at an unstated symbol fact, no parameter but, when
/// `with_rule`, the rule whose match needs the fact; and the readings its path took
/// (`readings`), absent when none. A next state's `rule-id` names the rule that produced it, so a remainder among
/// next states, which no rule produced, is given no rule.
fn with_undecided_answer(
    mut state: RpcValue,
    undecided: &UndecidedStep,
    readings: &[k_rust_backend::open_point::ParameterReading],
    with_rule: bool,
) -> RpcValue {
    let RpcValue::Object(object) = &mut state else {
        unreachable!("execute_state always returns an object")
    };
    object.insert("reason".into(), Value::String("aborted".into()).into());
    let (points, rule) = match undecided {
        // A step's undecided remainder: a step's stop, never an end's.
        UndecidedStep::Indeterminate(IndeterminateReason::OpenPoint {
            rule_id, points, ..
        })
        | UndecidedStep::Incomplete(IndeterminateReason::OpenPoint {
            rule_id, points, ..
        }) => (Some(*points), Some(rule_id)),
        UndecidedStep::Simplification(SimplificationError::OpenPoint { points, .. }) => {
            (Some(*points), None)
        }
        // A fact of a symbol no sentence states (the injectivity of a non-free head a rule
        // matched by one instance, kk:t493): no parameter, but the rule whose match needs it.
        UndecidedStep::Indeterminate(IndeterminateReason::UnstatedFact { rule_id, .. })
        | UndecidedStep::Incomplete(IndeterminateReason::UnstatedFact { rule_id, .. }) => {
            (None, Some(rule_id))
        }
        UndecidedStep::Indeterminate(_)
        | UndecidedStep::Incomplete(_)
        | UndecidedStep::Simplification(_) => (None, None),
    };
    if let Some(points) = points {
        let (key, value) = OpenPointNames::of(points).member("open-point", "open-points");
        object.insert(key.into(), value.into());
        if let Some((key, value)) = OpenPointsKindOutput::member(points) {
            object.insert(key.into(), value.into());
        }
    }
    if let Some(rule) = rule.filter(|_| with_rule) {
        object.insert("rule-id".into(), Value::String(rule.clone()).into());
    }
    for (key, value) in readings_members(readings) {
        object.insert(key.into(), value.into());
    }
    state
}

fn execute_applied_state(
    definition: &BackendDefinition,
    applied: &AppliedRule,
    configuration_variables: &BTreeSet<Variable>,
) -> Result<RpcValue, RpcFault> {
    let mut state = execute_state(definition, &applied.pattern, configuration_variables)?;
    let RpcValue::Object(object) = &mut state else {
        unreachable!("execute_state always returns an object")
    };
    // k-rust extension: the readings the candidate's own work took (`readings`, `picks`).
    for (key, value) in readings_members(&k_rust_backend::diagnostic::parameter_readings(
        &applied.diagnostics,
    )) {
        object.insert(key.into(), value.into());
    }
    object.insert(
        "rule-id".into(),
        Value::String(applied.unique_id.clone()).into(),
    );
    if let Some(rule_predicate) = externalize::predicates_pattern(
        &applied.rule_predicates,
        &applied.pattern.term.sort(),
        |predicate| {
            externalize::booster_rule_predicate_pattern_in_definition(
                definition,
                predicate,
                &applied.pattern.term.sort(),
            )
        },
        externalize::ConjunctionShape::LeftNested,
    ) {
        object.insert(
            "rule-predicate".into(),
            encode_kore_source_raw(&rule_predicate)?,
        );
    }
    let (_, state_substitution) = split_constraints(
        &applied.pattern.constraints,
        configuration_variables,
        definition.sort_graph(),
    );
    let response_variables = configuration_variables
        .iter()
        .chain(&pattern_variables(&applied.pattern))
        .cloned()
        .collect::<BTreeSet<_>>();
    let substitution = project_rule_substitution(
        &applied.rule_substitution,
        &state_substitution,
        &response_variables,
    );
    if let Some(value) = encode_substitution_source(
        &substitution,
        &applied.pattern.term.sort(),
        externalize::ConjunctionShape::LeftNested,
    )? {
        object.insert("rule-substitution".into(), value);
    }
    Ok(state)
}

/// The rule substitution of an applied rule as the response prints it: each rule variable
/// bound to its value under the state's substitution.
///
/// The bindings are one predicate, so a rule variable and a variable of a value must print
/// apart, or the predicate would equate two variables under one name. A rule variable prints
/// with its `Rule#` marker escaped (`Rule-hX`), which only a name read from KORE spelled that
/// way can print like. When a variable of a value, or of the response (`response_variables`:
/// the request's and the next state's), prints like a rule variable, that rule variable is
/// renamed apart to the first `{name}!apart{N}` that prints like none of them and like no
/// other key (`Rule-hX-bapart0`); its rule name is still the part before the `!`.
fn project_rule_substitution(
    substitution: &Substitution,
    state_substitution: &Substitution,
    response_variables: &BTreeSet<Variable>,
) -> Substitution {
    let projected = substitution
        .iter()
        .map(|(variable, value)| (variable.clone(), substitute(value, state_substitution)))
        .collect::<Vec<_>>();
    let mut taken = response_variables
        .iter()
        .chain(
            projected
                .iter()
                .flat_map(|(_, value)| value.attributes().variables.iter()),
        )
        .map(|variable| encode_variable_name(&variable.name))
        .collect::<BTreeSet<_>>();
    let clashing = projected
        .iter()
        .filter(|(variable, _)| taken.contains(&encode_variable_name(&variable.name)))
        .map(|(variable, _)| variable.clone())
        .collect::<BTreeSet<_>>();
    taken.extend(
        projected
            .iter()
            .map(|(variable, _)| encode_variable_name(&variable.name)),
    );
    projected
        .into_iter()
        .map(|(variable, value)| {
            if !clashing.contains(&variable) {
                return (variable, value);
            }
            // Invariant: `counter` only grows, so at most |taken| + 1 names are tried.
            let mut counter = 0;
            let name = loop {
                let name = with_fresh_marker(&variable.name, FreshMarker::Apart, counter);
                counter += 1;
                if taken.insert(encode_variable_name(&name)) {
                    break name;
                }
            };
            (variable.with_name(name), value)
        })
        .collect()
}

fn pattern_variables(pattern: &Pattern) -> BTreeSet<Variable> {
    pattern
        .term
        .attributes()
        .variables
        .iter()
        .cloned()
        .chain(
            pattern
                .constraints
                .iter()
                .flat_map(Predicate::free_variables),
        )
        .collect()
}

fn split_constraints(
    constraints: &[Predicate],
    configuration_variables: &BTreeSet<Variable>,
    sorts: &SortGraph,
) -> (Vec<Predicate>, Substitution) {
    let (extracted, mut predicates) = extract_substitution(constraints, sorts);
    let mut substitution = Substitution::new();
    for (variable, value) in extracted {
        if configuration_variables.contains(&variable) || is_rewrite_existential(&variable) {
            substitution.insert(variable, value);
        } else {
            predicates.push(Predicate::Equals(Term::variable(variable), value));
        }
    }
    (predicates, substitution)
}

/// Whether `variable` is a right-hand-side existential a rewrite of this request minted: its
/// name carries the `Ex#` marker the rewriter gives it, and its rule name is a K `?` variable.
/// No request variable has a marker, whatever it is spelled (`Ex-hVar'Ques'X-b0` is read as an
/// ordinary variable), so a variable of the request is never projected as one.
fn is_rewrite_existential(variable: &Variable) -> bool {
    let (provenance, rest) = split_marker(&variable.name, &[VariableProvenance::Existential]);
    if provenance != Some(VariableProvenance::Existential) {
        return false;
    }
    let (_, decoded) = k_rust::kast::identifier::decode_variable(&rest);
    decoded.is_ok_and(|name| name.starts_with('?'))
}

#[deny(clippy::wildcard_enum_match_arm)]
fn implication_result(
    antecedent: &KorePattern,
    consequent: &KorePattern,
    result_sort: &BackendSort,
    verdict: ImplicationVerdict,
) -> Result<Value, RpcFault> {
    let status = match verdict.status() {
        ImplicationStatus::Valid => "valid",
        ImplicationStatus::Invalid => "invalid",
        ImplicationStatus::Indeterminate => "indeterminate",
    };
    let implication = KorePattern::Implies {
        sort: externalize::sort(result_sort),
        left: Box::new(antecedent.clone()),
        right: Box::new(consequent.clone()),
    };
    let mut output = json!({
        "implication": encode_kore(&implication)?,
        "status": status,
    });
    if let Some(condition) = verdict.into_condition() {
        let sides = backend_implication::ImplicationSides::new(antecedent, consequent);
        let substitution = backend_implication::condition_substitution(
            &condition.substitution,
            result_sort,
            &sides,
        )
        .unwrap_or_else(|| KorePattern::Top {
            sort: externalize::sort(result_sort),
        });
        let predicate = externalize::predicates_pattern(
            &condition.predicates,
            result_sort,
            |predicate| externalize::predicate_pattern(predicate, result_sort),
            externalize::ConjunctionShape::LeftNested,
        )
        .unwrap_or_else(|| KorePattern::Top {
            sort: externalize::sort(result_sort),
        });
        output["condition"] = json!({
            "substitution": encode_kore(&substitution)?,
            "predicate": encode_kore(&predicate)?,
        });
    }
    Ok(output)
}

pub(super) fn serve(
    backend: Backend,
    address: impl ToSocketAddrs,
    reading_mode: k_rust::backend::ReadingModeArg,
) -> Result<(), Box<dyn Error>> {
    let listener = TcpListener::bind(address)?;
    eprintln!("KORE JSON-RPC listening on {}", listener.local_addr()?);
    let service = Arc::new(Mutex::new(
        RpcService::with_backend(backend).with_reading_mode(reading_mode),
    ));
    #[cfg(feature = "measure")]
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    #[cfg(all(feature = "measure", unix))]
    {
        // The handler only sets a flag. A local wake-up connection after SIGTERM releases accept;
        // finished sessions are joined before main writes the process counter dump.
        unsafe {
            libc::signal(
                libc::SIGTERM,
                request_shutdown as *const () as libc::sighandler_t,
            );
            libc::signal(
                libc::SIGINT,
                request_shutdown as *const () as libc::sighandler_t,
            );
        }
    }
    #[cfg(all(feature = "measure", unix))]
    let mut workers = Vec::new();
    for connection in listener.incoming() {
        #[cfg(all(feature = "measure", unix))]
        if SHUTDOWN_REQUESTED.load(std::sync::atomic::Ordering::Relaxed) {
            break;
        }
        let stream = connection?;
        let service = Arc::clone(&service);
        #[cfg(feature = "measure")]
        let dispatch = dispatch.clone();
        let worker = thread::Builder::new()
            .name("krust-kore-rpc".into())
            .stack_size(CONNECTION_STACK_SIZE)
            .spawn(move || {
                #[cfg(feature = "measure")]
                let _merge = k_rust_kore::measure::MergeOnDrop;
                #[cfg(feature = "measure")]
                let _default = tracing::dispatcher::set_default(&dispatch);
                if let Err(error) = serve_connection(stream, service) {
                    eprintln!("KORE JSON-RPC connection failed: {error}");
                }
            })?;
        #[cfg(all(feature = "measure", unix))]
        workers.push(worker);
        #[cfg(not(all(feature = "measure", unix)))]
        drop(worker);
    }
    // Only the measured Unix server returns on a signal. Wait for those sessions so their
    // MergeOnDrop counters are present before the process dump; ordinary serving never exits.
    #[cfg(all(feature = "measure", unix))]
    for worker in workers {
        worker
            .join()
            .map_err(|_| io::Error::other("KORE JSON-RPC connection panicked"))?;
    }
    Ok(())
}

/// Serves one connection until its client stops sending. Closing either direction of the
/// connection ends the session: nothing more can be requested, so every active and queued
/// request of the connection is cancelled and none of them is answered.
///
/// Every path out of this function ends the [`ConnectionSession`]: the normal end through
/// [`ConnectionSession::finish`], an early return or an unwind through its `Drop`, so no request
/// of the connection outlives it.
fn serve_connection(
    stream: TcpStream,
    service: Arc<Mutex<RpcService>>,
) -> Result<(), Box<dyn Error>> {
    enable_keepalive(&stream)?;
    let mut reader = stream.try_clone()?;
    let writer = Arc::new(Mutex::new(BufWriter::new(stream)));
    let session = ConnectionSession::start(Arc::clone(&writer), service)?;

    let mut buffer = Vec::new();
    let mut connection_error = None;
    loop {
        let message = match read_json_message(&mut reader, &mut buffer) {
            Ok(Some(message)) => message,
            Ok(None) => break,
            Err(error) => {
                connection_error = Some(error);
                break;
            }
        };
        if message.value.as_ref().is_some_and(is_standalone_cancel) {
            if let Some(active) = session.active()?
                && active.cancel()
                && let Some(response) = active.cancellation_response()
                && let Err(error) = write_response(&writer, response)
            {
                connection_error = Some(error);
                break;
            }
            continue;
        }
        if !session.admit(message.value)? {
            break;
        }
    }
    session.finish()?;
    if let Some(error) = connection_error {
        return Err(error.into());
    }
    Ok(())
}

use session::ConnectionSession;

/// A connection's requests and the worker that runs them. A
/// [`RequestControl`](session::RequestControl) exists only as a request admitted by a
/// [`ConnectionSession`] (its constructor is private to this module), so every request is in the
/// queue of the session that ends it.
mod session {
    use std::{
        collections::VecDeque,
        io::{self, BufWriter},
        net::TcpStream,
        sync::{
            Arc, Mutex, PoisonError,
            atomic::{AtomicU8, Ordering},
            mpsc,
        },
        thread,
    };

    use k_rust_backend::stop::CancellationToken;

    use super::{CONNECTION_STACK_SIZE, Frame, RpcService, cancellation_response, write_response};

    const REQUEST_PENDING: u8 = 0;
    const REQUEST_CANCELLED: u8 = 1;
    const REQUEST_COMPLETED: u8 = 2;

    /// One admitted request: its cancellation token, whether it was cancelled or completed
    /// first, and the answer a standalone cancel of it receives.
    pub(super) struct RequestControl {
        token: CancellationToken,
        state: AtomicU8,
        cancellation_response: Option<String>,
    }

    impl RequestControl {
        fn new(message: Option<&Frame>) -> Self {
            Self {
                token: CancellationToken::new(),
                state: AtomicU8::new(REQUEST_PENDING),
                cancellation_response: message.and_then(cancellation_response),
            }
        }

        /// Cancels the request unless it already completed or was cancelled; returns whether
        /// this call cancelled it.
        pub(super) fn cancel(&self) -> bool {
            if self
                .state
                .compare_exchange(
                    REQUEST_PENDING,
                    REQUEST_CANCELLED,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                )
                .is_err()
            {
                return false;
            }
            self.token.cancel();
            true
        }

        /// The answer to a standalone cancel of this request, if the request has an id.
        pub(super) fn cancellation_response(&self) -> Option<&str> {
            self.cancellation_response.as_deref()
        }

        fn is_cancelled(&self) -> bool {
            self.state.load(Ordering::Acquire) == REQUEST_CANCELLED
        }

        fn complete(&self) -> bool {
            self.state
                .compare_exchange(
                    REQUEST_PENDING,
                    REQUEST_COMPLETED,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                )
                .is_ok()
        }
    }

    type Controls = Arc<Mutex<VecDeque<Arc<RequestControl>>>>;
    type Admitted = (Option<Frame>, Arc<RequestControl>);
    type Worker = thread::JoinHandle<io::Result<()>>;

    fn queue_poisoned() -> io::Error {
        io::Error::other("KORE JSON-RPC request queue was poisoned")
    }

    /// A connection's session: owns every request control it admitted and the worker that runs
    /// them, in admission order. Ending it, by [`Self::finish`] or by dropping it, cancels every
    /// admitted request, closes the queue and joins the worker, in that order, so no request of
    /// the connection outlives its session and the worker never holds the shared service for a
    /// request nobody can ask about any more.
    pub(super) struct ConnectionSession {
        controls: Controls,
        sender: Option<mpsc::Sender<Admitted>>,
        worker: Option<Worker>,
    }

    impl ConnectionSession {
        /// Starts the worker that runs this session's requests one at a time on `service` and
        /// writes their answers to `writer`.
        pub(super) fn start(
            writer: Arc<Mutex<BufWriter<TcpStream>>>,
            service: Arc<Mutex<RpcService>>,
        ) -> io::Result<Self> {
            #[cfg(feature = "measure")]
            let dispatch = tracing::dispatcher::get_default(Clone::clone);
            let controls = Controls::default();
            let (sender, receiver) = mpsc::channel::<Admitted>();
            let worker_controls = Arc::clone(&controls);
            let worker = thread::Builder::new()
                .name("krust-kore-rpc-worker".into())
                .stack_size(CONNECTION_STACK_SIZE)
                .spawn(move || -> io::Result<()> {
                    #[cfg(feature = "measure")]
                    let _merge = k_rust_kore::measure::MergeOnDrop;
                    #[cfg(feature = "measure")]
                    let _default = tracing::dispatcher::set_default(&dispatch);
                    for (message, control) in receiver {
                        // A request that was cancelled before it runs (its session ended while it
                        // was queued, or while this worker waited for another connection's request)
                        // is not run.
                        let response = if control.is_cancelled() {
                            None
                        } else {
                            control.token.scope(|| {
                                service
                                    .lock()
                                    .map_err(|_| {
                                        io::Error::other("KORE JSON-RPC session lock was poisoned")
                                    })
                                    .map(|mut service| {
                                        if control.is_cancelled() {
                                            None
                                        } else {
                                            service.handle_parsed(message.as_ref())
                                        }
                                    })
                            })?
                        };
                        if control.complete()
                            && let Some(response) = response
                        {
                            write_response(&writer, &response)?;
                        }
                        let removed = worker_controls
                            .lock()
                            .map_err(|_| queue_poisoned())?
                            .pop_front();
                        debug_assert!(removed.is_some_and(|queued| Arc::ptr_eq(&queued, &control)));
                    }
                    Ok(())
                })?;
            Ok(Self {
                controls,
                sender: Some(sender),
                worker: Some(worker),
            })
        }

        /// Admits one request and queues it for the worker; `Ok(false)` when the worker has
        /// stopped and nothing more can be served.
        pub(super) fn admit(&self, message: Option<Frame>) -> io::Result<bool> {
            let control = Arc::new(RequestControl::new(message.as_ref()));
            self.controls
                .lock()
                .map_err(|_| queue_poisoned())?
                .push_back(Arc::clone(&control));
            Ok(self
                .sender
                .as_ref()
                .is_some_and(|sender| sender.send((message, control)).is_ok()))
        }

        /// The request the worker runs now or runs next: the oldest admitted one that has not
        /// finished.
        pub(super) fn active(&self) -> io::Result<Option<Arc<RequestControl>>> {
            Ok(self
                .controls
                .lock()
                .map_err(|_| queue_poisoned())?
                .front()
                .cloned())
        }

        /// Ends the session normally: cancels, closes and joins as `Drop` does, then reports a
        /// poisoned queue or the worker's error.
        pub(super) fn finish(mut self) -> io::Result<()> {
            let (poisoned, joined) = self.end();
            if poisoned {
                return Err(queue_poisoned());
            }
            match joined {
                Some(Ok(result)) => result,
                Some(Err(_)) => Err(io::Error::other("KORE JSON-RPC worker panicked")),
                None => Ok(()),
            }
        }

        /// Cancels every admitted request, closes the queue and joins the worker. The controls
        /// are cancelled even when their lock is poisoned: a poisoned lock says a thread panicked
        /// while holding it, not that the queue lost its requests, and a request left running
        /// would keep the worker, and the service lock it holds, for as long as it runs. Returns
        /// whether the lock was poisoned and the worker's outcome (`None` once already ended).
        fn end(&mut self) -> (bool, Option<thread::Result<io::Result<()>>>) {
            let controls = self.controls.lock();
            let poisoned = controls.is_err();
            for control in controls.unwrap_or_else(PoisonError::into_inner).iter() {
                control.cancel();
            }
            self.sender = None;
            (poisoned, self.worker.take().map(Worker::join))
        }
    }

    impl Drop for ConnectionSession {
        fn drop(&mut self) {
            // The outcome belongs to `finish`; a session dropped on another path only needs
            // its requests ended.
            let _ = self.end();
        }
    }

    #[cfg(test)]
    mod tests {
        use std::{
            io::Read,
            net::{TcpListener, TcpStream},
            sync::{TryLockError, mpsc},
            time::{Duration, Instant},
        };

        use super::super::tests::{divergent_execute, looping_service};
        use super::*;

        /// A hang detector, not a timing assertion.
        const WATCHDOG: Duration = Duration::from_secs(60);

        /// What the test observes of a session's divergent request after the session ends.
        struct Observed {
            service: Arc<Mutex<RpcService>>,
            control: Arc<RequestControl>,
            client: TcpStream,
        }

        /// A session whose worker is running a divergent request, with its controls lock
        /// poisoned by a thread that panicked while holding it.
        fn running_divergent_request_with_poisoned_controls() -> (ConnectionSession, Observed) {
            let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
            let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (stream, _) = listener.accept().unwrap();
            let writer = Arc::new(Mutex::new(BufWriter::new(stream)));
            let service = Arc::new(Mutex::new(looping_service()));
            let session = ConnectionSession::start(writer, Arc::clone(&service)).unwrap();
            assert!(
                session
                    .admit(Some(
                        Frame::parse(&divergent_execute().to_string()).unwrap()
                    ))
                    .unwrap()
            );
            let control = session.active().unwrap().expect("the admitted request");

            // The request runs once the worker holds the service lock.
            let started = Instant::now();
            while !matches!(service.try_lock(), Err(TryLockError::WouldBlock)) {
                assert!(started.elapsed() < WATCHDOG, "the request never started");
                thread::yield_now();
            }

            let controls = Arc::clone(&session.controls);
            let poisoner = thread::spawn(move || {
                let _held = controls.lock().unwrap();
                panic!("poison the session's controls lock");
            });
            assert!(poisoner.join().is_err());
            assert!(session.controls.is_poisoned());
            assert!(session.active().is_err());
            assert!(!control.is_cancelled(), "the request is still running");
            let observed = Observed {
                service,
                control,
                client,
            };
            (session, observed)
        }

        /// Ends the session on another thread, so a session that fails to end fails the test
        /// instead of hanging it.
        fn end_within_watchdog<T: Send + 'static>(
            session: ConnectionSession,
            end: impl FnOnce(ConnectionSession) -> T + Send + 'static,
        ) -> T {
            let (done, ended) = mpsc::channel();
            thread::spawn(move || {
                let _ = done.send(end(session));
            });
            ended
                .recv_timeout(WATCHDOG)
                .expect("ending the session must cancel its running request and join the worker")
        }

        fn assert_request_ended_by_cancellation(observed: Observed) {
            let Observed {
                service,
                control,
                mut client,
            } = observed;
            // The worker was joined, so the divergent request returned; it returns only by
            // observing its cancellation.
            assert!(control.is_cancelled());
            assert!(control.token.is_cancelled());
            assert!(
                service.try_lock().is_ok(),
                "the service lock is released and not poisoned"
            );
            // The session's writer is gone with its worker, and nothing was answered.
            client.set_read_timeout(Some(WATCHDOG)).unwrap();
            let mut answer = String::new();
            client.read_to_string(&mut answer).unwrap();
            assert!(
                answer.is_empty(),
                "a request that was cancelled by the end of its session is not answered: {answer}"
            );
        }

        #[test]
        fn dropping_a_session_with_a_poisoned_queue_cancels_its_running_request_then_joins() {
            let (session, observed) = running_divergent_request_with_poisoned_controls();
            end_within_watchdog(session, drop);
            assert_request_ended_by_cancellation(observed);
        }

        #[test]
        fn finishing_a_session_with_a_poisoned_queue_cancels_joins_and_reports_the_poison() {
            let (session, observed) = running_divergent_request_with_poisoned_controls();
            let result = end_within_watchdog(session, ConnectionSession::finish);
            assert_eq!(
                result.unwrap_err().to_string(),
                queue_poisoned().to_string()
            );
            assert_request_ended_by_cancellation(observed);
        }
    }
}

fn enable_keepalive(stream: &TcpStream) -> io::Result<()> {
    let keepalive = socket2::TcpKeepalive::new()
        .with_time(KEEPALIVE_IDLE)
        .with_interval(KEEPALIVE_INTERVAL)
        .with_retries(KEEPALIVE_RETRIES);
    let socket = socket2::SockRef::from(stream);
    socket.set_tcp_keepalive(&keepalive)?;
    #[cfg(any(target_os = "linux", target_os = "android"))]
    socket.set_tcp_user_timeout(Some(UNACKNOWLEDGED_DATA_TIMEOUT))?;
    Ok(())
}

/// The size of every read from a connection.
const READ_CHUNK: usize = 4096;

struct FramedMessage {
    /// The message, or `None` when the frame was not valid JSON.
    value: Option<Frame>,
    #[cfg(test)]
    raw: String,
}

/// Reads the next message of a connection, `None` at the end of the stream; `buffer` holds the
/// bytes read but not yet framed, between calls.
///
/// A message is one JSON value ([`framing::Scanner`]). The connection is read in chunks of
/// [`READ_CHUNK`] bytes, only when the scanner needs a byte past those buffered, so which bytes
/// form a frame depends on the bytes and on where reads end:
///
/// - A value that starts with `t`, `f`, `n`, `-` or a digit (a scalar) never waits for another
///   read while it is scanned: the end of the bytes read so far ends it. A number is complete
///   there (`12` then `34` are two messages); a number that cannot end there (`1.`, `1e`, `-`) is
///   malformed; an unfinished literal (`tr`) reads once more and is scanned again, and is
///   malformed if the stream has ended. A read error there ends the connection.
/// - Any other value waits for more bytes until it is complete or malformed. A read error while
///   it waits (other than an interrupted read, which is retried) makes the frame malformed.
/// - A malformed frame is the buffered bytes up to and including the first line feed, or every
///   buffered byte when none is buffered; it is answered as a parse error. Bytes that are not
///   UTF-8 in it end the connection instead.
/// - At the end of the stream, buffered bytes that are not all whitespace are one malformed frame.
fn read_json_message(
    reader: &mut impl Read,
    buffer: &mut Vec<u8>,
) -> io::Result<Option<FramedMessage>> {
    let mut scanner = Scanner::default();
    // The stream has ended: a read returned no bytes.
    let mut ended = false;
    loop {
        // A scalar ends at the end of the bytes read so far.
        let at_end = ended || scanner.is_scalar();
        match scanner.scan(buffer, at_end) {
            Outcome::Complete(end) => {
                return match Frame::take(buffer, &scanner, end) {
                    Some(frame) => Ok(Some(FramedMessage {
                        #[cfg(test)]
                        raw: frame.raw().to_owned(),
                        value: Some(frame),
                    })),
                    // A value that is not UTF-8 is malformed.
                    None => malformed_line(buffer),
                };
            }
            Outcome::Syntax => return malformed_line(buffer),
            Outcome::NeedByte if scanner.is_scalar() => {}
            Outcome::NeedByte => match read_chunk(reader, buffer) {
                Ok(0) => ended = true,
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(_) => return malformed_line(buffer),
            },
            Outcome::Eof if scanner.is_scalar() => {
                if read_chunk(reader, buffer)? == 0 {
                    return malformed(buffer, buffer.len());
                }
                scanner = Scanner::default();
            }
            Outcome::Eof => {
                if buffer.iter().all(u8::is_ascii_whitespace) {
                    buffer.clear();
                    return Ok(None);
                }
                return malformed(buffer, buffer.len());
            }
        }
    }
}

/// Reads one chunk into the end of `buffer`; the number of bytes read.
fn read_chunk(reader: &mut impl Read, buffer: &mut Vec<u8>) -> io::Result<usize> {
    let length = buffer.len();
    buffer.resize(length + READ_CHUNK, 0);
    let read = reader.read(&mut buffer[length..]);
    buffer.truncate(length + *read.as_ref().unwrap_or(&0));
    read
}

/// The malformed frame of the buffered bytes up to the first line feed.
fn malformed_line(buffer: &mut Vec<u8>) -> io::Result<Option<FramedMessage>> {
    let consumed = buffer
        .iter()
        .position(|byte| *byte == b'\n')
        .map_or(buffer.len(), |newline| newline + 1);
    malformed(buffer, consumed)
}

/// The malformed frame of the first `consumed` buffered bytes, an error when they are not UTF-8.
fn malformed(buffer: &mut Vec<u8>, consumed: usize) -> io::Result<Option<FramedMessage>> {
    let raw = std::str::from_utf8(&buffer[..consumed])
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    #[cfg(test)]
    let raw = raw.to_owned();
    #[cfg(not(test))]
    let _ = raw;
    buffer.drain(..consumed);
    Ok(Some(FramedMessage {
        value: None,
        #[cfg(test)]
        raw,
    }))
}

fn write_response(writer: &Mutex<BufWriter<TcpStream>>, response: &str) -> io::Result<()> {
    let mut writer = writer
        .lock()
        .map_err(|_| io::Error::other("KORE JSON-RPC response writer was poisoned"))?;
    writer.write_all(response.as_bytes())?;
    writer.write_all(b"\n")?;
    #[cfg(feature = "measure")]
    if measure::output_counting_enabled() {
        measure::add(Counter::RpcJsonBytesWritten, response.len() as u64 + 1);
    }
    writer.flush()
}

fn is_standalone_cancel(message: &Frame) -> bool {
    let Some(RequestMembers {
        jsonrpc,
        method,
        id,
        ..
    }) = message.members()
    else {
        return false;
    };
    jsonrpc.and_then(json_string).as_deref() == Some(JSON_RPC_VERSION)
        && method.and_then(json_string).as_deref() == Some("cancel")
        && id.is_none_or(|id| request_id(id).is_some())
}

fn cancellation_response(message: &Frame) -> Option<String> {
    let response = match json_elements(message.value()) {
        Some(requests) => {
            let responses = requests
                .iter()
                .filter_map(|request| {
                    let [id] = object_members(request.get(), ["id"])?;
                    cancellation_error(id.as_deref().map(RawValue::get))
                })
                .collect::<Vec<_>>();
            (!responses.is_empty()).then_some(RpcValue::Array(responses))
        }
        None => cancellation_error(message.members()?.id),
    }?;
    Some(response.to_json_string())
}

/// The cancelled fault for an object request whose `id` member is `id`, echoing that member as
/// sent; `None` for a request without one.
fn cancellation_error(id: Option<&str>) -> Option<RpcValue> {
    let id = id?;
    let id = request_id(id).map_or_else(|| echo(id), RpcValue::Plain);
    Some(RpcFault::cancelled().into_response(id))
}

#[cfg(test)]
mod tests {
    use std::{
        collections::VecDeque,
        io::{BufRead, BufReader, Read, Write},
        net::{Shutdown, TcpListener, TcpStream},
        sync::{Arc, Mutex, mpsc},
    };

    use k_rust::builtin::embedded;
    use k_rust::kompile::{CompilationBackend, CompileOptions, compile_loaded_definition};
    use k_rust::kore::{
        ast::Symbol,
        parser::{parse_definition, parse_pattern},
    };
    use k_rust::outer::{LoadOptions, ResolvedSource, load_with_options};
    use k_rust_backend::term::Term;

    use super::*;

    struct Chunks(VecDeque<Vec<u8>>);

    impl Read for Chunks {
        fn read(&mut self, destination: &mut [u8]) -> io::Result<usize> {
            let Some(chunk) = self.0.pop_front() else {
                return Ok(0);
            };
            assert!(chunk.len() <= destination.len());
            destination[..chunk.len()].copy_from_slice(&chunk);
            Ok(chunk.len())
        }
    }

    /// A stop inside `implies` reaches it on the outer layer of the check's result and is the
    /// request's fault, with the fault every method gives that cause (`From<StopCause>`); only a
    /// failure of the check itself is an implication-check error.
    #[test]
    fn a_stopped_implication_check_is_the_requests_fault() {
        let token = k_rust_backend::stop::CancellationToken::new();
        token.cancel();
        let cancelled: Stoppable<Result<ImplicationVerdict, ImplicationError>> =
            token.scope(|| stop::check().map(|()| Ok(ImplicationVerdict::VacuouslyValid)));
        let fault = implication_check_result(cancelled).expect_err("a stop is a fault");
        assert_eq!(
            (fault.code, fault.message.as_str()),
            (-32000, "Request cancelled")
        );
        let exhausted =
            StopCause::StackExhausted(k_rust_backend::stop::StackLimit::ThreadBudget(1 << 30));
        let fault = RpcFault::from(exhausted.clone());
        assert_eq!(
            (fault.code, fault.message.as_str()),
            (-32002, "Runtime error")
        );
        assert_eq!(fault.data_value().unwrap()["error"], exhausted.to_string());

        let fault = implication_check_result(Ok(Err(ImplicationError::Simplification(
            SimplificationError::DisjunctiveResult {
                rule_id: "r".into(),
                alternatives: 2,
            },
        ))))
        .expect_err("a failure is a fault");
        assert_eq!(
            (fault.code, fault.message.as_str()),
            (
                BackendErrorKind::ImplicationCheckError as i64,
                "Implication check error"
            )
        );
    }

    fn read_raw(reader: &mut impl Read, buffer: &mut Vec<u8>) -> Option<String> {
        read_json_message(reader, buffer)
            .unwrap()
            .map(|message| message.raw)
    }

    #[test]
    fn framing_keeps_split_and_coalesced_messages_and_trailing_whitespace() {
        let mut reader = Chunks(VecDeque::from([
            b"  {\"id\":1,\"message\":\"part".to_vec(),
            b" two\"}\n{\"id\":2} \n{\"id\":3}\n \t".to_vec(),
        ]));
        let mut buffer = Vec::new();
        assert_eq!(
            read_raw(&mut reader, &mut buffer).as_deref(),
            Some("  {\"id\":1,\"message\":\"part two\"}")
        );
        assert_eq!(
            read_raw(&mut reader, &mut buffer).as_deref(),
            Some("\n{\"id\":2}")
        );
        assert_eq!(
            read_raw(&mut reader, &mut buffer).as_deref(),
            Some(" \n{\"id\":3}")
        );
        assert_eq!(read_raw(&mut reader, &mut buffer), None);
    }

    #[test]
    fn framing_returns_malformed_line_then_next_message() {
        let mut reader = Chunks(VecDeque::from([b"{bad}\n{\"id\":4}\n".to_vec()]));
        let mut buffer = Vec::new();
        assert_eq!(
            read_raw(&mut reader, &mut buffer).as_deref(),
            Some("{bad}\n")
        );
        assert_eq!(
            read_raw(&mut reader, &mut buffer).as_deref(),
            Some("{\"id\":4}")
        );
    }

    #[test]
    fn framing_returns_incomplete_message_at_eof() {
        let mut reader = Chunks(VecDeque::from([b"  {\"id\":".to_vec(), b"5".to_vec()]));
        let mut buffer = Vec::new();
        assert_eq!(
            read_raw(&mut reader, &mut buffer).as_deref(),
            Some("  {\"id\":5")
        );
        assert_eq!(read_raw(&mut reader, &mut buffer), None);
    }

    #[test]
    fn framing_ends_complete_scalar_at_read_boundary() {
        struct OneRead(bool);
        impl Read for OneRead {
            fn read(&mut self, destination: &mut [u8]) -> io::Result<usize> {
                assert!(!self.0, "complete scalar must not wait for another read");
                self.0 = true;
                destination[..4].copy_from_slice(b"true");
                Ok(4)
            }
        }
        let mut buffer = Vec::new();
        assert_eq!(
            read_raw(&mut OneRead(false), &mut buffer),
            Some("true".into())
        );

        let mut split = Chunks(VecDeque::from([b"tr".to_vec(), b"ue".to_vec()]));
        assert_eq!(read_raw(&mut split, &mut buffer), Some("true".into()));
    }

    #[test]
    fn malformed_message_then_valid_message_keeps_error_response_bytes() {
        let expected_error = service().handle_line("{bad}\n").unwrap();
        let valid = r#"{"jsonrpc":"2.0","id":5,"method":"missing"}"#;
        let expected_valid = service().handle_line(valid).unwrap();
        let (address, done) = spawn_server(service(), 1);
        let mut client = TcpStream::connect(address).unwrap();
        client
            .write_all(format!("{{bad}}\n{valid}").as_bytes())
            .unwrap();
        let mut responses = BufReader::new(client.try_clone().unwrap());
        let mut line = String::new();
        responses.read_line(&mut line).unwrap();
        assert_eq!(line, format!("{expected_error}\n"));
        line.clear();
        responses.read_line(&mut line).unwrap();
        assert_eq!(line, format!("{expected_valid}\n"));
        client.shutdown(Shutdown::Write).unwrap();
        done.recv_timeout(Duration::from_secs(5)).unwrap().unwrap();
    }

    /// The protocol tests' text. It writes no no-junk sentence at SortState, so
    /// kk:t396-ctor-attribute-alone's default no junk confines SortState to its generators; with
    /// `next` alone that is one element, and `state`, no generator, would be demanded a value of
    /// a finite sort (nojunk-default-bound, NOJUNK-COUNT). The unused recursive constructor
    /// `more` keeps SortState infinite, so these tests keep testing the protocol (AUDIT396-5's
    /// pattern).
    const DEFINITION: &str = r#"[]
        module TEST
          sort SortState{} []
          symbol state{}() : SortState{}
            [function{}(), total{}(), injective{}(), no-evaluators{}()]
          symbol next{}() : SortState{}
            [constructor{}(), total{}(), injective{}()]
          symbol more{}(SortState{}) : SortState{}
            [constructor{}(), total{}(), injective{}()]
          axiom{} \rewrites{SortState{}}(
            \and{SortState{}}(state{}(), \top{SortState{}}()),
            \and{SortState{}}(next{}(), \top{SortState{}}())
          )
            [label{}("TEST.step"), UNIQUE'Unds'ID{}("rule-id")]
        endmodule []"#;

    fn service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(DEFINITION).unwrap(),
            "TEST",
        ))
    }

    fn implication_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  sort SortK{} []
                  symbol value{}() : SortK{} [constructor{}()]
                  symbol other{}() : SortK{} [constructor{}()]
                  symbol macroValue{}() : SortK{} [functional{}(), macro{}()]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn simplifying_implication_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  sort SortState{} []
                  symbol initial{}() : SortState{} [function{}(), total{}()]
                  symbol state{}() : SortState{} [constructor{}()]
                  axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortState{}, R}(
                      initial{}(),
                      \and{SortState{}}(state{}(), \top{SortState{}}())
                    )
                  ) [label{}("init"), simplification{}()]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn budget_policy_service() -> RpcService {
        let mut theory = String::new();
        for index in 0..=128 {
            theory.push_str(&format!(
                "symbol chain{index}{{}}() : SortState{{}} [function{{}}()]\n"
            ));
        }
        for index in 0..128 {
            let next = index + 1;
            theory.push_str(&format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortState{{}}, R}}(
                        chain{index}{{}}(),
                        \and{{SortState{{}}}}(chain{next}{{}}(), \top{{SortState{{}}}}())
                    )
                ) [label{{}}("chain-{index}"), simplification{{}}()]
                "#
            ));
        }
        theory.push_str(
            r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortState{}, R}(
                    chain128{}(),
                    \and{SortState{}}(\dv{SortState{}}("done"), \top{SortState{}}())
                )
            ) [label{}("chain-done"), simplification{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(
                    wrap{}(X:SortState{}),
                    \equals{SortState{}, SortState{}}(chain0{}(), \dv{SortState{}}("done"))
                ),
                \dv{SortState{}}("done")
            ) [label{}("conditional")]
            "#,
        );
        let source = format!(
            r#"[]
            module TEST
                sort SortState{{}} [hasDomainValues{{}}()]
                symbol wrap{{}}(SortState{{}}) : SortState{{}}
                    [function{{}}(), total{{}}(), injective{{}}(), no-evaluators{{}}()]
                {theory}
            endmodule []"#
        );
        RpcService::new(BackendSession::new(
            parse_definition(&source).expect("budget definition should parse"),
            "TEST",
        ))
    }

    fn smt_implication_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), smt-hook{}("<")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn boolean_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn unsupported_hook_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  sort SortState{} [hasDomainValues{}()]
                  hooked-symbol missing{}(SortState{}) : SortState{}
                    [function{}(), hook{}("TEST.missing")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    /// A text whose start applies the console hook `IO.write`. SortK writes no no-junk sentence;
    /// with `dotk` its only generator, t396's default no junk would confine SortK to one element
    /// and refuse the start's `write`, no generator, before the hook is met (nojunk-default-bound).
    /// The unused recursive constructor `more` keeps SortK infinite, so the test keeps testing
    /// the unsupported hook (AUDIT396-5's pattern).
    fn console_hook_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                  sort SortK{} []
                  symbol dotk{}() : SortK{} [constructor{}(), total{}()]
                  symbol more{}(SortK{}) : SortK{} [constructor{}(), total{}(), injective{}()]
                  hooked-symbol write{}(SortInt{}, SortString{}) : SortK{}
                    [function{}(), total{}(), hook{}("IO.write")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    /// `hz(I) => val(10 /Int I) ensures I ==Int 0`, compiled from K source: every instance of
    /// `hz(X)` has an applicable rule whose one candidate carries `10 /Int X` defined and
    /// `X = 0`, which together are `\bottom`.
    fn carried_empty_candidate_service() -> RpcService {
        use k_rust::{
            backend::Backend,
            builtin::embedded,
            kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
            outer::{LoadOptions, ResolvedSource, load_with_options},
        };
        const SOURCE: &str = r#"module HZ-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= hz(Int) [symbol(hz)] | val(Int) [symbol(val)]
endmodule

module HZ
  imports HZ-SYNTAX
  imports BASIC-K
  imports INT
  configuration <k> $PGM:Prog </k>
  rule [hz]: <k> hz(I) => val(10 /Int I) </k> ensures I ==Int 0
endmodule
"#;
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("hz.k", SOURCE),
            "HZ",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        let compiled = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
        RpcService::with_backend(
            Backend::new(&compiled.definition_kore, "HZ", BackendOptions::DEFAULT).unwrap(),
        )
    }

    /// The candidate's successor normalizes to `\bottom`, so it is no successor: every instance
    /// of `hz(X)` is the step's undefined step, which `execute` answers `vacuous` at the
    /// pre-step depth. The pre-step state is not `stuck`, since a rule applies to every instance
    /// of it.
    #[test]
    fn execute_answers_vacuous_for_a_carried_step_with_an_empty_successor() {
        let mut service = carried_empty_candidate_service();
        let state = encode_kore(
            &parse_pattern(
                "Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortProg{}, SortKItem{}}(Lblhz{}(X:SortInt{})), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\\dv{SortInt{}}(\"0\")))",
            )
            .unwrap(),
        )
        .unwrap();
        let response = request(&mut service, 1, "execute", json!({ "state": state }));
        assert_eq!(response["result"]["reason"], "vacuous", "{response}");
        assert_eq!(response["result"]["depth"], 0, "{response}");
    }

    /// A list sort whose element and concatenation are hooked; its unit's key names `Lbldot`,
    /// hooked `LIST.unit` exactly when `unit_played`. The run from `a` ends at `wrap(make(0,
    /// 1))`, the empty list `LIST.make` builds.
    fn empty_list_service(unit_played: bool) -> RpcService {
        let unit = if unit_played {
            r#"hooked-symbol Lbldot{}() : SortL{} [function{}(), total{}(), hook{}("LIST.unit")]"#
        } else {
            "symbol Lbldot{}() : SortL{} [function{}(), total{}()]"
        };
        let text = format!(
            r#"
[]
module M
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortKItem{{}} []
  sort SortS{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  hooked-sort SortL{{}}
    [hook{{}}("LIST.List"), unit{{}}(Lbldot{{}}()), element{{}}(Lblitem{{}}()), concat{{}}(Lblcat{{}}())]
  {unit}
  hooked-symbol Lblitem{{}}(SortInt{{}}) : SortL{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.element")]
  hooked-symbol Lblcat{{}}(SortL{{}}, SortL{{}}) : SortL{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.concat")]
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblwrap{{}}(SortL{{}}) : SortS{{}} [constructor{{}}()]
  hooked-symbol Lblmake{{}}(SortInt{{}}, SortInt{{}}) : SortL{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.make")]
  axiom{{}} \rewrites{{SortS{{}}}} (\and{{SortS{{}}}} (Lbla{{}}(), \top{{SortS{{}}}}()), Lblwrap{{}}(Lblmake{{}}(\dv{{SortInt{{}}}}("0"), \dv{{SortInt{{}}}}("1")))) []
endmodule []
"#
        );
        RpcService::with_backend(Backend::new(&text, "M", BackendOptions::DEFAULT).unwrap())
    }

    /// `execute`'s state that holds the empty list where no symbol plays the unit carries
    /// `unwritable: {sort, role, entry}` (kk:t794-collection-sort-keys: a symbol plays a role
    /// only by its hook, so `Lbldot` is a plain symbol); where the unit is played, the same
    /// final carries no mark, and the state's `term` is the same text in both.
    #[test]
    fn execute_marks_a_state_holding_an_unwritable_list() {
        let run = |unit_played| {
            let mut service = empty_list_service(unit_played);
            let state = encode_kore(&parse_pattern("Lbla{}()").unwrap()).unwrap();
            request(&mut service, 1, "execute", json!({ "state": state }))
        };
        let marked = run(false);
        let written = run(true);
        assert_eq!(marked["result"]["reason"], "stuck", "{marked}");
        assert_eq!(written["result"]["reason"], "stuck", "{written}");
        assert_eq!(
            marked["result"]["state"]["unwritable"],
            json!({
                "sort": "SortL{}",
                "role": "unit",
                "entry": "kk:t794-collection-sort-keys",
            }),
            "{marked}"
        );
        assert!(
            written["result"]["state"].get("unwritable").is_none(),
            "{written}"
        );
        assert_eq!(
            marked["result"]["state"]["term"], written["result"]["state"]["term"],
            "{marked} {written}"
        );
    }

    /// `go(I)` steps to `yes` where `tDiv(I) >Int 0` and to `no` otherwise; `tDiv` is declared
    /// `total`, and its equation reduces `tDiv(0)` to `10 /Int 0`, `\bottom`: at that
    /// application the declaration and the equation are two axioms no model holds together, so
    /// the text has no model, whichever program is run (kk:t190-eq-ens-total).
    const NO_MODEL_SOURCE: &str = r#"module NM-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= go(Int) [symbol(go)] | "yes" [symbol(yes)] | "no" [symbol(no)]
endmodule

module NM
  imports NM-SYNTAX
  imports BASIC-K
  imports INT
  configuration <k> $PGM:Prog </k>
  syntax Int ::= tDiv(Int) [function, total]
  rule [tdiv-eq]: tDiv(I) => 10 /Int I
  rule [go-yes]: <k> go(I) => yes </k> requires tDiv(I) >Int 0
  rule [go-no]: <k> go(_) => no </k> [owise]
endmodule
"#;

    /// `gb(I)` steps to `yes` where `tb(I) >Int 0` and to `no` otherwise; `tb` is declared
    /// `total`, and its equation reduces `tb(I)` to `10 /Int 0`, `\bottom`, where `pb(I)` holds.
    /// `pb` is `total` with no equation, so a model where it is false everywhere holds every
    /// axiom: the text has a model. It has none of [`NO_MODEL_SOURCE`]'s `tDiv`, whose equation
    /// leaves a text no model whatever the run applies (lane REDFIX, 2026-12-04: the two shared
    /// one text, which NMWHOLE's form existence-no-value rightly answers no model everywhere).
    const POSSIBLY_NO_MODEL_SOURCE: &str = r#"module NM-SYNTAX
  imports INT-SYNTAX
  syntax Prog ::= gb(Int) [symbol(gb)] | "yes" [symbol(yes)] | "no" [symbol(no)]
endmodule

module NM
  imports NM-SYNTAX
  imports BASIC-K
  imports INT
  configuration <k> $PGM:Prog </k>
  syntax Bool ::= pb(Int) [function, total, symbol(pb)]
  syntax Int ::= tb(Int) [function, total, symbol(tb)]
  rule [tb-eq]: tb(I) => 10 /Int 0 requires pb(I)
  rule [gb-yes]: <k> gb(I) => yes </k> requires tb(I) >Int 0
  rule [gb-no]: <k> gb(_) => no </k> [owise]
endmodule
"#;

    /// A server of the K text `source` (module `NM`).
    fn no_model_service(source: &'static str) -> RpcService {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("nm.k", source),
            "NM",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        let compiled = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
        RpcService::with_backend(
            Backend::new(&compiled.definition_kore, "NM", BackendOptions::DEFAULT).unwrap(),
        )
    }

    /// `go(0)` decides `go-yes`'s `requires` through `tDiv(0)`, so the run's path rests on a
    /// contradicted `total` declaration and no model reaches the `no` the `owise` rule gives:
    /// `execute` answers no model, as the runtime error an answer the backend cannot give has
    /// (no `reason`, since each names a state the run stands at, and `vacuous` would say that
    /// state denotes nothing in a model). Its `error` names the ticket, the symbol and the
    /// equation, and its `term` the application. `go(5)` never applies `tdiv-eq` at `0`, yet
    /// the text has no model all the same, since every model has `tDiv(0)`
    /// (kk:t190-eq-ens-total (3)): the load decides it from the text (form existence-no-value)
    /// and `execute` answers no model there too, never a final of a text with no model. Moved
    /// (lane REDFIX, 2026-12-04, after NMWHOLE 4db72c807b): `go(5)` answered `stuck` at `yes`.
    /// Moved (NOMODELIDS-2): the no value is `10 /Int 0` reached undefined, not a refuted
    /// `ensures`, so the set names t836 (c) alone, not t190 (KCore's NOMODELSET rulings).
    #[test]
    fn execute_answers_no_model_where_an_equation_contradicts_a_total_declaration() {
        let mut service = no_model_service(NO_MODEL_SOURCE);
        let state = |argument: &str| {
            encode_kore(
                &parse_pattern(&format!(
                    "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortProg{{}}, SortKItem{{}}}}(Lblgo{{}}(\\dv{{SortInt{{}}}}(\"{argument}\"))), dotk{{}}())), Lbl'-LT-'generatedCounter'-GT-'{{}}(\\dv{{SortInt{{}}}}(\"0\")))"
                ))
                .unwrap(),
            )
            .unwrap()
        };
        let response = request(&mut service, 1, "execute", json!({ "state": state("0") }));
        assert!(response.get("result").is_none(), "{response:#}");
        assert_eq!(response["error"]["code"], -32002, "{response:#}");
        let error = response["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.starts_with("no model: ")
                && error.contains(k_rust::direct_answer::tickets::NO_MODEL)
                && error.contains("the `total` attribute of tDiv")
                && error.contains("NM.tdiv-eq"),
            "{error}"
        );
        let term = kore_json::from_str(&response["error"]["data"]["term"].to_string()).unwrap();
        let term = k_rust::kore::printer::Printer::compact().print_pattern(&term);
        assert!(
            term.starts_with("LbltDiv") && term.ends_with(r#"(\dv{SortInt{}}("0"))"#),
            "{term}"
        );
        let off_path = request(&mut service, 2, "execute", json!({ "state": state("5") }));
        assert!(off_path.get("result").is_none(), "{off_path:#}");
        assert_eq!(off_path["error"]["code"], -32002, "{off_path:#}");
        let error = off_path["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.starts_with("no model: ")
                && error.contains(k_rust::direct_answer::tickets::NO_MODEL)
                && error.contains("(existence-no-value), false ")
                && error.ends_with("no model (kk:t836-written-facts-no-denotation)"),
            "{error}"
        );
    }

    /// a8's case: a contradiction that rests on a path condition not established satisfiable.
    /// The start is `gb(X)` under the condition `pb(X)`, where `pb` is declared `total` and has
    /// no equation, so the theory leaves it open: in a model where `pb` is false everywhere,
    /// `tb-eq` never applies and every axiom holds, so the theory has a model. On this path
    /// `gb-yes`'s `requires` evaluates `tb(X)`, whose equation applies by the condition and
    /// reduces it to `10 /Int 0`, `\bottom`: a contradicted `total` record, not ground (the
    /// application has a variable and the work assumed the condition). The condition is never
    /// checked for an instance (an execution asks no solver whether its path condition is
    /// satisfiable, and no fact on the record says so), so the contradiction is only possible:
    /// `execute` answers "possibly no model" with its own ticket, never "no model".
    #[test]
    fn execute_answers_possibly_no_model_where_the_contradiction_rests_on_an_unestablished_condition()
     {
        let mut service = no_model_service(POSSIBLY_NO_MODEL_SOURCE);
        let state = encode_kore(
            &parse_pattern(
                r#"\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortProg{}, SortKItem{}}(Lblgb{}(VarX:SortInt{})), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0"))), \equals{SortBool{}, SortGeneratedTopCell{}}(\dv{SortBool{}}("true"), Lblpb{}(VarX:SortInt{})))"#,
            )
            .unwrap(),
        )
        .unwrap();
        let response = request(&mut service, 1, "execute", json!({ "state": state }));
        assert!(response.get("result").is_none(), "{response:#}");
        assert_eq!(response["error"]["code"], -32002, "{response:#}");
        let error = response["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.starts_with("possibly no model: ")
                && error.contains(k_rust::direct_answer::tickets::POSSIBLY_NO_MODEL)
                && !error.contains(&format!("({})", k_rust::direct_answer::tickets::NO_MODEL))
                && error.contains("the `total` attribute of tb")
                && error.contains("NM.tb-eq"),
            "{error}"
        );
    }

    /// The `execute` response for the native control `name`'s start, over a server of its text
    /// whose default module is the control's.
    fn whole_text_execute(name: &str) -> Value {
        let directory = std::env::var_os("KRS_KORE_ROOT")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| {
                std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore")
            })
            .join("native/controls")
            .join(name);
        let text = std::fs::read_to_string(directory.join(format!("{name}.kore"))).unwrap();
        let start = std::fs::read_to_string(directory.join("start.kore")).unwrap();
        whole_text_request(&text, &name.to_uppercase(), "execute", "state", &start)
    }

    /// The `method` response for the request whose member `member` is `pattern`, over a server of
    /// `text` whose default module is `module`.
    fn whole_text_request(
        text: &str,
        module: &str,
        method: &str,
        member: &str,
        pattern: &str,
    ) -> Value {
        let mut service = RpcService::with_backend(
            Backend::new(text, module.to_owned(), BackendOptions::DEFAULT).unwrap(),
        );
        let pattern = encode_kore(&parse_pattern(pattern).unwrap()).unwrap();
        request(&mut service, 1, method, json!({ member: pattern }))
    }

    /// c1840's text with only its sentence's right side changed from `B` to `h(B)`, `h` a
    /// function at `B` the text declares with no sentence: or(B, true) = h(B) is false of the
    /// hook only where `h(B)` is not true, which nothing states, so krust does not decide it
    /// (`whole_text`'s hook-not-joined form), where c1840's sentence is decided false.
    const UNDECIDED_HOOK_TEXT: &str = r#"[]
module UNDECIDED
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  symbol Lblh{}(SortB{}) : SortB{} [function{}()]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortB{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  hooked-symbol Lblor{}(SortB{}, SortB{}) : SortB{} [function{}(), total{}(), hook{}("BOOL.or"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortB{}))) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortB{}))) []
  axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortB{}, R} (X0:SortB{}, VarB:SortB{}), \and{R} (\in{SortB{}, R} (X1:SortB{}, \dv{SortB{}}("true")), \top{R}()))), \equals{SortB{}, R} (Lblor{}(X0:SortB{}, X1:SortB{}), \and{SortB{}} (Lblh{}(VarB:SortB{}), \top{SortB{}}()))) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lblor{}(\dv{SortB{}}("false"), \dv{SortB{}}("false")))) []
endmodule []
"#;

    /// A sentence of the text's own that krust decides false of every model leaves the text no
    /// model (kk:t340-hook-eq-values, kk:t836-written-facts-no-denotation), and a theory with no model
    /// has no final configuration in any model (kk:t340-hook-eq-values [ruling] (6)): `execute`
    /// gives no state but the runtime error a "no model" has, its `error` naming the ticket, the
    /// sentence and its entry, and no `term`, which only a claim of the run has. One control of
    /// each form decided false (c4053: a BOOL hook sentence false of the hook that no rule
    /// applies; c1619: a LIST sentence of no law's form; c3573: a no-junk sentence beside symbols
    /// written apart from every generator); the contrast c1841, whose sentence is true of the
    /// hook, answers a state.
    #[test]
    fn execute_answers_no_model_at_a_whole_text_sentence_decided_false() {
        for (name, entry, form) in [
            (
                "c4053-audit4-t340-bool-eq-false-unapplied",
                "kk:t340-hook-eq-values",
                "hook-not-joined",
            ),
            (
                "c1619-hookeqc-t34-list-unit-false-kept",
                "kk:t340-hook-eq-values",
                "collection-law",
            ),
            (
                "c3573-condnfnarrow2-nojunk-three-apart-nomodel",
                "kk:t836-written-facts-no-denotation",
                "nojunk-apart",
            ),
        ] {
            let response = whole_text_execute(name);
            assert!(response.get("result").is_none(), "{name}: {response:#}");
            assert_eq!(response["error"]["code"], -32002, "{name}: {response:#}");
            let error = response["error"]["data"]["error"].as_str().unwrap();
            assert!(
                error.starts_with("no model: ")
                    && error.contains(k_rust::direct_answer::tickets::NO_MODEL)
                    && error.contains(&format!("({form}), false "))
                    && error.contains(&format!("no model ({entry})"))
                    && !error.contains("undecided text"),
                "{name}: {error}"
            );
            assert!(
                response["error"]["data"].get("term").is_none(),
                "{name}: {response:#}"
            );
        }
        let contrast = whole_text_execute("c1841-hookeqb-t193-bool-eq-true");
        assert!(
            contrast["result"]["state"].is_object(),
            "c1841: {contrast:#}"
        );
    }

    /// A sentence of the text's own that could leave it no model and that krust does not decide
    /// (k-rust-a8's rule of 2026-12-02): `execute` gives no state beside it, but the runtime
    /// error a refusal has, its `error` naming the ticket and the sentence, and no `term`. The
    /// text differs from c1840's, which answers "no model", only in the sentence not being
    /// decided false ([`UNDECIDED_HOOK_TEXT`]).
    #[test]
    fn execute_refuses_at_a_whole_text_sentence_krust_does_not_decide() {
        let response = whole_text_request(
            UNDECIDED_HOOK_TEXT,
            "UNDECIDED",
            "execute",
            "state",
            "Lblgo{}()",
        );
        assert!(response.get("result").is_none(), "{response:#}");
        assert_eq!(response["error"]["code"], -32002, "{response:#}");
        let error = response["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.starts_with("undecided text: ")
                && error.contains(k_rust::direct_answer::tickets::HOOK_SENTENCE)
                && error.ends_with(" (hook-not-joined)"),
            "{error}"
        );
        assert!(
            response["error"]["data"].get("term").is_none(),
            "{response:#}"
        );
        let decided = whole_text_execute("c1840-hookeqb-t340-bool-eq-false");
        let error = decided["error"]["data"]["error"].as_str().unwrap();
        assert!(error.starts_with("no model: "), "c1840: {error}");
    }

    /// NJROUTES (k-rust-a8's ruling of 2026-12-05): the server loads a definition whose
    /// `constructor{}()` `\or` lists `pair`'s diagonal alone, an axiom the load sets aside, and
    /// an execute request, which reads the text, refuses at it as the whole text does
    /// (`constructor-axiom-unread`), so the route needs no load gate
    /// (`Backend::refuse_unread_set_aside`). The listing of `pair`'s whole image runs.
    #[test]
    fn execute_refuses_at_a_set_aside_axiom_no_reader_reads() {
        let text = |generator: &str| {
            format!(
                r"[]
module TEST
  sort SortK{{}} []
  symbol value{{}}() : SortK{{}} [constructor{{}}()]
  symbol pair{{}}(SortK{{}}, SortK{{}}) : SortK{{}} [constructor{{}}()]
  axiom{{}} \or{{SortK{{}}}} (value{{}}(), {generator}, \bottom{{SortK{{}}}}()) [constructor{{}}()]
endmodule []"
            )
        };
        let diagonal = text(r"\exists{SortK{}} (X:SortK{}, pair{}(X:SortK{}, X:SortK{}))");
        let response = whole_text_request(&diagonal, "TEST", "execute", "state", "value{}()");
        assert!(response.get("result").is_none(), "{response:#}");
        let error = response["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.contains(k_rust::direct_answer::tickets::UNREAD_CONSTRUCTOR_AXIOM)
                && error.ends_with(" (constructor-axiom-unread)"),
            "{error}"
        );
        let listing = text(
            r"\exists{SortK{}} (X:SortK{}, \exists{SortK{}} (Y:SortK{}, pair{}(X:SortK{}, Y:SortK{})))",
        );
        let response = whole_text_request(&listing, "TEST", "execute", "state", "value{}()");
        assert!(response.get("result").is_some(), "{response:#}");
    }

    /// `get-model`'s `Sat` claims a model of the text in which the predicate holds: over a text
    /// with a sentence decided false it answers "no model", and over one with a sentence not
    /// decided it refuses, each with the runtime error `execute` gives. The contrast c1841,
    /// whose sentence is true of the hook, answers `Sat`. The predicate `go = go` holds.
    #[test]
    fn get_model_sat_answers_the_text_s_no_model_or_refusal() {
        let predicate = r#"\equals{SortS{}, SortS{}}(Lblgo{}(), Lblgo{}())"#;
        let text = |name: &str| {
            let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../krs/semantics/kore/native/controls")
                .join(name);
            std::fs::read_to_string(directory.join(format!("{name}.kore"))).unwrap()
        };
        let no_model = whole_text_request(
            &text("c1840-hookeqb-t340-bool-eq-false"),
            "C1840-HOOKEQB-T340-BOOL-EQ-FALSE",
            "get-model",
            "state",
            predicate,
        );
        let error = no_model["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.starts_with("no model: ") && error.contains("kk:t340-hook-eq-values"),
            "{no_model:#}"
        );
        let refused = whole_text_request(
            UNDECIDED_HOOK_TEXT,
            "UNDECIDED",
            "get-model",
            "state",
            predicate,
        );
        let error = refused["error"]["data"]["error"].as_str().unwrap();
        assert!(error.starts_with("undecided text: "), "{refused:#}");
        let contrast = whole_text_request(
            &text("c1841-hookeqb-t193-bool-eq-true"),
            "C1841-HOOKEQB-T193-BOOL-EQ-TRUE",
            "get-model",
            "state",
            predicate,
        );
        assert_eq!(contrast["result"]["satisfiable"], "Sat", "{contrast:#}");
    }

    /// The `execute` responses for `start` over a server of `text` whose default module is
    /// `module`, in each of the three ways a request is strict or not: a default server and a
    /// default request, a default server and a strict request, a strict server (whose mode is a
    /// floor) and a default request. Each is named for the pin's message.
    fn execute_in_each_mode(text: &str, module: &str, start: &str) -> Vec<(&'static str, Value)> {
        use k_rust::backend::ReadingModeArg::{Default, Strict};
        let state = encode_kore(&parse_pattern(start).unwrap()).unwrap();
        [
            ("default", Default, "default"),
            ("strict request", Default, "strict"),
            ("strict server", Strict, "default"),
        ]
        .into_iter()
        .map(|(name, server, request_mode)| {
            let mut service = RpcService::with_backend(
                Backend::new(text, module.to_owned(), BackendOptions::DEFAULT).unwrap(),
            )
            .with_reading_mode(server);
            let params = json!({ "state": state, "reading-mode": request_mode });
            (name, request(&mut service, 1, "execute", params))
        })
        .collect()
    }

    /// NJCOV-3 over the wire (lane RPCWATCH; k-rust-a8's ruling of 2026-12-05: the no-junk
    /// coverage is checked at every state the run visits): NJCOV2-INJ's text (whole_text's
    /// `MET_COVERAGE_INJ_TEXT`) with one more rule, out(X) => fin(). The run's one end, fin(),
    /// holds no application of h, and the start go() holds none either, so neither the start's
    /// reading nor the ends' check finds it; only the visited state out(f(inj(h(b())))) holds one
    /// at a covered position. A default `execute` refuses with the coverage, naming that position,
    /// and gives no state. A strict one (by its request or by the server's floor) stops at its
    /// start, depth 0, `aborted` with the open points functional-attribute-meaning or
    /// constructor-term-value-count, so it never visits the state the coverage is met at, nor
    /// gives fin(); measured, the same with `assume-state-defined` or `evaluation-mode`
    /// `execution`, and the cause is not established here. kore-exec's strict run of the same
    /// text reaches that state and refuses with the coverage at t396's
    /// constructor-attribute-meaning; both are stops, neither a value. The strict watch over the
    /// wire is pinned by `execute_withholds_an_overload_axiom_meet_in_both_modes`'s midway case.
    #[test]
    fn execute_refuses_a_coverage_the_run_meets_at_an_intermediate_state() {
        const MET_COVERAGE_MID_TEXT: &str = r#"[]
module NJCOV3-MID
  sort SortD{} []
  sort SortT{} []
  sort SortE{} []
  sort SortP{} []
  sort SortQ{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblz{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls{}(SortD{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla{}() : SortE{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortE{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblh{}(SortE{}) : SortD{} [function{}()]
  symbol Lblf{}(SortT{}) : SortP{} [function{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblf{}(K0:SortT{}))) []
  symbol Lbldone{}() : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblgo{}() : SortQ{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblout{}(SortP{}) : SortQ{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, inj{SortD{}, SortT{}} (From:SortD{}))) [subsort{SortD{}, SortT{}}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblh{}(K0:SortE{}))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortE{}, R} (X0:SortE{}, Lbla{}()), \top{R} ())), \equals{SortD{}, R} (Lblh{}(X0:SortE{}), \and{SortD{}} (Lblz{}(), \top{SortD{}} ()))) []
  axiom{} \or{SortD{}} (Lblz{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortT{}, R} (X0:SortT{}, inj{SortD{}, SortT{}} (Lblz{}())), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortT{}), \and{SortP{}} (Lbldone{}(), \top{SortP{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortT{}, R} (X0:SortT{}, inj{SortD{}, SortT{}} (Lbls{}(X:SortD{}))), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortT{}), \and{SortP{}} (Lbldone{}(), \top{SortP{}} ()))) []
  axiom{} \rewrites{SortQ{}} (Lblgo{}(), Lblout{}(Lblf{}(inj{SortD{}, SortT{}} (Lblh{}(Lblb{}()))))) []
  symbol Lblfin{}() : SortQ{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortQ{}} (Lblout{}(X:SortP{}), Lblfin{}()) []
endmodule []
"#;
        for (mode, response) in
            execute_in_each_mode(MET_COVERAGE_MID_TEXT, "NJCOV3-MID", "Lblgo{}()")
        {
            if mode != "default" {
                let result = &response["result"];
                assert!(
                    result["reason"] == "aborted"
                        && result["depth"] == 0
                        && result["state"]["term"]["term"]["name"] == "Lblgo"
                        && result["open-points"]
                            .as_array()
                            .is_some_and(|points| { !points.is_empty() }),
                    "{mode}: {response:#}"
                );
                continue;
            }
            assert!(response.get("result").is_none(), "{mode}: {response:#}");
            assert_eq!(response["error"]["code"], -32002, "{mode}: {response:#}");
            let error = response["error"]["data"]["error"].as_str().unwrap();
            assert!(
                error.starts_with("undecided text: ")
                    && error.contains(k_rust::direct_answer::tickets::NOJUNK_COVERAGE)
                    && error.contains("Lblh, whose application the run reached unevaluated")
                    && error.contains("the argument 0 of inj within the argument 0 of Lblf"),
                "{mode}: {error}"
            );
        }
    }

    /// OVLCOV over the wire (lane RPCWATCH; k-rust-a8's ruling of 2026-12-05): an overload axiom
    /// holds as written, so where its left side sumEE(K0, inj(K1)) may meet a state term at
    /// another injection, sumEE(a, inj2(v)), the rule on sumEI may apply where the run's step
    /// found none (kk:t841-several-sort-injections (3)). c4536's start is the run's one state and
    /// leaf; its midway variant adds sumEE(X, inj2(Y)) => d, which the step applies at the start,
    /// so the start is only visited and d is the one end. Every `execute` refuses with
    /// overload-axiom-meet-undecided in both modes (the overload watch takes no strict stop), and
    /// none gives a state.
    #[test]
    fn execute_withholds_an_overload_axiom_meet_in_both_modes() {
        let name = "c4536-t197written-twin-ovldown-inj2";
        let directory = std::env::var_os("KRS_KORE_ROOT")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| {
                std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore")
            })
            .join("native/controls")
            .join(name);
        let control = std::fs::read_to_string(directory.join(format!("{name}.kore"))).unwrap();
        let start = std::fs::read_to_string(directory.join("start.kore")).unwrap();
        let midway = control.replace(
            "endmodule []",
            r"  symbol Lbld{}() : SortE{} [constructor{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, Lbld{}())) []
  axiom{} \rewrites{SortE{}} (LblsumEE{}(X:SortE{}, inj2{SortV{}, SortE{}}(Y:SortV{})), Lbld{}()) []
endmodule []",
        );
        assert_ne!(midway, control, "c4536's text closes with `endmodule []`");
        for (context, text) in [("c4536", &control), ("midway", &midway)] {
            for (mode, response) in execute_in_each_mode(text, &name.to_uppercase(), &start) {
                assert!(
                    response.get("result").is_none(),
                    "{context}, {mode}: {response:#}"
                );
                assert_eq!(
                    response["error"]["code"], -32002,
                    "{context}, {mode}: {response:#}"
                );
                let error = response["error"]["data"]["error"].as_str().unwrap();
                assert!(
                    error.starts_with("undecided text: ")
                        && error.contains(k_rust::direct_answer::tickets::UNDECIDED)
                        && error.contains("overload-axiom-meet-undecided"),
                    "{context}, {mode}: {error}"
                );
            }
        }
    }

    /// whole_text's NJONE-SEVEN-UNFREE text (NJONE-7, KCore's t396 bullet): D = z | s(D) | e, e
    /// a function generator tied to s(z), so D's generators are not all free and h, applied by
    /// go => r(h()), is not determined. A default request answers under t396's
    /// constructors-unless-equated; a strict one takes no reading of
    /// constructor-attribute-meaning and stops open there (`TextAnswer::in_mode`, STRICTROUTES).
    const UNFREE_TEXT: &str = r#"[]
module NJONE-SEVEN-UNFREE
  sort SortD{} []
  sort SortP{} []
  symbol Lblz{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls{}(SortD{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblh{}() : SortD{} [function{}(), functional{}()]
  symbol Lble{}() : SortD{} [function{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblr{}(SortD{}) : SortP{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblh{}())) [functional{}()]
  axiom{} \or{SortD{}} (Lblz{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), Lble{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lble{}(), \and{SortD{}} (Lbls{}(Lblz{}()), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblr{}(Lblh{}())) []
endmodule []
"#;

    /// `execute`, `implies` (an invalid verdict: go is not r(z)) and `get-model` (`Sat` of
    /// go = go) answer [`UNFREE_TEXT`] in the request's reading mode, the server's floor
    /// included: in default mode with their answer, strictly with the runtime error of the
    /// strict stop at constructor-attribute-meaning. Before, each answered a strict request as
    /// a default one.
    #[test]
    fn the_text_answers_in_the_request_s_reading_mode() {
        let service = |mode: k_rust::backend::ReadingModeArg| {
            RpcService::with_backend(
                Backend::new(
                    UNFREE_TEXT,
                    "NJONE-SEVEN-UNFREE".to_owned(),
                    BackendOptions::DEFAULT,
                )
                .unwrap(),
            )
            .with_reading_mode(mode)
        };
        let pattern = |text: &str| encode_kore(&parse_pattern(text).unwrap()).unwrap();
        let strict_stop = |response: &Value, method: &str| {
            assert!(response.get("result").is_none(), "{method}: {response:#}");
            assert_eq!(response["error"]["code"], -32002, "{method}: {response:#}");
            let error = response["error"]["data"]["error"].as_str().unwrap();
            assert!(
                error.contains("open-point halt open(constructor-attribute-meaning)"),
                "{method}: {error}"
            );
        };
        let default = k_rust::backend::ReadingModeArg::Default;
        let execute = |mode: &str| json!({ "state": pattern("Lblgo{}()"), "reading-mode": mode });
        let answered = request(&mut service(default), 1, "execute", execute("default"));
        assert!(answered["result"]["state"].is_object(), "{answered:#}");
        // Each default answer lists t396's reading its text's answer took (RPCSTART ruling 2).
        takes_t396(&answered, "execute");
        strict_stop(
            &request(&mut service(default), 1, "execute", execute("strict")),
            "execute",
        );
        let implies = |mode: &str| {
            json!({
                "antecedent": pattern("Lblgo{}()"),
                "consequent": pattern("Lblr{}(Lblz{}())"),
                "reading-mode": mode,
            })
        };
        let answered = request(&mut service(default), 1, "implies", implies("default"));
        assert_eq!(answered["result"]["status"], "invalid", "{answered:#}");
        takes_t396(&answered, "implies");
        strict_stop(
            &request(&mut service(default), 1, "implies", implies("strict")),
            "implies",
        );
        let model = json!({
            "state": pattern(r"\equals{SortP{}, SortP{}}(Lblgo{}(), Lblgo{}())"),
        });
        let answered = request(&mut service(default), 1, "get-model", model.clone());
        assert_eq!(answered["result"]["satisfiable"], "Sat", "{answered:#}");
        takes_t396(&answered, "get-model");
        strict_stop(
            &request(
                &mut service(k_rust::backend::ReadingModeArg::Strict),
                1,
                "get-model",
                model,
            ),
            "get-model",
        );
    }

    /// FACADEWATCH (k-rust-a8's ruling (B) of 2026-12-05, the minimal form): `simplify` reads
    /// the whole text first, as `implies` does, and refuses where it refuses, since a step
    /// taken because no sentence is read that says otherwise is no consequence of the theory.
    /// Over [`UNDECIDED_HOOK_TEXT`], whose sentence krust does not decide, it refuses with the
    /// runtime error `execute` gives there; over [`UNFREE_TEXT`] it answers in default mode,
    /// under t396's reading, and a strict request stops at constructor-attribute-meaning, the
    /// no-junk hazard a strict run takes no reading of.
    #[test]
    fn simplify_answers_the_text_s_refusal_first() {
        let refused = whole_text_request(
            UNDECIDED_HOOK_TEXT,
            "UNDECIDED",
            "simplify",
            "state",
            "Lblgo{}()",
        );
        assert!(refused.get("result").is_none(), "{refused:#}");
        assert_eq!(refused["error"]["code"], -32002, "{refused:#}");
        let error = refused["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.starts_with("undecided text: ")
                && error.contains(k_rust::direct_answer::tickets::HOOK_SENTENCE)
                && error.ends_with(" (hook-not-joined)"),
            "{error}"
        );
        let simplify = |mode: &str| {
            let mut service = RpcService::with_backend(
                Backend::new(
                    UNFREE_TEXT,
                    "NJONE-SEVEN-UNFREE".to_owned(),
                    BackendOptions::DEFAULT,
                )
                .unwrap(),
            );
            let state = encode_kore(&parse_pattern("Lblgo{}()").unwrap()).unwrap();
            request(
                &mut service,
                1,
                "simplify",
                json!({ "state": state, "reading-mode": mode }),
            )
        };
        let answered = simplify("default");
        assert!(answered["result"]["state"].is_object(), "{answered:#}");
        let stopped = simplify("strict");
        assert!(stopped.get("result").is_none(), "{stopped:#}");
        let error = stopped["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.contains("open-point halt open(constructor-attribute-meaning)"),
            "{error}"
        );
    }

    /// A class of `function{}()`, `functional{}()` constants written equal and apart: the theory
    /// has no model by kk:t397-functional-attribute-alone's `functional-axiom` reading
    /// (`direct_answer::theory_no_model`), the default of functional-attribute-meaning, which is
    /// the form `cli`'s `kore_exec_answers_a_no_model_that_rests_on_a_reading` pins on
    /// `kore-exec`. Without `apart`, the apart sentence, it is the control, which has a model.
    fn theory_class_text(apart: bool) -> String {
        format!(
            "[]\nmodule APART-CLASS\n  sort SortS{{}} []\n  sort SortP{{}} []\n  \
             symbol Lbla{{}}() : SortS{{}} [function{{}}(), functional{{}}()]\n  \
             symbol Lblb{{}}() : SortS{{}} [function{{}}(), functional{{}}()]\n  \
             symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]\n  \
             symbol Lbldone{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]\n  \
             axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\top{{R}}()), \
             \\equals{{SortS{{}}, R}}(Lbla{{}}(), \\and{{SortS{{}}}}(Lblb{{}}(), \\top{{SortS{{}}}}()))) []\n\
             {}endmodule []\n",
            if apart {
                "  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lbla{}(), Lblb{}())) []\n"
            } else {
                ""
            }
        )
    }

    /// THEORYROUTES (k-rust-a8, 2026-12-05): every request answers the theory's no model that
    /// rests on a reading before its own work, whatever that work would answer
    /// (`RpcService::over_theory`). Over [`theory_class_text`], a default `execute`, an
    /// `implies` whose verdict would be `valid`, and a `get-model` whose answer would be `Sat` or
    /// `Unsat` each give the runtime error of "no model", naming kk:t836 and the reading
    /// `functional-axiom` it rests on: an `Unsat` there would drop the no model and its
    /// readings, as no `Unsat` response lists the readings a no model rests on (THEORYROUTES-2
    /// ruling 2); a strict request (or any request to a strict server)
    /// stops at functional-attribute-meaning. The control without the apart sentence answers
    /// all four. A no model resting on no reading (c1840's hook sentence, decided false) answers
    /// an `invalid` and a `valid` implication and a `Sat` model "no model" by the text's
    /// sentences (ruling 1), and an `Unsat` predicate stands, the right and complete answer
    /// where the no model rests on no reading (ruling 2).
    #[test]
    fn every_request_answers_the_theory_s_no_model_resting_on_a_reading() {
        let service = |text: &str, mode: k_rust::backend::ReadingModeArg| {
            RpcService::with_backend(
                Backend::new(text, "APART-CLASS".to_owned(), BackendOptions::DEFAULT).unwrap(),
            )
            .with_reading_mode(mode)
        };
        let pattern = |text: &str| encode_kore(&parse_pattern(text).unwrap()).unwrap();
        let requests = |mode: &str| {
            [
                (
                    "execute",
                    json!({ "state": pattern("Lblgo{}()"), "reading-mode": mode }),
                ),
                (
                    "implies",
                    json!({
                        "antecedent": pattern("Lblgo{}()"),
                        "consequent": pattern("Lblgo{}()"),
                        "reading-mode": mode,
                    }),
                ),
                (
                    "get-model",
                    json!({
                        "state": pattern(r"\equals{SortP{}, SortP{}}(Lblgo{}(), Lblgo{}())"),
                    }),
                ),
                (
                    "get-model",
                    json!({
                        "state": pattern(r"\equals{SortP{}, SortP{}}(Lblgo{}(), Lbldone{}())"),
                    }),
                ),
            ]
        };
        let default = k_rust::backend::ReadingModeArg::Default;
        let strict = k_rust::backend::ReadingModeArg::Strict;
        let error = |response: &Value, context: &str| -> String {
            assert!(response.get("result").is_none(), "{context}: {response:#}");
            assert_eq!(response["error"]["code"], -32002, "{context}: {response:#}");
            response["error"]["data"]["error"]
                .as_str()
                .unwrap()
                .to_owned()
        };
        let apart = theory_class_text(true);
        for (method, params) in requests("default") {
            let response = request(&mut service(&apart, default), 1, method, params);
            let error = error(&response, method);
            assert!(
                error.starts_with("no model: ")
                    && error.contains("kk:t836-written-facts-no-denotation")
                    && error.contains("kk:t397-functional-attribute-alone#functional-axiom"),
                "{method}: {error}"
            );
        }
        for (method, params) in requests("strict") {
            // `get-model` names no mode: the strict server's answers it strictly.
            let response = request(&mut service(&apart, strict), 1, method, params);
            let error = error(&response, method);
            assert!(
                error.contains("a strict run stops at the open point functional-attribute-meaning")
                    && !error.starts_with("no model"),
                "{method}, strict: {error}"
            );
        }
        let control = theory_class_text(false);
        let [execute, implies, model, unsat] = requests("default")
            .map(|(method, params)| request(&mut service(&control, default), 1, method, params));
        assert!(execute["result"]["state"].is_object(), "{execute:#}");
        assert_eq!(implies["result"]["status"], "valid", "{implies:#}");
        assert_eq!(model["result"]["satisfiable"], "Sat", "{model:#}");
        assert_eq!(unsat["result"]["satisfiable"], "Unsat", "{unsat:#}");

        let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../krs/semantics/kore/native/controls/c1840-hookeqb-t340-bool-eq-false");
        let decided =
            std::fs::read_to_string(directory.join("c1840-hookeqb-t340-bool-eq-false.kore"))
                .unwrap();
        let mut service = RpcService::with_backend(
            Backend::new(
                &decided,
                "C1840-HOOKEQB-T340-BOOL-EQ-FALSE".to_owned(),
                BackendOptions::DEFAULT,
            )
            .unwrap(),
        );
        // An `invalid` and a `valid` implication (ruling 1) and a `Sat` model answer "no model";
        // an `Unsat` predicate stands (ruling 2).
        for (method, params) in [
            (
                "implies",
                json!({
                    "antecedent": pattern("Lblgo{}()"),
                    "consequent": pattern(r#"Lblc{}(\dv{SortB{}}("true"))"#),
                }),
            ),
            (
                "implies",
                json!({
                    "antecedent": pattern("Lblgo{}()"),
                    "consequent": pattern("Lblgo{}()"),
                }),
            ),
            (
                "get-model",
                json!({
                    "state": pattern(r"\equals{SortS{}, SortS{}}(Lblgo{}(), Lblgo{}())"),
                }),
            ),
        ] {
            let response = request(&mut service, 1, method, params);
            let error = error(&response, &format!("c1840 {method}"));
            assert!(
                error.starts_with("no model: ")
                    && error.contains("no model (kk:t340-hook-eq-values)"),
                "{method}: {error}"
            );
        }
        let unsat = request(
            &mut service,
            1,
            "get-model",
            json!({
                "state": pattern(
                    r#"\equals{SortS{}, SortS{}}(Lblgo{}(), Lblc{}(\dv{SortB{}}("true")))"#
                ),
            }),
        );
        assert_eq!(unsat["result"]["satisfiable"], "Unsat", "{unsat:#}");
    }

    /// The response `answered` lists, under `readings`, t396's constructors-unless-equated, the
    /// reading a default request's text answer takes at a no-junk sentence whose generators are
    /// not all free (`TextAnswer::readings`).
    fn takes_t396(answered: &Value, method: &str) {
        let t396 = json!({
            "parameter": "constructor-attribute-meaning",
            "reading": "constructors-unless-equated",
        });
        let listed = answered["result"]["readings"]
            .as_array()
            .unwrap_or_else(|| panic!("{method}: no readings: {answered:#}"));
        assert!(listed.contains(&t396), "{method}: {answered:#}");
    }

    /// [`UNFREE_TEXT`] with no sentence applying h (the rewrite is go => r(z)): only a start
    /// that applies h makes it t396's applier (`whole_text::read_sentences_from`, NJONE-7, KCore
    /// B "in the start").
    const UNFREE_START_TEXT: &str = r#"[]
module NJONE-SEVEN-UNFREE-START
  sort SortD{} []
  sort SortP{} []
  symbol Lblz{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls{}(SortD{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblh{}() : SortD{} [function{}(), functional{}()]
  symbol Lble{}() : SortD{} [function{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblr{}(SortD{}) : SortP{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblh{}())) [functional{}()]
  axiom{} \or{SortD{}} (Lblz{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), Lble{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lble{}(), \and{SortD{}} (Lbls{}(Lblz{}()), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblr{}(Lblz{}())) []
endmodule []
"#;

    /// RPCSTART (a8 ruling 1): `execute` reads the text with the request's state as the run's
    /// start, as krun reads its start. From r(h()), whose h no sentence applies, a default request
    /// answers the state and lists t396's reading the text's answer took (ruling 2); a strict one
    /// stops open at constructor-attribute-meaning, as `krun --strict-readings` does. The
    /// contrast: from go, which applies no h, a strict request answers, so the start is what
    /// found h. Before, the text was read without the state and a strict request answered from
    /// r(h()) too.
    #[test]
    fn execute_reads_the_text_with_the_request_s_start() {
        let mut service = RpcService::with_backend(
            Backend::new(
                UNFREE_START_TEXT,
                "NJONE-SEVEN-UNFREE-START".to_owned(),
                BackendOptions::DEFAULT,
            )
            .unwrap(),
        );
        let execute = |state: &str, mode: &str| {
            json!({
                "state": encode_kore(&parse_pattern(state).unwrap()).unwrap(),
                "reading-mode": mode,
            })
        };
        let started = "Lblr{}(Lblh{}())";
        let answered = request(&mut service, 1, "execute", execute(started, "default"));
        assert!(answered["result"]["state"].is_object(), "{answered:#}");
        takes_t396(&answered, "execute");
        let stopped = request(&mut service, 2, "execute", execute(started, "strict"));
        assert!(stopped.get("result").is_none(), "{stopped:#}");
        assert_eq!(stopped["error"]["code"], -32002, "{stopped:#}");
        let error = stopped["error"]["data"]["error"].as_str().unwrap();
        assert!(
            error.contains("open-point halt open(constructor-attribute-meaning)"),
            "{error}"
        );
        let contrast = request(&mut service, 3, "execute", execute("Lblgo{}()", "strict"));
        assert!(contrast["result"]["state"].is_object(), "{contrast:#}");
        assert!(contrast["result"].get("readings").is_none(), "{contrast:#}");
    }

    #[test]
    fn execute_omits_the_rule_when_a_trivial_leaf_is_vacuous_on_the_wire() {
        let mut service = carried_empty_candidate_service();
        let state = encode_kore(
            &parse_pattern(
                "Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortProg{}, SortKItem{}}(Lblhz{}(\\dv{SortInt{}}(\"0\"))), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\\dv{SortInt{}}(\"0\")))",
            )
            .unwrap(),
        )
        .unwrap();
        let response = request(&mut service, 1, "execute", json!({ "state": state }));
        assert_eq!(response["result"]["reason"], "vacuous", "{response}");
        assert!(response["result"].get("rule").is_none(), "{response}");
    }

    /// `stop-count` ends the run at that arrival at a stop and answers the arrivals the run
    /// counted as `stops`: on `a -> b -> c -> d`, every step a terminal rule, a count of 2 ends at
    /// `c` after 2 steps, and a count past the arrivals ends stuck at `d` after 3; without it the
    /// run ends at its first and the answer has no `stops`.
    #[test]
    fn execute_counts_stop_arrivals_with_stop_count() {
        const CHAIN: &str = r#"[]
            module MAIN
                sort SortState{} []
                symbol a{}() : SortState{} [constructor{}()]
                symbol b{}() : SortState{} [constructor{}()]
                symbol c{}() : SortState{} [constructor{}()]
                symbol d{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(a{}(), \top{SortState{}}()), b{}()
                ) [label{}("ab")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(b{}(), \top{SortState{}}()), c{}()
                ) [label{}("bc")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(c{}(), \top{SortState{}}()), d{}()
                ) [label{}("cd")]
            endmodule []"#;
        let mut service = RpcService::with_backend(
            k_rust::backend::Backend::new(CHAIN, "MAIN", BackendOptions::DEFAULT).unwrap(),
        );
        let state = encode_kore(&parse_pattern("a{}()").unwrap()).unwrap();
        let rules = json!(["ab", "bc", "cd"]);
        let response = request(
            &mut service,
            1,
            "execute",
            json!({ "state": state, "terminal-rules": rules, "stop-count": 2 }),
        );
        assert_eq!(response["result"]["reason"], "terminal-rule", "{response}");
        assert_eq!(response["result"]["depth"], 2, "{response}");
        assert_eq!(response["result"]["stops"], 2, "{response}");
        let response = request(
            &mut service,
            2,
            "execute",
            json!({ "state": state, "terminal-rules": rules, "stop-count": 5 }),
        );
        assert_eq!(response["result"]["reason"], "stuck", "{response}");
        assert_eq!(response["result"]["depth"], 3, "{response}");
        assert_eq!(response["result"]["stops"], 3, "{response}");
        let response = request(
            &mut service,
            3,
            "execute",
            json!({ "state": state, "terminal-rules": rules }),
        );
        assert_eq!(response["result"]["depth"], 1, "{response}");
        assert!(response["result"].get("stops").is_none(), "{response}");
    }

    /// A rule `1 => cond(true)` whose `requires` holds only in k-rust's order of `keys_list`
    /// (decimal text order for Int keys, -1 10 2), compiled from K source.
    fn keys_list_order_service() -> RpcService {
        use k_rust::{
            backend::Backend,
            builtin::embedded,
            kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
            outer::{LoadOptions, ResolvedSource, load_with_options},
        };
        const SOURCE: &str = r#"module ORDREQ
  imports DOMAINS
  imports COLLECTIONS
  syntax KItem ::= cond(Bool) [symbol(cond)]
  configuration <k> $PGM:Int </k>
  rule 1 => cond(true) requires keys_list(10 |-> 1 2 |-> 2 -1 |-> 3) ==K ListItem(-1) ListItem(10) ListItem(2)
endmodule
"#;
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("ordreq.k", SOURCE),
            "ORDREQ",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        let compiled = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
        RpcService::with_backend(
            Backend::new(&compiled.definition_kore, "ORDREQ", BackendOptions::DEFAULT).unwrap(),
        )
    }

    /// kk:t451-collection-member-order: `keys_list` of a map of three keys has one value that
    /// differs between models of the definition, so no evaluation mode evaluates it: the rule
    /// whose `requires` holds only in k-rust's listing order is not taken as one that applies, and
    /// the state branches on its condition, by default, as a proof and as an execution alike.
    /// (Moved by T451RESID: `"evaluation-mode": "execution"` listed the keys in k-rust's order and
    /// took the rule; this test was
    /// `execute_evaluates_an_order_the_definition_leaves_open_only_on_request`.)
    #[test]
    fn execute_evaluates_an_order_the_definition_leaves_open_in_no_mode() {
        let mut service = keys_list_order_service();
        let state = encode_kore(
            &parse_pattern(
                "Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortInt{}, SortKItem{}}(\\dv{SortInt{}}(\"1\")), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\\dv{SortInt{}}(\"0\")))",
            )
            .unwrap(),
        )
        .unwrap();
        let taken = |response: &Value| {
            response["result"]["reason"] == "stuck"
                && response["result"]["depth"] == 1
                && response["result"]["state"].to_string().contains("Lblcond")
        };
        // In every mode the condition is undecided, so the state branches on it.
        for (id, mode) in [(1, None), (2, Some("execution")), (3, Some("proof"))] {
            let params = match mode {
                None => json!({ "state": state }),
                Some(mode) => json!({ "state": state, "evaluation-mode": mode }),
            };
            let response = request(&mut service, id, "execute", params);
            assert_eq!(
                response["result"]["reason"], "branching",
                "{mode:?}: {response}"
            );
            assert!(!taken(&response), "{mode:?}: {response}");
        }
    }

    fn mixed_float_service() -> RpcService {
        use k_rust::{
            backend::Backend,
            builtin::embedded,
            kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
            outer::{LoadOptions, ResolvedSource, load_with_options},
        };
        const SOURCE: &str = r#"module MIXED
  imports DOMAINS
  imports FLOAT
  syntax KItem ::= div(Float, Float) [symbol(div)] | res(Float) [symbol(res)]
  configuration <k> $PGM:K </k>
  rule div(X, Y) => res(X /Float Y)
endmodule
"#;
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("mixed.k", SOURCE),
            "MIXED",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap();
        let compiled = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
        RpcService::with_backend(
            Backend::new(&compiled.definition_kore, "MIXED", BackendOptions::DEFAULT).unwrap(),
        )
    }

    /// A Float operation over a binary32 and a binary64 operand has a result format the
    /// definition leaves open, so a default `execute`, the step primitive of provers, leaves it
    /// unevaluated. With `"evaluation-mode": "execution"` it is still unevaluated: `/Float` is a
    /// hook kk:t145-float-arith-two-formats names, so the run takes and records the registry's
    /// some-value of float-arith-mixed-formats, a Float of a format no text names, beside the
    /// rounding reading the one-format quotient rests on, and the end the step wrote records its
    /// count. (Moved: the execution rounded it to binary64, class float-destination, since
    /// removed; then re-pinned with the end's count, T400-END.)
    #[test]
    fn execute_leaves_a_mixed_format_float_operation_unevaluated_in_either_mode() {
        let mut service = mixed_float_service();
        let state = encode_kore(
            &parse_pattern(
                "Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(Lbldiv{}(\\dv{SortFloat{}}(\"0.1f\"), \\dv{SortFloat{}}(\"2.0\")), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\\dv{SortInt{}}(\"0\")))",
            )
            .unwrap(),
        )
        .unwrap();
        let quotient = "5.0000000745058060e-02p53x11";
        // The request's `0.1f` is loaded as the canonical text of its binary32 value.
        let operand = "1.00000001e-01p24x8";
        let response = request(&mut service, 1, "execute", json!({ "state": state }));
        let result = response["result"]["state"].to_string();
        assert_eq!(response["result"]["reason"], "stuck", "{response}");
        assert!(
            result.contains("Lblres") && result.contains(operand) && !result.contains(quotient),
            "{response}"
        );
        let response = request(
            &mut service,
            2,
            "execute",
            json!({ "state": state, "evaluation-mode": "execution" }),
        );
        let result = response["result"]["state"].to_string();
        assert_eq!(response["result"]["reason"], "stuck", "{response}");
        assert!(
            result.contains("Lblres") && result.contains(operand) && !result.contains(quotient),
            "{response}"
        );
        assert_eq!(
            response["result"]["readings"],
            json!([
                { "parameter": "constructor-term-value-count", "reading": "one-value" },
                { "parameter": "float-arith-mixed-formats", "reading": "some-value" },
                { "parameter": "float-inexact-arithmetic-rounding", "reading": "nearest-even" },
                { "parameter": "functional-attribute-meaning", "reading": "functional-axiom" }
            ]),
            "{response}"
        );
        // The end, run again from itself with no step: it owes no count (T400-BOUND), so the
        // readings left are the quotient's alone. Under some-value the quotient is the one-format
        // quotient at the operands' values, and the exact 0.1f / 2 is no datum of p26x3, a format
        // holding both operands (its least quantum 2^-27 is 0.1f's, the quotient's 2^-28), so
        // whether it has a value rests on float-inexact-arithmetic-rounding
        // (kk:t804-float-inexact-arithmetic), whose `nearest-even` gives one. The pair before it
        // is the count of the end `res(..)` the step wrote, `res` a constructor written
        // `functional{}()` (T400-END; ruling a8, 2026-12-02, the pair from the symbol).
        let end = response["result"]["state"]["term"].clone();
        let response = request(
            &mut service,
            3,
            "execute",
            json!({ "state": end, "max-depth": 0, "evaluation-mode": "execution" }),
        );
        assert_eq!(response["result"]["reason"], "depth-bound", "{response}");
        assert_eq!(
            response["result"]["readings"],
            json!([
                { "parameter": "float-arith-mixed-formats", "reading": "some-value" },
                { "parameter": "float-inexact-arithmetic-rounding", "reading": "nearest-even" }
            ]),
            "{response}"
        );
    }

    fn symbolic_branch_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  symbol wrap{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                  symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), smt-hook{}("<")]
                  axiom{} \rewrites{SortInt{}}(
                    \and{SortInt{}}(
                      wrap{}(X:SortInt{}),
                      \equals{SortBool{}, SortInt{}}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                      )
                    ),
                    \dv{SortInt{}}("-1")
                  ) [label{}("TEST.negative"), UNIQUE'Unds'ID{}("negative-rule")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn invalid_injection_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  sort SortKItem{} []
                  sort SortK{} []
                  symbol inj{From, To}(From) : To [sortInjection{}()]
                  symbol wrap{}(SortK{}) : SortK{} [constructor{}()]
                  symbol dotk{}() : SortK{} [constructor{}()]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn simplify_validation_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  sort SortKItem{} []
                  sort SortInt{} [hasDomainValues{}()]
                  sort SortBool{} [hasDomainValues{}()]
                  symbol inj{From, To}(From) : To [sortInjection{}()]
                  symbol Lblite{Sort}(SortBool{}, Sort, Sort) : Sort [function{}(), total{}()]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    fn implication_error(antecedent: &str, consequent: &str) -> Value {
        implication_response(antecedent, consequent)["error"].clone()
    }

    fn implication_response(antecedent: &str, consequent: &str) -> Value {
        let mut service = implication_service();
        let antecedent = encode_kore(&parse_pattern(antecedent).unwrap()).unwrap();
        let consequent = encode_kore(&parse_pattern(consequent).unwrap()).unwrap();
        request(
            &mut service,
            1,
            "implies",
            json!({ "antecedent": antecedent, "consequent": consequent }),
        )
    }

    #[test]
    fn reports_protocol_errors_and_preserves_string_ids() {
        let mut service = service();
        let parse: Value = serde_json::from_str(&service.handle_line("{").unwrap()).unwrap();
        assert_eq!(parse["error"]["code"], -32700);
        assert_eq!(parse["id"], Value::Null);

        let missing: Value = serde_json::from_str(
            &service
                .handle_line(r#"{"jsonrpc":"2.0","id":"request-7","method":"missing"}"#)
                .unwrap(),
        )
        .unwrap();
        assert_eq!(missing["id"], "request-7");
        assert_eq!(missing["error"]["code"], -32601);
        assert_eq!(missing["error"]["data"], "missing");
    }

    /// The fixture is the verbatim line returned by the pinned reference servers
    /// (`kore-rpc` and `kore-rpc-booster` v0.1.155, K v7.1.337's haskell-backend pin) for
    /// the `error-unknown` request of the RPC differential matrix, recorded from the
    /// bounded-search definition. Every field is compared, not only the code.
    #[test]
    fn unknown_method_fault_matches_the_recorded_reference_response() {
        let recorded: Value = serde_json::from_str(include_str!(
            "../tests/fixtures/reference/rpc/error-unknown.json"
        ))
        .unwrap();
        let mut service = service();
        let actual: Value = serde_json::from_str(
            &service
                .handle_line(r#"{"jsonrpc":"2.0","id":"unknown-1","method":"unknown"}"#)
                .unwrap(),
        )
        .unwrap();

        assert_eq!(actual, recorded);
    }

    #[test]
    fn invalid_requests_get_an_invalid_request_error_echoing_the_request() {
        let cases = vec![
            ("empty batch", json!([]), Some(json!([]))),
            ("non-object", json!(42), Some(json!(42))),
            (
                "missing version",
                json!({ "id": 1, "method": "execute" }),
                Some(json!({ "id": 1, "method": "execute" })),
            ),
            (
                "wrong version",
                json!({ "jsonrpc": "1.0", "id": 1, "method": "execute" }),
                Some(json!({ "jsonrpc": "1.0", "id": 1, "method": "execute" })),
            ),
            (
                "missing method",
                json!({ "jsonrpc": "2.0", "id": 1 }),
                Some(json!({ "jsonrpc": "2.0", "id": 1 })),
            ),
            (
                "object id",
                json!({ "jsonrpc": "2.0", "id": {}, "method": "execute" }),
                Some(json!({ "jsonrpc": "2.0", "id": {}, "method": "execute" })),
            ),
            (
                "array id",
                json!({ "jsonrpc": "2.0", "id": [], "method": "execute" }),
                Some(json!({ "jsonrpc": "2.0", "id": [], "method": "execute" })),
            ),
        ];

        for (name, message, expected_data) in cases {
            let mut service = service();
            let response: Value = serde_json::from_str(
                &service
                    .handle_line(&message.to_string())
                    .unwrap_or_else(|| panic!("{name} must receive an error response")),
            )
            .unwrap();
            assert_eq!(response["jsonrpc"], "2.0", "{name}");
            assert_eq!(response["id"], Value::Null, "{name}");
            assert_eq!(response["error"]["code"], -32600, "{name}");
            assert_eq!(response["error"]["message"], "Invalid request", "{name}");
            assert_eq!(
                response["error"].get("data"),
                expected_data.as_ref(),
                "{name}"
            );
        }
    }

    #[test]
    fn invalid_params_report_code_32602_for_every_method() {
        let state = trivial_model_state();
        let cases = vec![
            ("simplify missing state", "simplify", json!({})),
            ("simplify wrong state", "simplify", json!({ "state": 7 })),
            (
                "implies missing consequent",
                "implies",
                json!({ "antecedent": state.clone() }),
            ),
            (
                "implies wrong consequent",
                "implies",
                json!({ "antecedent": state.clone(), "consequent": 7 }),
            ),
            ("add-module missing module", "add-module", json!({})),
            (
                "add-module wrong module",
                "add-module",
                json!({ "module": 7 }),
            ),
            ("get-model missing state", "get-model", json!({})),
            ("get-model wrong state", "get-model", json!({ "state": 7 })),
        ];

        for (name, method, params) in cases {
            let mut service = service();
            let response = request(&mut service, 17, method, params.clone());
            assert_eq!(response["id"], 17, "{name}");
            assert_eq!(response["error"]["code"], -32602, "{name}");
            assert_eq!(response["error"]["message"], "Invalid params", "{name}");
            assert_eq!(response["error"]["data"], params, "{name}");
        }
    }

    #[test]
    fn absent_and_null_params_omit_invalid_params_data() {
        for request in [
            json!({ "jsonrpc": "2.0", "id": 17, "method": "execute" }),
            json!({ "jsonrpc": "2.0", "id": 17, "method": "execute", "params": null }),
        ] {
            let mut service = service();
            let response: Value = serde_json::from_str(
                &service
                    .handle_line(&request.to_string())
                    .expect("requests with ids receive responses"),
            )
            .unwrap();

            assert_eq!(response["error"]["code"], -32602, "{response:#}");
            assert_eq!(
                response["error"]["message"], "Invalid params",
                "{response:#}"
            );
            assert!(response["error"].get("data").is_none(), "{response:#}");
        }
    }

    #[test]
    fn unknown_param_keys_are_invalid_params() {
        let state = encode_kore(&parse_pattern("state{}()").unwrap()).unwrap();
        let model_state = trivial_model_state();
        let with_key = |params: &Value, key: &str| {
            let mut params = params.clone();
            params.as_object_mut().unwrap().insert(key.into(), json!(0));
            params
        };
        // `max-depth: 0` halts this state on the depth bound; the misspelt `max-dept` would
        // otherwise run it unbounded and report a different result.
        let cases = vec![
            (
                "execute",
                json!({ "state": state.clone(), "max-depth": 0 }),
                "max-dept",
            ),
            (
                "simplify",
                json!({ "state": state.clone() }),
                "future-option",
            ),
            (
                "implies",
                json!({ "antecedent": state.clone(), "consequent": state.clone() }),
                "assume-defind",
            ),
            (
                "add-module",
                json!({ "module": "module EXTRA import TEST [] endmodule []" }),
                "name-as-ids",
            ),
            (
                "get-model",
                json!({ "state": model_state }),
                "future-option",
            ),
        ];

        for (method, declared, unknown) in cases {
            let accepted = request(&mut service(), 1, method, declared.clone());
            assert!(accepted.get("error").is_none(), "{method}: {accepted:#}");
            if method == "execute" {
                assert_eq!(accepted["result"]["reason"], "depth-bound");
            }

            let params = with_key(&declared, unknown);
            let rejected = request(&mut service(), 1, method, params.clone());
            assert!(rejected.get("result").is_none(), "{method}: {rejected:#}");
            assert_eq!(rejected["error"]["code"], -32602, "{method}");
            assert_eq!(rejected["error"]["message"], "Invalid params", "{method}");
            assert_eq!(rejected["error"]["data"], params, "{method}");
        }

        // Every declared key, including the k-rust extension and the routing and logging keys,
        // is still accepted.
        let response = request(
            &mut service(),
            1,
            "execute",
            json!({
                "state": state,
                "max-depth": 0,
                "max-simplification-iterations": 4,
                "booster-only": true,
                "haskell-logging": ["Rewrite"],
            }),
        );
        assert!(response.get("error").is_none(), "{response:#}");
        assert_eq!(response["result"]["reason"], "depth-bound");
    }

    #[test]
    fn malformed_kore_envelopes_are_invalid_params() {
        let mut service = service();
        let params = json!({ "state": "aaaa", "max-depth": 1 });
        let response = request(&mut service, 1, "execute", params.clone());

        assert_eq!(response["error"]["code"], -32602);
        assert_eq!(response["error"]["message"], "Invalid params");
        assert_eq!(response["error"]["data"], params);
    }

    #[test]
    fn pattern_verification_errors_identify_the_offending_kore_subterm() {
        let mut arity_service = service();
        let invalid_application = parse_pattern("state{}(next{}())").unwrap();
        let arity_error = request(
            &mut arity_service,
            1,
            "execute",
            json!({ "state": encode_kore(&invalid_application).unwrap() }),
        );
        assert_eq!(
            arity_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "term": encode_kore(&invalid_application).unwrap(),
                    "error": "Inconsistent pattern. Symbol 'state' expected 0 arguments but got 1",
                }],
            })
        );

        let mut sort_service = symbolic_branch_service();
        let invalid_argument = parse_pattern(r#"\dv{SortBool{}}("true")"#).unwrap();
        let invalid_application = parse_pattern(r#"wrap{}(\dv{SortBool{}}("true"))"#).unwrap();
        let sort_error = request(
            &mut sort_service,
            2,
            "execute",
            json!({ "state": encode_kore(&invalid_application).unwrap() }),
        );
        assert_eq!(
            sort_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "term": encode_kore(&invalid_argument).unwrap(),
                    "error": "Incorrect sort: expected SortInt{} but got SortBool{}",
                }],
            })
        );

        let mut injection_service = invalid_injection_service();
        let invalid_injection =
            parse_pattern(r#"inj{SortKItem{}, SortK{}}(VarX:SortKItem{})"#).unwrap();
        let invalid_pattern =
            parse_pattern(r#"wrap{}(inj{SortKItem{}, SortK{}}(VarX:SortKItem{}))"#).unwrap();
        let injection_error = request(
            &mut injection_service,
            3,
            "execute",
            json!({ "state": encode_kore(&invalid_pattern).unwrap() }),
        );
        assert_eq!(
            injection_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "term": encode_kore(&invalid_injection).unwrap(),
                    "error": "SortKItem{} is not a subsort of SortK{}",
                }],
            })
        );

        let mut unknown_symbol_service = service();
        let unknown_symbol = parse_pattern("missing{}()").unwrap();
        let unknown_symbol_error = request(
            &mut unknown_symbol_service,
            4,
            "execute",
            json!({ "state": encode_kore(&unknown_symbol).unwrap() }),
        );
        assert_eq!(
            unknown_symbol_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "term": encode_kore(&unknown_symbol).unwrap(),
                    "error": "Unknown symbol 'missing'",
                }],
            })
        );

        let mut unknown_sort_service = service();
        let unknown_sort = parse_pattern("VarX:SortMissing{}").unwrap();
        let unknown_sort_error = request(
            &mut unknown_sort_service,
            5,
            "execute",
            json!({ "state": encode_kore(&unknown_sort).unwrap() }),
        );
        assert_eq!(
            unknown_sort_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{ "error": "Unknown sort 'SortMissing'" }],
            })
        );
    }

    #[test]
    fn simplify_reports_the_validation_error_for_a_term_input() {
        let mut service = simplify_validation_service();
        let invalid_ite =
            parse_pattern(r#"Lblite{SortInt{}}(\dv{SortBool{}}("true"), \dv{SortInt{}}("0"))"#)
                .unwrap();
        let invalid_input = parse_pattern(
            r#"inj{SortInt{}, SortKItem{}}(Lblite{SortInt{}}(\dv{SortBool{}}("true"), \dv{SortInt{}}("0")))"#,
        )
        .unwrap();
        let arity_error = request(
            &mut service,
            1,
            "simplify",
            json!({ "state": encode_kore(&invalid_input).unwrap() }),
        );
        assert_eq!(
            arity_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "term": encode_kore(&invalid_ite).unwrap(),
                    "error": "Inconsistent pattern. Symbol 'Lblite' expected 3 arguments but got 2",
                }],
            })
        );

        let invalid_condition = parse_pattern(r#"\dv{SortInt{}}("42")"#).unwrap();
        let invalid_input = parse_pattern(
            r#"inj{SortInt{}, SortKItem{}}(Lblite{SortInt{}}(\dv{SortInt{}}("42"), \dv{SortInt{}}("1"), \dv{SortInt{}}("0")))"#,
        )
        .unwrap();
        let sort_error = request(
            &mut service,
            2,
            "simplify",
            json!({ "state": encode_kore(&invalid_input).unwrap() }),
        );
        assert_eq!(
            sort_error["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "term": encode_kore(&invalid_condition).unwrap(),
                    "error": "Incorrect sort: expected SortBool{} but got SortInt{}",
                }],
            })
        );
    }

    #[test]
    fn implication_rejects_a_non_function_like_antecedent_with_context() {
        let error = implication_error(
            r#"\or{SortK{}}(X:SortK{}, \not{SortK{}}(X:SortK{}))"#,
            "X:SortK{}",
        );
        assert_eq!(
            error,
            json!({
                "code": 4,
                "message": "Implication check error",
                "data": {
                    "context": [r#"\or{SortK{}}(X:SortK{}, \not{SortK{}}(X:SortK{}))"#],
                    "error": "The check implication step expects the antecedent term to be function-like.",
                },
            })
        );
    }

    #[test]
    fn implication_accepts_a_bottom_antecedent_as_vacuously_valid() {
        let response = implication_response(r#"\bottom{SortK{}}()"#, "X:SortK{}");

        assert_eq!(response["result"]["status"], "valid");
        assert_eq!(
            response["result"]["condition"]["predicate"]["term"]["tag"],
            "Bottom"
        );
        assert_eq!(
            response["result"]["condition"]["substitution"]["term"]["tag"],
            "Top"
        );
    }

    #[test]
    fn non_unifying_configurations_omit_condition() {
        let response = implication_response("value{}()", "other{}()");

        assert_eq!(response["result"]["status"], "invalid", "{response:#}");
        assert!(
            response["result"].get("condition").is_none(),
            "{response:#}"
        );
    }

    #[test]
    fn an_indeterminate_implication_has_status_indeterminate_and_no_condition() {
        let pattern = parse_pattern("value{}()").unwrap();
        let response = implication_result(
            &pattern,
            &pattern,
            &BackendSort::simple("SortK"),
            ImplicationVerdict::Indeterminate { outside: None },
        )
        .unwrap();

        assert_eq!(response["status"], "indeterminate", "{response:#}");
        assert!(response.get("condition").is_none(), "{response:#}");
    }

    #[test]
    fn bottom_antecedent_response_simplifies_the_consequent() {
        let mut service = simplifying_implication_service();
        let antecedent = encode_kore(&parse_pattern(r#"\bottom{SortState{}}()"#).unwrap()).unwrap();
        let consequent = encode_kore(&parse_pattern("initial{}()").unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "implies",
            json!({ "antecedent": antecedent, "consequent": consequent }),
        );

        assert_eq!(response["result"]["status"], "valid", "{response:#}");
        assert_eq!(
            response["result"]["implication"]["term"]["second"]["name"], "state",
            "{response:#}"
        );
    }

    #[test]
    fn implication_accepts_a_top_consequent_as_valid() {
        let response = implication_response("X:SortK{}", r#"\top{SortK{}}()"#);

        assert_eq!(response["result"]["status"], "valid");
        assert_eq!(
            response["result"]["condition"]["predicate"]["term"]["tag"],
            "Top"
        );
        assert_eq!(
            response["result"]["condition"]["substitution"]["term"]["tag"],
            "Top"
        );
    }

    #[test]
    fn implication_retains_a_bottom_consequent_as_the_invalid_condition() {
        let response = implication_response("X:SortK{}", r#"\bottom{SortK{}}()"#);

        assert_eq!(response["result"]["status"], "invalid");
        assert_eq!(
            response["result"]["condition"]["predicate"]["term"]["tag"],
            "Bottom"
        );
        assert_eq!(
            response["result"]["condition"]["substitution"]["term"]["tag"],
            "Top"
        );
    }

    #[test]
    fn implications_between_bottom_top_and_a_regular_pattern_have_fixed_verdicts() {
        let bottom = r#"\bottom{SortK{}}()"#;
        let top = r#"\top{SortK{}}()"#;
        let regular = "value{}()";
        let cases = [
            (bottom, bottom, "valid", "Bottom"),
            (bottom, top, "valid", "Bottom"),
            (bottom, regular, "valid", "Bottom"),
            (regular, bottom, "invalid", "Bottom"),
            (regular, top, "valid", "Top"),
            (regular, regular, "valid", "Top"),
        ];

        for (antecedent, consequent, status, predicate) in cases {
            let response = implication_response(antecedent, consequent);
            assert_eq!(response["result"]["status"], status, "{response:#}");
            assert_eq!(
                response["result"]["condition"]["predicate"]["term"]["tag"], predicate,
                "{response:#}"
            );
            assert_eq!(
                response["result"]["condition"]["substitution"]["term"]["tag"], "Top",
                "{response:#}"
            );
        }

        for consequent in [bottom, top, regular] {
            let response = implication_response(top, consequent);
            assert_eq!(response["error"]["code"], 4, "{response:#}");
            assert_eq!(
                response["error"]["data"]["error"],
                "The check implication step expects the antecedent term to be function-like.",
                "{response:#}"
            );
        }
    }

    #[test]
    fn implication_uses_an_smt_counterexample_as_a_public_refutation() {
        let mut service = smt_implication_service();
        let constrained = |bound| {
            encode_kore(
                &parse_pattern(&format!(
                    r#"\and{{SortInt{{}}}}(
                        X:SortInt{{}},
                        \equals{{SortBool{{}}, SortInt{{}}}}(
                            \dv{{SortBool{{}}}}("true"),
                            lt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("{bound}"))
                        )
                    )"#
                ))
                .expect("constrained integer pattern should parse"),
            )
            .expect("constrained integer pattern should encode")
        };

        let response = request(
            &mut service,
            1,
            "implies",
            json!({
                "antecedent": constrained(100),
                "consequent": constrained(10),
                "assume-defined": true,
            }),
        );

        assert_eq!(response["result"]["status"], "invalid");
        assert_eq!(
            response["result"]["condition"]["predicate"]["term"]["tag"],
            "Top"
        );
        assert_eq!(
            response["result"]["condition"]["substitution"]["term"]["tag"],
            "Top"
        );
    }

    fn boxed_integer_implication(antecedent: &str, consequent: &str) -> Value {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  sort SortK{} []
                  symbol box{}(SortInt{}) : SortK{} [constructor{}()]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ));
        let antecedent = encode_kore(&parse_pattern(antecedent).unwrap()).unwrap();
        let consequent = encode_kore(&parse_pattern(consequent).unwrap()).unwrap();
        request(
            &mut service,
            1,
            "implies",
            json!({ "antecedent": antecedent, "consequent": consequent }),
        )
    }

    /// A free variable of the consequent that the antecedent shares denotes the same value on both
    /// sides, so matching `box(X)` against `box(0)` yields the equation `X = 0`, which the
    /// antecedent must entail.
    #[test]
    fn implication_checks_the_binding_of_a_shared_universal_variable() {
        let antecedent = |value: &str| {
            format!(
                r#"\and{{SortK{{}}}}(
                    box{{}}(\dv{{SortInt{{}}}}("0")),
                    \equals{{SortInt{{}}, SortK{{}}}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("{value}"))
                )"#
            )
        };
        let consequent = "box{}(X:SortInt{})";

        let refuted = boxed_integer_implication(&antecedent("1"), consequent);
        assert_eq!(refuted["result"]["status"], "invalid", "{refuted:#}");
        let substitution = &refuted["result"]["condition"]["substitution"]["term"];
        assert_eq!(substitution["tag"], "Equals", "{refuted:#}");
        assert_eq!(substitution["first"]["name"], "X", "{refuted:#}");
        assert_eq!(substitution["second"]["value"], "0", "{refuted:#}");

        let entailed = boxed_integer_implication(&antecedent("0"), consequent);
        assert_eq!(entailed["result"]["status"], "valid", "{entailed:#}");
    }

    #[test]
    fn implication_orients_configuration_substitutions_from_variable_to_value() {
        let response = implication_response("X:SortK{}", "value{}()");
        let substitution = &response["result"]["condition"]["substitution"]["term"];

        // A counterexample `X =/= value()` ranges over `SortK`, which the solver sees as an
        // uninterpreted sort, so its `Sat` shows no instance and the answer stays undecided.
        assert_eq!(response["result"]["status"], "indeterminate");
        assert_eq!(substitution["tag"], "Equals");
        assert_eq!(substitution["first"]["tag"], "EVar");
        assert_eq!(substitution["first"]["name"], "X");
        assert_eq!(substitution["second"]["tag"], "App");
        assert_eq!(substitution["second"]["name"], "value");
    }

    #[test]
    fn implication_orients_fresh_consequent_existentials_toward_the_antecedent() {
        let response =
            implication_response("X:SortK{}", r#"\exists{SortK{}}(Z:SortK{}, Z:SortK{})"#);
        let substitution = &response["result"]["condition"]["substitution"]["term"];

        assert_eq!(response["result"]["status"], "valid");
        assert_eq!(substitution["tag"], "Equals");
        assert_eq!(substitution["first"]["name"], "X");
        assert_eq!(substitution["second"]["name"], "Z");
    }

    #[test]
    fn implication_response_simplifies_both_function_terms() {
        let mut service = simplifying_implication_service();
        let initial = encode_kore(&parse_pattern("initial{}()").unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "implies",
            json!({
                "antecedent": initial,
                "consequent": initial,
            }),
        );
        let implication = &response["result"]["implication"]["term"];

        assert_eq!(response["result"]["status"], "valid");
        assert_eq!(implication["first"]["name"], "state");
        assert_eq!(implication["second"]["name"], "state");
    }

    #[test]
    fn special_consequent_responses_still_simplify_non_vacuous_antecedents() {
        let mut service = simplifying_implication_service();
        for (consequent, status) in [
            (r#"\top{SortState{}}()"#, "valid"),
            (r#"\bottom{SortState{}}()"#, "invalid"),
        ] {
            let antecedent = encode_kore(&parse_pattern("initial{}()").unwrap()).unwrap();
            let consequent = encode_kore(&parse_pattern(consequent).unwrap()).unwrap();
            let response = request(
                &mut service,
                1,
                "implies",
                json!({
                    "antecedent": antecedent,
                    "consequent": consequent,
                }),
            );

            assert_eq!(response["result"]["status"], status, "{response:#}");
            assert_eq!(
                response["result"]["implication"]["term"]["first"]["name"],
                "state"
            );
        }
    }

    #[test]
    fn implication_simplification_preserves_leading_binder_order() {
        let mut service = simplifying_implication_service();
        let source = r#"\exists{SortState{}}(
            X:SortState{},
            \exists{SortState{}}(Y:SortState{}, initial{}())
        )"#;
        let pattern = encode_kore(&parse_pattern(source).unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "implies",
            json!({
                "antecedent": pattern,
                "consequent": pattern,
            }),
        );
        let antecedent = &response["result"]["implication"]["term"]["first"];

        assert_eq!(response["result"]["status"], "valid", "{response:#}");
        assert_eq!(antecedent["tag"], "Exists");
        assert_eq!(antecedent["var"], "X");
        assert_eq!(antecedent["arg"]["tag"], "Exists");
        assert_eq!(antecedent["arg"]["var"], "Y");
        assert_eq!(antecedent["arg"]["arg"]["name"], "state");
    }

    #[test]
    fn not_consequent_early_response_still_simplifies_both_patterns() {
        let mut service = simplifying_implication_service();
        let antecedent = encode_kore(&parse_pattern("initial{}()").unwrap()).unwrap();
        let consequent =
            encode_kore(&parse_pattern(r#"\not{SortState{}}(initial{}())"#).unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "implies",
            json!({
                "antecedent": antecedent,
                "consequent": consequent,
            }),
        );

        assert_eq!(response["result"]["status"], "invalid", "{response:#}");
        assert_eq!(
            response["result"]["implication"]["term"]["first"]["name"],
            "state"
        );
        assert_eq!(
            response["result"]["implication"]["term"]["second"]["arg"]["name"],
            "state"
        );
    }

    #[test]
    fn implication_response_rendering_surfaces_simplification_failure() {
        let syntax = parse_definition(
            r#"[]
            module TEST
              sort SortState{} []
              symbol state{}() : SortState{} [constructor{}()]
              symbol loop{}(SortState{}) : SortState{} [function{}(), total{}()]
              axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortState{}, R}(
                  loop{}(X:SortState{}),
                  \and{SortState{}}(
                    loop{}(loop{}(X:SortState{})),
                    \top{SortState{}}()
                  )
                )
              ) [label{}("loop"), simplification{}()]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "TEST").unwrap();
        let original = parse_pattern("loop{}(state{}())").unwrap();
        let (pattern, _) = definition
            .admit_unverified(&original, &[])
            .internalize_implication_pattern()
            .unwrap();

        let fault = simplified_implication_response_syntax(
            &definition,
            &original,
            &pattern,
            &k_rust_backend::smt::NoSolver,
        )
        .expect_err("a diverging simplification rule should fail the request");

        assert_eq!(fault.code, 6);
        assert_eq!(fault.message, "Aborted");
        let debug = format!("{fault:#?}");
        assert!(
            fault
                .data_value()
                .as_ref()
                .and_then(Value::as_str)
                .is_some_and(|error| error.contains("simplification reached its limit of")),
            "{debug}"
        );
    }

    #[test]
    fn implication_normalization_drops_constraints_that_simplified_away() {
        let sort = BackendSort::simple("SortK");
        let configuration = Term::variable(Variable::new("CONFIG", sort));
        let x = Term::variable(Variable::new("X", sort));
        let stale = Predicate::Equals(Term::raw_domain_value(sort, "3"), x);
        let original = KorePattern::And {
            sort: externalize::sort(&sort),
            arguments: vec![
                externalize::term(&configuration),
                externalize::predicate_pattern(&stale, &sort),
            ],
        };

        let normalized = normalized_implication_syntax(
            &original,
            &Pattern {
                term: configuration.clone(),
                constraints: Vec::new(),
            },
        );

        assert_eq!(normalized, externalize::term(&configuration));
    }

    #[test]
    fn implication_keeps_nested_consequent_existentials_on_the_left() {
        let sort = BackendSort::simple("SortK");
        let variable = Variable::new("X!exists0", sort);
        let value = Term::raw_domain_value(sort, "value");
        let substitution = Substitution::from([(variable, value)]);

        let sides = backend_implication::ImplicationSides::new(
            &parse_pattern("value{}()").unwrap(),
            &parse_pattern(r"\exists{SortK{}}(X:SortK{}, X:SortK{})").unwrap(),
        );
        let output = backend_implication::condition_substitution(&substitution, &sort, &sides)
            .expect("the binding should externalize");
        let output = encode_kore(&output).unwrap();

        assert_eq!(output["term"]["first"]["tag"], "EVar");
        assert_eq!(output["term"]["first"]["name"], "X");
        assert_eq!(output["term"]["second"]["tag"], "DV");
        assert_eq!(output["term"]["second"]["value"], "value");
    }

    #[test]
    fn implication_normalization_preserves_conjunction_shape() {
        let sort = BackendSort::simple("SortK");
        let configuration = Term::variable(Variable::new("CONFIG", sort));
        let x = Term::variable(Variable::new("X", sort));
        let constraints = vec![
            Predicate::Equals(Term::raw_domain_value(sort, "3"), x.clone()),
            Predicate::Equals(Term::raw_domain_value(sort, "0"), x),
        ];
        let mut canonical = constraints
            .iter()
            .map(|predicate| externalize::predicate_pattern(predicate, &sort))
            .collect::<Vec<_>>();
        canonical.sort();
        let original = KorePattern::And {
            sort: externalize::sort(&sort),
            arguments: vec![
                externalize::term(&configuration),
                KorePattern::And {
                    sort: externalize::sort(&sort),
                    arguments: canonical.iter().cloned().rev().collect(),
                },
            ],
        };

        let normalized = normalized_implication_syntax(
            &original,
            &Pattern {
                term: configuration.clone(),
                constraints,
            },
        );
        let KorePattern::And { arguments, .. } = &normalized else {
            panic!("the outer conjunction should be preserved");
        };
        assert_eq!(arguments.len(), 2);
        assert_eq!(arguments[0], externalize::term(&configuration));
        let KorePattern::And { arguments, .. } = &arguments[1] else {
            panic!("the nested conjunction should be preserved");
        };
        assert_eq!(arguments, &canonical);
    }

    #[test]
    fn implication_normalization_uses_backend_order_and_balanced_constraint_groups() {
        fn flatten_and<'a>(pattern: &'a KorePattern, leaves: &mut Vec<&'a KorePattern>) {
            if let KorePattern::And { arguments, .. } = pattern {
                for argument in arguments {
                    flatten_and(argument, leaves);
                }
            } else {
                leaves.push(pattern);
            }
        }

        let sort = BackendSort::simple("SortK");
        let configuration = Term::variable(Variable::new("CONFIG", sort));
        let x = Term::variable(Variable::new("X", sort));
        let value = |value| Term::raw_domain_value(sort, value);
        let constraints = vec![
            Predicate::Equals(x.clone(), value("5")),
            Predicate::Equals(value("2"), x.clone()),
            Predicate::Equals(x.clone(), value("4")),
            Predicate::Equals(value("0"), x.clone()),
            Predicate::Equals(x.clone(), value("3")),
            Predicate::Equals(value("1"), x),
        ];
        let original_constraints = constraints
            .iter()
            .map(|predicate| externalize::predicate_pattern(predicate, &sort))
            .collect::<Vec<_>>();
        let original_condition =
            original_constraints
                .into_iter()
                .reduce(|left, right| KorePattern::And {
                    sort: externalize::sort(&sort),
                    arguments: vec![left, right],
                });
        let original = KorePattern::And {
            sort: externalize::sort(&sort),
            arguments: vec![
                externalize::term(&configuration),
                original_condition.expect("there are six constraints"),
            ],
        };

        let normalized = normalized_implication_syntax(
            &original,
            &Pattern {
                term: configuration.clone(),
                constraints: constraints.clone(),
            },
        );
        let KorePattern::And { arguments, .. } = &normalized else {
            panic!("the normalized pattern should retain its term conjunction");
        };
        assert_eq!(arguments[0], externalize::term(&configuration));
        let KorePattern::And {
            arguments: groups, ..
        } = &arguments[1]
        else {
            panic!("six constraints should be divided into two groups");
        };
        assert_eq!(groups.len(), 2);
        assert!(groups.iter().all(|group| matches!(
            group,
            KorePattern::And { arguments, .. } if arguments.len() == 2
        )));

        let mut expected = constraints.iter().collect::<Vec<_>>();
        expected.sort();
        let expected = expected
            .into_iter()
            .map(|predicate| externalize::predicate_pattern(predicate, &sort))
            .collect::<Vec<_>>();
        let mut actual = Vec::new();
        flatten_and(&arguments[1], &mut actual);
        assert_eq!(actual, expected.iter().collect::<Vec<_>>());
    }

    #[test]
    fn implication_rejects_a_top_antecedent_as_non_function_like() {
        let error = implication_error(r#"\top{SortK{}}()"#, "X:SortK{}");

        assert_eq!(
            error,
            json!({
                "code": 4,
                "message": "Implication check error",
                "data": {
                    "context": [r#"\top{SortK{}}()"#],
                    "error": "The check implication step expects the antecedent term to be function-like.",
                },
            })
        );
    }

    #[test]
    fn implication_rejects_a_non_singleton_consequent_with_context() {
        let error = implication_error(
            "X:SortK{}",
            r#"\or{SortK{}}(X:SortK{}, \not{SortK{}}(X:SortK{}))"#,
        );
        assert_eq!(
            error,
            json!({
                "code": 4,
                "message": "Implication check error",
                "data": {
                    "context": [r#"RHS: \or{SortK{}}(X:SortK{}, \not{SortK{}}(X:SortK{}))"#],
                    "error": "Term does not simplify to a singleton pattern",
                },
            })
        );
    }

    #[test]
    fn implication_rejects_existential_name_capture_with_context() {
        let error = implication_error("X:SortK{}", r#"\exists{SortK{}}(X:SortK{}, X:SortK{})"#);
        assert_eq!(
            error,
            json!({
                "code": 4,
                "message": "Implication check error",
                "data": {
                    "context": [
                        "LHS: X:SortK{}",
                        "RHS: X:SortK{}",
                        "existentials: [X]",
                    ],
                    "error": "Existentials capture free variables of the antecedent: X",
                },
            })
        );
    }

    /// A free variable that only the consequent mentions is universal over the implication, so it
    /// is decided like any other: valid under an unsatisfiable antecedent or when nothing
    /// constrains it, invalid when a satisfiable antecedent allows a value of its sort that
    /// violates the match's obligation. `SortInt` has such values; a sort whose no-junk axiom
    /// leaves the bound value as the only one does not
    /// (`implication_decides_a_free_consequent_variable_by_the_no_junk_axiom`).
    #[test]
    fn implication_decides_free_consequent_variables() {
        let refuted =
            boxed_integer_implication(r#"box{}(\dv{SortInt{}}("0"))"#, "box{}(Y:SortInt{})");
        assert_eq!(refuted["result"]["status"], "invalid", "{refuted:#}");

        let vacuous = boxed_integer_implication(
            r#"\and{SortK{}}(
                box{}(X:SortInt{}),
                \and{SortK{}}(
                    \equals{SortInt{}, SortK{}}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \equals{SortInt{}, SortK{}}(X:SortInt{}, \dv{SortInt{}}("1"))
                )
            )"#,
            "box{}(Y:SortInt{})",
        );
        assert_eq!(vacuous["result"]["status"], "valid", "{vacuous:#}");

        let unconstrained = boxed_integer_implication(
            r#"box{}(\dv{SortInt{}}("0"))"#,
            r#"\and{SortK{}}(
                box{}(\dv{SortInt{}}("0")),
                \or{SortK{}}(
                    \equals{SortInt{}, SortK{}}(Y:SortInt{}, \dv{SortInt{}}("0")),
                    \not{SortK{}}(
                        \equals{SortInt{}, SortK{}}(Y:SortInt{}, \dv{SortInt{}}("0"))
                    )
                )
            )"#,
        );
        assert_eq!(
            unconstrained["result"]["status"], "valid",
            "{unconstrained:#}"
        );

        // An antecedent existential is not the consequent's universal of the same name.
        let captured = boxed_integer_implication(
            r#"\exists{SortK{}}(Y:SortInt{}, box{}(Y:SortInt{}))"#,
            "box{}(Y:SortInt{})",
        );
        assert_eq!(captured["result"]["status"], "invalid", "{captured:#}");
    }

    fn wrapped_constructor_implication(constructors: &str, axiom: &str) -> Value {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(&format!(
                r#"[]
                module TEST
                  sort SortU{{}} []
                  sort SortK{{}} []
                  {constructors}
                  {axiom}
                  symbol wrap{{}}(SortU{{}}) : SortK{{}} [constructor{{}}()]
                endmodule []"#
            ))
            .unwrap(),
            "TEST",
        ));
        let antecedent = encode_kore(&parse_pattern("wrap{}(u{}())").unwrap()).unwrap();
        let consequent = encode_kore(&parse_pattern("wrap{}(Y:SortU{})").unwrap()).unwrap();
        request(
            &mut service,
            1,
            "implies",
            json!({ "antecedent": antecedent, "consequent": consequent }),
        )
    }

    /// The consequent-only universal `Y` ranges over the values of `SortU` in the models of the
    /// definition, and the match binds it to `u()`. With one nullary constructor and the no-junk
    /// axiom, `u()` is the only value, so the obligation `Y = u()` holds for every `Y` and the
    /// implication is valid even though the solver, which treats `SortU` as uninterpreted, has a
    /// counterexample. Without the axiom, or with a second constructor, a violating value exists,
    /// but the solver's counterexample `Y =/= u()` is over the uninterpreted sort, so it does not
    /// show one and the answer is indeterminate rather than invalid.
    #[test]
    fn implication_decides_a_free_consequent_variable_by_the_no_junk_axiom() {
        let only_u = wrapped_constructor_implication(
            "symbol u{}() : SortU{} [constructor{}()]",
            r#"axiom{} \or{SortU{}}(u{}(), \bottom{SortU{}}()) [constructor{}()]"#,
        );
        assert_eq!(only_u["result"]["status"], "valid", "{only_u:#}");

        let junk = wrapped_constructor_implication("symbol u{}() : SortU{} [constructor{}()]", "");
        assert_eq!(junk["result"]["status"], "indeterminate", "{junk:#}");

        let two = wrapped_constructor_implication(
            "symbol u{}() : SortU{} [constructor{}()]
                  symbol v{}() : SortU{} [constructor{}()]",
            r#"axiom{} \or{SortU{}}(u{}(), v{}(), \bottom{SortU{}}()) [constructor{}()]"#,
        );
        assert_eq!(two["result"]["status"], "indeterminate", "{two:#}");
    }

    #[test]
    fn implication_rejects_fixpoint_antecedents_as_non_function_like() {
        let error = implication_error(
            r#"\mu{}(@A:SortK{}, @A:SortK{})"#,
            r#"\exists{SortK{}}(Z:SortK{}, Z:SortK{})"#,
        );
        assert_eq!(
            error,
            json!({
                "code": 4,
                "message": "Implication check error",
                "data": {
                    "context": [r#"\mu{}(@A:SortK{}, @A:SortK{})"#],
                    "error": "The check implication step expects the antecedent term to be function-like.",
                },
            })
        );
    }

    #[test]
    fn implication_macro_errors_name_the_symbol() {
        let error = implication_error(
            r#"\and{SortK{}}(X:SortK{}, \and{SortK{}}(X:SortK{}, \equals{SortK{}, SortK{}}(X:SortK{}, macroValue{}())))"#,
            "X:SortK{}",
        );
        assert_eq!(
            error,
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{
                    "context": ["symbol or alias 'macroValue'"],
                    "error": "A symbol cannot be an alias or a macro",
                }],
            })
        );
    }

    #[test]
    fn implication_rejects_syntactic_sort_mismatch_before_sort_lookup() {
        let error = implication_error("X:S1{}", r#"\exists{SortK{}}(Y:SortK{}, Y:SortK{})"#);
        assert_eq!(
            error,
            json!({
                "code": 4,
                "message": "Implication check error",
                "data": {
                    "context": ["LHS sort: S1{}", "RHS sort: SortK{}"],
                    "error": "Antecedent and consequent must have the same sort.",
                },
            })
        );
    }

    #[test]
    fn implication_internalized_sort_mismatch_is_a_pattern_fault() {
        let definition = parse_definition(
            r#"[]
            module TEST
              sort SortA{} []
              sort SortB{} []
              symbol a{}() : SortA{} [constructor{}()]
              symbol b{}() : SortB{} [constructor{}()]
            endmodule []"#,
        )
        .unwrap();
        let mut service = RpcService::new(BackendSession::new(definition, "TEST"));
        let antecedent = encode_kore(&parse_pattern("a{}()").unwrap()).unwrap();
        let consequent = encode_kore(&parse_pattern("b{}()").unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "implies",
            json!({ "antecedent": antecedent, "consequent": consequent }),
        );

        assert_eq!(
            response["error"],
            json!({
                "code": 2,
                "message": "Could not verify pattern",
                "data": [{ "error": "antecedent and consequent sorts differ" }],
            })
        );
    }

    #[test]
    fn internal_solver_failures_use_runtime_error_taxonomy() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol f{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), smtlib{}("f")]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortInt{}, R}(
                        f{}(X:SortInt{}),
                        \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}())
                    )
                ) [simplification{}(), smt-lemma{}(), label{}("f-is-one")]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortInt{}, R}(
                        f{}(X:SortInt{}),
                        \and{SortInt{}}(\dv{SortInt{}}("2"), \top{SortInt{}}())
                    )
                ) [simplification{}(), smt-lemma{}(), label{}("f-is-two")]
            endmodule []"#,
        )
        .unwrap();
        let mut service = RpcService::with_backend(
            Backend::from_definition(syntax, "MAIN", BackendOptions::DEFAULT)
                .expect("an unused SMT prelude does not affect initialization"),
        );
        let zero_query = request(
            &mut service,
            0,
            "get-model",
            json!({ "state": encode_kore(&parse_pattern(r#"\dv{SortInt{}}("1")"#).unwrap()).unwrap() }),
        );
        assert_eq!(zero_query["result"]["satisfiable"], "Unknown");
        let state = encode_kore(
            &parse_pattern(r#"\equals{SortInt{}, SortInt{}}(X:SortInt{}, \dv{SortInt{}}("1"))"#)
                .unwrap(),
        )
        .unwrap();
        let fault = request(&mut service, 1, "get-model", json!({ "state": state }));

        assert_eq!(fault["error"]["code"], -32002, "{fault:#}");
        assert_eq!(fault["error"]["message"], "Runtime error", "{fault:#}");
        assert_eq!(
            fault["error"]["data"]["error"],
            "could not initialize Z3: the SMT prelude (the definition's SMT axioms and any user prelude) is unsatisfiable",
            "{fault:#}"
        );
        assert!(fault["error"]["data"].get("term").is_none(), "{fault:#}");
    }

    #[test]
    fn execute_reports_a_prelude_failure_and_later_requests_keep_the_runtime_fault() {
        let definition = parse_definition(include_str!(
            "../tests/fixtures/inconsistent-smt-prelude-loop.kore"
        ))
        .unwrap();
        let mut service = RpcService::new(BackendSession::new(definition, "MAIN"));
        let state = |source: &str| encode_kore(&parse_pattern(source).unwrap()).unwrap();
        let (sender, receiver) = mpsc::channel();
        thread::spawn(move || {
            let first = request(
                &mut service,
                1,
                "execute",
                json!({ "state": state("probe{}(X:SortInt{})") }),
            );
            let later = request(
                &mut service,
                2,
                "execute",
                json!({
                    "state": state(r#"wrap{}(\dv{SortInt{}}("0"))"#),
                    "max-depth": 0,
                }),
            );
            sender.send((first, later)).unwrap();
        });
        let (first, later) = receiver
            .recv_timeout(Duration::from_secs(20))
            .expect("an SMT prelude failure must interrupt execution promptly");
        for response in [first, later] {
            assert_eq!(response["error"]["code"], -32002, "{response:#}");
            assert_eq!(
                response["error"]["message"], "Runtime error",
                "{response:#}"
            );
            assert_eq!(
                response["error"]["data"]["error"],
                "could not initialize Z3: the SMT prelude (the definition's SMT axioms and any user prelude) is unsatisfiable",
                "{response:#}"
            );
        }
    }

    /// The definition of `a_prelude_failure_dismissed_by_the_last_leafs_refinement_*`: two
    /// `smt-lemma` equations give `f` two values, so the solver's prelude is inconsistent, and
    /// no rule applies to `stuck`, so executing it decides a `Stuck` leaf at once.
    const STUCK_UNDER_AN_INCONSISTENT_PRELUDE: &str = r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            sort SortS{} []
            symbol stuck{}(SortInt{}) : SortS{} [constructor{}()]
            symbol f{}(SortInt{}) : SortInt{} [function{}(), total{}(), smtlib{}("f")]
            hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(f{}(X:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}()))
            ) [simplification{}(), smt-lemma{}(), label{}("f-is-one")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(f{}(X:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("2"), \top{SortInt{}}()))
            ) [simplification{}(), smt-lemma{}(), label{}("f-is-two")]
        endmodule []"#;

    /// `stuck(X)` under `X >Int 0`, whose decided `Stuck` leaf is normalised with the solver.
    const STUCK_UNDER_A_CONSTRAINT: &str = r#"\and{SortS{}}(
        stuck{}(X:SortInt{}),
        \equals{SortBool{}, SortS{}}(
            gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")),
            \dv{SortBool{}}("true")
        )
    )"#;

    /// An operation's result as `Backend::with_solver` hands it to a caller that acts on the
    /// cause.
    #[derive(Debug, PartialEq)]
    enum OperationError {
        Backend(String),
        Stopped(StopCause),
    }

    impl From<BackendError> for OperationError {
        fn from(error: BackendError) -> Self {
            Self::Backend(error.message().to_owned())
        }
    }

    impl From<StopCause> for OperationError {
        fn from(cause: StopCause) -> Self {
            Self::Stopped(cause)
        }
    }

    /// A prelude failure found while the decided leaf of an execution's last state is normalised
    /// is a stop the normalisation dismisses: the leaf keeps `Stuck`, which holds without the
    /// refinement, and no state is left whose poll would observe the raised prelude signal. The
    /// operation boundary's exit poll still makes the failure the operation's result: the caller
    /// receives `SolverPrelude(Inconsistent)` itself, and `execute` answers with the runtime
    /// prelude fault. The control, `stuck(0)` without a constraint, asks the solver nothing: its
    /// operation returns the `Stuck` leaf and `execute` answers `stuck`.
    #[test]
    fn a_prelude_failure_dismissed_by_the_last_leafs_refinement_is_the_operations_result() {
        use k_rust_backend::stop::PreludeFailure;

        let backend = || {
            Backend::from_definition(
                parse_definition(STUCK_UNDER_AN_INCONSISTENT_PRELUDE).unwrap(),
                "MAIN",
                BackendOptions::DEFAULT,
            )
            .expect("an unused SMT prelude does not affect initialization")
        };
        let execute_leaves = |state: &str| {
            let state = parse_pattern(state).unwrap();
            let mut leaves = None;
            let operation = backend().with_solver(None, |definition, solver| {
                let initial = definition
                    .admit_unverified(&state, &[])
                    .internalize_pattern()
                    .map_err(|error| BackendError::new(format!("{error:?}")))?;
                let result = backend_execution::run(
                    definition,
                    initial,
                    ExecutionOptions {
                        mode: ExecutionMode::All,
                        branch_mode: ExecutionBranchMode::StopAtBranch,
                        ..ExecutionOptions::default()
                    },
                    solver,
                );
                leaves = Some(
                    result
                        .leaves
                        .into_iter()
                        .map(|leaf| leaf.halt_reason)
                        .collect::<Vec<_>>(),
                );
                Ok::<_, OperationError>(())
            });
            (operation, leaves.expect("the operation ran"))
        };

        assert_eq!(
            execute_leaves(r#"stuck{}(\dv{SortInt{}}("0"))"#),
            (Ok(()), vec![HaltReason::Stuck])
        );
        assert_eq!(
            execute_leaves(STUCK_UNDER_A_CONSTRAINT),
            (
                Err(OperationError::Stopped(StopCause::SolverPrelude(
                    PreludeFailure::Inconsistent
                ))),
                vec![HaltReason::Stuck]
            )
        );

        let execute = |state: &str| {
            let mut service = RpcService::with_backend(backend());
            request(
                &mut service,
                1,
                "execute",
                json!({ "state": encode_kore(&parse_pattern(state).unwrap()).unwrap() }),
            )
        };
        let control = execute(r#"stuck{}(\dv{SortInt{}}("0"))"#);
        assert_eq!(control["result"]["reason"], "stuck", "{control:#}");
        let fault = execute(STUCK_UNDER_A_CONSTRAINT);
        assert_eq!(fault["error"]["code"], -32002, "{fault:#}");
        assert_eq!(fault["error"]["message"], "Runtime error", "{fault:#}");
        assert_eq!(
            fault["error"]["data"]["error"],
            "could not initialize Z3: the SMT prelude (the definition's SMT axioms and any user prelude) is unsatisfiable",
            "{fault:#}"
        );
    }

    #[test]
    fn rewrite_existential_names_use_the_shared_identifier_decoder() {
        let sort = BackendSort::simple("SortS");
        for name in ["Ex#?X!0", "Ex#Var?X!1", "Ex#Var'Ques'X!2"] {
            assert!(is_rewrite_existential(&Variable::new(name, sort)), "{name}");
        }
        for name in [
            "Var'Ques'X",
            "Rule#Var'Ques'X",
            "Ex#VarX!0",
            "Ex-hVar'Ques'X-b0",
            "VarX",
        ] {
            assert!(
                !is_rewrite_existential(&Variable::new(name, sort)),
                "{name}"
            );
        }
    }

    const DEEP_LEVELS: usize = 200_000;

    /// A KORE JSON `\not` chain `levels` deep, built without a JSON value.
    fn deep_kore_json(levels: usize) -> String {
        let sort = r#"{"tag":"SortApp","name":"SortState","args":[]}"#;
        let mut json = String::from(r#"{"format":"KORE","version":1,"term":"#);
        for _ in 0..levels {
            json.push_str(&format!(r#"{{"tag":"Not","sort":{sort},"arg":"#));
        }
        json.push_str(&format!(r#"{{"tag":"Top","sort":{sort}}}"#));
        json.push_str(&"}".repeat(levels + 1));
        json
    }

    fn deep_array(levels: usize) -> String {
        format!("{}{}", "[".repeat(levels), "]".repeat(levels))
    }

    /// A service answers ordinary requests after the deep ones.
    fn assert_still_serving(service: &mut RpcService) {
        let response = request(service, 3, "missing", Value::Null);
        assert_eq!(response["error"]["code"], -32601);
    }

    #[test]
    fn framing_reads_deep_frames_on_the_test_thread() {
        let valid = format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"execute","params":{{"state":{}}}}}"#,
            deep_kore_json(DEEP_LEVELS)
        );
        let malformed = format!(r#"{{"jsonrpc":{}}}"#, "[".repeat(DEEP_LEVELS));
        let mut reader = Chunks(
            format!(
                "{malformed}\n{valid}\n{{\"id\":2}}\n{}",
                "[".repeat(DEEP_LEVELS)
            )
            .into_bytes()
            .chunks(4096)
            .map(<[u8]>::to_vec)
            .collect(),
        );
        let mut buffer = Vec::new();

        let message = read_json_message(&mut reader, &mut buffer)
            .unwrap()
            .unwrap();
        assert!(message.value.is_none());
        assert_eq!(message.raw, format!("{malformed}\n"));
        let message = read_json_message(&mut reader, &mut buffer)
            .unwrap()
            .unwrap();
        assert_eq!(message.value.unwrap().value(), valid);
        let message = read_json_message(&mut reader, &mut buffer)
            .unwrap()
            .unwrap();
        assert_eq!(message.value.unwrap().value(), r#"{"id":2}"#);
        let message = read_json_message(&mut reader, &mut buffer)
            .unwrap()
            .unwrap();
        assert!(
            message.value.is_none(),
            "an unfinished frame at EOF is malformed"
        );
        assert!(
            read_json_message(&mut reader, &mut buffer)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn deep_requests_are_answered_on_the_test_thread() {
        let mut service = service();
        let deep = deep_array(DEEP_LEVELS);

        // A deep valid state is decoded into a pattern and dropped; the missing module is the
        // request's fault.
        let response = service
            .handle_line(&format!(
                r#"{{"jsonrpc":"2.0","id":1,"method":"execute","params":{{"state":{},"module":"MISSING"}}}}"#,
                deep_kore_json(DEEP_LEVELS)
            ))
            .unwrap();
        assert_eq!(
            serde_json::from_str::<Value>(&response).unwrap(),
            json!({
                "jsonrpc": "2.0",
                "id": 1,
                "error": { "code": 3, "message": "Could not find module", "data": "MISSING" },
            })
        );

        // A deep id, deep params of the wrong type, and a deep batch element are rejected with
        // the request echoed as sent.
        for (request, code) in [
            (
                format!(r#"{{"jsonrpc":"2.0","id":{deep},"method":"execute"}}"#),
                -32600,
            ),
            (
                format!(
                    r#"{{"jsonrpc":"2.0","id":2,"method":"execute","params":{{"state":{deep}}}}}"#
                ),
                -32602,
            ),
            (
                format!(r#"{{"jsonrpc":"2.0","id":2,"method":"execute","params":{deep}}}"#),
                -32602,
            ),
            (format!("[{deep}]"), -32600),
        ] {
            let response = service.handle_line(&request).unwrap();
            assert!(response.contains(&format!(r#""code":{code}"#)), "{code}");
            assert!(response.contains(&deep), "{code}: the request is echoed");
            assert!(!response.contains('\n'));
        }

        // Members the server does not read are skipped, whatever their depth.
        let response = service
            .handle_line(&format!(
                r#"{{"jsonrpc":"2.0","id":4,"method":"missing","extra":{deep},"params":{{"haskell-logging":{deep}}}}}"#
            ))
            .unwrap();
        assert_eq!(
            serde_json::from_str::<Value>(&response).unwrap()["error"]["code"],
            -32601
        );

        assert_still_serving(&mut service);
    }

    #[test]
    fn deep_cancellations_are_recognized_and_answered_on_the_test_thread() {
        let deep = deep_array(DEEP_LEVELS);
        let cancel = |id: &str| {
            Frame::parse(&format!(
                r#"{{"jsonrpc":"2.0","method":"cancel","id":{id},"extra":{deep}}}"#
            ))
            .unwrap()
        };
        assert!(is_standalone_cancel(&cancel("7")));
        assert!(!is_standalone_cancel(&cancel(&deep)));

        let execute = Frame::parse(&format!(
            r#"[{{"jsonrpc":"2.0","method":"execute","id":{deep}}},{{"id":"x"}},{deep}]"#
        ))
        .unwrap();
        let response = cancellation_response(&execute).unwrap();
        assert!(
            response.starts_with(r#"[{"error":{"code":-32000"#),
            "{}",
            &response[..80]
        );
        assert!(response.contains(&format!(r#""id":{deep}"#)));
        assert!(response.ends_with(r#""id":"x","jsonrpc":"2.0"}]"#));
    }

    #[test]
    fn echoed_requests_lose_only_the_whitespace_between_tokens() {
        assert_eq!(
            compact_json("{ \"a b\" :\n [ 1 ,\t\"x\\\" \\n y\" ]\r\n}"),
            r#"{"a b":[1,"x\" \n y"]}"#
        );
        let mut service = service();
        let response = service
            .handle_line("{ \"jsonrpc\" : \"1.0\" ,\n \"id\" : 1 , \"method\" : \"execute\" }")
            .unwrap();
        assert_eq!(
            response,
            r#"{"error":{"code":-32600,"data":{"jsonrpc":"1.0","id":1,"method":"execute"},"message":"Invalid request"},"id":null,"jsonrpc":"2.0"}"#
        );
    }

    #[test]
    fn a_connection_keeps_serving_after_deep_frames() {
        let (address, done) = spawn_server(service(), 1);
        let mut client = TcpStream::connect(address).unwrap();
        let deep = deep_array(DEEP_LEVELS);
        write!(
            client,
            "{{\"jsonrpc\":{}}}\n{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"execute\",\"params\":{{\"state\":{},\"module\":\"MISSING\"}}}}\n{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"missing\",\"params\":{deep}}}\n",
            "[".repeat(DEEP_LEVELS),
            deep_kore_json(DEEP_LEVELS),
        )
        .unwrap();
        let mut responses = BufReader::new(client.try_clone().unwrap());
        let mut codes = Vec::new();
        for _ in 0..3 {
            let mut line = String::new();
            responses.read_line(&mut line).unwrap();
            codes.push(serde_json::from_str::<Value>(&line).unwrap()["error"]["code"].clone());
        }
        assert_eq!(codes, [json!(-32700), json!(3), json!(-32601)]);
        client.shutdown(Shutdown::Write).unwrap();
        done.recv_timeout(Duration::from_secs(60)).unwrap().unwrap();
    }

    /// The deep invalid frames of `deep_invalid_frames_are_answered_and_the_connection_keeps_serving`:
    /// a `\not` chain `levels` deep over a symbol the definition does not declare, sent to
    /// every pattern method and to `add-module` as an axiom.
    fn deep_invalid_frames(levels: usize) -> Vec<String> {
        let deep = deep_kore_json(levels).replacen(
            r#"{"tag":"Top","sort":{"tag":"SortApp","name":"SortState","args":[]}}"#,
            r#"{"tag":"App","name":"undefined","sorts":[],"args":[]}"#,
            1,
        );
        let shallow = r#"{"format":"KORE","version":1,"term":{"tag":"Top","sort":{"tag":"SortApp","name":"SortState","args":[]}}}"#;
        vec![
            format!(r#""method":"execute","params":{{"state":{deep},"max-depth":0}}"#),
            format!(r#""method":"simplify","params":{{"state":{deep}}}"#),
            format!(r#""method":"get-model","params":{{"state":{deep}}}"#),
            format!(r#""method":"implies","params":{{"antecedent":{deep},"consequent":{shallow}}}"#),
            format!(
                r#""method":"add-module","params":{{"module":{}}}"#,
                serde_json::to_string(&format!(
                    r"module EXTRA import TEST [] axiom{{}} \rewrites{{SortState{{}}}}(\and{{SortState{{}}}}(next{{}}(), {}undefined{{}}(){}), \and{{SortState{{}}}}(next{{}}(), \top{{SortState{{}}}}())) [] endmodule []",
                    r"\not{SortState{}}(".repeat(levels),
                    ")".repeat(levels)
                ))
                .unwrap()
            ),
        ]
    }

    /// A deep state that decodes but is not a pattern of the definition (a `\not` chain over a
    /// symbol the definition does not declare) is answered on the 64 MiB worker thread by the
    /// pattern methods and by `add-module` as an axiom, and the connection keeps serving. At the
    /// depth for which the backend provides six times the worker's stack, so beyond what the
    /// worker holds for the passes over these frames, which take at most about 2.2 KiB of the 6 KiB
    /// per level provided at opt-level 1, 2.7 of 4 KiB in a release build, and 19 of 24 KiB
    /// unoptimized (65,536 levels at opt-level 1, 98,304 in a release build, 16,384 unoptimized),
    /// each method answers as it does one level deep, its passes run on the stack the backend
    /// provides; at the depth beyond the largest stack the backend provides (about 700,000 levels
    /// at opt-level 1, a million in a release build, 175,000 unoptimized), each is refused for want
    /// of stack before any pass runs. One frame is held at a time; at opt-level 1 the test peaks at
    /// about 1.2 GB of resident memory and finishes in about 8 s.
    #[test]
    fn deep_invalid_frames_are_answered_and_the_connection_keeps_serving() {
        let (address, done) = spawn_server(service(), 1);
        let mut client = TcpStream::connect(address).unwrap();
        let mut responses = BufReader::new(client.try_clone().unwrap());
        let mut exchange = |id: usize, frame: &str| {
            writeln!(client, r#"{{"jsonrpc":"2.0","id":{id},{frame}}}"#).unwrap();
            let mut line = String::new();
            responses.read_line(&mut line).unwrap();
            let response = serde_json::from_str::<Value>(&line).unwrap();
            assert_eq!(response["id"], id, "{line}");
            line
        };
        // What each method answers for the same fault one level deep.
        let shallow = deep_invalid_frames(1)
            .iter()
            .map(|frame| {
                let line = exchange(0, frame);
                let response = serde_json::from_str::<Value>(&line).unwrap();
                (
                    response["error"]["code"].clone(),
                    response["result"].clone(),
                )
            })
            .collect::<Vec<_>>();
        let per_level = nesting::stack_for_depth(1) - nesting::stack_for_depth(0);
        let beyond_the_worker = 6 * CONNECTION_STACK_SIZE / per_level;
        let mut id = 0;
        for (levels, refused) in [(beyond_the_worker, false), (nesting::max_depth() + 1, true)] {
            for (frame, (code, result)) in deep_invalid_frames(levels).into_iter().zip(&shallow) {
                id += 1;
                let line = exchange(id, &frame);
                drop(frame);
                let refusal = line.contains("InsufficientStack")
                    || line.contains("the backend provides for one operation");
                assert_eq!(refusal, refused, "{line}");
                if !refused {
                    let response = serde_json::from_str::<Value>(&line).unwrap();
                    assert_eq!(&response["error"]["code"], code, "{line}");
                    assert_eq!(&response["result"], result, "{line}");
                }
            }
        }
        let line = exchange(0, r#""method":"missing""#);
        assert_eq!(
            serde_json::from_str::<Value>(&line).unwrap()["error"]["code"],
            -32601
        );
        client.shutdown(Shutdown::Write).unwrap();
        done.recv_timeout(Duration::from_secs(60)).unwrap().unwrap();
    }

    /// A definition with a builtin `List` of integers and a constructor `wrap` of a list, and no
    /// rule.
    const LIST_DEFINITION: &str = r#"[]
    module MAIN
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        hooked-sort SortList{}
            [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
        sort SortState{} []
        hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
        hooked-symbol listItem{}(SortInt{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
        hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
            [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
        symbol wrap{}(SortList{}) : SortState{} [constructor{}(), functional{}()]
    endmodule []"#;

    /// An `execute` and a `simplify` whose state holds a list one entry longer than the deepest
    /// pattern the backend provides a stack for, written as a right-nested `listConcat` chain,
    /// are answered on an 8 MiB thread with the state, every entry kept: the server sizes the
    /// operation for the state with its builtin collections associated and reads that form.
    /// Sized for the nested chain, each was refused for want of stack on any thread.
    #[test]
    #[ignore = "36 s and 2.6 GB of resident memory in the dev profile; the facade's execute at this \
                depth runs by default in tests/all/stack_cases.rs, and the association of every RPC \
                method's request is the same call"]
    fn a_state_holding_a_list_longer_than_the_backend_depth_is_answered() {
        thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(|| {
                let entries = nesting::max_depth() + 1;
                let item = |value: usize| {
                    format!(
                        r#"{{"tag":"App","name":"listItem","sorts":[],"args":[{{"tag":"DV","sort":{{"tag":"SortApp","name":"SortInt","args":[]}},"value":"{value}"}}]}}"#
                    )
                };
                let mut state = String::from(
                    r#"{"format":"KORE","version":1,"term":{"tag":"App","name":"wrap","sorts":[],"args":["#,
                );
                for value in 0..entries - 1 {
                    state.push_str(r#"{"tag":"App","name":"listConcat","sorts":[],"args":["#);
                    state.push_str(&item(value));
                    state.push(',');
                }
                state.push_str(&item(entries - 1));
                state.push_str(&"]}".repeat(entries - 1));
                state.push_str("]}}");
                let mut service = RpcService::new(BackendSession::new(
                    parse_definition(LIST_DEFINITION).unwrap(),
                    "MAIN",
                ));
                for (id, method, extra) in [(1, "execute", r#","max-depth":0"#), (2, "simplify", "")] {
                    let response = service
                        .handle_line(&format!(
                            r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{{"state":{state}{extra}}}}}"#
                        ))
                        .unwrap();
                    assert!(
                        response.contains(r#""result""#),
                        "{method}: {}",
                        &response[..response.len().min(2000)]
                    );
                    assert_eq!(
                        response.matches(r#""listItem""#).count(),
                        entries,
                        "{method}"
                    );
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A fault inside a collection's spine locates the pattern it names in the state as
    /// received: the server reads an associated copy of the state, in which the ill-sorted
    /// `listConcat` application is one fold of an associative application and has no
    /// arguments of its own to locate.
    #[test]
    fn a_fault_inside_a_spine_is_located_in_the_state_as_received() {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(LIST_DEFINITION).unwrap(),
            "MAIN",
        ));
        let item = |value: u8| format!(r#"listItem{{}}(\dv{{SortInt{{}}}}("{value}"))"#);
        let misplaced = format!("wrap{{}}({})", item(2));
        let state = parse_pattern(&format!(
            "wrap{{}}(listConcat{{}}({}, listConcat{{}}({}, {misplaced})))",
            item(0),
            item(1)
        ))
        .unwrap();
        for (id, method) in [(1, "execute"), (2, "simplify")] {
            let response = request(
                &mut service,
                id,
                method,
                json!({ "state": encode_kore(&state).unwrap() }),
            );
            assert_eq!(
                response["error"],
                json!({
                    "code": 2,
                    "message": "Could not verify pattern",
                    "data": [{
                        "term": encode_kore(&parse_pattern(&misplaced).unwrap()).unwrap(),
                        "error": "Incorrect sort: expected SortList{} but got SortState{}",
                    }],
                }),
                "{method}"
            );
        }
    }

    /// A response that carries deep KORE as JSON values is written and dropped on a 1 MiB
    /// thread: an implication whose antecedent constrains `next` by 30,001 negations of `\top`,
    /// which is `\bottom`, is vacuously valid and echoes the antecedent as written. The values'
    /// own recursive serialization and destruction overflow that thread optimized or not: in
    /// the `dev` profile (opt-level 1) serialization alone overflows it from about 8,500 levels
    /// and destruction alone from under 6,000, and unoptimized each from under 2,000.
    #[test]
    fn deep_responses_are_written_without_recursion() {
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                let mut service = service();
                let levels = 30_001;
                let sort = r#"{"tag":"SortApp","name":"SortState","args":[]}"#;
                let next = r#"{"tag":"App","name":"next","sorts":[],"args":[]}"#;
                let negations = format!(
                    "{}{{\"tag\":\"Top\",\"sort\":{sort}}}{}",
                    format!(r#"{{"tag":"Not","sort":{sort},"arg":"#).repeat(levels),
                    "}".repeat(levels)
                );
                let antecedent = format!(
                    r#"{{"format":"KORE","version":1,"term":{{"tag":"And","sort":{sort},"patterns":[{next},{negations}]}}}}"#
                );
                let consequent = format!(r#"{{"format":"KORE","version":1,"term":{next}}}"#);
                let response = service
                    .handle_line(&format!(
                        r#"{{"jsonrpc":"2.0","id":1,"method":"implies","params":{{"antecedent":{antecedent},"consequent":{consequent}}}}}"#
                    ))
                    .unwrap();
                assert!(response.contains(r#""status":"valid""#), "{}", &response[..200]);
                assert_eq!(response.matches(r#""tag":"Not""#).count(), levels);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Responses are written as `serde_json` writes the same values.
    #[test]
    fn responses_are_written_as_serde_json_writes_them() {
        let value = json!({
            "b": [1, -2.5, "x\"\n\u{1}", null, true, [], {}],
            "a": { "nested": [{ "k": "v" }, [[[]]]] },
            "\u{e9}": false,
        });
        let response = RpcValue::object([
            ("plain", RpcValue::Plain(value.clone())),
            ("raw", RpcValue::Raw(r#"{"z":1,"a":2}"#.into())),
            (
                "list",
                RpcValue::Array(vec![RpcValue::Plain(value.clone())]),
            ),
        ]);
        let text = response.to_json_string();
        response.release();
        let plain = serde_json::to_string(&value).unwrap();
        assert_eq!(
            text,
            format!(r#"{{"list":[{plain}],"plain":{plain},"raw":{{"z":1,"a":2}}}}"#)
        );
    }

    #[test]
    fn kore_encoder_accepts_deep_patterns_without_serde_recursion_limits() {
        let mut pattern = KorePattern::Application {
            symbol: Symbol {
                name: "value".into(),
                sort_parameters: vec![],
            },
            arguments: vec![],
        };
        for _ in 0..160 {
            pattern = KorePattern::Application {
                symbol: Symbol {
                    name: "wrap".into(),
                    sort_parameters: vec![],
                },
                arguments: vec![pattern],
            };
        }

        assert!(encode_kore(&pattern).is_ok());
    }

    #[test]
    fn execute_accepts_a_deep_state_payload() {
        std::thread::Builder::new()
            .stack_size(CONNECTION_STACK_SIZE)
            .spawn(|| {
                let definition = parse_definition(
                    r#"[]
                    module TEST
                      sort SortK{} []
                      symbol value{}() : SortK{} [constructor{}()]
                      symbol wrap{}(SortK{}) : SortK{} [constructor{}()]
                    endmodule []"#,
                )
                .unwrap();
                let mut service = RpcService::new(BackendSession::new(definition, "TEST"));
                let depth = 2_000;
                let prefix = r#"{"tag":"App","name":"wrap","sorts":[],"args":["#;
                let suffix = "]}";
                let term = format!(
                    "{}{}{}",
                    prefix.repeat(depth),
                    r#"{"tag":"App","name":"value","sorts":[],"args":[]}"#,
                    suffix.repeat(depth)
                );
                let request = format!(
                    r#"{{"jsonrpc":"2.0","id":1,"method":"execute","params":{{"state":{{"format":"KORE","version":1,"term":{term}}},"max-depth":0}}}}"#
                );

                let response = service
                    .handle_line(&request)
                    .expect("execute requests receive a response");
                // The response is read with serde's recursion limit on: its deep state is kept
                // as raw text and decoded by the iterative KORE JSON codec.
                #[derive(Deserialize)]
                struct Response {
                    result: Option<Executed>,
                    error: Option<Box<RawValue>>,
                }
                #[derive(Deserialize)]
                struct Executed {
                    depth: u64,
                    state: State,
                }
                #[derive(Deserialize)]
                struct State {
                    term: Box<RawValue>,
                }
                let response = serde_json::from_str::<Response>(&response).unwrap();
                assert!(response.error.is_none(), "{:?}", response.error);
                let result = response.result.expect("execute answers with a result");
                assert_eq!(result.depth, 0);
                let state = kore_json::from_str(result.state.term.get()).unwrap();
                let written = kore_json::from_str(&format!(
                    r#"{{"format":"KORE","version":1,"term":{term}}}"#
                ))
                .unwrap();
                assert!(state == written, "the stuck state is the request's");
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn notifications_and_notification_only_batches_have_no_response() {
        let mut service = service();
        assert_eq!(
            service.handle_line(r#"{"jsonrpc":"2.0","method":"cancel"}"#),
            None
        );
        assert_eq!(
            service.handle_line(r#"[{"jsonrpc":"2.0","method":"cancel"}]"#),
            None
        );
    }

    #[test]
    fn mixed_batches_answer_requests_in_order_and_skip_notifications() {
        let mut service = service();
        let batch = json!([
            { "jsonrpc": "2.0", "id": "first", "method": "missing" },
            { "jsonrpc": "2.0", "method": "missing-notification" },
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "get-model",
                "params": { "state": trivial_model_state() },
            },
        ]);
        let response: Value = serde_json::from_str(
            &service
                .handle_line(&batch.to_string())
                .expect("the requests in a mixed batch need responses"),
        )
        .unwrap();
        let responses = response
            .as_array()
            .expect("batch response must be an array");

        assert_eq!(responses.len(), 2);
        assert_eq!(responses[0]["id"], "first");
        assert_eq!(responses[0]["error"]["code"], -32601);
        assert_eq!(responses[1]["id"], 2);
        assert_eq!(responses[1]["result"]["satisfiable"], "Sat");
    }

    #[test]
    fn cancel_in_batch_fixture_answers_32601() {
        let mut service = service();
        let request =
            include_str!("../tests/fixtures/reference/rpc/cancel-in-batch/cancel-request.json");
        let response: Value = serde_json::from_str(&service.handle_line(request).unwrap()).unwrap();
        let expected: Value = serde_json::from_str(include_str!(
            "../tests/fixtures/reference/rpc/cancel-in-batch/cancel-response.json"
        ))
        .unwrap();

        assert_eq!(response, expected);
    }

    #[test]
    fn adds_modules_statefully_and_returns_the_canonical_id() {
        let mut service = service();
        let module = "module EXTRA import TEST [] endmodule []";
        let request = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "add-module",
            "params": { "module": module, "name-as-id": true }
        });
        let response: Value =
            serde_json::from_str(&service.handle_line(&request.to_string()).unwrap()).unwrap();
        let id = response["result"]["module"].as_str().unwrap();
        assert!(id.starts_with('m'));
        assert_eq!(id.len(), 65);

        let definition = service.backend.select_definition(Some("EXTRA")).unwrap();
        assert_eq!(definition.main_module().as_ref(), id);
    }

    #[test]
    fn add_module_locates_written_unlicensed_injection() {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(
                r#"[] module TEST
            sort SortA{} []
            sort SortB{} []
            symbol a{}() : SortA{} [constructor{}(), total{}()]
            symbol b{}() : SortB{} [constructor{}(), total{}()]
            symbol inj{From, To}(From) : To [sortInjection{}()]
        endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ));
        let response = request(
            &mut service,
            1,
            "add-module",
            json!({
            "module": r#"module BAD-AXIOM
                import TEST []
                axiom{} \rewrites{SortB{}}(
                    \and{SortB{}}(inj{SortA{}, SortB{}}(X:SortA{}), \top{SortB{}}()),
                    b{}()
                ) [label{}("dead-matched")]
                axiom{} \rewrites{SortB{}}(
                    \and{SortB{}}(b{}(), \top{SortB{}}()), b{}()
                ) [label{}("benign")]
                axiom{} \rewrites{SortB{}}(
                    \and{SortB{}}(b{}(), \top{SortB{}}()),
                    inj{SortA{}, SortB{}}(a{}())
                ) [label{}("written-rewrite")]
            endmodule []"#,
            }),
        );
        assert_eq!(
            response["error"],
            json!({
                "code": 8,
                "message": "Invalid module",
                "data": {
                    "error": "Unlicensed injection from SortA{} to SortB{} in axiom written-rewrite",
                    "term": {
                        "format": "KORE",
                        "version": 1,
                        "term": {
                            "tag": "App",
                            "name": "inj",
                            "sorts": [
                                {"tag": "SortApp", "name": "SortA", "args": []},
                                {"tag": "SortApp", "name": "SortB", "args": []}
                            ],
                            "args": [{"tag": "App", "name": "a", "sorts": [], "args": []}]
                        }
                    }
                },
            }),
            "{response:#}",
        );
    }

    /// An added module whose axiom conjoins a connective over terms to a term is refused with
    /// that axiom named, and the error detail's term is that axiom, not the module's first
    /// sentence.
    #[test]
    fn add_module_locates_a_refused_predicate_reading() {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(
                r#"[] module TEST
            sort SortB{} []
            symbol b{}() : SortB{} [constructor{}(), total{}()]
            symbol c{}() : SortB{} [constructor{}(), total{}()]
        endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ));
        let response = request(
            &mut service,
            1,
            "add-module",
            json!({
            "module": r#"module BAD-AXIOM
                import TEST []
                axiom{} \rewrites{SortB{}}(
                    \and{SortB{}}(b{}(), \top{SortB{}}()), c{}()
                ) [label{}("benign")]
                axiom{} \rewrites{SortB{}}(
                    \and{SortB{}}(c{}(), \top{SortB{}}()),
                    \and{SortB{}}(\and{SortB{}}(b{}(), \not{SortB{}}(c{}())), \top{SortB{}}())
                ) [label{}("conjoined-negation")]
            endmodule []"#,
            }),
        );
        let error = &response["error"];
        assert_eq!(error["code"], 8, "{response:#}");
        let message = error["data"]["error"].as_str().unwrap_or_default();
        assert!(
            message.contains("axiom conjoined-negation") && message.contains("\\not"),
            "{response:#}"
        );
        let term = &error["data"]["term"]["term"];
        assert_eq!(term["tag"], "Rewrites", "{response:#}");
        assert_eq!(term["dest"]["tag"], "And", "{response:#}");
    }

    /// A `simplify` state that states no term but has a term in a predicate position is a
    /// connective over terms, a set of values, not a predicate: `\not(true)` and
    /// `\implies(true, false)` over Bool are `{false}`, and `\not(X ∧ X = true)` is `{false}` where
    /// `X` is `true`. Each is refused, not answered with its terms read as `t = true` (`\bottom`,
    /// `\bottom` and `\not(X)`).
    #[test]
    fn simplify_refuses_a_term_below_a_connective_with_no_term() {
        let mut service = simplify_validation_service();
        for (id, pattern) in [
            r#"\not{SortBool{}}(\dv{SortBool{}}("true"))"#,
            r#"\implies{SortBool{}}(\dv{SortBool{}}("true"), \dv{SortBool{}}("false"))"#,
            r#"\not{SortBool{}}(\and{SortBool{}}(X:SortBool{}, \equals{SortBool{}, SortBool{}}(X:SortBool{}, \dv{SortBool{}}("true"))))"#,
        ]
        .into_iter()
        .enumerate()
        {
            let state = encode_kore(&parse_pattern(pattern).unwrap()).unwrap();
            let response = request(
                &mut service,
                id as u64 + 1,
                "simplify",
                json!({ "state": state }),
            );
            let error = &response["error"];
            assert_eq!(error["code"], 2, "{pattern}: {response:#}");
            assert!(
                error["data"][0]["error"]
                    .as_str()
                    .is_some_and(|message| message.contains("states no term")),
                "{pattern}: {response:#}"
            );
        }
    }

    /// A `simplify` response to a predicate prints a Boolean term `t` it keeps as a predicate as
    /// `true = t`, so the response, sent back, is read as the same predicate and simplifies to
    /// itself; a bare `\not(X)` would be the set `Bool ∖ {X}`, which is refused.
    #[test]
    fn a_simplified_predicate_reads_back_as_the_same_predicate() {
        let mut service = simplify_validation_service();
        let pattern = r#"\not{SortBool{}}(\equals{SortBool{}, SortBool{}}(X:SortBool{}, \dv{SortBool{}}("true")))"#;
        let first = request(
            &mut service,
            1,
            "simplify",
            json!({ "state": encode_kore(&parse_pattern(pattern).unwrap()).unwrap() }),
        );
        let state = first["result"]["state"].clone();
        assert!(state.is_object(), "{first:#}");
        let second = request(&mut service, 2, "simplify", json!({ "state": state }));
        assert_eq!(second["result"]["state"], state, "{second:#}");
    }

    #[test]
    fn add_module_does_not_locate_imported_unlicensed_injection() {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(
                r#"[] module TEST
                    sort SortA{} []
                    sort SortB{} []
                    symbol a{}() : SortA{} [constructor{}(), total{}()]
                    symbol b{}() : SortB{} [constructor{}(), total{}()]
                    symbol inj{From, To}(From) : To [sortInjection{}()]
                endmodule []
                module BAD-BASE
                    import TEST []
                    axiom{} \rewrites{SortB{}}(
                        \and{SortB{}}(b{}(), \top{SortB{}}()),
                        inj{SortA{},SortB{}}(a{}())
                    ) [label{}("imported-written")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ));
        let response = request(
            &mut service,
            1,
            "add-module",
            json!({
                "module": r#"module EXTRA
                    import BAD-BASE []
                    axiom{} \rewrites{SortB{}}(
                        \and{SortB{}}(inj{SortA{},SortB{}}(X:SortA{}), \top{SortB{}}()),
                        b{}()
                    ) [label{}("dead-matched")]
                endmodule []"#,
            }),
        );
        assert_eq!(
            response["error"],
            json!({
                "code": 8,
                "message": "Invalid module",
                "data": {
                    "error": "Unlicensed injection from SortA{} to SortB{} in axiom imported-written",
                },
            }),
            "{response:#}",
        );
    }

    /// An added module arrives as KORE text inside the request's JSON, so the string literal
    /// grammar holds of it (`kore-syntax.md`:17-29): a literal that writes U+00E9 as itself makes
    /// it no KORE text, refused as an invalid module naming the entry, the sentence and the
    /// character. The contrast is the same module with the code point written as an escape, which
    /// is added. The two differ in that literal alone, so the refusal is the literal's.
    #[test]
    fn add_module_refuses_a_raw_non_ascii_literal_and_adds_its_escape() {
        let module = |label: &str| {
            format!(
                r#"module RAW-LABEL
                    import TEST []
                    axiom{{}} \rewrites{{SortState{{}}}}(
                        \and{{SortState{{}}}}(state{{}}(), \top{{SortState{{}}}}()),
                        \and{{SortState{{}}}}(next{{}}(), \top{{SortState{{}}}}())
                    ) [label{{}}("{label}")]
                endmodule []"#
            )
        };
        let mut service = service();

        let raw = request(
            &mut service,
            0,
            "add-module",
            json!({ "module": module(&format!("caf{}", '\u{e9}')) }),
        );
        assert_eq!(raw["error"]["code"], 8, "{raw:#}");
        assert_eq!(raw["error"]["message"], "Invalid module", "{raw:#}");
        let error = raw["error"]["data"]["error"]
            .as_str()
            .unwrap_or_else(|| panic!("the refusal names its cause: {raw:#}"));
        assert!(
            error.starts_with("invalid KORE (kk:t492-raw-non-ascii-literal): module 'm"),
            "{error}"
        );
        for part in [
            ", sentence 1: ",
            "U+00E9",
            "(kore-syntax.md:17-29, String literals)",
        ] {
            assert!(error.contains(part), "{error:?} does not contain {part:?}");
        }

        let escaped = request(
            &mut service,
            1,
            "add-module",
            json!({ "module": module(r"caf\xe9") }),
        );
        assert!(escaped["result"]["module"].is_string(), "{escaped:#}");
    }

    #[test]
    fn add_module_reports_invalid_and_duplicate_modules_with_their_error_codes() {
        let mut service = service();

        let malformed = request(
            &mut service,
            0,
            "add-module",
            json!({ "module": "module EXTRA" }),
        );
        assert_eq!(malformed["error"]["code"], 8, "{malformed:#}");
        assert_eq!(malformed["error"]["message"], "Invalid module");
        assert!(
            malformed["error"]["data"]["error"]
                .as_str()
                .is_some_and(|error| !error.is_empty()),
            "{malformed:#}"
        );

        let unknown_import = request(
            &mut service,
            1,
            "add-module",
            json!({ "module": "module EXTRA import MISSING [] endmodule []" }),
        );
        // The extended text imports a module it does not define, so it is invalid (an import
        // names an earlier module): the protocol's code, message and error stand, and the detail
        // carries the condition's entry and citation beside them.
        assert_eq!(
            unknown_import["error"],
            json!({
                "code": 8,
                "message": "Invalid module",
                "data": {
                    "error": "Module MISSING not found.",
                    "validity": {
                        "entry": "kk:t415-import-order",
                        "citation": "kore-syntax.md Validity, definition 6a",
                    },
                },
            })
        );

        let first = "module EXTRA import TEST [] endmodule []";
        assert!(
            request(
                &mut service,
                2,
                "add-module",
                json!({ "module": first, "name-as-id": true }),
            )["result"]["module"]
                .is_string()
        );
        let replacement = r#"module EXTRA
            import TEST []
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(state{}(), \top{SortState{}}()),
                \and{SortState{}}(next{}(), \top{SortState{}}())
            ) []
        endmodule []"#;
        let duplicate = request(
            &mut service,
            3,
            "add-module",
            json!({ "module": replacement, "name-as-id": true }),
        );
        assert_eq!(
            duplicate["error"],
            json!({
                "code": 9,
                "message": "Duplicate module name",
                "data": "EXTRA",
            })
        );

        let new_sort = request(
            &mut service,
            4,
            "add-module",
            json!({
                "module": "module NEW-SORT sort SortNew{} [] endmodule []",
            }),
        );
        assert_eq!(
            new_sort["error"],
            json!({
                "code": 8,
                "message": "Invalid module",
                "data": { "error": "Module introduces new sorts: SortNew" },
            })
        );

        let new_symbol = request(
            &mut service,
            5,
            "add-module",
            json!({
                "module": "module NEW-SYMBOL symbol fresh{}() : SortState{} [] endmodule []",
            }),
        );
        assert_eq!(
            new_symbol["error"],
            json!({
                "code": 8,
                "message": "Invalid module",
                "data": { "error": "Module introduces new symbols: fresh" },
            })
        );

        let unknown_symbol = request(
            &mut service,
            6,
            "add-module",
            json!({
                "module": r#"module BAD-AXIOM
                    axiom{} missing{}() []
                endmodule []"#,
            }),
        );
        assert_eq!(unknown_symbol["error"]["code"], 8, "{unknown_symbol:#}");
        assert_eq!(unknown_symbol["error"]["message"], "Invalid module");
        assert!(
            unknown_symbol["error"]["data"].get("context").is_none(),
            "{unknown_symbol:#}"
        );
        assert_eq!(
            unknown_symbol["error"]["data"]["error"], "Unknown symbol 'missing'",
            "{unknown_symbol:#}"
        );
        assert!(
            unknown_symbol["error"]["data"]["term"].is_object(),
            "{unknown_symbol:#}"
        );
        // The axiom applies a symbol no module in its scope declares: invalid, the use of an
        // undeclared head.
        assert_eq!(
            unknown_symbol["error"]["data"]["validity"],
            json!({
                "entry": "kk:t417-undeclared-use",
                "citation": "kore-syntax.md Validity, pattern 3",
            }),
            "{unknown_symbol:#}"
        );

        // Contrast: a valid text whose load fails. A rewrite rule whose right side holds a set
        // variable its left side does not bind is valid KORE, and the load refuses it (a step
        // would put a free set variable in the state); the detail is the load's error alone.
        let unbound_set_variable = request(
            &mut service,
            7,
            "add-module",
            json!({
                "module": r#"module UNBOUND-SET-VARIABLE
                    import TEST []
                    axiom{} \rewrites{SortState{}}(
                        \and{SortState{}}(next{}(), \top{SortState{}}()),
                        @Y:SortState{}
                    ) [label{}("unbound-set-variable")]
                endmodule []"#,
            }),
        );
        assert_eq!(
            unbound_set_variable["error"]["code"], 8,
            "{unbound_set_variable:#}"
        );
        assert_eq!(
            unbound_set_variable["error"]["message"], "Invalid module",
            "{unbound_set_variable:#}"
        );
        assert_eq!(
            unbound_set_variable["error"]["data"]["error"],
            "Invalid pattern: the rewrite rule unbound-set-variable holds the set variable `@Y`, \
             which its left-hand side does not bind; a step would put it in the state free, where \
             it may denote several elements or none, while the backend reads each term as \
             denoting at most one element; use an element variable",
            "{unbound_set_variable:#}"
        );
        // The detail is the load's error located at its rule, and nothing beside it.
        assert_eq!(
            unbound_set_variable["error"]["data"]
                .as_object()
                .map(|data| data.keys().map(String::as_str).collect::<Vec<_>>()),
            Some(vec!["error", "term"]),
            "{unbound_set_variable:#}"
        );
        assert_eq!(
            unbound_set_variable["error"]["data"]["term"]["term"]["tag"], "Rewrites",
            "{unbound_set_variable:#}"
        );
    }

    #[test]
    fn non_smt_simplification_failures_use_the_aborted_taxonomy() {
        let sort = BackendSort::simple("SortState");
        let fault = simplify_fault(
            SimplificationError::IterationLimit {
                limit: 0,
                term: Term::raw_domain_value(sort, "value"),
            },
            &sort,
        )
        .into_response(json!(1).into())
        .into_value();

        assert_eq!(fault["error"]["code"], 6, "{fault:#}");
        assert_eq!(fault["error"]["message"], "Aborted", "{fault:#}");
        assert!(
            fault["error"]["data"]
                .as_str()
                .is_some_and(|error| error.contains("simplification reached its limit of")),
            "{fault:#}"
        );
    }

    #[test]
    fn fault_responses_preserve_ids_of_every_scalar_type() {
        for id in [json!("request-id"), json!(0), Value::Null] {
            let mut invalid_params_service = service();
            let invalid_params = request_with_id(
                &mut invalid_params_service,
                id.clone(),
                "simplify",
                json!({}),
            );

            let mut pattern_service = service();
            let invalid_application = encode_kore(
                &parse_pattern("state{}(next{}())").expect("invalid arity remains valid syntax"),
            )
            .unwrap();
            let pattern = request_with_id(
                &mut pattern_service,
                id.clone(),
                "execute",
                json!({ "state": invalid_application }),
            );

            let mut missing_module_service = service();
            let state = encode_kore(&parse_pattern("state{}()").unwrap()).unwrap();
            let module = request_with_id(
                &mut missing_module_service,
                id.clone(),
                "execute",
                json!({ "state": state, "module": "MISSING" }),
            );

            let mut implication_service = implication_service();
            let antecedent = encode_kore(&parse_pattern("X:S1{}").unwrap()).unwrap();
            let consequent =
                encode_kore(&parse_pattern(r#"\exists{SortK{}}(Y:SortK{}, Y:SortK{})"#).unwrap())
                    .unwrap();
            let implication = request_with_id(
                &mut implication_service,
                id.clone(),
                "implies",
                json!({ "antecedent": antecedent, "consequent": consequent }),
            );

            let mut invalid_module_service = service();
            let invalid_module = request_with_id(
                &mut invalid_module_service,
                id.clone(),
                "add-module",
                json!({ "module": "module EXTRA import MISSING [] endmodule []" }),
            );

            for (name, response, code) in [
                ("invalid params", invalid_params, -32602),
                ("pattern", pattern, 2),
                ("missing module", module, 3),
                ("implication", implication, 4),
                ("invalid module", invalid_module, 8),
            ] {
                assert_eq!(response["id"], id, "{name}");
                assert_eq!(response["error"]["code"], code, "{name}, id {id}");
            }
        }
    }

    #[test]
    fn missing_module_faults_cover_every_definition_consumer() {
        let state = encode_kore(&parse_pattern("state{}()").unwrap()).unwrap();
        let cases = [
            (
                "execute",
                json!({ "state": state.clone(), "module": "MISSING" }),
            ),
            (
                "simplify",
                json!({ "state": state.clone(), "module": "MISSING" }),
            ),
            (
                "implies",
                json!({
                    "antecedent": state.clone(),
                    "consequent": state.clone(),
                    "module": "MISSING",
                }),
            ),
            ("get-model", json!({ "state": state, "module": "MISSING" })),
        ];

        for (method, params) in cases {
            let mut service = service();
            let response = request(&mut service, 1, method, params);
            assert_eq!(
                response["error"],
                json!({
                    "code": 3,
                    "message": "Could not find module",
                    "data": "MISSING",
                }),
                "{method}"
            );
        }
    }

    #[test]
    fn executes_zero_steps_using_the_kore_json_envelope() {
        let mut service = service();
        let state = encode_kore(&KorePattern::Application {
            symbol: Symbol {
                name: "state".into(),
                sort_parameters: vec![],
            },
            arguments: vec![],
        })
        .unwrap();
        let request = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "execute",
            "params": { "state": state, "max-depth": 0 }
        });
        let response: Value =
            serde_json::from_str(&service.handle_line(&request.to_string()).unwrap()).unwrap();
        assert_eq!(response["result"]["reason"], "depth-bound");
        assert_eq!(response["result"]["depth"], 0);
        assert_eq!(response["result"]["state"]["term"]["format"], "KORE");
    }

    /// A service whose rule `a => b` states two priorities, 40 and 60, beside `a => c` at
    /// `second`: whether a steps to b alone, to c alone or to both depends on which number ranks
    /// the first rule (the parameter rule-with-two-priorities).
    fn two_priorities_service(second: &str) -> RpcService {
        let text = format!(
            r#"[]
            module TEST
              sort SortS{{}} []
              symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
              symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
              symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
              axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(\top{{SortS{{}}}}(), a{{}}()), \and{{SortS{{}}}}(\top{{SortS{{}}}}(), b{{}}())) [priority{{}}("40"), priority{{}}("60"), UNIQUE'Unds'ID{{}}("to-b")]
              axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(\top{{SortS{{}}}}(), a{{}}()), \and{{SortS{{}}}}(\top{{SortS{{}}}}(), c{{}}())) [priority{{}}("{second}"), UNIQUE'Unds'ID{{}}("to-c")]
            endmodule []"#
        );
        RpcService::new(BackendSession::new(
            parse_definition(&text).unwrap(),
            "TEST",
        ))
    }

    /// The server's strict reading mode is a floor: a request that names `default` still stops
    /// at the step depending on the parameter, taking no reading; a default server answers a `default` request with the
    /// step the reading gives and lists the reading, beside the count of the end `b` the step
    /// wrote (T400-END), a constructor written `functional{}()`: the pair `one-value` and
    /// `functional-axiom` (ruling a8, 2026-12-02, the pair from the symbol).
    #[test]
    fn a_strict_server_answers_open_whatever_reading_mode_a_request_names() {
        let state = encode_kore(&parse_pattern("a{}()").unwrap()).unwrap();
        let params = json!({ "state": state, "max-depth": 1, "reading-mode": "default" });
        let mut strict =
            two_priorities_service("50").with_reading_mode(k_rust::backend::ReadingModeArg::Strict);
        let response = request(&mut strict, 1, "execute", params.clone());
        assert_eq!(response["result"]["reason"], "aborted", "{response:#}");
        assert_eq!(
            response["result"]["open-point"], "rule-with-two-priorities",
            "{response:#}"
        );
        assert!(response["result"].get("readings").is_none(), "{response:#}");
        let mut default = two_priorities_service("50");
        let response = request(&mut default, 1, "execute", params);
        assert_eq!(
            response["result"]["readings"],
            json!([
                { "parameter": "constructor-term-value-count", "reading": "one-value" },
                { "parameter": "functional-attribute-meaning", "reading": "functional-axiom" },
                { "parameter": "rule-with-two-priorities", "reading": "priority-smaller" }
            ]),
            "{response:#}"
        );
    }

    /// A service of machine integers of width 8 whose state `wrap(M)` steps to `done(M)`.
    fn machine_integer_service() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  sort Sort8{} []
                  sort SortS{} []
                  symbol wrap{}(SortMInt{Sort8{}}) : SortS{} [constructor{}(), functional{}()]
                  symbol done{}(SortMInt{Sort8{}}) : SortS{} [constructor{}(), functional{}()]
                  axiom{} \rewrites{SortS{}}(\and{SortS{}}(\top{SortS{}}(), wrap{}(M:SortMInt{Sort8{}})), \and{SortS{}}(\top{SortS{}}(), done{}(M:SortMInt{Sort8{}}))) [UNIQUE'Unds'ID{}("step")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    /// A request that is no run and holds a machine-integer literal its width cannot hold
    /// (`256p8`) is not refused: in default mode it takes the residue and lists the reading;
    /// in strict mode, the server's or the request's, it answers `open-point` and no state. A
    /// strict `execute` holding one answers `aborted` at open(mint-literal-out-of-range).
    #[test]
    fn requests_holding_an_out_of_range_literal_answer_by_reading_mode() {
        let wide =
            encode_kore(&parse_pattern(r#"wrap{}(\dv{SortMInt{Sort8{}}}("256p8"))"#).unwrap())
                .unwrap();
        let narrow =
            encode_kore(&parse_pattern(r#"wrap{}(\dv{SortMInt{Sort8{}}}("0p8"))"#).unwrap())
                .unwrap();
        let residue = json!([{ "parameter": "mint-literal-out-of-range", "reading": "residue" }]);
        let mut service = machine_integer_service();
        let simplified = request(&mut service, 1, "simplify", json!({ "state": wide }));
        assert_eq!(simplified["result"]["readings"], residue, "{simplified:#}");
        assert!(
            simplified["result"].get("state").is_some(),
            "{simplified:#}"
        );
        let implied = request(
            &mut service,
            2,
            "implies",
            json!({ "antecedent": wide, "consequent": narrow }),
        );
        assert_eq!(implied["result"]["readings"], residue, "{implied:#}");
        assert_eq!(implied["result"]["status"], "valid", "{implied:#}");
        for (method, params) in [
            (
                "simplify",
                json!({ "state": wide, "reading-mode": "strict" }),
            ),
            (
                "implies",
                json!({ "antecedent": wide, "consequent": narrow, "reading-mode": "strict" }),
            ),
        ] {
            let response = request(&mut service, 3, method, params);
            assert_eq!(
                response["result"],
                json!({ "open-point": "mint-literal-out-of-range" }),
                "{method}: {response:#}"
            );
        }
        let mut strict =
            machine_integer_service().with_reading_mode(k_rust::backend::ReadingModeArg::Strict);
        let response = request(&mut strict, 4, "simplify", json!({ "state": wide }));
        assert_eq!(
            response["result"],
            json!({ "open-point": "mint-literal-out-of-range" }),
            "{response:#}"
        );
        let executed = request(
            &mut strict,
            5,
            "execute",
            json!({ "state": wide, "max-depth": 1 }),
        );
        assert_eq!(executed["result"]["reason"], "aborted", "{executed:#}");
        assert_eq!(
            executed["result"]["open-point"], "mint-literal-out-of-range",
            "{executed:#}"
        );
        // A request holding no such literal is answered as before, with no `readings`.
        let plain = request(&mut strict, 6, "simplify", json!({ "state": narrow }));
        assert!(plain["result"].get("readings").is_none(), "{plain:#}");
        assert!(plain["result"].get("state").is_some(), "{plain:#}");
    }

    /// A default run whose step writes `Float2Int` of a NaN at a symbol declared `total` takes
    /// krust's own pick `unspecified` at float-to-int-non-finite, whose choice gives `rest`: the
    /// answer lists it under `readings` and, beside them, under `picks` as `{row, pick}`. The
    /// same step's counts take decided readings, which are under `readings` and not under
    /// `picks`: where occurrences overlap (`"aa"` in `"aaa"`) string-count-overlapping-occurrences'
    /// default `left-to-right`, and at the empty needle the defaults of count-empty-needle
    /// (`description`) and search-at-length (`occurs-at-length`). A run that takes a decided
    /// reading only (rule-with-two-priorities' `priority-smaller`) lists no `picks`. Moved: the
    /// pick was kk:t712's former row's `no-value` at `chrChar(55296)`, then that row's default
    /// and no pick (cause: KCore's rel51), then replaceat-empty-off-range's `letter` at
    /// `replaceAtBytes(abcd, 5, "")`, now no pick, the row decided `description` (cause: KCore's
    /// rel44a), and then string-count-overlapping-occurrences' `left-to-right`, now that row's
    /// default and no pick (cause: KCore's rel64). The first two picks gave no value, so the step
    /// also took rule-blocks-with-undefined-result's decided `applied-blocks`; `unspecified` at a
    /// `total` symbol leaves a defined application, so no step here takes it.
    #[test]
    fn an_answer_lists_krusts_picks_beside_its_readings() {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
                  sort SortS{} []
                  hooked-symbol countAllOccurrences{}(SortString{}, SortString{}) : SortInt{} [function{}(), total{}(), hook{}("STRING.countAllOccurrences")]
                  hooked-symbol totalFloat2Int{}(SortFloat{}) : SortInt{} [function{}(), total{}(), hook{}("FLOAT.float2int")]
                  symbol go{}(SortString{}) : SortS{} [constructor{}(), functional{}()]
                  symbol done{}(SortInt{}, SortInt{}, SortInt{}) : SortS{} [constructor{}(), functional{}()]
                  axiom{} \rewrites{SortS{}}(\and{SortS{}}(\top{SortS{}}(), go{}(S:SortString{})), \and{SortS{}}(\top{SortS{}}(), done{}(countAllOccurrences{}(S:SortString{}, \dv{SortString{}}("aa")), countAllOccurrences{}(S:SortString{}, \dv{SortString{}}("")), totalFloat2Int{}(\dv{SortFloat{}}("NaN"))))) [UNIQUE'Unds'ID{}("step")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ));
        let state =
            encode_kore(&parse_pattern(r#"go{}(\dv{SortString{}}("aaa"))"#).unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );
        // The end `done(..)` the step wrote records its count (T400-END), `done` a constructor
        // written `functional{}()`: the pair, decided readings, so no pick (ruling a8,
        // 2026-12-02, the pair from the symbol).
        assert_eq!(
            response["result"]["readings"],
            json!([
                { "parameter": "constructor-term-value-count", "reading": "one-value" },
                { "parameter": "count-empty-needle", "reading": "description" },
                { "parameter": "float-to-int-non-finite", "reading": "unspecified" },
                { "parameter": "functional-attribute-meaning", "reading": "functional-axiom" },
                { "parameter": "search-at-length", "reading": "occurs-at-length" },
                { "parameter": "string-count-overlapping-occurrences", "reading": "left-to-right" }
            ]),
            "{response:#}"
        );
        assert_eq!(
            response["result"]["picks"],
            json!([{ "row": "float-to-int-non-finite", "pick": "unspecified" }]),
            "{response:#}"
        );
        let state = encode_kore(&parse_pattern("a{}()").unwrap()).unwrap();
        let mut decided = two_priorities_service("50");
        let response = request(&mut decided, 1, "execute", json!({ "state": state }));
        assert!(response["result"].get("readings").is_some(), "{response:#}");
        assert!(response["result"].get("picks").is_none(), "{response:#}");
    }

    /// At a branch, each next state lists the readings its own candidate took: with `a => b` at
    /// 40 under `priority-smaller` beside `a => c` at 40, both apply.
    #[test]
    fn next_states_carry_their_own_readings() {
        let state = encode_kore(&parse_pattern("a{}()").unwrap()).unwrap();
        let mut service = two_priorities_service("40");
        let response = request(
            &mut service,
            1,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );
        assert_eq!(response["result"]["reason"], "branching", "{response:#}");
        let next_states = response["result"]["next-states"].as_array().unwrap();
        let to_b = next_states
            .iter()
            .find(|state| state["rule-id"] == "to-b")
            .unwrap_or_else(|| panic!("{response:#}"));
        assert_eq!(
            to_b["readings"],
            json!([{ "parameter": "rule-with-two-priorities", "reading": "priority-smaller" }]),
            "{response:#}"
        );
    }

    /// A service whose one rule is `a(V) => b(V)`, `V` spelled `variable` (`@X`, a set
    /// variable, or `X`, an element variable), with unique id `set-step`.
    fn set_variable_service(variable: &str) -> RpcService {
        let text = format!(
            r#"[]
            module TEST
              sort SortS{{}} []
              symbol a{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
              symbol b{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
              symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
              axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(a{{}}({variable}:SortS{{}}), \top{{SortS{{}}}}()), \and{{SortS{{}}}}(b{{}}({variable}:SortS{{}}), \top{{SortS{{}}}}())) [UNIQUE'Unds'ID{{}}("set-step")]
            endmodule []"#
        );
        RpcService::new(BackendSession::new(
            parse_definition(&text).unwrap(),
            "TEST",
        ))
    }

    /// The pattern of the KORE JSON term `term`, an answer's.
    fn answered_pattern(term: &Value) -> KorePattern {
        serde_json::from_value::<KoreJson>(term.clone())
            .unwrap_or_else(|error| panic!("{error}: {term:#}"))
            .0
    }

    /// rewrite-free-set-variable (decided, default `model-condition`): from `a(c())` through
    /// `a(@X) => b(@X)` the diagonal step to `b(c())` is in every model, and other models add
    /// cross edges the step does not name. `execute`, which stops at branches, takes the step
    /// and goes on to `b(c())`, recording the reading; the open alternative is no next state and
    /// does not make `a(c())` a branch point: the answer lists it under `open-alternatives`,
    /// standing at `a(c())`, `aborted` at the open point, so it claims no complete successor
    /// set. A strict server takes no reading and stops at `a(c())`. Contrast: through
    /// `a(X) => b(X)`, an element variable, the step is a plain step with nothing open and
    /// no model-condition recorded. The end `b(c())` the step wrote, in both, records its count
    /// (T400-END): `b` is a constructor written `functional{}()`, so the count rests on the pair
    /// `one-value` and `functional-axiom` (ruling a8, 2026-12-02, the pair from the symbol);
    /// the open alternative stands at the start, which no step wrote, and owes none
    /// (T400-BOUND).
    #[test]
    fn execute_takes_a_set_variable_step_and_lists_its_open_alternative() {
        let state = encode_kore(&parse_pattern("a{}(c{}())").unwrap()).unwrap();
        let initial = parse_pattern("a{}(c{}())").unwrap();
        let diagonal = parse_pattern("b{}(c{}())").unwrap();
        let model_condition =
            json!([{ "parameter": "rewrite-free-set-variable", "reading": "model-condition" }]);
        let end_count = json!([
            { "parameter": "constructor-term-value-count", "reading": "one-value" },
            { "parameter": "functional-attribute-meaning", "reading": "functional-axiom" }
        ]);
        let mut sets = set_variable_service("@X");
        let response = request(&mut sets, 1, "execute", json!({ "state": state }));
        let result = &response["result"];
        assert_eq!(result["reason"], "stuck", "{response:#}");
        assert_eq!(result["depth"], 1, "{response:#}");
        assert_eq!(
            answered_pattern(&result["state"]["term"]),
            diagonal,
            "{response:#}"
        );
        assert!(result.get("next-states").is_none(), "{response:#}");
        assert_eq!(
            result["readings"],
            json!([
                { "parameter": "constructor-term-value-count", "reading": "one-value" },
                { "parameter": "functional-attribute-meaning", "reading": "functional-axiom" },
                { "parameter": "rewrite-free-set-variable", "reading": "model-condition" }
            ]),
            "{response:#}"
        );
        let open = result["open-alternatives"]
            .as_array()
            .unwrap_or_else(|| panic!("{response:#}"));
        let [open] = open.as_slice() else {
            panic!("one open alternative: {response:#}");
        };
        assert_eq!(answered_pattern(&open["term"]), initial, "{response:#}");
        assert_eq!(open["reason"], "aborted", "{response:#}");
        assert_eq!(
            open["open-point"], "rewrite-free-set-variable",
            "{response:#}"
        );
        assert_eq!(open["rule-id"], "set-step", "{response:#}");
        assert_eq!(open["readings"], model_condition, "{response:#}");

        let mut strict =
            set_variable_service("@X").with_reading_mode(k_rust::backend::ReadingModeArg::Strict);
        let response = request(&mut strict, 2, "execute", json!({ "state": state }));
        let result = &response["result"];
        assert_eq!(result["reason"], "aborted", "{response:#}");
        assert_eq!(
            result["open-point"], "rewrite-free-set-variable",
            "{response:#}"
        );
        assert_eq!(
            answered_pattern(&result["state"]["term"]),
            initial,
            "{response:#}"
        );
        assert!(result.get("readings").is_none(), "{response:#}");
        assert!(result.get("open-alternatives").is_none(), "{response:#}");

        let mut elements = set_variable_service("X");
        let response = request(&mut elements, 3, "execute", json!({ "state": state }));
        let result = &response["result"];
        assert_eq!(result["reason"], "stuck", "{response:#}");
        assert_eq!(result["depth"], 1, "{response:#}");
        assert_eq!(
            answered_pattern(&result["state"]["term"]),
            diagonal,
            "{response:#}"
        );
        assert_eq!(result["readings"], end_count, "{response:#}");
        assert!(result.get("open-alternatives").is_none(), "{response:#}");
    }

    /// kk:t493 + a8 option 3: from `h(c())` through `h(X) => b(X)` with `h` a declared function,
    /// a non-free head, the match `X = c()` is one instance, so its step is a step, but other
    /// arguments with `h`'s value at `c()` may match too: the step's successor set is not shown
    /// complete, for want of `h`'s injectivity, which no sentence states. `execute`, which stops
    /// at branches, takes the step and goes on to `b(c())`; the open alternative is no next state
    /// and does not make `h(c())` a branch point: the answer lists it under `open-alternatives`,
    /// standing at `h(c())`, `aborted`, naming the rule (`rule-id`) and no `open-point`, since
    /// the missing fact is no registry parameter. Contrast: with `h` a constructor the match is
    /// the only one, and nothing is listed.
    #[test]
    fn execute_takes_an_instance_step_and_lists_its_open_alternative() {
        let service = |role: &str| {
            let text = format!(
                r#"[]
                module TEST
                  sort SortS{{}} []
                  symbol h{{}}(SortS{{}}) : SortS{{}} [{role}]
                  symbol b{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                  symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                  axiom{{}} \rewrites{{SortS{{}}}}(\and{{SortS{{}}}}(h{{}}(X:SortS{{}}), \top{{SortS{{}}}}()), \and{{SortS{{}}}}(b{{}}(X:SortS{{}}), \top{{SortS{{}}}}())) [UNIQUE'Unds'ID{{}}("instance-step")]
                endmodule []"#
            );
            RpcService::new(BackendSession::new(
                parse_definition(&text).unwrap(),
                "TEST",
            ))
        };
        let state = encode_kore(&parse_pattern("h{}(c{}())").unwrap()).unwrap();
        let initial = parse_pattern("h{}(c{}())").unwrap();
        let successor = parse_pattern("b{}(c{}())").unwrap();

        let mut function = service(r"function{}(), functional{}(), no-evaluators{}()");
        let response = request(&mut function, 1, "execute", json!({ "state": state }));
        let result = &response["result"];
        assert_eq!(result["reason"], "stuck", "{response:#}");
        assert_eq!(result["depth"], 1, "{response:#}");
        assert_eq!(
            answered_pattern(&result["state"]["term"]),
            successor,
            "{response:#}"
        );
        assert!(result.get("next-states").is_none(), "{response:#}");
        let open = result["open-alternatives"]
            .as_array()
            .unwrap_or_else(|| panic!("{response:#}"));
        let [open] = open.as_slice() else {
            panic!("one open alternative: {response:#}");
        };
        assert_eq!(answered_pattern(&open["term"]), initial, "{response:#}");
        assert_eq!(open["reason"], "aborted", "{response:#}");
        assert_eq!(open["rule-id"], "instance-step", "{response:#}");
        assert!(open.get("open-point").is_none(), "{response:#}");

        let mut constructor = service(r"constructor{}(), functional{}(), injective{}()");
        let response = request(&mut constructor, 2, "execute", json!({ "state": state }));
        let result = &response["result"];
        assert_eq!(result["reason"], "stuck", "{response:#}");
        assert_eq!(result["depth"], 1, "{response:#}");
        assert_eq!(
            answered_pattern(&result["state"]["term"]),
            successor,
            "{response:#}"
        );
        assert!(result.get("open-alternatives").is_none(), "{response:#}");
    }

    /// A set-variable candidate whose `requires` may fail: from `w(c(), N)` through
    /// `w(@X, N) => b(@X) requires 0 < N`, the diagonal candidate covers the instances with
    /// `0 < N`, and the step's remainder holds those with `N <= 0`, which no candidate covers.
    /// That remainder is the one slot the open point takes, as undecided instances
    /// (`UndecidedStep::Indeterminate`), not as withheld completeness: the step branches over
    /// it. The remainder is a next state of the `branching` answer, carrying `reason`
    /// `aborted`, `open-point` and `readings` but no `rule-id`, and nothing is listed under
    /// `open-alternatives`.
    #[test]
    fn execute_branches_at_a_set_variable_candidate_whose_requires_may_fail() {
        let mut service = RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  sort SortS{} []
                  symbol w{}(SortS{}, SortInt{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
                  symbol b{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
                  symbol c{}() : SortS{} [constructor{}(), functional{}()]
                  symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), smt-hook{}("<")]
                  axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                      w{}(@X:SortS{}, N:SortInt{}),
                      \equals{SortBool{}, SortS{}}(
                        lt{}(\dv{SortInt{}}("0"), N:SortInt{}),
                        \dv{SortBool{}}("true")
                      )
                    ),
                    \and{SortS{}}(b{}(@X:SortS{}), \top{SortS{}}())
                  ) [UNIQUE'Unds'ID{}("guarded")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ));
        let state = encode_kore(&parse_pattern("w{}(c{}(), N:SortInt{})").unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );
        let result = &response["result"];
        assert_eq!(result["reason"], "branching", "{response:#}");
        assert_eq!(result["depth"], 0, "{response:#}");
        assert!(result.get("open-alternatives").is_none(), "{response:#}");
        let next_states = result["next-states"]
            .as_array()
            .unwrap_or_else(|| panic!("{response:#}"));
        let [candidate, remainder] = next_states.as_slice() else {
            panic!("the candidate and the remainder: {response:#}");
        };
        assert_eq!(candidate["rule-id"], "guarded", "{response:#}");
        assert_eq!(
            answered_pattern(&candidate["term"]),
            parse_pattern("b{}(c{}())").unwrap(),
            "{response:#}"
        );
        assert!(remainder.get("rule-id").is_none(), "{response:#}");
        assert!(remainder.get("predicate").is_some(), "{response:#}");
        assert_eq!(remainder["reason"], "aborted", "{response:#}");
        assert_eq!(
            remainder["open-point"], "rewrite-free-set-variable",
            "{response:#}"
        );
        assert_eq!(
            remainder["readings"],
            json!([{ "parameter": "rewrite-free-set-variable", "reading": "model-condition" }]),
            "{response:#}"
        );
    }

    #[test]
    fn execute_returns_the_satisfiable_remainder_at_a_symbolic_branch() {
        let mut service = symbolic_branch_service();
        let state = encode_kore(&parse_pattern("wrap{}(X:SortInt{})").unwrap()).unwrap();

        let response = request(
            &mut service,
            1,
            "execute",
            json!({
                "state": state,
                "max-depth": 1,
            }),
        );

        assert_eq!(response["result"]["reason"], "branching");
        assert_eq!(response["result"]["depth"], 0);
        let next_states = response["result"]["next-states"].as_array().unwrap();
        assert_eq!(next_states.len(), 2);
        assert_eq!(next_states[0]["rule-id"], "negative-rule");
        assert!(next_states[1].get("rule-id").is_none());
        assert!(next_states[1].get("predicate").is_some());
    }

    #[test]
    fn execute_rule_provenance_preserves_symbolic_float_equality() {
        let syntax = parse_definition(
            r#"[]
                module TEST
                  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  sort SortState{} []
                  symbol wrap{}(SortFloat{}) : SortState{}
                    [constructor{}(), functional{}(), injective{}()]
                  symbol done{}() : SortState{} [constructor{}(), functional{}()]
                  hooked-symbol floatEq{}(SortFloat{}, SortFloat{}) : SortBool{}
                    [function{}(), total{}(), hook{}("FLOAT.eq")]
                  axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                      wrap{}(X:SortFloat{}),
                      \equals{SortBool{}, SortState{}}(
                        floatEq{}(X:SortFloat{}, X:SortFloat{}),
                        \dv{SortBool{}}("true")
                      )
                    ),
                    done{}()
                  ) [label{}("TEST.float-reflexive"), UNIQUE'Unds'ID{}("float-reflexive")]
                endmodule []"#,
        )
        .expect("Float provenance definition should parse");
        let mut service = RpcService::new(BackendSession::new(syntax, "TEST"));
        let state = encode_kore(&parse_pattern("wrap{}(X:SortFloat{})").unwrap()).unwrap();

        let response = request(
            &mut service,
            1,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );

        assert_eq!(response["result"]["reason"], "branching", "{response:#}");
        let rule_predicate = &response["result"]["next-states"][0]["rule-predicate"]["term"];
        assert_eq!(rule_predicate["tag"], "Equals", "{response:#}");
        assert_eq!(
            rule_predicate["argSort"]["name"], "SortBool",
            "{response:#}"
        );
        assert_eq!(rule_predicate["first"]["tag"], "DV", "{response:#}");
        assert_eq!(rule_predicate["first"]["value"], "true", "{response:#}");
        assert_eq!(rule_predicate["second"]["tag"], "App", "{response:#}");
        assert_eq!(rule_predicate["second"]["name"], "floatEq", "{response:#}");
    }

    #[test]
    fn execute_rule_provenance_uses_the_declared_boolean_sort() {
        let syntax = parse_definition(
            r#"[]
                module TEST
                  hooked-sort SortTruth{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  sort SortBool{} [hasDomainValues{}()]
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  sort SortState{} []
                  symbol wrapTruth{}(SortInt{}) : SortState{}
                    [constructor{}(), functional{}(), injective{}()]
                  symbol wrapLookalike{}(SortInt{}) : SortState{}
                    [constructor{}(), functional{}(), injective{}()]
                  symbol doneTruth{}() : SortState{} [constructor{}(), functional{}()]
                  symbol doneLookalike{}() : SortState{} [constructor{}(), functional{}()]
                  hooked-symbol intEqTruth{}(SortInt{}, SortInt{}) : SortTruth{}
                    [function{}(), total{}(), hook{}("INT.eq")]
                  hooked-symbol opaqueEqLookalike{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("TEST.eq")]
                  axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                      wrapTruth{}(X:SortInt{}),
                      \equals{SortTruth{}, SortState{}}(
                        intEqTruth{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortTruth{}}("true")
                      )
                    ),
                    doneTruth{}()
                  ) [UNIQUE'Unds'ID{}("truth-rule")]
                  axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                      wrapLookalike{}(X:SortInt{}),
                      \equals{SortBool{}, SortState{}}(
                        opaqueEqLookalike{}(X:SortInt{}, \dv{SortInt{}}("0")),
                        \dv{SortBool{}}("true")
                      )
                    ),
                    doneLookalike{}()
                  ) [UNIQUE'Unds'ID{}("lookalike-rule")]
                endmodule []"#,
        )
        .expect("Boolean-sort provenance definition should parse");
        let mut service = RpcService::new(BackendSession::new(syntax, "TEST"));

        let state = encode_kore(&parse_pattern("wrapTruth{}(X:SortInt{})").unwrap()).unwrap();
        let renamed = request(
            &mut service,
            1,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );
        assert_eq!(renamed["result"]["reason"], "branching", "{renamed:#}");
        let predicate = &renamed["result"]["next-states"][0]["rule-predicate"]["term"];
        assert_eq!(predicate["tag"], "Equals", "{renamed:#}");
        assert_eq!(predicate["argSort"]["name"], "SortInt", "{renamed:#}");
        assert_eq!(predicate["first"]["name"], "X", "{renamed:#}");
        assert_eq!(predicate["second"]["value"], "0", "{renamed:#}");

        let state = encode_kore(&parse_pattern("wrapLookalike{}(X:SortInt{})").unwrap()).unwrap();
        let lookalike = request(
            &mut service,
            2,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );
        assert_eq!(lookalike["result"]["reason"], "branching", "{lookalike:#}");
        let predicate = &lookalike["result"]["next-states"][0]["rule-predicate"]["term"];
        assert_eq!(predicate["tag"], "Equals", "{lookalike:#}");
        assert_eq!(predicate["argSort"]["name"], "SortBool", "{lookalike:#}");
        assert_eq!(predicate["first"]["value"], "true", "{lookalike:#}");
        assert_eq!(
            predicate["second"]["name"], "opaqueEqLookalike",
            "{lookalike:#}"
        );
    }

    #[test]
    fn execute_can_assume_the_current_configuration_is_defined() {
        let definition = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol wrap{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol partial{}(SortS{}) : SortS{} [function{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}()),
                    \dv{SortS{}}("done")
                ) [label{}("variable-match"), UNIQUE'Unds'ID{}("variable-match")]
            endmodule []"#,
        )
        .unwrap();
        let mut service = RpcService::new(BackendSession::new(definition, "MAIN"));
        let state =
            encode_kore(&parse_pattern(r#"wrap{}(partial{}(\dv{SortS{}}("value")))"#).unwrap())
                .unwrap();

        let response = request(
            &mut service,
            1,
            "execute",
            json!({
                "state": state,
                "max-depth": 1,
                "assume-state-defined": true,
            }),
        );

        assert_eq!(response["result"]["reason"], "depth-bound");
        assert_eq!(response["result"]["depth"], 1);
        assert_eq!(response["result"]["state"]["term"]["term"]["tag"], "DV");
        assert_eq!(response["result"]["state"]["term"]["term"]["value"], "done");
        assert!(response["result"]["state"].get("predicate").is_none());
    }

    #[test]
    fn emits_requested_successful_rewrite_logs() {
        let mut service = service();
        let state = encode_kore(&KorePattern::Application {
            symbol: Symbol {
                name: "state".into(),
                sort_parameters: vec![],
            },
            arguments: vec![],
        })
        .unwrap();
        let response = request(
            &mut service,
            1,
            "execute",
            json!({
                "state": state,
                "max-depth": 1,
                "log-successful-rewrites": true,
            }),
        );

        assert_eq!(
            response["result"]["logs"],
            json!([{
                "tag": "rewrite",
                "origin": "booster",
                "result": { "tag": "success", "rule-id": "rule-id" },
            }])
        );
    }

    #[test]
    fn emits_failed_rewrite_logs_only_when_a_step_actually_fails() {
        let mut service = service();
        let state = encode_kore(&parse_pattern("state{}()").unwrap()).unwrap();
        let response = request(
            &mut service,
            1,
            "execute",
            json!({
                "state": state,
                "log-successful-rewrites": true,
                "log-failed-rewrites": true,
            }),
        );

        assert_eq!(
            response["result"]["logs"],
            json!([
                {
                    "tag": "rewrite",
                    "origin": "booster",
                    "result": {
                        "tag": "success",
                        "rule-id": "rule-id",
                    },
                },
                {
                    "tag": "rewrite",
                    "origin": "booster",
                    "result": {
                        "tag": "failure",
                        "reason": "No applicable rules found",
                    },
                },
                {
                    "tag": "rewrite",
                    "origin": "booster",
                    "result": {
                        "tag": "failure",
                        "reason": "No applicable rules found",
                    },
                },
            ])
        );

        let next = encode_kore(&parse_pattern("next{}()").unwrap()).unwrap();
        let without_failures = request(
            &mut service,
            2,
            "execute",
            json!({
                "state": next,
                "log-successful-rewrites": true,
            }),
        );
        assert!(without_failures["result"].get("logs").is_none());
    }

    #[test]
    fn failed_rewrite_logs_preserve_the_uncertain_rule_id() {
        let reason =
            HaltReason::Indeterminate(k_rust_backend::rewrite::IndeterminateReason::Match {
                rule_id: "uncertain-rule".into(),
                substitution: Substitution::new(),
                remainder: Vec::new(),
            });
        let logs = execute_failed_rewrite_logs(&reason);
        assert_eq!(
            logs.len(),
            2,
            "an undecided match logs the attempt as received and the retry after simplification"
        );
        let log = &logs[0];

        assert_eq!(log["result"]["tag"], "failure");
        assert_eq!(
            log["result"]["reason"],
            "Uncertain about unification of rule"
        );
        assert_eq!(log["result"]["rule-id"], "uncertain-rule");
    }

    /// A stop at an open point met while normalising the state is logged as the open answer a
    /// rule's stop at one is, not as an internal error, and names no rule; its legacy entry
    /// carries the indeterminate context.
    #[test]
    fn a_normalisation_stop_at_an_open_point_is_logged_as_open_with_no_rule() {
        let sort = BackendSort::simple("SortK");
        let reason = HaltReason::Simplification(SimplificationError::OpenPoint {
            points: k_rust_backend::open_point::OpenPoint::COLLECTION_MEMBER_ORDER.into(),
            term: Term::raw_domain_value(sort, "3"),
        });
        let [log] = execute_failed_rewrite_logs(&reason).try_into().unwrap();
        assert_eq!(log["result"]["tag"], "failure");
        assert_eq!(
            log["result"]["reason"],
            "A state's normalisation stopped at a step depending on a parameter, taking no reading of it"
        );
        assert!(log["result"].get("rule-id").is_none(), "{log}");
        let entries = legacy_execution_log_entries(&["Indeterminate".to_owned()], &[], &reason);
        let [entry] = entries.as_slice() else {
            panic!("one failure entry: {entries:?}");
        };
        assert_eq!(
            entry["context"],
            json!(["booster", "execute", "failure", "indeterminate", "abort"])
        );
    }

    #[test]
    fn captures_selected_legacy_context_logs_in_band() {
        let mut service = service();
        let state = encode_kore(&parse_pattern("state{}()").unwrap()).unwrap();
        let proxy = request(
            &mut service,
            1,
            "execute",
            json!({
                "state": state,
                "max-depth": 1,
                "haskell-logging": ["Proxy"],
            }),
        );
        let proxy_entries = proxy["result"]["haskell-log-entries"].as_array().unwrap();
        assert!(!proxy_entries.is_empty());
        assert!(proxy_entries.iter().all(|entry| {
            entry["context"]
                .as_array()
                .is_some_and(|context| context.iter().any(|part| part == "proxy"))
        }));

        let rewrite = request(
            &mut service,
            2,
            "execute",
            json!({
                "state": state,
                "max-depth": 1,
                "haskell-logging": ["Rewrite"],
            }),
        );
        assert_eq!(
            rewrite["result"]["haskell-log-entries"][0]["context"][2]["rewrite"],
            "rule-id"
        );
        assert_eq!(
            rewrite["result"]["haskell-log-entries"][0]["message"]["tag"],
            "success"
        );

        let unknown = request(
            &mut service,
            3,
            "execute",
            json!({
                "state": state,
                "max-depth": 1,
                "haskell-logging": ["UnknownEntryType"],
            }),
        );
        assert_eq!(unknown["result"]["haskell-log-entries"], json!([]));

        let control = request(
            &mut service,
            4,
            "execute",
            json!({ "state": state, "max-depth": 1 }),
        );
        assert!(control["result"].get("haskell-log-entries").is_none());
    }

    #[test]
    fn projects_solved_configuration_equalities_as_substitutions() {
        let definition =
            BackendDefinition::internalize(&parse_definition(DEFINITION).unwrap(), "TEST").unwrap();
        let sort = BackendSort::simple("SortState");
        let variable = Variable::new("X", sort);
        let value = Term::raw_domain_value(sort, "resolved");
        let pattern = Pattern {
            term: Term::variable(variable.clone()),
            constraints: vec![Predicate::Equals(
                Term::variable(variable.clone()),
                value.clone(),
            )],
        };

        let state = execute_state(&definition, &pattern, &BTreeSet::from([variable]))
            .unwrap()
            .into_value();
        assert_eq!(state["term"]["term"]["tag"], "DV");
        assert_eq!(state["term"]["term"]["value"], "resolved");
        assert_eq!(state["substitution"]["term"]["tag"], "Equals");
        assert_eq!(state["substitution"]["term"]["first"]["name"], "X");
        assert_eq!(state["substitution"]["term"]["second"]["value"], "resolved");
        assert!(state.get("predicate").is_none());
    }

    #[test]
    fn projects_saturated_configuration_substitutions() {
        let definition =
            BackendDefinition::internalize(&parse_definition(DEFINITION).unwrap(), "TEST").unwrap();
        let sort = BackendSort::simple("SortState");
        let x = Variable::new("X", sort);
        let y = Variable::new("Y", sort);
        let value = Term::raw_domain_value(sort, "resolved");
        let pattern = Pattern {
            term: Term::variable(y.clone()),
            constraints: vec![
                Predicate::Equals(Term::variable(y.clone()), Term::variable(x.clone())),
                Predicate::Equals(Term::variable(x.clone()), value),
            ],
        };

        let state = execute_state(&definition, &pattern, &BTreeSet::from([x, y]))
            .unwrap()
            .into_value();

        assert_eq!(state["term"]["term"]["value"], "resolved");
        assert_eq!(state["substitution"]["term"]["tag"], "And");
        let bindings = state["substitution"]["term"]["patterns"]
            .as_array()
            .unwrap();
        assert_eq!(bindings.len(), 2);
        assert!(bindings.iter().all(|binding| binding["tag"] == "Equals"));
        assert!(
            bindings
                .iter()
                .all(|binding| binding["second"]["value"] == "resolved")
        );
        assert!(state.get("predicate").is_none());
    }

    #[test]
    fn execute_projects_a_resolved_rewrite_existential_as_a_substitution() {
        let syntax = parse_definition(
            r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  sort SortState{} []
                  symbol initial{}() : SortState{} [constructor{}()]
                  symbol state{}(SortInt{}) : SortState{} [constructor{}()]
                  hooked-symbol eq{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
                  axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    \exists{SortState{}}(
                      Var'Ques'X:SortInt{},
                      \and{SortState{}}(
                        state{}(Var'Ques'X:SortInt{}),
                        \equals{SortBool{}, SortState{}}(
                          eq{}(Var'Ques'X:SortInt{}, \dv{SortInt{}}("42")),
                          \dv{SortBool{}}("true")
                        )
                      )
                    )
                  ) [label{}("TEST.resolve"), UNIQUE'Unds'ID{}("resolve-rule")]
                endmodule []"#,
        )
        .expect("definition should parse");
        let mut service = RpcService::new(BackendSession::new(syntax, "TEST"));
        let state = encode_kore(&parse_pattern("initial{}()").unwrap()).unwrap();

        let response = request(&mut service, 1, "execute", json!({ "state": state }));

        assert_eq!(response["result"]["reason"], "stuck", "{response:#}");
        assert_eq!(response["result"]["depth"], 1);
        assert_eq!(
            response["result"]["state"]["term"]["term"]["args"][0]["value"],
            "42"
        );
        let substitution = &response["result"]["state"]["substitution"]["term"];
        assert_eq!(substitution["tag"], "Equals");
        assert_eq!(substitution["first"]["name"], "Ex-hVar'Ques'X-b0");
        assert_eq!(substitution["second"]["value"], "42");
        assert!(response["result"]["state"].get("predicate").is_none());
    }

    #[test]
    fn execute_reports_kequal_ensures_as_substitution() {
        let syntax = parse_definition(
            r#"[]
                module TEST
                  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                  sort SortFoo{} []
                  sort SortKItem{} []
                  sort SortK{} []
                  sort SortState{} []
                  symbol initial{}() : SortState{} [constructor{}()]
                  symbol value{}() : SortFoo{} [constructor{}()]
                  symbol state{}(SortFoo{}) : SortState{} [constructor{}()]
                  symbol dotk{}() : SortK{} [constructor{}()]
                  symbol kseq{}(SortKItem{}, SortK{}) : SortK{}
                    [constructor{}(), injective{}()]
                  hooked-symbol equalK{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.eq")]
                  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                  axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                      Value:SortKItem{},
                      inj{SortFoo{}, SortKItem{}}(From:SortFoo{})
                    )
                  ) [subsort{SortFoo{}, SortKItem{}}()]
                  axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    \exists{SortState{}}(
                      Var'Ques'Y:SortFoo{},
                      \and{SortState{}}(
                        state{}(Var'Ques'Y:SortFoo{}),
                        \equals{SortBool{}, SortState{}}(
                          equalK{}(
                            kseq{}(
                              inj{SortFoo{}, SortKItem{}}(Var'Ques'Y:SortFoo{}),
                              dotk{}()
                            ),
                            kseq{}(
                              inj{SortFoo{}, SortKItem{}}(value{}()),
                              dotk{}()
                            )
                          ),
                          \dv{SortBool{}}("true")
                        )
                      )
                    )
                  ) [label{}("TEST.resolve-k"), UNIQUE'Unds'ID{}("resolve-k-rule")]
                endmodule []"#,
        )
        .expect("definition should parse");
        let mut service = RpcService::new(BackendSession::new(syntax, "TEST"));
        let state = encode_kore(&parse_pattern("initial{}()").unwrap()).unwrap();

        let response = request(&mut service, 1, "execute", json!({ "state": state }));

        assert_eq!(response["result"]["reason"], "stuck", "{response:#}");
        assert_eq!(response["result"]["depth"], 1);
        assert_eq!(
            response["result"]["state"]["term"]["term"]["args"][0]["name"],
            "value"
        );
        let substitution = &response["result"]["state"]["substitution"]["term"];
        assert_eq!(substitution["tag"], "Equals");
        assert_eq!(substitution["first"]["name"], "Ex-hVar'Ques'Y-b0");
        assert_eq!(substitution["second"]["name"], "value");
        assert!(response["result"]["state"].get("predicate").is_none());
    }

    #[test]
    fn retains_a_cycle_breaking_equation_outside_the_rpc_substitution() {
        let sort = BackendSort::simple("SortState");
        let x = Variable::new("X", sort);
        let y = Variable::new("Y", sort);
        let constraints = vec![
            Predicate::Equals(Term::variable(y.clone()), Term::variable(x.clone())),
            Predicate::Equals(Term::variable(x.clone()), Term::variable(y.clone())),
        ];

        let (predicates, substitution) = split_constraints(
            &constraints,
            &BTreeSet::from([x.clone(), y.clone()]),
            &SortGraph::default(),
        );

        assert_eq!(
            substitution,
            Substitution::from([(y.clone(), Term::variable(x))])
        );
        assert_eq!(predicates, [constraints[1].clone()]);
    }

    #[test]
    fn externalizes_rule_provenance_and_applies_state_substitutions() {
        let sort = BackendSort::simple("SortState");
        let rule_variable = Variable::new("Rule#X", sort);
        let state_variable = Variable::new("X", sort);
        let rule_substitution =
            Substitution::from([(rule_variable, Term::variable(state_variable.clone()))]);
        let state_substitution =
            Substitution::from([(state_variable, Term::raw_domain_value(sort, "resolved"))]);

        let substitution =
            project_rule_substitution(&rule_substitution, &state_substitution, &BTreeSet::new());
        let pattern = encode_substitution_source(
            &substitution,
            &sort,
            externalize::ConjunctionShape::LeftNested,
        )
        .unwrap()
        .unwrap()
        .into_value();
        assert_eq!(pattern["term"]["first"]["name"], "Rule-hX");
        assert_eq!(pattern["term"]["second"]["value"], "resolved");
    }

    /// A rule substitution is one predicate: a request variable spelled `Rule-hX`, the printed
    /// spelling of the rule variable `Rule#X`, must not print under the same name as the rule
    /// variable it is bound to, so the rule variable is renamed apart while a rule variable
    /// that clashes with nothing keeps its spelling.
    #[test]
    fn execute_prints_a_rule_variable_apart_from_a_request_variable_spelled_like_it() {
        let syntax = parse_definition(
            r#"[]
                module TEST
                  sort SortS{} []
                  symbol a{}() : SortS{} [constructor{}(), functional{}()]
                  symbol start{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
                  symbol fin{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
                  axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(X:SortS{}), \top{SortS{}}()),
                    fin{}(X:SortS{}, a{}())
                  ) [UNIQUE'Unds'ID{}("left-rule")]
                  axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(start{}(X:SortS{}), \top{SortS{}}()),
                    fin{}(a{}(), X:SortS{})
                  ) [UNIQUE'Unds'ID{}("right-rule")]
                endmodule []"#,
        )
        .expect("definition should parse");
        let mut service = RpcService::new(BackendSession::new(syntax, "TEST"));
        for (id, (variable, key)) in [("Rule-hX", "Rule-hX-bapart0"), ("V", "Rule-hX")]
            .into_iter()
            .enumerate()
        {
            let state =
                encode_kore(&parse_pattern(&format!("start{{}}({variable}:SortS{{}})")).unwrap())
                    .unwrap();
            let response = request(
                &mut service,
                id as u64 + 1,
                "execute",
                json!({ "state": state, "max-depth": 1 }),
            );
            assert_eq!(response["result"]["reason"], "branching", "{response:#}");
            let next_states = response["result"]["next-states"].as_array().unwrap();
            assert_eq!(next_states.len(), 2, "{response:#}");
            for next in next_states {
                let binding = &next["rule-substitution"]["term"];
                assert_eq!(binding["tag"], "Equals", "{response:#}");
                assert_eq!(binding["first"]["name"], key, "{response:#}");
                assert_eq!(binding["second"]["name"], variable, "{response:#}");
            }
        }
    }

    #[test]
    fn left_associates_rule_substitution_provenance() {
        let sort = BackendSort::simple("SortState");
        let substitution = Substitution::from([
            (
                Variable::new("Rule#A", sort),
                Term::raw_domain_value(sort, "a"),
            ),
            (
                Variable::new("Rule#B", sort),
                Term::raw_domain_value(sort, "b"),
            ),
            (
                Variable::new("Rule#C", sort),
                Term::raw_domain_value(sort, "c"),
            ),
        ]);

        let substitution =
            project_rule_substitution(&substitution, &Substitution::new(), &BTreeSet::new());
        let pattern = encode_substitution_source(
            &substitution,
            &sort,
            externalize::ConjunctionShape::LeftNested,
        )
        .unwrap()
        .unwrap()
        .into_value();
        assert_eq!(pattern["term"]["tag"], "And");
        assert_eq!(pattern["term"]["patterns"][0]["tag"], "And");
        assert_eq!(pattern["term"]["patterns"][1]["tag"], "Equals");
        let old = backend_simplification::model_substitution(&substitution, &sort).unwrap();
        let kore_sort = externalize::sort(&sort);
        let old = externalize::conjunction(
            &kore_sort,
            old.into_conjuncts_at(&kore_sort),
            externalize::ConjunctionShape::LeftNested,
        )
        .unwrap();
        assert_eq!(pattern, encode_kore(&old).unwrap());
    }

    #[test]
    fn get_model_without_a_predicate_reports_unknown() {
        let mut service = service();
        let state = encode_kore(&parse_pattern("state{}()").unwrap()).unwrap();
        let response = request(&mut service, 1, "get-model", json!({ "state": state }));
        assert_eq!(response["result"], json!({ "satisfiable": "Unknown" }));

        // A state with an actual satisfiable predicate still reaches the solver.
        let response = request(
            &mut service,
            2,
            "get-model",
            json!({ "state": trivial_model_state() }),
        );
        assert_eq!(response["result"], json!({ "satisfiable": "Sat" }));
    }

    #[test]
    fn dispatches_simplify_implies_and_get_model() {
        let mut service = service();
        let state = encode_kore(&KorePattern::Application {
            symbol: Symbol {
                name: "state".into(),
                sort_parameters: vec![],
            },
            arguments: vec![],
        })
        .unwrap();
        let model_state = trivial_model_state();

        let simplify = request(
            &mut service,
            1,
            "simplify",
            json!({ "state": state, "haskell-logging": ["Simplify"] }),
        );
        assert_eq!(simplify["result"]["state"]["term"]["tag"], "App");
        assert!(
            !simplify["result"]["haskell-log-entries"]
                .as_array()
                .unwrap()
                .is_empty()
        );

        let implies = request(
            &mut service,
            2,
            "implies",
            json!({
                "antecedent": state,
                "consequent": state,
                "assume-defined": true,
            }),
        );
        assert_eq!(implies["result"]["status"], "valid");
        assert_eq!(
            implies["result"]["condition"]["predicate"]["format"],
            "KORE"
        );

        let model = request(
            &mut service,
            3,
            "get-model",
            json!({ "state": model_state }),
        );
        assert_eq!(model["result"], json!({ "satisfiable": "Sat" }));
    }

    #[test]
    fn simplify_and_execute_budget_asymmetry_is_deliberate() {
        let mut service = budget_policy_service();
        let chain = encode_kore(&parse_pattern("chain0{}()").unwrap()).unwrap();
        let simplify = request(&mut service, 1, "simplify", json!({ "state": chain }));

        // The standalone simplify API is intentionally unbounded for reference parity, while
        // execution uses the shared finite default and continues from the partial result.
        assert!(simplify.get("error").is_none(), "{simplify:#}");
        assert!(simplify["result"]["state"].to_string().contains("done"));

        let initial =
            encode_kore(&parse_pattern(r#"wrap{}(\dv{SortState{}}("value"))"#).unwrap()).unwrap();
        let execute = request(&mut service, 2, "execute", json!({ "state": initial }));
        assert_eq!(execute["result"]["reason"], "branching", "{execute:#}");
        assert_eq!(
            execute["result"]["next-states"].as_array().map(Vec::len),
            Some(2),
            "{execute:#}"
        );

        let configured = request(
            &mut service,
            3,
            "execute",
            json!({
                "state": initial,
                "max-simplification-iterations": 256,
            }),
        );
        assert_eq!(configured["result"]["reason"], "stuck", "{configured:#}");
        assert!(
            configured["result"]["state"].to_string().contains("done"),
            "{configured:#}"
        );
    }

    /// An application of an unimplemented partial hook is refused at the step that needs its
    /// definedness, and only there. `execute` needs it: a run's starting state is assumed
    /// defined, which asks the definedness of `missing(v)`, and the run is refused with the hook
    /// named. A standalone `simplify` takes no step that needs it: it answers the term unchanged,
    /// which states only that the term is equivalent to itself, and answers `\ceil(missing(v))`
    /// unchanged too, the definedness carried undecided rather than decided either way. No shape
    /// of a `simplify` request makes it decide the definedness, so the cause, the definedness
    /// being needed, is shown by `execute` on the same term.
    #[test]
    fn unimplemented_partial_hook_refuses_where_definedness_is_needed() {
        let term = r#"missing{}(\dv{SortState{}}("value"))"#;
        let state = encode_kore(&parse_pattern(term).unwrap()).unwrap();
        let definedness = encode_kore(
            &parse_pattern(&format!(r#"\ceil{{SortState{{}}, SortState{{}}}}({term})"#)).unwrap(),
        )
        .unwrap();

        for (id, state) in [(1, state.clone()), (2, definedness)] {
            let mut service = unsupported_hook_service();
            let simplified = request(
                &mut service,
                id,
                "simplify",
                json!({ "state": state.clone() }),
            );
            assert!(simplified.get("error").is_none(), "{simplified:#}");
            assert_eq!(simplified["result"]["state"], state, "{simplified:#}");
        }

        let mut service = unsupported_hook_service();
        let response = request(&mut service, 3, "execute", json!({ "state": state }));
        assert_eq!(response["error"]["code"], -32002, "{response:#}");
        assert_eq!(
            response["error"]["message"], "Runtime error",
            "{response:#}"
        );
        let error = response["error"]["data"]["error"]
            .as_str()
            .expect("runtime error should contain a textual reason");
        assert!(error.contains("TEST.missing"), "{response:#}");
        assert!(
            response["error"]["data"]["term"].is_object(),
            "{response:#}"
        );
    }

    #[test]
    fn rpc_execute_keeps_console_io_unsupported() {
        let state = encode_kore(
            &parse_pattern(r#"write{}(\dv{SortInt{}}("1"), \dv{SortString{}}("not delivered"))"#)
                .unwrap(),
        )
        .unwrap();
        let mut service = console_hook_service();

        let response = request(&mut service, 1, "execute", json!({ "state": state }));

        assert_eq!(response["error"]["code"], -32002, "{response:#}");
        assert_eq!(
            response["error"]["message"], "Runtime error",
            "{response:#}"
        );
        assert!(
            response["error"]["data"]["error"]
                .as_str()
                .is_some_and(|error| error.contains("unsupported hook 'IO.write'")),
            "{response:#}"
        );
    }

    #[test]
    fn simplify_distinguishes_boolean_terms_from_ml_truth() {
        let mut service = boolean_service();
        let boolean = encode_kore(
            &parse_pattern(r#"\dv{SortBool{}}("true")"#).expect("boolean term should parse"),
        )
        .unwrap();
        let logical =
            encode_kore(&parse_pattern(r#"\top{SortBool{}}()"#).expect("ML truth should parse"))
                .unwrap();

        let boolean = request(&mut service, 1, "simplify", json!({ "state": boolean }));
        let logical = request(&mut service, 2, "simplify", json!({ "state": logical }));

        assert_eq!(boolean["result"]["state"]["term"]["tag"], "DV");
        assert_eq!(boolean["result"]["state"]["term"]["value"], "true");
        assert_eq!(logical["result"]["state"]["term"]["tag"], "Top");
    }

    fn divergent_recursion_service() -> RpcService {
        let mut service = divergent_recursion_session();
        // The recursion never ends, so it takes the simplifier's whole stack budget before it
        // stops; 16 MiB beyond the connection thread keeps that cheap.
        service.backend.set_simplification_stack_budget(16 << 20);
        service
    }

    fn divergent_recursion_session() -> RpcService {
        RpcService::new(BackendSession::new(
            parse_definition(
                r#"[]
                module TEST
                  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                  hooked-symbol intAdd{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add")]
                  symbol down{}(SortInt{}) : SortInt{} [function{}()]
                  axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, N:SortInt{}), \top{R}())),
                    \equals{SortInt{}, R}(
                      down{}(X0:SortInt{}),
                      \and{SortInt{}}(
                        intAdd{}(
                          \dv{SortInt{}}("1"),
                          down{}(intAdd{}(N:SortInt{}, \dv{SortInt{}}("1")))
                        ),
                        \top{SortInt{}}()
                      )
                    )
                  ) [label{}("down")]
                endmodule []"#,
            )
            .unwrap(),
            "TEST",
        ))
    }

    #[test]
    fn stack_exhaustion_is_an_error_response_and_the_connection_keeps_serving() {
        // `down(N) = 1 +Int down(N +Int 1)` never reaches a value, and `simplify` runs without
        // an iteration bound, so only the connection thread's stack ends the request.
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let service = Arc::new(Mutex::new(divergent_recursion_service()));
        let server_service = Arc::clone(&service);
        let worker = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            serve_connection(stream, server_service).unwrap();
        });

        let state = |source: &str| encode_kore(&parse_pattern(source).unwrap()).unwrap();
        let mut client = TcpStream::connect(address).unwrap();
        let messages = [
            json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "simplify",
                "params": { "state": state(r#"down{}(\dv{SortInt{}}("0"))"#) },
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "simplify",
                "params": {
                    "state": state(r#"intAdd{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))"#)
                },
            }),
        ];
        for message in messages {
            writeln!(client, "{message}").unwrap();
        }
        // Closing the sending side ends the session, so the answers are read first.
        let mut reader = BufReader::new(client.try_clone().unwrap());
        let mut responses = Vec::new();
        for _ in 0..2 {
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            responses.push(serde_json::from_str::<Value>(&line).unwrap());
        }
        client.shutdown(Shutdown::Write).unwrap();
        let mut rest = String::new();
        reader.read_to_string(&mut rest).unwrap();
        worker.join().unwrap();

        assert!(rest.is_empty(), "{rest}");
        assert_eq!(responses[0]["id"], 1);
        assert_eq!(responses[0]["error"]["code"], -32002, "{:#}", responses[0]);
        assert!(
            responses[0]["error"]["data"]["error"].as_str().is_some_and(
                |error| error.starts_with("simplification exhausted its native stack: ")
            ),
            "{:#}",
            responses[0]
        );
        assert_eq!(responses[1]["id"], 2);
        assert_eq!(
            responses[1]["result"]["state"]["term"]["value"], "3",
            "{:#}",
            responses[1]
        );
    }

    #[test]
    fn standalone_cancel_with_a_scalar_id_is_consumed_without_a_response() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let service = Arc::new(Mutex::new(service()));
        let server_service = Arc::clone(&service);
        let worker = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            serve_connection(stream, server_service).unwrap();
        });

        let mut client = TcpStream::connect(address).unwrap();
        let messages = [
            json!({ "jsonrpc": "2.0", "id": "swallowed-cancel", "method": "cancel" }),
            json!({ "jsonrpc": "2.0", "id": 1, "method": "missing" }),
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "get-model",
                "params": { "state": trivial_model_state() },
            }),
        ];
        for message in messages {
            writeln!(client, "{message}").unwrap();
        }
        // Closing the sending side ends the session, so the answers are read first.
        let mut reader = BufReader::new(client.try_clone().unwrap());
        let mut responses = Vec::new();
        for _ in 0..2 {
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            responses.push(serde_json::from_str::<Value>(&line).unwrap());
        }
        client.shutdown(Shutdown::Write).unwrap();
        let mut rest = String::new();
        reader.read_to_string(&mut rest).unwrap();
        worker.join().unwrap();

        assert!(
            rest.is_empty(),
            "a standalone cancel must not receive a response even when it has an id: {rest}"
        );
        assert_eq!(responses[0]["error"]["code"], -32601);
        assert_eq!(responses[1]["result"]["satisfiable"], "Sat");
    }

    /// A hang detector, not a timing assertion: a wedged server fails the test instead of
    /// blocking the suite.
    const WATCHDOG: Duration = Duration::from_secs(60);

    pub(super) fn looping_service() -> RpcService {
        let definition = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol wrap{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}()),
                    wrap{}(X:SortS{})
                ) [label{}("loop"), UNIQUE'Unds'ID{}("loop")]
            endmodule []"#,
        )
        .unwrap();
        RpcService::new(BackendSession::new(definition, "MAIN"))
    }

    pub(super) fn divergent_execute() -> Value {
        let state =
            encode_kore(&parse_pattern(r#"wrap{}(\dv{SortS{}}("zero"))"#).unwrap()).unwrap();
        json!({
            "jsonrpc": "2.0",
            "id": "divergent",
            "method": "execute",
            "params": { "state": state },
        })
    }

    /// Accepts `connections` connections on one shared service, each served on its own thread;
    /// every server thread reports its result on the returned channel.
    fn spawn_server(
        service: RpcService,
        connections: usize,
    ) -> (std::net::SocketAddr, mpsc::Receiver<Result<(), String>>) {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let service = Arc::new(Mutex::new(service));
        let (done, finished) = mpsc::channel();
        thread::spawn(move || {
            for _ in 0..connections {
                let (stream, _) = listener.accept().unwrap();
                let service = Arc::clone(&service);
                let done = done.clone();
                thread::spawn(move || {
                    let result = serve_connection(stream, service).map_err(|e| e.to_string());
                    let _ = done.send(result);
                });
            }
        });
        (address, finished)
    }

    /// A second connection on the same service is answered, which needs the service lock the
    /// first connection's divergent request held.
    fn assert_second_connection_is_served(address: std::net::SocketAddr) {
        let mut client = TcpStream::connect(address).unwrap();
        client.set_read_timeout(Some(WATCHDOG)).unwrap();
        writeln!(
            client,
            "{}",
            json!({ "jsonrpc": "2.0", "id": 9, "method": "missing" })
        )
        .unwrap();
        let mut line = String::new();
        BufReader::new(client.try_clone().unwrap())
            .read_line(&mut line)
            .expect("the second connection must be served once the first one has ended");
        let response: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(response["id"], 9);
        assert_eq!(response["error"]["code"], -32601);
    }

    #[test]
    fn closing_a_connection_cancels_its_divergent_request() {
        let (address, finished) = spawn_server(looping_service(), 2);

        let mut client = TcpStream::connect(address).unwrap();
        writeln!(client, "{}", divergent_execute()).unwrap();
        thread::sleep(Duration::from_millis(50));
        drop(client);

        finished
            .recv_timeout(WATCHDOG)
            .expect("the closed connection's session must end")
            .unwrap();
        assert_second_connection_is_served(address);
    }

    #[test]
    fn half_closing_a_connection_cancels_its_divergent_request() {
        let (address, finished) = spawn_server(looping_service(), 2);

        let mut client = TcpStream::connect(address).unwrap();
        client.set_read_timeout(Some(WATCHDOG)).unwrap();
        writeln!(client, "{}", divergent_execute()).unwrap();
        thread::sleep(Duration::from_millis(50));
        client.shutdown(Shutdown::Write).unwrap();

        let mut answer = String::new();
        client
            .read_to_string(&mut answer)
            .expect("the server must close the connection after its session ends");
        assert!(
            answer.is_empty(),
            "a request that was cancelled by the end of its session is not answered: {answer}"
        );
        finished
            .recv_timeout(WATCHDOG)
            .expect("the half-closed connection's session must end")
            .unwrap();
        assert_second_connection_is_served(address);
    }

    #[test]
    fn accepted_connections_carry_tcp_keepalive_and_user_timeout() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let client = TcpStream::connect(address).unwrap();
        let (stream, _) = listener.accept().unwrap();
        // A duplicate descriptor of the served socket, to read its options back.
        let served = stream.try_clone().unwrap();
        let server = thread::spawn(move || {
            serve_connection(stream, Arc::new(Mutex::new(service()))).unwrap();
        });

        let mut client = client;
        client.set_read_timeout(Some(WATCHDOG)).unwrap();
        writeln!(
            client,
            "{}",
            json!({ "jsonrpc": "2.0", "id": 1, "method": "missing" })
        )
        .unwrap();
        let mut line = String::new();
        BufReader::new(client.try_clone().unwrap())
            .read_line(&mut line)
            .unwrap();

        let socket = socket2::SockRef::from(&served);
        assert!(socket.keepalive().unwrap());
        assert_eq!(socket.tcp_keepalive_time().unwrap(), KEEPALIVE_IDLE);
        assert_eq!(socket.tcp_keepalive_interval().unwrap(), KEEPALIVE_INTERVAL);
        assert_eq!(socket.tcp_keepalive_retries().unwrap(), KEEPALIVE_RETRIES);
        #[cfg(any(target_os = "linux", target_os = "android"))]
        assert_eq!(
            socket.tcp_user_timeout().unwrap(),
            Some(UNACKNOWLEDGED_DATA_TIMEOUT)
        );

        drop(client);
        server.join().unwrap();
    }

    #[test]
    fn serves_a_complete_request_without_waiting_for_a_newline_or_eof() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let service = Arc::new(Mutex::new(service()));
        let server_service = Arc::clone(&service);
        let worker = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            serve_connection(stream, server_service).unwrap();
        });

        let mut client = TcpStream::connect(address).unwrap();
        let mut response = BufReader::new(client.try_clone().unwrap());
        write!(
            client,
            "{}",
            json!({ "jsonrpc": "2.0", "id": 7, "method": "missing" })
        )
        .unwrap();
        client.flush().unwrap();

        let mut line = String::new();
        response.read_line(&mut line).unwrap();
        let response: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(response["id"], 7);
        assert_eq!(response["error"]["code"], -32601);

        client.shutdown(Shutdown::Write).unwrap();
        worker.join().unwrap();
    }

    #[test]
    fn standalone_cancel_interrupts_the_active_request_and_keeps_the_connection_alive() {
        let definition = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol wrap{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}()),
                    wrap{}(X:SortS{})
                ) [label{}("loop"), UNIQUE'Unds'ID{}("loop")]
            endmodule []"#,
        )
        .unwrap();
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let service = Arc::new(Mutex::new(RpcService::new(BackendSession::new(
            definition, "MAIN",
        ))));
        let server_service = Arc::clone(&service);
        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            serve_connection(stream, server_service).unwrap();
        });

        let mut client = TcpStream::connect(address).unwrap();
        let mut responses = BufReader::new(client.try_clone().unwrap());
        let state =
            encode_kore(&parse_pattern(r#"wrap{}(\dv{SortS{}}("zero"))"#).unwrap()).unwrap();
        writeln!(
            client,
            "{}",
            json!({
                "jsonrpc": "2.0",
                "id": "slow-request",
                "method": "execute",
                "params": { "state": state },
            })
        )
        .unwrap();
        thread::sleep(Duration::from_millis(10));
        writeln!(
            client,
            "{}",
            json!({ "jsonrpc": "2.0", "id": "cancel-command", "method": "cancel" })
        )
        .unwrap();

        let mut line = String::new();
        responses.read_line(&mut line).unwrap();
        let cancelled: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(
            cancelled,
            json!({
                "jsonrpc": "2.0",
                "id": "slow-request",
                "error": {
                    "code": -32000,
                    "message": "Request cancelled",
                    "data": null,
                },
            })
        );

        writeln!(
            client,
            "{}",
            json!({ "jsonrpc": "2.0", "id": 8, "method": "missing" })
        )
        .unwrap();
        line.clear();
        responses.read_line(&mut line).unwrap();
        let next: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(next["id"], 8);
        assert_eq!(next["error"]["code"], -32601);

        client.shutdown(Shutdown::Write).unwrap();
        server.join().unwrap();
    }

    #[test]
    fn cancelling_a_batch_yields_a_batch_shaped_cancellation_response() {
        let definition = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol wrap{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}()),
                    wrap{}(X:SortS{})
                ) [label{}("loop"), UNIQUE'Unds'ID{}("loop")]
            endmodule []"#,
        )
        .unwrap();
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let service = Arc::new(Mutex::new(RpcService::new(BackendSession::new(
            definition, "MAIN",
        ))));
        let server_service = Arc::clone(&service);
        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            serve_connection(stream, server_service).unwrap();
        });

        let mut client = TcpStream::connect(address).unwrap();
        let mut responses = BufReader::new(client.try_clone().unwrap());
        let state =
            encode_kore(&parse_pattern(r#"wrap{}(\dv{SortS{}}("zero"))"#).unwrap()).unwrap();
        writeln!(
            client,
            "{}",
            json!([{
                "jsonrpc": "2.0",
                "id": "slow-batch-request",
                "method": "execute",
                "params": { "state": state },
            }])
        )
        .unwrap();
        thread::sleep(Duration::from_millis(10));
        writeln!(
            client,
            "{}",
            json!({ "jsonrpc": "2.0", "id": "cancel-command", "method": "cancel" })
        )
        .unwrap();

        let mut line = String::new();
        responses.read_line(&mut line).unwrap();
        let cancelled: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(
            cancelled,
            json!([{
                "jsonrpc": "2.0",
                "id": "slow-batch-request",
                "error": {
                    "code": -32000,
                    "message": "Request cancelled",
                    "data": null,
                },
            }])
        );

        client.shutdown(Shutdown::Write).unwrap();
        server.join().unwrap();
    }

    fn request(service: &mut RpcService, id: u64, method: &str, params: Value) -> Value {
        request_with_id(service, Value::from(id), method, params)
    }

    fn request_with_id(service: &mut RpcService, id: Value, method: &str, params: Value) -> Value {
        let request = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        serde_json::from_str(&service.handle_line(&request.to_string()).unwrap()).unwrap()
    }

    fn trivial_model_state() -> Value {
        let sort = k_rust::kore::ast::Sort::Application {
            name: "SortState".into(),
            arguments: vec![],
        };
        let state = || KorePattern::Application {
            symbol: Symbol {
                name: "state".into(),
                sort_parameters: vec![],
            },
            arguments: vec![],
        };
        encode_kore(&KorePattern::Equals {
            operand_sort: Box::new(sort.clone()),
            result_sort: sort,
            left: Box::new(state()),
            right: Box::new(state()),
        })
        .unwrap()
    }
}
