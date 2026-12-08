//! `krs session`: a persistent JSONL stdio server that loads a definition once and evaluates
//! multiple sequential typed configurations with the exact execution, observation, stop, and end
//! semantics of single-shot `krs run`.
//!
//! Protocol:
//! - Reads one JSON object per line from stdin (blank lines ignored); EOF exits cleanly with 0.
//! - Writes one [`SESSION_SCHEMA`] JSON object per line to stdout and flushes immediately.
//! - Operations (`"op"` field; defaults to `"run"`):
//!   - `"run"`: configures inputs (typed `inputs`, text `variables`, surface `program`, or `case`)
//!     OR resumes a saved `state_id`, runs `Semantics::run_with`, and returns `halt`, `steps`,
//!     `exit_code`, typed `end` (matching `krs run --output end`), `observations` (matching
//!     `krs run --output observations`), `coverage`, `readings`, `reading_mode`, `open_point`,
//!     `open_together`, `declared_end`, `refusals`, `end_undecided`, optional full `report`, and
//!     optional `state_id` (when `save_state: true`).
//!   - `"drop_state"`: releases one saved `state_id`.
//!   - `"clear_states"`: releases all saved states.
//!   - `"shutdown"`: replies `{"schema":"krs-session/1","ok":true}` and exits cleanly.

use std::collections::BTreeMap;
use std::io::{BufRead, Write};
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

use krs_exec::{
    BackendOptions, CompiledStage, ConfigInputs, CoverageOptions, ExecError, Halt,
    ObservationSpec, Observations, Observers, ProgramInput, RunOptions, Semantics, SourceText,
    State, StopCriterion, StopRules, StopWhen,
};
use krs_ir::measure::{Measurement, Timings};
use krs_ir_levels::DefinitionIr;
use serde::Deserialize;
use serde_json::{Value, json};

use super::cases::PrepareObserver;
use super::definition_cache::RunDefinition;
use super::exec::{
    self, CaseFiles, Failure, Inputs, ObserverDefinition, SelectedCase, StageReuse, WORKER_STACK,
};
use super::{CommandError, CommandOutcome, exit_status};
use crate::DiagnosticSources;

/// The schema every response line of `krs session` carries.
pub const SESSION_SCHEMA: &str = "krs-session/1";

/// `krs session` configuration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SessionRequest {
    /// `--smt-resource-limit`, `--smt-clock-ms` and `--smt-retries`.
    pub solver: BackendOptions,
    /// `--view-budget`: the polls each evaluation of a stop condition or observation function may
    /// take.
    pub view_budget: u64,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct IncomingRequest {
    #[serde(default)]
    id: Option<Value>,
    #[serde(default = "default_op")]
    op: String,
    #[serde(default)]
    inputs: BTreeMap<String, Value>,
    #[serde(default)]
    variables: BTreeMap<String, String>,
    #[serde(default)]
    program: Option<String>,
    #[serde(default)]
    case: Option<PathBuf>,
    #[serde(default)]
    case_name: Option<String>,
    #[serde(default)]
    base_dir: Option<PathBuf>,
    #[serde(default)]
    state_id: Option<String>,
    #[serde(default)]
    save_state: bool,
    #[serde(default)]
    depth: Option<u64>,
    #[serde(default)]
    stop_before: Vec<String>,
    #[serde(default)]
    stop_after: Vec<String>,
    #[serde(default)]
    stop_count: Option<u64>,
    #[serde(default)]
    stop_when: Option<StopWhenRequest>,
    #[serde(default)]
    observe: Option<Value>,
    #[serde(default)]
    observe_file: Option<PathBuf>,
    #[serde(default)]
    include_end: Option<bool>,
    #[serde(default)]
    include_report: bool,
    #[serde(default)]
    include_observations: Option<bool>,
    #[serde(default)]
    coverage: bool,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct StopWhenRequest {
    function: String,
    #[serde(default)]
    cells: Vec<String>,
    #[serde(default)]
    observer: Option<String>,
}

fn default_op() -> String {
    "run".to_owned()
}

/// Live session state holding the compiled stage, primary `Semantics`, lazily-loaded observer
/// `Semantics` instances (separate maps for stop conditions and observations so a shared observer
/// name is loaded once per slot and never reloaded per request), and saved states for multi-step
/// resumption.
struct SessionState<'a> {
    definition: &'a DefinitionIr,
    facet: &'a str,
    stage: CompiledStage,
    semantics: Semantics,
    own_condition: Option<Semantics>,
    own_observations: Option<Semantics>,
    condition_observers: BTreeMap<String, Semantics>,
    observation_observers: BTreeMap<String, Semantics>,
    /// Cached observer definitions (`None` means the name resolves to this definition itself).
    observer_defs: BTreeMap<String, Option<ObserverDefinition>>,
    prepare_observer: &'a PrepareObserver<'a>,
    restore: bool,
    solver: BackendOptions,
    view_budget: u64,
    saved_states: BTreeMap<String, State>,
    next_state_id: u64,
}

impl<'a> SessionState<'a> {
    #[expect(
        clippy::too_many_arguments,
        reason = "Session setup threads the prepared definition, stage, observer hook, and solver options."
    )]
    fn new(
        definition: &'a DefinitionIr,
        facet: &'a str,
        stage: CompiledStage,
        sources: DiagnosticSources,
        prepare_observer: &'a PrepareObserver<'a>,
        restore: bool,
        solver: BackendOptions,
        view_budget: u64,
        timings: &mut Timings,
    ) -> Result<Self, ExecError> {
        let provider: SourceText = Box::new(move |file| sources.source_text(file));
        let semantics = Semantics::from_stage_with_solver(
            definition,
            stage.clone(),
            Some(provider),
            solver,
            timings,
        )?;
        Ok(Self {
            definition,
            facet,
            stage,
            semantics,
            own_condition: None,
            own_observations: None,
            condition_observers: BTreeMap::new(),
            observation_observers: BTreeMap::new(),
            observer_defs: BTreeMap::new(),
            prepare_observer,
            restore,
            solver,
            view_budget,
            saved_states: BTreeMap::new(),
            next_state_id: 1,
        })
    }

    /// Resolves `name` through `prepare_observer` once, caching `None` when `name` refers to this
    /// session's own definition. Returns `true` if `name` is an external observer.
    fn resolve_observer_def(&mut self, name: &str) -> Result<bool, String> {
        if !self.observer_defs.contains_key(name) {
            let prepared = (self.prepare_observer)(name)?;
            self.observer_defs.insert(name.to_owned(), prepared);
        }
        Ok(self.observer_defs.get(name).and_then(Option::as_ref).is_some())
    }

    fn ensure_own_condition(&mut self) -> Result<(), String> {
        if self.own_condition.is_none() {
            let mut timings = Timings::default();
            let loaded = Semantics::from_stage_with_solver(
                self.definition,
                self.stage.clone(),
                None,
                self.solver,
                &mut timings,
            )
            .map_err(|error| error.to_string())?;
            self.own_condition = Some(loaded);
        }
        Ok(())
    }

    fn ensure_own_observations(&mut self) -> Result<(), String> {
        if self.own_observations.is_none() {
            let mut timings = Timings::default();
            let loaded = Semantics::from_stage_with_solver(
                self.definition,
                self.stage.clone(),
                None,
                self.solver,
                &mut timings,
            )
            .map_err(|error| error.to_string())?;
            self.own_observations = Some(loaded);
        }
        Ok(())
    }

    /// Ensures the condition observer for `observer_name` (`None` = own definition, `Some(name)` =
    /// named observer which may itself resolve to own definition) is loaded. Returns `Some(name)`
    /// if stored in `condition_observers`, or `None` if stored in `own_condition`.
    fn ensure_condition_observer(
        &mut self,
        observer_name: Option<&str>,
    ) -> Result<Option<String>, String> {
        if let Some(name) = observer_name
            && self.resolve_observer_def(name)?
        {
            if !self.condition_observers.contains_key(name) {
                let def = self.observer_defs[name]
                    .as_ref()
                    .expect("external observer definition cached");
                let mut timings = Timings::default();
                let loaded = exec::load_observer(def, self.restore, self.solver, &mut timings)
                    .map_err(|error| error.to_string())?;
                self.condition_observers.insert(name.to_owned(), loaded);
            }
            return Ok(Some(name.to_owned()));
        }
        self.ensure_own_condition()?;
        Ok(None)
    }

    /// Ensures the observations observer for `observer_name` is loaded. Returns `Some(name)` if
    /// stored in `observation_observers`, or `None` if stored in `own_observations`.
    fn ensure_observation_observer(
        &mut self,
        observer_name: Option<&str>,
    ) -> Result<Option<String>, String> {
        if let Some(name) = observer_name
            && self.resolve_observer_def(name)?
        {
            if !self.observation_observers.contains_key(name) {
                let def = self.observer_defs[name]
                    .as_ref()
                    .expect("external observer definition cached");
                let mut timings = Timings::default();
                let loaded = exec::load_observer(def, self.restore, self.solver, &mut timings)
                    .map_err(|error| error.to_string())?;
                self.observation_observers.insert(name.to_owned(), loaded);
            }
            return Ok(Some(name.to_owned()));
        }
        self.ensure_own_observations()?;
        Ok(None)
    }

    fn handle_line(&mut self, line: &str) -> (Value, bool) {
        let raw: Value = match serde_json::from_str(line) {
            Ok(value) => value,
            Err(error) => {
                return (
                    error_response(None, format!("invalid session request JSON: {error}")),
                    false,
                );
            }
        };
        let raw_id = raw.get("id").filter(|value| !value.is_null()).cloned();
        let request: IncomingRequest = match serde_json::from_value(raw) {
            Ok(request) => request,
            Err(error) => {
                return (
                    error_response(raw_id, format!("invalid session request: {error}")),
                    false,
                );
            }
        };
        let id = request.id.clone();
        match request.op.as_str() {
            "shutdown" => (ok_response(id, json!({})), true),
            "drop_state" => {
                let Some(state_id) = request.state_id.as_deref() else {
                    return (
                        error_response(id, "`drop_state` requires `state_id`".to_owned()),
                        false,
                    );
                };
                let removed = self.saved_states.remove(state_id).is_some();
                (ok_response(id, json!({ "dropped": removed })), false)
            }
            "clear_states" => {
                let cleared = self.saved_states.len();
                self.saved_states.clear();
                (ok_response(id, json!({ "cleared": cleared })), false)
            }
            "run" => match self.handle_run(request) {
                Ok(payload) => (ok_response(id, payload), false),
                Err(message) => (error_response(id, message), false),
            },
            other => (
                error_response(
                    id,
                    format!(
                        "unknown session op `{other}`; expected `run`, `drop_state`, `clear_states`, or `shutdown`"
                    ),
                ),
                false,
            ),
        }
    }

    fn handle_run(&mut self, request: IncomingRequest) -> Result<Value, String> {
        let has_config_inputs = !request.inputs.is_empty()
            || !request.variables.is_empty()
            || request.program.is_some()
            || request.case.is_some();

        if request.state_id.is_some() && has_config_inputs {
            return Err(
                "`state_id` cannot be combined with `inputs`, `variables`, `program`, or `case`"
                    .to_owned(),
            );
        }

        let selected_case = match &request.case {
            Some(path) => {
                let resolved = resolve_with_base(path, request.base_dir.as_deref());
                Some(
                    exec::read_case(&resolved, request.case_name.as_deref(), self.facet)
                        .map_err(failure_message)?,
                )
            }
            None if request.case_name.is_some() => {
                return Err("`case_name` requires `case`".to_owned());
            }
            None => None,
        };

        let state = if let Some(state_id) = &request.state_id {
            self.saved_states
                .get(state_id)
                .cloned()
                .ok_or_else(|| format!("unknown `state_id` `{state_id}`"))?
        } else {
            self.configure_state(&request, selected_case.as_ref())?
        };

        let stop = build_stop(&request, selected_case.as_ref())?;
        let observe = build_observe(&request, selected_case.as_ref())?;
        let depth = match &selected_case {
            Some(case) => case.depth(request.depth).map_err(failure_message)?,
            None => request.depth,
        };

        // Ensure condition and observation observers are loaded in their own disjoint maps so
        // `self.semantics`, condition observer, and observation observer can be borrowed
        // mutably at the same time with zero per-request reloads.
        let cond_slot = match &stop {
            StopCriterion::Rules {
                when: Some(when), ..
            } => Some(self.ensure_condition_observer(when.observer.as_deref())?),
            _ => None,
        };
        let obs_slot = match observe.as_ref().filter(|spec| spec.declares_function()) {
            Some(spec) => Some(self.ensure_observation_observer(spec.observer.as_deref())?),
            None => None,
        };

        let options = RunOptions {
            depth,
            stop,
            condition_budget: Some(self.view_budget),
            observe: observe.clone(),
            coverage: request.coverage.then_some(CoverageOptions { offered: false }),
            ..RunOptions::default()
        };

        let cond_ref = match &cond_slot {
            None => None,
            Some(None) => self.own_condition.as_mut(),
            Some(Some(name)) => self.condition_observers.get_mut(name),
        };
        let obs_ref = match &obs_slot {
            None => None,
            Some(None) => self.own_observations.as_mut(),
            Some(Some(name)) => self.observation_observers.get_mut(name),
        };

        let report = self
            .semantics
            .run_with(
                &state,
                options,
                Observers {
                    condition: cond_ref,
                    observations: obs_ref,
                },
            )
            .map_err(|error| error.to_string())?;

        // Build typed `end` document matching `krs run --output end`. When `include_end` is
        // explicitly `true`, fail cleanly if no single end document can be produced; when
        // defaulted (`None`), surface `end_error` without discarding `state_id` / `observations`.
        let (end_value, end_error) = match request.include_end {
            Some(false) => (None, None),
            explicit @ (None | Some(true)) => {
                let strict = explicit == Some(true);
                if !report.halt.is_complete() {
                    if strict {
                        return Err(format!(
                            "cannot build end document for incomplete halt `{}`",
                            report.halt.as_str()
                        ));
                    }
                    (None, None)
                } else {
                    match self.semantics.end_of(&report) {
                        Ok(ends) => match ends.ends.as_slice() {
                            [end] => match self.semantics.end_document(end) {
                                Ok(doc) => (Some(doc), None),
                                Err(error) if strict => return Err(error.to_string()),
                                Err(error) => (None, Some(error.to_string())),
                            },
                            _ => {
                                let detail = ends
                                    .incomplete
                                    .unwrap_or_else(|| "the run has no one end".to_owned());
                                if strict {
                                    return Err(detail);
                                }
                                (None, Some(detail))
                            }
                        },
                        Err(error) if strict => return Err(error.to_string()),
                        Err(error) => (None, Some(error.to_string())),
                    }
                }
            }
        };

        let include_observations = request.include_observations.unwrap_or(observe.is_some());
        let observations_value = if include_observations {
            Some(report.observations.as_ref().map_or_else(
                || Observations::default().document(),
                Observations::document,
            ))
        } else {
            None
        };

        let (state_id, save_state_error) = if request.save_state {
            if report.halt == Halt::Undefined {
                (
                    None,
                    Some("cannot save resumable state after an `undefined` halt".to_owned()),
                )
            } else {
                let handle = format!("s{}", self.next_state_id);
                self.next_state_id += 1;
                self.saved_states.insert(handle.clone(), report.resume());
                (Some(handle), None)
            }
        } else {
            (None, None)
        };

        let mut payload = serde_json::Map::new();
        payload.insert("halt".to_owned(), json!(report.halt.as_str()));
        payload.insert("steps".to_owned(), json!(report.steps));
        if let Some(exit_code) = report.exit_code {
            payload.insert("exit_code".to_owned(), json!(exit_code));
        }
        if let Some(end) = end_value {
            payload.insert("end".to_owned(), end);
        }
        if let Some(end_error) = end_error {
            payload.insert("end_error".to_owned(), json!(end_error));
        }
        if let Some(observations) = observations_value {
            payload.insert("observations".to_owned(), observations);
        }
        if let Some(coverage) = &report.coverage {
            payload.insert("coverage".to_owned(), json!(coverage));
        }
        if !report.readings.is_empty() {
            payload.insert("readings".to_owned(), json!(report.readings));
        }
        if let Some(open_point) = &report.open_point {
            payload.insert("open_point".to_owned(), json!(open_point));
        }
        if let Some(open_together) = &report.open_together {
            payload.insert("open_together".to_owned(), json!(open_together));
        }
        if let Some(reading_mode) = &report.reading_mode {
            payload.insert("reading_mode".to_owned(), json!(reading_mode));
        }
        if let Some(declared_end) = &report.end {
            payload.insert("declared_end".to_owned(), json!(declared_end));
        }
        if !report.refusals.is_empty() {
            payload.insert("refusals".to_owned(), json!(report.refusals));
        }
        if let Some(end_undecided) = &report.end_undecided {
            payload.insert("end_undecided".to_owned(), json!(end_undecided));
        }
        if let Some(state_id) = state_id {
            payload.insert("state_id".to_owned(), json!(state_id));
        }
        if let Some(save_state_error) = save_state_error {
            payload.insert("save_state_error".to_owned(), json!(save_state_error));
        }
        if request.include_report {
            payload.insert("report".to_owned(), json!(report));
        }
        Ok(Value::Object(payload))
    }

    fn configure_state(
        &mut self,
        request: &IncomingRequest,
        selected_case: Option<&SelectedCase>,
    ) -> Result<State, String> {
        if let Some(case) = selected_case
            && request.inputs.is_empty()
            && request.variables.is_empty()
            && request.program.is_none()
        {
            return exec::configure(&mut self.semantics, Inputs::of_case(case), false)
                .map_err(failure_message);
        }

        let (mut bindings, case_program, case_stdin) = match selected_case {
            Some(case) => {
                let ci = self
                    .semantics
                    .case_inputs(&case.case, None, &mut case.files())
                    .map_err(|error| error.to_string())?;
                (ci.variables, ci.program, ci.stdin)
            }
            None => (Vec::new(), None, None),
        };

        let mut files = CaseFiles {
            base: request.base_dir.clone().unwrap_or_default(),
        };
        for (name, value) in &request.inputs {
            let decoded = self
                .semantics
                .decode_input(name, value, &mut files)
                .map_err(|error| error.to_string())?;
            bindings.push((name.clone(), decoded));
        }
        for (name, text) in &request.variables {
            bindings.push((name.clone(), text.as_str().into()));
        }

        let program = match (&request.program, case_program) {
            (Some(_), Some(_)) => {
                return Err(
                    "both `program` and `case` bind the program input".to_owned(),
                );
            }
            (Some(text), None) => Some(ProgramInput {
                name: "<session>".to_owned(),
                text: text.clone(),
            }),
            (None, existing) => existing,
        };

        let state = self
            .semantics
            .configure(&ConfigInputs {
                program,
                variables: bindings,
                stdin: case_stdin,
            })
            .map_err(|error| error.to_string())?;

        match selected_case {
            Some(case) => self
                .semantics
                .state_instances(state, &case.case, &mut case.files())
                .map_err(|error| error.to_string()),
            None => Ok(state),
        }
    }
}

fn resolve_with_base(path: &Path, base_dir: Option<&Path>) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else if let Some(base) = base_dir {
        base.join(path)
    } else {
        path.to_path_buf()
    }
}

fn build_stop(
    request: &IncomingRequest,
    selected_case: Option<&SelectedCase>,
) -> Result<StopCriterion, String> {
    let has_rules = !request.stop_before.is_empty() || !request.stop_after.is_empty();
    let criterion = if has_rules {
        let count = match request.stop_count {
            Some(0) => return Err("`stop_count` must be at least 1".to_owned()),
            Some(n) => NonZeroU64::new(n).expect("non-zero"),
            None => NonZeroU64::MIN,
        };
        let when = request.stop_when.as_ref().map(|when| StopWhen {
            function: when.function.clone(),
            cells: when.cells.clone(),
            observer: when.observer.clone(),
        });
        StopCriterion::Rules {
            rules: StopRules {
                before: request.stop_before.clone(),
                after: request.stop_after.clone(),
            },
            count,
            when,
        }
    } else if request.stop_count.is_some() || request.stop_when.is_some() {
        return Err(
            "`stop_count` and `stop_when` require `stop_before` or `stop_after`".to_owned(),
        );
    } else {
        StopCriterion::None
    };

    match selected_case {
        Some(case) => case.stop(&criterion, None).map_err(failure_message),
        None => Ok(criterion),
    }
}

fn build_observe(
    request: &IncomingRequest,
    selected_case: Option<&SelectedCase>,
) -> Result<Option<ObservationSpec>, String> {
    if request.observe.is_some() && request.observe_file.is_some() {
        return Err("`observe` and `observe_file` cannot both be set".to_owned());
    }
    let direct = if let Some(value) = &request.observe {
        // Accept both the natural inline table `{"point": [...]}` and the file-style wrapped form
        // `{"observe": {"point": [...]}}`.
        let wrapped = match value.as_object() {
            Some(map) if map.len() == 1 && map.contains_key("observe") => value.clone(),
            _ => json!({ "observe": value }),
        };
        let text = serde_json::to_string(&wrapped).map_err(|error| error.to_string())?;
        Some(ObservationSpec::from_json(&text).map_err(|error| error.to_string())?)
    } else if let Some(path) = &request.observe_file {
        let resolved = resolve_with_base(path, request.base_dir.as_deref());
        Some(exec::read_observations(&resolved).map_err(failure_message)?)
    } else {
        None
    };
    if direct.is_some() && selected_case.is_some_and(|case| case.case.observe.is_some()) {
        return Err("both the request and the case declare observations".to_owned());
    }
    Ok(direct.or_else(|| selected_case.and_then(|case| case.case.observe.as_deref().cloned())))
}

fn ok_response(id: Option<Value>, mut payload: Value) -> Value {
    let map = payload
        .as_object_mut()
        .expect("session ok payload is a JSON object");
    map.insert("schema".to_owned(), json!(SESSION_SCHEMA));
    map.insert("ok".to_owned(), json!(true));
    if let Some(id) = id {
        map.insert("id".to_owned(), id);
    }
    payload
}

fn error_response(id: Option<Value>, message: String) -> Value {
    let mut doc = json!({
        "schema": SESSION_SCHEMA,
        "ok": false,
        "error": message,
    });
    if let Some(id) = id {
        doc["id"] = id;
    }
    doc
}

fn failure_message(failure: Failure) -> String {
    failure.reason()
}

/// Serve a `krs session` over `reader` and `writer` on a prepared definition, loading the
/// compiled stage and `Semantics` once.
#[expect(
    clippy::too_many_arguments,
    reason = "Session execution accepts the prepared definition, IO streams, observer callback, and timings."
)]
pub(super) fn execute_io(
    prepared: &RunDefinition,
    facet: &str,
    request: &SessionRequest,
    sources: &DiagnosticSources,
    reuse: StageReuse<'_>,
    prepare_observer: &PrepareObserver<'_>,
    reader: impl BufRead + Send,
    mut writer: impl Write + Send,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    let definition = prepared.definition();
    let sources = sources.clone();
    let timings = &mut measurement.timings;
    let solver = request.solver;
    let view_budget = request.view_budget;
    let restore = reuse.restore;
    let mut reused = false;
    let reused_flag = &mut reused;

    let result: Result<(), Failure> = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("krs-session".into())
            .stack_size(WORKER_STACK)
            .spawn_scoped(scope, move || {
                let (stage, stage_reused) =
                    exec::compiled_stage(definition, reuse, timings).map_err(Failure::Exec)?;
                *reused_flag = stage_reused;
                let mut session = SessionState::new(
                    definition,
                    facet,
                    stage,
                    sources,
                    prepare_observer,
                    restore,
                    solver,
                    view_budget,
                    timings,
                )
                .map_err(Failure::Exec)?;

                let mut line = String::new();
                let mut reader = reader;
                loop {
                    line.clear();
                    let read = reader.read_line(&mut line).map_err(|error| {
                        Failure::Read(format!("session stdin read failed: {error}"))
                    })?;
                    if read == 0 {
                        break;
                    }
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let (response, shutdown) = session.handle_line(trimmed);
                    let encoded = serde_json::to_string(&response).map_err(|error| {
                        Failure::Read(format!("session response serialization failed: {error}"))
                    })?;
                    writeln!(writer, "{encoded}")
                        .and_then(|()| writer.flush())
                        .map_err(|error| {
                            Failure::Read(format!("session stdout write failed: {error}"))
                        })?;
                    if shutdown {
                        break;
                    }
                }
                Ok(())
            })
            .map_err(|error| Failure::Read(format!("cannot spawn session thread: {error}")))?
            .join()
            .unwrap_or_else(|_| Err(Failure::Read("session worker thread panicked".to_owned())))
    });

    measurement.counters.set("stage.reused", u64::from(reused));
    match result {
        Ok(()) => Ok(CommandOutcome {
            stdout: Vec::new(),
            stderr: Vec::new(),
            exit_code: exit_status::YES,
            warnings: crate::DiagnosticReports::default(),
        }),
        Err(failure) => Err(failure.into_command_error(prepared.source_map())),
    }
}

/// Entry point for CLI `krs session`, serving over process stdin/stdout.
pub(super) fn execute(
    prepared: &RunDefinition,
    facet: &str,
    request: &SessionRequest,
    sources: &DiagnosticSources,
    reuse: StageReuse<'_>,
    prepare_observer: &PrepareObserver<'_>,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    let reader = std::io::BufReader::new(std::io::stdin());
    let writer = std::io::stdout();
    execute_io(
        prepared,
        facet,
        request,
        sources,
        reuse,
        prepare_observer,
        reader,
        writer,
        measurement,
    )
}
