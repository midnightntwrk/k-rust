//! Newline-delimited JSON native backend session.

use crate::{
    compile::read_ir,
    kore_digest,
    pattern::{self, PatternContext},
};
use k_rust::{
    backend::{
        Backend, ChosenValueOutput, ExecuteRequest, InProcess, LeafState, ProbeRules, ProveRequest,
        ReadingModeArg, SearchRequest, StartReadingArg,
    },
    k_rust_backend::definition::Admission,
    kast::identifier,
    kore::{
        ast::{Pattern, Sort, Symbol},
        parser::{parse_definition, parse_pattern},
    },
};
use krs_exec::{
    ConfigInputs, ProgramInput, ProveOptions, RunOptions, SearchMode, SearchOptions, Semantics,
};
use krs_ir::measure::Timings;
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    error::Error,
    io::{self, BufRead, Write},
    path::Path,
};

/// How every run, search and proof of a gate session reads the parameters of KCore's registry:
/// default, since a conformance gate compares decided answers. A step depending on a parameter
/// takes the reading its default or policy gives and records it (`readings` on the leaf, state
/// or proof), so the answer is reached under that reading and the gate reports it beside the
/// answer; a step at an undecided parameter, or one default mode does not yet take, still stops
/// there taking no reading (an `open-point` cause). No gate operation checks strict stops: that
/// is a utility check of the reading modes, not conformance coverage.
pub const GATE_READING_MODE: ReadingModeArg = ReadingModeArg::Default;

fn required_string<'a>(request: &'a Value, key: &str) -> Result<&'a str, Box<dyn Error>> {
    request
        .get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("request field `{key}` must be a string").into())
}

/// The readings of KCore's registry an `execute` or `search` request's `pattern` rests on
/// (request field `start_readings`): an array of `{"parameter": NAME, "reading": NAME}` as the
/// registry names them, the shape of the `readings` a configure step returns beside its pattern
/// (the napi binding's `kompiledStart`), passed through unchanged. A pattern krust configured is
/// that term only under those readings, so a caller that executes it passes them; absent or
/// null, the pattern is as written and rests on no reading. The run takes each at its start
/// (`ExecuteRequest::start_readings`): the gate's default mode records it on every path. A pair
/// that names no reading of a registry parameter is refused before the run, naming it.
fn start_readings(request: &Value) -> Result<Vec<StartReadingArg>, Box<dyn Error>> {
    match request.get("start_readings") {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(value) => Vec::<StartReadingArg>::deserialize(value).map_err(|error| {
            format!(
                "request field `start_readings` must be an array of \
                 {{\"parameter\", \"reading\"}} objects: {error}"
            )
            .into()
        }),
    }
}

fn execute(
    backend: &mut Backend,
    request: &Value,
) -> Result<(Value, Option<Pattern>), Box<dyn Error>> {
    let max_depth = match request.get("max_depth") {
        None | Some(Value::Null) => None,
        Some(value) => Some(
            value
                .as_u64()
                .ok_or("request field `max_depth` must be an unsigned integer or null")?,
        ),
    };
    let mut execute = ExecuteRequest::new(parse_pattern(required_string(request, "pattern")?)?);
    execute.max_depth = max_depth;
    execute.reading_mode = GATE_READING_MODE;
    execute.start_readings = start_readings(request)?;
    if let Some(value) = request.get("max_simplification_iterations") {
        execute.max_simplification_iterations =
            usize::try_from(value.as_u64().ok_or(
                "request field `max_simplification_iterations` must be an unsigned integer",
            )?)?;
    }
    let mut result = backend.execute_kore(execute)?;
    if !request
        .get("trace")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        for leaf in &mut result.leaves {
            leaf.trace.clear();
        }
    }
    let retained = if request.get("keep").is_some() {
        if result.leaves.len() != 1 {
            return Err(format!(
                "execute with `keep` requires exactly one leaf, got {}",
                result.leaves.len()
            )
            .into());
        }
        Some(result.leaves[0].state.clone())
    } else {
        None
    };
    let output = if retained.is_some() {
        let leaves = result
            .leaves
            .iter()
            .map(|leaf| {
                let mut summary = json!({
                    "reason": leaf.reason, "depth": leaf.depth, "detail": leaf.detail,
                    "trace": leaf.trace,
                });
                // As the full response spells them: the readings the leaf's path took and the
                // stopped step's structured cause, each omitted when absent.
                if !leaf.readings.is_empty() {
                    summary["readings"] = json!(leaf.readings);
                }
                if let Some(cause) = &leaf.cause {
                    summary["cause"] = serde_json::to_value(cause)?;
                }
                Ok(summary)
            })
            .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
        with_marks(
            json!({"modality": result.modality, "leaves": leaves}),
            &result.implementation_chosen_values,
        )
    } else {
        serde_json::to_value(result)?
    };
    Ok((output, retained))
}

/// A retaining response's summary with the open values the run or search read
/// (`implementationChosenValues`), spelled as the full response spells them: omitted when empty.
fn with_marks(mut summary: Value, marks: &[ChosenValueOutput]) -> Value {
    if !marks.is_empty() {
        summary["implementationChosenValues"] = json!(marks);
    }
    summary
}

/// A retaining search response's summary with its marks ([`with_marks`]) and the readings of
/// parameters of KCore's registry the search took (`readings`), each spelled as the full response
/// spells it: omitted when empty.
fn with_search_choices(summary: Value, result: &k_rust::backend::KoreSearchResponse) -> Value {
    let mut summary = with_marks(summary, &result.implementation_chosen_values);
    if !result.readings.is_empty() {
        summary["readings"] = json!(result.readings);
    }
    summary
}

/// A claim whose left-hand side is a disjunction is proven one disjunct per backend request; it
/// holds only if every disjunct does, so its result has the weakest of their statuses, all of
/// their leaves and the sums of their state counts.
fn prove(backend: &mut Backend, request: &Value) -> Result<Value, Box<dyn Error>> {
    let claim = required_string(request, "claim")?;
    let disjuncts = backend.claim_disjuncts(None, claim)?;
    if disjuncts.len() <= 1 {
        let result = backend.prove_kore(ProveRequest {
            claim: Some(claim.to_owned()),
            reading_mode: GATE_READING_MODE,
            ..ProveRequest::default()
        })?;
        return Ok(serde_json::to_value(result)?);
    }
    let mut combined: Option<k_rust::backend::KoreProofResult> = None;
    for selector in disjuncts {
        let result = backend.prove_kore(ProveRequest {
            claim: Some(selector),
            reading_mode: GATE_READING_MODE,
            ..ProveRequest::default()
        })?;
        combined = Some(match combined {
            None => result,
            Some(mut combined) => {
                if status_rank(&result.status) < status_rank(&combined.status) {
                    combined.status = result.status;
                }
                combined.explored_states += result.explored_states;
                combined.unexplored_states += result.unexplored_states;
                combined.leaves.extend(result.leaves);
                combined.trusted_claims.extend(result.trusted_claims);
                combined.trusted_claims.sort();
                combined.trusted_claims.dedup();
                // The claim depends on every provided hook any disjunct's proof evaluated.
                combined.provided_hooks.extend(result.provided_hooks);
                combined
            }
        });
    }
    let mut combined = combined.expect("a disjunctive claim has disjuncts");
    claim.clone_into(&mut combined.claim);
    Ok(serde_json::to_value(combined)?)
}

/// How weak a proof status is: a counterexample before a failure, a failure before an
/// undecided result, and an undecided result before a bound; an unknown status is weakest.
fn status_rank(status: &str) -> u8 {
    match status {
        "disproved" => 1,
        "failed" => 2,
        "indeterminate" => 3,
        "depth-bound" => 4,
        "breadth-bound" => 5,
        "proven" => 6,
        _ => 0,
    }
}

/// A search result and the states a `keep` or `keep_each` request retains.
type SearchOutcome = (Value, Option<Vec<Pattern>>);

fn search(backend: &mut Backend, request: &Value) -> Result<SearchOutcome, Box<dyn Error>> {
    let limit = |key: &str| -> Result<Option<u64>, Box<dyn Error>> {
        match request.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(value) => Ok(Some(value.as_u64().ok_or_else(|| {
                format!("request field `{key}` must be an unsigned integer or null")
            })?)),
        }
    };
    let mut search = SearchRequest::new(parse_pattern(required_string(request, "pattern")?)?);
    search.max_depth = limit("max_depth")?;
    search.max_results = limit("max_results")?.map(usize::try_from).transpose()?;
    search.reading_mode = GATE_READING_MODE;
    search.start_readings = start_readings(request)?;
    let result = backend.search_kore(search)?;
    if request.get("keep_each").is_some() {
        let retained = result
            .states
            .iter()
            .map(|state| state.state.clone())
            .collect::<Vec<_>>();
        return Ok((
            with_search_choices(
                json!({"modality": result.modality, "states": result.states.len()}),
                &result,
            ),
            Some(retained),
        ));
    }
    if request.get("keep").is_some() {
        if result.states.len() != 1 {
            return Err(format!(
                "search with `keep` requires exactly one result state, got {}",
                result.states.len()
            )
            .into());
        }
        let retained = result.states[0].state.clone();
        Ok((
            with_search_choices(
                json!({"modality": result.modality, "states": result.states.len()}),
                &result,
            ),
            Some(vec![retained]),
        ))
    } else {
        Ok((serde_json::to_value(result)?, None))
    }
}

fn optional_u64(request: &Value, key: &str) -> Result<Option<u64>, Box<dyn Error>> {
    match request.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(value) => Ok(Some(value.as_u64().ok_or_else(|| {
            format!("request field `{key}` must be an unsigned integer or null")
        })?)),
    }
}

/// The `krs run` inputs of an `exec.*` request: `program` (text) with optional `program_name`, and `variables` (an object of `-c` bindings).
fn printed_value(printed: &krs_exec::Printed) -> Value {
    json!({
        "text": printed.text,
        "warnings": printed.warnings.iter().map(ToString::to_string).collect::<Vec<_>>(),
    })
}

fn config_inputs(request: &Value) -> Result<ConfigInputs, Box<dyn Error>> {
    let program = match request.get("program") {
        None | Some(Value::Null) => None,
        Some(value) => Some(ProgramInput {
            name: request
                .get("program_name")
                .and_then(Value::as_str)
                .unwrap_or("<program>")
                .to_owned(),
            text: value
                .as_str()
                .ok_or("request field `program` must be a string")?
                .to_owned(),
        }),
    };
    let variables = match request.get("variables") {
        None | Some(Value::Null) => Vec::new(),
        Some(value) => value
            .as_object()
            .ok_or("request field `variables` must be an object")?
            .iter()
            .map(|(name, text)| {
                text.as_str()
                    .map(|text| (name.clone(), text.into()))
                    .ok_or_else(|| format!("variable `{name}` must be surface text"))
            })
            .collect::<Result<_, _>>()?,
    };
    Ok(ConfigInputs {
        program,
        variables,
        stdin: None,
    })
}

/// A session with at most one loaded definition.
#[derive(Default)]
pub struct Session {
    semantics: Option<Semantics>,
    patterns: Option<PatternContext>,
    states: BTreeMap<String, Pattern>,
    load_attempted: bool,
}

impl Session {
    /// Create an unloaded session.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Process one request, returning a response or a fatal protocol error.
    ///
    /// Operation failures are returned as response errors and preserve the session.
    ///
    /// # Errors
    ///
    /// Returns an error for a protocol violation.
    pub fn dispatch(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let id = required_string(request, "id")?.to_owned();
        let operation = required_string(request, "operation")?;
        if !matches!(
            operation,
            "definition.load"
                | "configure"
                | "execute"
                | "search"
                | "prove"
                | "exec.run"
                | "exec.search"
                | "exec.prove"
                | "term.unparse"
                | "kore.read"
                | "function.apply"
                | "kore.digest"
                | "kore.attributes"
                | "kore.instances"
                | "k.load"
                | "ir.query"
                | "registration.table"
                | "expansion.digest"
                | "kast.normalize"
                | "kast.project"
                | "kast.frontier"
                | "kast.inspect"
                | "observe"
                | "expect"
        ) {
            return Err(format!("unsupported operation `{operation}`").into());
        }
        if self.semantics.is_none()
            && !matches!(
                operation,
                "definition.load"
                    | "kore.digest"
                    | "kore.attributes"
                    | "kore.instances"
                    | "k.load"
                    | "ir.query"
                    | "registration.table"
                    | "expansion.digest"
                    | "kast.normalize"
                    | "kast.project"
                    | "kast.frontier"
                    | "kast.inspect"
            )
        {
            return Err(format!("operation `{operation}` before definition.load").into());
        }
        if self.load_attempted && operation == "definition.load" {
            return Err("definition.load may occur only once".into());
        }
        if operation == "definition.load" {
            self.load_attempted = true;
        }
        let result: Result<Value, Box<dyn Error>> = match operation {
            "definition.load" => self.load(request),
            "configure" => self.configure(request),
            "execute" => self.execute(request),
            "search" => self.search(request),
            "prove" => prove(self.backend()?, request),
            "exec.run" => self.exec_run(request),
            "exec.search" => self.exec_search(request),
            "exec.prove" => self.exec_prove(request),
            "term.unparse" => self.unparse(request),
            "kore.read" => self.read(request),
            "function.apply" => self.apply(request),
            "kore.digest" => Self::digest(request),
            "kore.attributes" => Self::attributes(request),
            "kore.instances" => Self::instances(request),
            "k.load" => Self::load_source(request),
            "ir.query" => crate::ir_query::dispatch(request),
            "registration.table" | "expansion.digest" => crate::registration::dispatch(request),
            "kast.normalize" | "kast.project" | "kast.frontier" | "kast.inspect" => {
                crate::kast::dispatch(operation, request).map_err(Into::into)
            }
            "observe" => self.observe(request),
            "expect" => self.expect(request),
            _ => unreachable!("validated operation"),
        };
        Ok(match result {
            Ok(value) => json!({"id": id, "result": value}),
            Err(error) => json!({"id": id, "error": {"message": error.to_string()}}),
        })
    }

    fn backend(&mut self) -> Result<&mut Backend, Box<dyn Error>> {
        Ok(self
            .semantics
            .as_mut()
            .ok_or("backend not loaded")?
            .backend_mut())
    }

    fn semantics(&mut self) -> Result<&mut Semantics, Box<dyn Error>> {
        Ok(self.semantics.as_mut().ok_or("definition not loaded")?)
    }

    fn load(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let module = required_string(request, "module")?;
        if request.get("kore").is_some() {
            return Err("definition.load does not accept `kore`".into());
        }
        let path = required_string(request, "definition_ir")?;
        let mut timings = Timings::disabled();
        let definition_ir = read_ir(&mut timings, Path::new(path))?;
        let semantics = Semantics::compile_with(&definition_ir, None, &mut timings).map_err(
            |error| match error {
                krs_exec::ExecError::Compile(error) => format!("{error:#?}"),
                error => error.to_string(),
            },
        )?;
        if semantics.main_module() != module {
            return Err(format!(
                "Definition IR main module is `{}`, not requested `{module}`",
                semantics.main_module()
            )
            .into());
        }
        let patterns =
            PatternContext::from_definition(&parse_definition(semantics.definition_kore())?)?
                .with_frontend_cells(semantics.frontend_definition())?;
        let digest = format!(
            "{:x}",
            Sha256::digest(semantics.definition_kore().as_bytes())
        );
        self.semantics = Some(semantics);
        self.patterns = Some(patterns);
        Ok(json!({
            "module": module,
            "definition_kore_sha256": digest,
        }))
    }

    fn configure(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let variables = request
            .get("variables")
            .and_then(Value::as_object)
            .ok_or("request field `variables` must be an object")?;
        self.semantics()?.configure_surface(variables)
    }

    /// `krs run` through `krs-exec`: configure from `program` and `variables`, then run with `depth` and `trace`.
    /// With `print` `"pretty"` and `KRS_CHECK_PRINTS=1`, the printed state is read back as `krs run` reads it back.
    fn exec_run(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let inputs = config_inputs(request)?;
        let options = RunOptions {
            depth: optional_u64(request, "depth")?,
            trace: request
                .get("trace")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            reading_mode: GATE_READING_MODE,
            ..RunOptions::default()
        };
        let pretty = match request.get("print") {
            None | Some(Value::Null) => false,
            Some(Value::String(style)) if style == "pretty" => true,
            Some(other) => {
                return Err(
                    format!("request field `print` must be \"pretty\", not {other}").into(),
                );
            }
        };
        let semantics = self.semantics()?;
        let state = semantics.configure(&inputs)?;
        let report = semantics.run(&state, options)?;
        let mut value = serde_json::to_value(&report)?;
        if pretty {
            value["printed"] = printed_value(&semantics.unparse(&report.state, false));
            // As `krs run` does under the variable: a print that does not read back as the state
            // fails the request.
            if std::env::var_os("KRS_CHECK_PRINTS").as_deref() == Some(std::ffi::OsStr::new("1")) {
                let failures = semantics
                    .check_prints(&report.state)?
                    .into_iter()
                    .filter_map(|(_, read)| match read {
                        krs_exec::ReadBack::Fails(failure) => Some(failure),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                if !failures.is_empty() {
                    return Err(format!(
                        "KRS_CHECK_PRINTS: a printed state does not read back as the state:\n  {}",
                        failures.join("\n  ")
                    )
                    .into());
                }
            }
        }
        Ok(value)
    }

    /// `krs parse --output program` (`mode` `"program"`, with `program` text and an optional `sort`),
    /// or `--output pretty` of a KORE pattern (`mode` `"pretty"`, with `kore` text).
    /// With `KRS_CHECK_PRINTS=1`, a program's print is read back as `krs parse --output program`
    /// reads it back.
    fn unparse(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let color = request
            .get("color")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let semantics = self.semantics()?;
        let printed = match required_string(request, "mode")? {
            "program" => {
                let input = ProgramInput {
                    name: request
                        .get("program_name")
                        .and_then(Value::as_str)
                        .unwrap_or("<program>")
                        .to_owned(),
                    text: required_string(request, "program")?.to_owned(),
                };
                let sort = request.get("sort").and_then(Value::as_str);
                let printed = semantics.unparse_program(sort, &input, color)?;
                if std::env::var_os("KRS_CHECK_PRINTS").as_deref()
                    == Some(std::ffi::OsStr::new("1"))
                    && let krs_exec::ReadBack::Fails(failure) =
                        semantics.read_back_program(sort, &input, &printed)?
                {
                    return Err(format!(
                        "KRS_CHECK_PRINTS: a printed program does not read back as the program:\n  {failure}"
                    )
                    .into());
                }
                printed
            }
            "pretty" => {
                let pattern = parse_pattern(required_string(request, "kore")?)?;
                let term = semantics.term(pattern)?;
                semantics.unparse(&term, color)
            }
            other => return Err(format!("unknown unparse mode `{other}`").into()),
        };
        Ok(printed_value(&printed))
    }

    /// `krs search` through `krs-exec`.
    fn exec_search(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let inputs = config_inputs(request)?;
        let mode = match request.get("mode") {
            None | Some(Value::Null) => SearchMode::Final,
            Some(value) => {
                let name = value
                    .as_str()
                    .ok_or("request field `mode` must be a string")?;
                SearchMode::ALL
                    .into_iter()
                    .find(|mode| mode.as_str() == name)
                    .ok_or_else(|| format!("unknown search mode `{name}`"))?
            }
        };
        let options = SearchOptions {
            mode,
            depth: optional_u64(request, "depth")?,
            max_solutions: optional_u64(request, "max_solutions")?
                .map(usize::try_from)
                .transpose()?,
            trace: request
                .get("trace")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            reading_mode: GATE_READING_MODE,
        };
        let semantics = self.semantics()?;
        let state = semantics.configure(&inputs)?;
        Ok(serde_json::to_value(semantics.search(&state, options)?)?)
    }

    /// `krs prove` through `krs-exec`: `module` (an author spec module, KF-041; absent proves the
    /// generated `<MAIN>-SPEC`), `claims` (labels; empty proves every claim), and `depth`.
    fn exec_prove(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let claims = match request.get("claims") {
            None | Some(Value::Null) => Vec::new(),
            Some(value) => value
                .as_array()
                .ok_or("request field `claims` must be an array")?
                .iter()
                .map(|label| {
                    label
                        .as_str()
                        .map(str::to_owned)
                        .ok_or("claim labels must be strings")
                })
                .collect::<Result<_, _>>()?,
        };
        let module = match request.get("module") {
            None | Some(Value::Null) => None,
            Some(_) => Some(required_string(request, "module")?.to_owned()),
        };
        let options = ProveOptions {
            module,
            claims,
            depth: optional_u64(request, "depth")?,
            claim_timeout: None,
            reading_mode: GATE_READING_MODE,
        };
        Ok(serde_json::to_value(self.semantics()?.prove(&options)?)?)
    }

    fn execute(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let keep = request
            .get("keep")
            .map(|_| required_string(request, "keep"))
            .transpose()?;
        let (result, state) = execute(self.backend()?, request)?;
        if let (Some(name), Some(state)) = (keep, state) {
            self.states.insert(name.to_owned(), state);
        }
        Ok(result)
    }

    fn read(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let name = required_string(request, "keep")?;
        let state = parse_pattern(required_string(request, "text")?)?;
        self.states.insert(name.to_owned(), state);
        Ok(json!({"state": name}))
    }

    /// Apply a function of a whole state to the retained state `state`.
    ///
    /// `function` is the K label of a function the definition declares with one argument, of
    /// the state's sort, `sort` the K sort of its values, which must be the one the definition
    /// declares, and `cell` names the state's computation cell.
    /// The backend holds the state as the end of a run of no step from it, and evaluates the
    /// application over the state it holds (`Backend::apply_to_held`).
    /// `keep` retains the state with the cell holding one item, the application's value, so an
    /// `expect` on the cell reads the value as surface text of the cell's sort.
    /// `write`, when present, names a file that receives the KORE text of the state with the
    /// cell holding one item, the application itself, followed by a newline: a run from that
    /// pattern evaluates the same application of the same function to the same state.
    /// Both patterns are built from the parsed state, whose other nodes they keep.
    fn apply(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let function = required_string(request, "function")?;
        let cell = required_string(request, "cell")?;
        let keep = required_string(request, "keep")?.to_owned();
        let write = request
            .get("write")
            .map(|_| required_string(request, "write"))
            .transpose()?;
        let sort = required_string(request, "sort")?;
        let state = self.state(request)?.clone();
        let patterns = self
            .patterns
            .as_ref()
            .ok_or("definition metadata not loaded")?;
        let backend = self
            .semantics
            .as_mut()
            .ok_or("backend not loaded")?
            .backend_mut();
        let applied = apply_function(backend, patterns, &state, function, sort, cell)?;
        if let Some(path) = write {
            std::fs::write(path, format!("{}\n", applied.application))
                .map_err(|error| format!("cannot write {path}: {error}"))?;
        }
        let text = applied.value.to_string();
        self.states.insert(keep.clone(), applied.valued);
        Ok(json!({"state": keep, "value": text}))
    }

    fn search(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let keep = request
            .get("keep")
            .map(|_| required_string(request, "keep"))
            .transpose()?
            .map(str::to_owned);
        let keep_each = request
            .get("keep_each")
            .map(|_| required_string(request, "keep_each"))
            .transpose()?
            .map(str::to_owned);
        if keep.is_some() && keep_each.is_some() {
            return Err("search accepts `keep` or `keep_each`, not both".into());
        }
        let (result, states) = search(self.backend()?, request)?;
        if let Some(states) = states {
            if let Some(name) = keep {
                self.states
                    .insert(name, states.into_iter().next().expect("one kept state"));
            } else if let Some(prefix) = keep_each {
                for (index, state) in states.into_iter().enumerate() {
                    self.states.insert(format!("{prefix}{index}"), state);
                }
            }
        }
        Ok(result)
    }

    fn digest(request: &Value) -> Result<Value, Box<dyn Error>> {
        let kore = Path::new(required_string(request, "kore")?);
        let semantics = Path::new(required_string(request, "semantics")?);
        Ok(json!({"sha256": kore_digest::digest_file(kore, semantics)?}))
    }

    fn attributes(request: &Value) -> Result<Value, Box<dyn Error>> {
        let kore = Path::new(required_string(request, "kore")?);
        let strings = |field: &str| -> Result<Vec<String>, Box<dyn Error>> {
            request
                .get(field)
                .and_then(Value::as_array)
                .ok_or_else(|| format!("request field `{field}` must be an array"))?
                .iter()
                .map(|value| {
                    value.as_str().map(str::to_owned).ok_or_else(|| {
                        format!("request field `{field}` must contain strings").into()
                    })
                })
                .collect()
        };
        let symbols = crate::kore_attributes::symbol_attributes(
            kore,
            &strings("labels")?,
            &strings("attributes")?,
        )?;
        let overloads = crate::kore_attributes::overload_axioms(kore)?;
        Ok(json!({"symbols": symbols, "overloads": overloads}))
    }

    fn instances(request: &Value) -> Result<Value, Box<dyn Error>> {
        let kore = Path::new(required_string(request, "kore")?);
        let labels = request
            .get("labels")
            .and_then(Value::as_array)
            .ok_or("request field `labels` must be an array")?
            .iter()
            .map(|value| {
                value
                    .as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| "request field `labels` must contain strings".into())
            })
            .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
        let instances = crate::kore_attributes::symbol_instances(kore, &labels)?;
        Ok(json!({"instances": instances}))
    }

    /// Loads a K source file with k-rust's outer loader, as Java's `kompile`
    /// reads one, and reports whether it loads or the loader's error. A
    /// `requires` names a builtin source or a file beside the entry; like
    /// Java K's prelude, `domains.md` is always required.
    fn load_source(request: &Value) -> Result<Value, Box<dyn Error>> {
        let entry = Path::new(required_string(request, "entry")?);
        let main_module = required_string(request, "main_module")?;
        let directory = entry
            .parent()
            .ok_or("request field `entry` must name a file")?
            .to_path_buf();
        let name = entry
            .file_name()
            .and_then(std::ffi::OsStr::to_str)
            .ok_or("request field `entry` must name a UTF-8 file")?;
        let source = k_rust::outer::ResolvedSource::new(
            "krs-gate://k-load.k",
            format!("requires \"domains.md\"\nrequires {name:?}\n"),
        );
        let mut resolver = |_: &str, required: &str| {
            k_rust::builtin::embedded(required).map_or_else(
                || {
                    let path = directory.join(required);
                    std::fs::read_to_string(&path)
                        .map(|text| {
                            k_rust::outer::ResolvedSource::new(path.display().to_string(), text)
                        })
                        .map_err(|error| format!("cannot read {}: {error}", path.display()))
                },
                Ok,
            )
        };
        Ok(
            match k_rust::outer::load(source, main_module, &mut resolver) {
                Ok(_) => json!({"loaded": true}),
                Err(error) => json!({"loaded": false, "error": error.to_string()}),
            },
        )
    }

    fn state(&self, request: &Value) -> Result<&Pattern, Box<dyn Error>> {
        let name = required_string(request, "state")?;
        self.states
            .get(name)
            .ok_or_else(|| format!("unknown retained state `{name}`").into())
    }

    fn observe(&self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let names = request
            .get("cells")
            .and_then(Value::as_array)
            .ok_or("request field `cells` must be an array")?;
        let context = self
            .patterns
            .as_ref()
            .ok_or("definition metadata not loaded")?;
        let state = self.state(request)?;
        let mut cells = serde_json::Map::new();
        for name in names {
            let name = name.as_str().ok_or("cell names must be strings")?;
            let cell_value = context.normalize(pattern::cell(state, name)?.clone());
            cells.insert(
                name.to_owned(),
                json!({"kore": cell_value.to_string(), "size": context.cell_collection_size(name, &cell_value)}),
            );
        }
        Ok(Value::Object(cells))
    }

    fn expect(&mut self, request: &Value) -> Result<Value, Box<dyn Error>> {
        let cell_name = required_string(request, "cell")?;
        let fields = ["text", "size", "head"]
            .into_iter()
            .filter(|field| request.get(*field).is_some())
            .collect::<Vec<_>>();
        if fields.len() != 1 {
            return Err("expect requires exactly one of `text`, `size`, or `head`".into());
        }
        let context = self
            .patterns
            .as_ref()
            .ok_or("definition metadata not loaded")?;
        let actual = context.normalize(pattern::cell(self.state(request)?, cell_name)?.clone());
        if let Some(size) = request.get("size") {
            let expected = size
                .as_u64()
                .ok_or("expect size must be an unsigned integer")?;
            let count = context
                .cell_collection_size(cell_name, &actual)
                .ok_or_else(|| {
                    format!(
                        "<{cell_name}> is not a collection (declared sort {:?})",
                        context.cell_sort(cell_name)
                    )
                })?;
            return Ok(
                json!({"met": u64::try_from(count)? == expected, "expected": expected.to_string(), "actual": count.to_string()}),
            );
        }
        let head = fields[0] == "head";
        let source = required_string(request, fields[0])?;
        let sort = context
            .cell_sort(cell_name)
            .ok_or_else(|| format!("unknown cell <{cell_name}>"))?
            .clone();
        let configuration = self.semantics()?.configuration_mut();
        let expected = if head {
            configuration.parse_head(cell_name, source)?
        } else {
            configuration.parse_cell(cell_name, &sort, source)?
        };
        let expected = self
            .patterns
            .as_ref()
            .ok_or("definition metadata not loaded")?
            .normalize(expected);
        let actual = if head {
            if let Pattern::Application { symbol, arguments } = &actual
                && symbol.name == "kseq"
                && let [first, _] = arguments.as_slice()
            {
                first.clone()
            } else {
                return Err(format!("<{cell_name}> does not contain a K sequence head").into());
            }
        } else {
            actual
        };
        let met = expected == actual || float_text(&expected) == float_text(&actual);
        Ok(json!({"met": met, "expected": expected.to_string(), "actual": actual.to_string()}))
    }
}

/// A function applied to a state ([`apply_function`]).
struct Applied {
    /// The state with its computation cell holding one item, the application.
    application: Pattern,
    /// The application's value.
    value: Pattern,
    /// The state with its computation cell holding one item, the value.
    valued: Pattern,
}

/// Apply `function`, the K label of a function of one argument with values of the K sort
/// `stated`, to `state`, whose computation cell is `cell`.
///
/// The backend holds `state` as the one end of a run of no step from it, and evaluates the
/// application over the state it holds.
fn apply_function(
    backend: &mut Backend,
    patterns: &PatternContext,
    state: &Pattern,
    function: &str,
    stated: &str,
    cell: &str,
) -> Result<Applied, Box<dyn Error>> {
    let name = identifier::encode_label(function);
    let sort = patterns.unary_result(&name).ok_or_else(|| {
        format!("`{function}` is not declared with one argument and no sort variable")
    })?;
    if !matches!(
        sort,
        Sort::Application { name, arguments }
            if arguments.is_empty() && *name == identifier::encode_sort_name(stated)
    ) {
        return Err(format!("`{function}` has values of sort {sort}, not `{stated}`").into());
    }
    let application = Pattern::Application {
        symbol: Symbol {
            name: name.clone(),
            sort_parameters: Vec::new(),
        },
        arguments: vec![state.clone()],
    };
    let application = pattern::with_computation(state, cell, application, sort)?;
    let mut none = ExecuteRequest::new(state.clone());
    none.max_depth = Some(0);
    let mut ends = backend
        .execute_kore_held(none, ProbeRules::default(), InProcess::default())?
        .leaves;
    let held = match (ends.pop().map(|leaf| leaf.state), ends.is_empty()) {
        (Some(LeafState::Held(held)), true) => held,
        (Some(LeafState::Kore(_)), true) => {
            return Err("the state has constraints, so the backend does not hold it".into());
        }
        (end, _) => {
            return Err(format!(
                "a run of no step from the state has {} ends, not one",
                ends.len() + usize::from(end.is_some())
            )
            .into());
        }
    };
    // The run above admitted the state's pattern, and the entry checks the application.
    let value = backend.apply_to_held(None, &name, &held, Admission::Unverified)?;
    let valued = pattern::with_computation(state, cell, value.clone(), sort)?;
    Ok(Applied {
        application,
        value,
        valued,
    })
}

/// The KORE text of `pattern` with each binary32 and binary64 Float domain
/// value as K's LLVM runtime prints it, so a native result compares by value
/// with the literal an expectation spells (k-rust writes its own canonical
/// Float token, `1.5000000000000000e+00p53x11` for `1.5`).
fn float_text(pattern: &Pattern) -> String {
    const FLOAT: &str = "\\dv{SortFloat{}}(\"";
    let text = pattern.to_string();
    let mut output = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(start) = rest.find(FLOAT) {
        let (before, after) = rest.split_at(start + FLOAT.len());
        output.push_str(before);
        let end = after.find('"').unwrap_or(after.len());
        let (token, tail) = after.split_at(end);
        match krs_unparse::llvm_float_text(token) {
            Some(printed) => output.push_str(&printed),
            None => output.push_str(token),
        }
        rest = tail;
    }
    output.push_str(rest);
    output
}

/// Serve a session using the given input and output streams.
///
/// A protocol violation terminates the stream with an error.
///
/// # Errors
///
/// Returns an error for invalid input, a protocol violation, or failed output.
pub fn serve<R: BufRead, W: Write>(input: R, mut output: W) -> Result<(), Box<dyn Error>> {
    let mut session = Session::new();
    for line in input.lines() {
        let line = line?;
        let mut decoder = serde_json::Deserializer::from_str(&line);
        decoder.disable_recursion_limit();
        let request = Value::deserialize(&mut decoder)?;
        decoder.end()?;
        let response = session.dispatch(&request)?;
        serde_json::to_writer(&mut output, &response)?;
        output.write_all(b"\n")?;
        output.flush()?;
    }
    Ok(())
}

/// Run a session on standard input and standard output in a 64 MiB stack worker.
///
/// # Errors
///
/// Returns an error when the worker or session fails.
pub fn run() -> Result<(), Box<dyn Error>> {
    let result = std::thread::Builder::new()
        .name("krs-native-backend".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let stdin = io::stdin();
            let stdout = io::stdout();
            serve(stdin.lock(), io::BufWriter::new(stdout.lock()))
                .map_err(|error| error.to_string())
        })?
        .join()
        .map_err(|_| "native backend thread panicked")?;
    result.map_err(Into::into)
}

#[cfg(test)]
mod tests {
    use super::{Session, apply_function, execute, float_text, prove, search};
    use crate::pattern::PatternContext;
    use k_rust::{
        backend::{Backend, BackendOptions, ExecuteRequest, ProveRequest, SearchRequest},
        kore::{
            json as kore_json,
            parser::{parse_definition, parse_pattern},
        },
    };
    use serde_json::{Value, json};

    /// `a` rewrites to `b` and `b` to `c`, with the claim that `a` reaches `c`.
    fn chain_backend() -> Backend {
        let definition = r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
                alias weakExistsFinally{S}(S) : S
                    where weakExistsFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()), \and{SortS{}}(b{}(), \top{SortS{}}())
                ) [label{}("a-to-b")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(b{}(), \top{SortS{}}()), \and{SortS{}}(c{}(), \top{SortS{}}())
                ) [label{}("b-to-c")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(\top{SortS{}}(), a{}()),
                    weakExistsFinally{SortS{}}(\and{SortS{}}(c{}(), \top{SortS{}}()))
                ) [label{}("reaches-c")]
            endmodule []"#;
        Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
    }

    /// The JSON text a facade `_json` method wrote, read back.
    fn text(json: &str) -> Value {
        serde_json::from_str(json).unwrap()
    }

    /// A raw `execute`, `search` or `prove` answers the backend's result as the facade's JSON
    /// text form writes it for the same request, and a retained state is the result's state as
    /// that text writes it: the gate serializes the pattern results with serde, and a pattern
    /// serializes as its KORE JSON.
    #[test]
    fn raw_responses_are_the_facade_json_text() {
        let a = || parse_pattern("a{}()").unwrap();
        let request =
            json!({"id": "run", "operation": "execute", "pattern": "a{}()", "trace": true});
        let (full, retained) = execute(&mut chain_backend(), &request).unwrap();
        assert!(retained.is_none());
        let expected = text(
            &chain_backend()
                .execute_json(ExecuteRequest::new(a()))
                .unwrap(),
        );
        assert_eq!(full, expected);
        let mut keep = request.clone();
        keep["keep"] = json!("final");
        let (_, retained) = execute(&mut chain_backend(), &keep).unwrap();
        let state = kore_json::from_str(&expected["leaves"][0]["state"].to_string()).unwrap();
        assert_eq!(retained, Some(state));

        let request = json!({"id": "search", "operation": "search", "pattern": "a{}()"});
        let (full, retained) = search(&mut chain_backend(), &request).unwrap();
        assert!(retained.is_none());
        let expected = text(
            &chain_backend()
                .search_json(SearchRequest::new(a()))
                .unwrap(),
        );
        assert_eq!(full, expected);
        let mut keep = request.clone();
        keep["keep_each"] = json!("final#");
        let (_, retained) = search(&mut chain_backend(), &keep).unwrap();
        let states = expected["states"]
            .as_array()
            .unwrap()
            .iter()
            .map(|state| kore_json::from_str(&state["state"].to_string()).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(retained, Some(states));

        let request = json!({"id": "prove", "operation": "prove", "claim": "reaches-c"});
        let full = prove(&mut chain_backend(), &request).unwrap();
        let expected = text(
            &chain_backend()
                .prove_json(ProveRequest {
                    claim: Some("reaches-c".into()),
                    ..ProveRequest::default()
                })
                .unwrap(),
        );
        assert_eq!(full["status"], "proven");
        assert_eq!(full, expected);
    }

    /// A function of a state is evaluated at the state, and both patterns built from it hold one
    /// item in the computation cell: the application, and its value.
    #[test]
    fn a_function_is_applied_to_a_state() {
        let definition = r#"[]
            module MAIN
                sort SortK{} []
                sort SortKItem{} []
                sort SortTop{} []
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}()]
                symbol dotk{}() : SortK{} [constructor{}(), functional{}()]
                symbol Lblhalt{}() : SortKItem{} [constructor{}(), functional{}()]
                symbol Lblstop{}() : SortKItem{} [constructor{}(), functional{}()]
                symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortTop{} [constructor{}(), functional{}()]
                symbol Lblreason{}(SortTop{}) : SortKItem{} [function{}()]
                symbol Lblpair{}(SortTop{}, SortTop{}) : SortKItem{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(
                        \in{SortTop{}, R}(
                            X0:SortTop{}, Lbl'-LT-'k'-GT-'{}(kseq{}(Lblhalt{}(), K:SortK{}))
                        ),
                        \top{R}()
                    )),
                    \equals{SortKItem{}, R}(
                        Lblreason{}(X0:SortTop{}), \and{SortKItem{}}(Lblstop{}(), \top{SortKItem{}}())
                    )
                ) [label{}("reason")]
            endmodule []"#;
        let mut backend = Backend::new(definition, "MAIN", BackendOptions::default()).unwrap();
        let patterns =
            PatternContext::from_definition(&parse_definition(definition).unwrap()).unwrap();
        let state = parse_pattern("Lbl'-LT-'k'-GT-'{}(kseq{}(Lblhalt{}(), dotk{}()))").unwrap();
        let applied =
            apply_function(&mut backend, &patterns, &state, "reason", "KItem", "k").unwrap();
        assert_eq!(
            applied.application,
            parse_pattern(
                "Lbl'-LT-'k'-GT-'{}(kseq{}(Lblreason{}(Lbl'-LT-'k'-GT-'{}(kseq{}(Lblhalt{}(), dotk{}()))), dotk{}()))"
            )
            .unwrap()
        );
        assert_eq!(applied.value, parse_pattern("Lblstop{}()").unwrap());
        assert_eq!(
            applied.valued,
            parse_pattern("Lbl'-LT-'k'-GT-'{}(kseq{}(Lblstop{}(), dotk{}()))").unwrap()
        );
        // A run from the written pattern ends with the value in the cell.
        let run = backend
            .execute_kore(ExecuteRequest::new(applied.application))
            .unwrap();
        assert_eq!(run.leaves.len(), 1);
        assert_eq!(run.leaves[0].state, applied.valued);
        for (function, sort, message) in [
            (
                "reason",
                "K",
                "`reason` has values of sort SortKItem{}, not `K`",
            ),
            (
                "pair",
                "KItem",
                "`pair` is not declared with one argument and no sort variable",
            ),
            (
                "halt",
                "KItem",
                "`halt` is not declared with one argument and no sort variable",
            ),
        ] {
            let error = apply_function(&mut backend, &patterns, &state, function, sort, "k")
                .err()
                .unwrap();
            assert_eq!(error.to_string(), message);
        }
        assert!(apply_function(&mut backend, &patterns, &state, "reason", "KItem", "n").is_err());
    }

    #[test]
    fn float_expectations_compare_by_value() {
        let native = parse_pattern(
            r#"inj{SortFloat{}, SortKItem{}}(\dv{SortFloat{}}("-1.5000000000000000e+00p53x11"))"#,
        )
        .unwrap();
        let expected = parse_pattern(
            r#"inj{SortFloat{}, SortKItem{}}(\dv{SortFloat{}}("-0.15000000000000000e1"))"#,
        )
        .unwrap();
        let other = parse_pattern(
            r#"inj{SortFloat{}, SortKItem{}}(\dv{SortFloat{}}("0.15000000000000000e1"))"#,
        )
        .unwrap();
        assert_eq!(float_text(&native), float_text(&expected));
        assert_ne!(float_text(&native), float_text(&other));
    }

    fn search_backend() -> Backend {
        let definition = r#"[]
            module MAIN
                sort SortState{} []
                symbol initial{}() : SortState{} [constructor{}()]
                symbol left{}() : SortState{} [constructor{}()]
                symbol right{}() : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()), left{}()
                ) [label{}("left")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()), right{}()
                ) [label{}("right")]
            endmodule []"#;
        Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
    }

    /// One step from `initial` to `done` of `Float2Int(2.5)`: the tie's rounding is open
    /// (`float-rounding`), so the step reads a value k-rust picks and marks.
    fn marked_backend() -> Backend {
        let definition = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
                sort SortState{} []
                hooked-symbol LblFloat2Int{}(SortFloat{}) : SortInt{}
                    [function{}(), hook{}("FLOAT.float2int")]
                symbol initial{}() : SortState{} [constructor{}()]
                symbol done{}(SortInt{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    done{}(LblFloat2Int{}(\dv{SortFloat{}}("2.5")))
                ) [label{}("tie")]
            endmodule []"#;
        Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
    }

    #[test]
    fn retaining_responses_keep_the_open_values_the_run_read() {
        let marks = json!([{
            "hook": "FLOAT.float2int", "class": "float-rounding", "row": "float-rounding"
        }]);
        let mut backend = marked_backend();
        let request = json!({"id": "run", "operation": "execute", "pattern": "initial{}()"});
        let (full, _) = execute(&mut backend, &request).unwrap();
        assert_eq!(full["implementationChosenValues"], marks);
        let mut keep = request.clone();
        keep["keep"] = json!("case");
        let (kept, retained) = execute(&mut backend, &keep).unwrap();
        assert!(retained.is_some());
        assert_eq!(kept["implementationChosenValues"], marks);
        for (key, value) in [("keep", "search"), ("keep_each", "search#")] {
            let (result, _) = search(
                &mut backend,
                &json!({"id": "search", "operation": "search", "pattern": "initial{}()", key: value}),
            )
            .unwrap();
            assert_eq!(result["implementationChosenValues"], marks, "{key}");
        }
        // An unmarked run's retaining response has no list, as its full response has none.
        let (kept, _) = execute(
            &mut search_backend(),
            &json!({"id": "run", "operation": "execute", "pattern": "left{}()", "keep": "case"}),
        )
        .unwrap();
        assert!(kept.get("implementationChosenValues").is_none());
    }

    /// One step from `initial` to `done` of `Set2List` of a two-item `Set` of `KItem`s: the
    /// listing's order is the parameter collection-member-order, whose default reading,
    /// `value-order`, the step takes.
    fn reading_backend() -> Backend {
        let definition = r#"[]
            module MAIN
                sort SortKItem{} []
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Value:SortKItem{},
                    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
                    [subsort{SortInt{}, SortKItem{}}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()),
                     concat{}(Lbl'Unds'List'Unds'{}())]
                hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
                hooked-symbol setToList{}(SortSet{}) : SortList{}
                    [function{}(), total{}(), hook{}("SET.set2list")]
                sort SortState{} []
                symbol initial{}() : SortState{} [constructor{}()]
                symbol done{}(SortList{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(initial{}(), \top{SortState{}}()),
                    done{}(setToList{}(setConcat{}(
                        setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))),
                        setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")))
                    )))
                ) [label{}("list")]
            endmodule []"#;
        Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
    }

    /// A gate session runs in default mode: a step at collection-member-order takes the reading
    /// and records it, rather than stopping there, and every response, retaining or full, reports
    /// the reading as the full response spells it: on each execute leaf, and on the search.
    #[test]
    fn gate_runs_take_and_report_default_readings() {
        let reading = json!([{"parameter": "collection-member-order", "reading": "value-order"}]);
        let mut backend = reading_backend();
        let request = json!({"id": "run", "operation": "execute", "pattern": "initial{}()"});
        let (full, _) = execute(&mut backend, &request).unwrap();
        let [leaf] = full["leaves"].as_array().unwrap().as_slice() else {
            panic!("one leaf: {full:#}");
        };
        assert_eq!(leaf["readings"], reading, "{full:#}");
        assert!(leaf.get("cause").is_none(), "{full:#}");
        assert_eq!(leaf["depth"], 1, "{full:#}");
        let mut keep = request.clone();
        keep["keep"] = json!("list");
        let (kept, retained) = execute(&mut backend, &keep).unwrap();
        assert!(retained.is_some());
        assert_eq!(kept["leaves"][0]["readings"], reading, "{kept:#}");
        for (key, value) in [("keep", "search"), ("keep_each", "search#")] {
            let (result, _) = search(
                &mut backend,
                &json!({"id": "search", "operation": "search", "pattern": "initial{}()", key: value}),
            )
            .unwrap();
            assert_eq!(result["readings"], reading, "{key}: {result:#}");
        }
        let (full, _) = search(
            &mut backend,
            &json!({"id": "search", "operation": "search", "pattern": "initial{}()"}),
        )
        .unwrap();
        assert_eq!(full["readings"], reading, "{full:#}");
        // A run that takes no reading lists none.
        let (kept, _) = execute(
            &mut search_backend(),
            &json!({"id": "run", "operation": "execute", "pattern": "left{}()", "keep": "case"}),
        )
        .unwrap();
        assert!(kept["leaves"][0].get("readings").is_none(), "{kept:#}");
    }

    /// A pattern a configure step built rests on the readings it returned beside it; an
    /// `execute` or `search` passing them as `start_readings` runs from the pattern under them,
    /// so the gate's default mode records them on every leaf and on the search. Absent, the
    /// pattern is as written: a run that takes no reading lists none. A pair naming no
    /// parameter of the registry is refused, naming it.
    #[test]
    fn gate_runs_record_the_readings_their_start_rests_on() {
        let reading = json!([{"parameter": "start-counter", "reading": "initializer-value"}]);
        let run = |extra: Option<Value>| {
            let mut request =
                json!({"id": "run", "operation": "execute", "pattern": "left{}()", "keep": "case"});
            if let Some(readings) = extra {
                request["start_readings"] = readings;
            }
            execute(&mut search_backend(), &request)
        };
        let (kept, _) = run(Some(reading.clone())).unwrap();
        assert_eq!(kept["leaves"][0]["readings"], reading, "{kept:#}");
        let (plain, _) = run(None).unwrap();
        assert!(plain["leaves"][0].get("readings").is_none(), "{plain:#}");
        let (searched, _) = search(
            &mut search_backend(),
            &json!({
                "id": "search", "operation": "search", "pattern": "left{}()",
                "start_readings": reading,
            }),
        )
        .unwrap();
        assert_eq!(searched["readings"], reading, "{searched:#}");
        let error = run(Some(
            json!([{"parameter": "no-such-parameter", "reading": "x"}]),
        ))
        .unwrap_err()
        .to_string();
        assert!(error.contains("no-such-parameter"), "{error}");
        let error = run(Some(json!([{"parameter": "start-counter"}])))
            .unwrap_err()
            .to_string();
        assert!(error.contains("start_readings"), "{error}");
    }

    #[test]
    fn search_returns_final_states_and_retains_a_single_result() {
        let mut backend = search_backend();
        let (result, retained) = search(
            &mut backend,
            &json!({
                "id": "raw", "operation": "search", "pattern": "initial{}()",
                "max_depth": null, "max_results": null
            }),
        )
        .unwrap();
        assert_eq!(result["states"].as_array().unwrap().len(), 2);
        assert!(retained.is_none());

        for (pattern, expected) in [("left{}()", "left{}()"), ("right{}()", "right{}()")] {
            let (result, retained) = search(
                &mut backend,
                &json!({
                    "id": "retained", "operation": "search", "pattern": pattern,
                    "max_depth": 1, "max_results": 1, "keep": "final"
                }),
            )
            .unwrap();
            assert_eq!(result["states"], 1);
            assert!(result["modality"].is_string());
            assert_eq!(result.as_object().unwrap().len(), 2);
            assert_eq!(retained.unwrap(), [parse_pattern(expected).unwrap()]);
        }

        let (result, retained) = search(
            &mut backend,
            &json!({
                "id": "each", "operation": "search", "pattern": "initial{}()",
                "keep_each": "final#"
            }),
        )
        .unwrap();
        assert_eq!(result["states"], 2);
        let mut retained = retained.unwrap();
        retained.sort_by_key(ToString::to_string);
        assert_eq!(
            retained,
            [
                parse_pattern("left{}()").unwrap(),
                parse_pattern("right{}()").unwrap()
            ]
        );
    }

    #[test]
    fn failed_search_reports_each_invalid_request() {
        let mut backend = search_backend();
        for (max_results, count) in [(json!(null), 2), (json!(0), 0)] {
            let error = search(
                &mut backend,
                &json!({
                    "id": "multiple", "operation": "search", "pattern": "initial{}()",
                    "max_results": max_results, "keep": "final"
                }),
            )
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                format!("search with `keep` requires exactly one result state, got {count}")
            );
        }
        for (field, value) in [("max_depth", json!(-1)), ("max_results", json!("1"))] {
            let mut request = json!({
                "id": "invalid", "operation": "search", "pattern": "left{}()"
            });
            request[field] = value;
            assert!(search(&mut backend, &request).is_err());
        }
        let (result, _) = search(
            &mut backend,
            &json!({"id": "valid", "operation": "search", "pattern": "left{}()"}),
        )
        .unwrap();
        assert_eq!(result["states"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn artifact_queries_are_independent_and_failures_keep_the_session_open() {
        let mut session = Session::new();
        for query in [
            json!({"id":"query","operation":"ir.query","artifacts":"missing","query":{"kind":"files"}}),
            json!({"id":"missing-path","operation":"ir.query","query":{"kind":"files"}}),
            json!({"id":"missing-query","operation":"ir.query","artifacts":"missing"}),
        ] {
            let response = session.dispatch(&query).unwrap();
            assert_eq!(response["id"], query["id"]);
            assert!(response.get("error").is_some());
            assert!(!session.load_attempted);
        }
    }

    #[test]
    fn rejects_protocol_violations_before_loading() {
        let mut session = Session::new();
        let digest = session
            .dispatch(&json!({
                "id": "digest", "operation": "kore.digest",
                "kore": "/nonexistent/krs-gate-definition.kore",
                "semantics": "/tmp/semantics.k"
            }))
            .unwrap();
        assert_eq!(digest["id"], "digest");
        assert!(digest["error"]["message"].is_string());
        let attributes = session
            .dispatch(&json!({
                "id": "attributes", "operation": "kore.attributes",
                "kore": "/nonexistent/krs-gate-definition.kore",
                "labels": ["while"], "attributes": ["format"]
            }))
            .unwrap();
        assert!(attributes["error"]["message"].is_string());
        let malformed = session
            .dispatch(&json!({
                "id": "malformed", "operation": "kore.attributes",
                "kore": "/nonexistent/krs-gate-definition.kore", "labels": "while"
            }))
            .unwrap();
        assert_eq!(
            malformed["error"]["message"],
            "request field `labels` must be an array"
        );
        assert!(
            session
                .dispatch(&json!({"operation": "definition.load"}))
                .is_err()
        );
        assert!(session.dispatch(&json!({"id": "1"})).is_err());
        assert!(
            session
                .dispatch(&json!({"id": "1", "operation": "execute"}))
                .is_err()
        );
        assert!(
            session
                .dispatch(&json!({"id": "1", "operation": "configure"}))
                .is_err()
        );
        for operation in ["search", "kore.read", "function.apply", "observe", "expect"] {
            assert!(
                session
                    .dispatch(&json!({"id": "1", "operation": operation}))
                    .is_err()
            );
        }
        assert!(
            session
                .dispatch(&json!({"id": "1", "operation": "other"}))
                .is_err()
        );
    }

    #[test]
    fn load_failure_responds_but_second_load_is_a_violation() {
        let mut session = Session::new();
        let response = session
            .dispatch(&json!({
                "id": "load", "operation": "definition.load",
                "definition_ir": "/nonexistent/krs-gate-definition-ir.json", "module": "MAIN"
            }))
            .unwrap();
        assert_eq!(response["id"], "load");
        assert!(response["error"]["message"].is_string());
        assert!(
            session
                .dispatch(&json!({"id": "2", "operation": "definition.load"}))
                .is_err()
        );
        assert!(
            session
                .dispatch(&json!({"id": "3", "operation": "execute"}))
                .is_err()
        );
    }

    #[test]
    fn rejects_kore_load_form() {
        let mut session = Session::new();
        let response = session
            .dispatch(&json!({
                "id": "load", "operation": "definition.load",
                "kore": "/nonexistent/krs-gate-definition.kore", "module": "MAIN"
            }))
            .unwrap();
        assert_eq!(
            response["error"]["message"],
            "definition.load does not accept `kore`"
        );
    }
}
