//! WebAssembly bindings for the portable, host-independent `k-rust` frontend.

mod campaign;
mod fuzz;
pub mod hooks;

use std::{collections::BTreeMap, path::Path};

use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, ImplicationRequest, ObservedRequest,
        PatternRequest, ProveRequest, SearchPatternRequest, SearchRequest, deserialize_request,
    },
    builtin::embedded,
    definition::checks::check_definition,
    diagnostic::{Diagnostic, DiagnosticPolicy, Severity},
    inner::ProgramParser,
    k_rust_backend::definition::BackendDefinition,
    kast::{
        json as kast_json,
        parser::{parse_sort, parse_term},
        printer::Printer as KastPrinter,
    },
    kompile::{CompilationBackend, CompileError, CompileOptions, compile_loaded_definition},
    kore::{
        json as kore_json, parser::parse_definition, printer::Printer as KorePrinter,
        validity::pattern_from_text,
    },
    outer::{
        LoadOptions, ResolvedSource, SourceResolver, load_with_options, normalize_virtual_path,
    },
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, value::RawValue};
use wasm_bindgen::prelude::*;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ParseProgramOptions {
    definition: String,
    module_name: String,
    sort: String,
    program: String,
    source_name: Option<String>,
    sources: Option<Vec<Source>>,
    markdown_selector: Option<String>,
    include_prelude: Option<bool>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CompileDefinitionOptions {
    definition: String,
    module_name: String,
    backend: Option<String>,
    source_name: Option<String>,
    sources: Option<Vec<Source>>,
    markdown_selector: Option<String>,
    include_prelude: Option<bool>,
    kore_width: Option<u32>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CreateBackendOptions {
    definition_kore: String,
    module_name: String,
    /// The order in which a run tries the rewrite rules of one priority, as `krs bundle` ships it
    /// ([`order_rewrites_as_shipped`]); absent, the rules keep the order the definition gives
    /// them.
    rewrite_order: Option<Vec<String>>,
    smt_timeout_ms: Option<u32>,
    smt_resource_limit: Option<u32>,
    smt_retry_limit: Option<u32>,
}

impl CreateBackendOptions {
    /// The solver options the fields ask for, as the native binding reads them. This build has
    /// no solver, so they bound nothing; they are read, and refused when they name both bounds,
    /// so that one options object means the same in both bindings.
    #[expect(
        clippy::disallowed_methods,
        reason = "the wasm binding's `smtTimeoutMs` asks for the clock (inert: no solver)"
    )]
    fn solver(&self) -> Result<BackendOptions, String> {
        BackendOptions::requested(
            self.smt_timeout_ms,
            self.smt_resource_limit,
            self.smt_retry_limit,
        )
    }
}

#[derive(Deserialize)]
struct Source {
    name: String,
    text: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SerializedKast {
    text: String,
    kast: Box<RawValue>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SerializedKore {
    text: String,
    kore: Box<RawValue>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ParsedProgram {
    text: String,
    kast: Box<RawValue>,
    diagnostics: Vec<WasmDiagnostic>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct CompiledDefinition {
    definition_kore: String,
    syntax_definition_kore: String,
    macros_kore: String,
    diagnostics: Vec<WasmDiagnostic>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmInputAddress {
    input: String,
    module: String,
    index: u32,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmDiagnostic {
    severity: String,
    code: String,
    message: String,
    source: Option<String>,
    start_line: Option<u32>,
    start_column: Option<u32>,
    end_line: Option<u32>,
    end_column: Option<u32>,
    input_addresses: Vec<WasmInputAddress>,
}

/// A persistent portable backend. SMT-dependent operations report an explicit capability error.
#[wasm_bindgen]
pub struct WasmBackend {
    inner: Backend,
}

#[wasm_bindgen]
impl WasmBackend {
    #[wasm_bindgen(getter)]
    pub fn capabilities(&self) -> Result<String, JsError> {
        serialize(&self.inner.capabilities()).map_err(js_error)
    }

    #[wasm_bindgen(js_name = ruleCatalog)]
    pub fn rule_catalog(&self, module_name: Option<String>) -> Result<String, JsError> {
        serialize(
            &self
                .inner
                .rule_catalog(module_name.as_deref())
                .map_err(js_error)?,
        )
        .map_err(js_error)
    }

    pub fn execute(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ExecuteRequest>(options).map_err(js_error)?;
        self.inner.execute_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = executeObserved)]
    pub fn execute_observed(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ObservedRequest<ExecuteRequest>>(options)
            .map_err(js_error)?;
        self.inner.execute_observed_json(request).map_err(js_error)
    }

    pub fn search(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<SearchRequest>(options).map_err(js_error)?;
        self.inner.search_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchPaths)]
    pub fn search_paths(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<SearchRequest>(options).map_err(js_error)?;
        self.inner.search_paths_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchPattern)]
    pub fn search_pattern(&mut self, options: &str) -> Result<String, JsError> {
        let request =
            deserialize_backend_request::<SearchPatternRequest>(options).map_err(js_error)?;
        self.inner.search_pattern_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchPatternPaths)]
    pub fn search_pattern_paths(&mut self, options: &str) -> Result<String, JsError> {
        let request =
            deserialize_backend_request::<SearchPatternRequest>(options).map_err(js_error)?;
        self.inner
            .search_pattern_paths_json(request)
            .map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchObserved)]
    pub fn search_observed(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ObservedRequest<SearchRequest>>(options)
            .map_err(js_error)?;
        self.inner.search_observed_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchPathsObserved)]
    pub fn search_paths_observed(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ObservedRequest<SearchRequest>>(options)
            .map_err(js_error)?;
        self.inner
            .search_paths_observed_json(request)
            .map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchPatternObserved)]
    pub fn search_pattern_observed(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ObservedRequest<SearchPatternRequest>>(options)
            .map_err(js_error)?;
        self.inner
            .search_pattern_observed_json(request)
            .map_err(js_error)
    }

    #[wasm_bindgen(js_name = searchPatternPathsObserved)]
    pub fn search_pattern_paths_observed(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ObservedRequest<SearchPatternRequest>>(options)
            .map_err(js_error)?;
        self.inner
            .search_pattern_paths_observed_json(request)
            .map_err(js_error)
    }

    pub fn simplify(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<PatternRequest>(options).map_err(js_error)?;
        self.inner.simplify_json(request).map_err(js_error)
    }

    pub fn implies(&mut self, options: &str) -> Result<String, JsError> {
        let request =
            deserialize_backend_request::<ImplicationRequest>(options).map_err(js_error)?;
        self.inner.implies_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = getModel)]
    pub fn get_model(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<PatternRequest>(options).map_err(js_error)?;
        self.inner.get_model_json(request).map_err(js_error)
    }

    pub fn prove(&mut self, options: &str) -> Result<String, JsError> {
        let request = deserialize_backend_request::<ProveRequest>(options).map_err(js_error)?;
        self.inner.prove_json(request).map_err(js_error)
    }

    #[wasm_bindgen(js_name = addModule)]
    pub fn add_module(
        &mut self,
        module: &str,
        name_as_id: Option<bool>,
    ) -> Result<String, JsError> {
        self.inner
            .add_module(module, name_as_id.unwrap_or(false))
            .map_err(js_error)
    }
}

/// Create a persistent portable backend from an already compiled textual KORE definition.
///
/// The definition is evaluated with this instance's hook table ([`hooks::registered_hook_table`]):
/// the default table and every hook module registered before the call
/// (`registerHookModule`). With `rewriteOrder`, the rewrite rules of each priority are tried in
/// that order (`order_rewrites_as_shipped`).
///
/// Without a `rewriteOrder` it is the lazy session over the whole definition, evaluated with that
/// table (`Backend::from_definition_with_hook_table`), so another module and `addModule` see the
/// registered modules too. With one, it holds the main module's ordered definition alone
/// (`Backend::from_internalized`): a request naming another module, and `addModule`, which
/// internalizes the added module over the definition's syntax, are refused or see an empty
/// definition.
#[wasm_bindgen(js_name = createBackendWasm)]
pub fn create_backend_wasm(options: &str) -> Result<WasmBackend, JsError> {
    let options: CreateBackendOptions = serde_json::from_str(options).map_err(js_error)?;
    let solver = options.solver().map_err(|error| JsError::new(&error))?;
    let inner = backend(
        &options.definition_kore,
        &options.module_name,
        options.rewrite_order.as_deref(),
        solver,
    )
    .map_err(|error| JsError::new(&error))?;
    Ok(WasmBackend { inner })
}

/// Compile an in-memory K definition and immediately create its portable backend, evaluated with
/// this instance's hook table as [`create_backend_wasm`]'s is.
#[wasm_bindgen(js_name = compileBackendWasm)]
pub fn compile_backend_wasm(options: &str) -> Result<WasmBackend, JsError> {
    let module_name = serde_json::from_str::<CompileDefinitionOptions>(options)
        .map_err(js_error)?
        .module_name;
    let compiled = compile_definition(options).map_err(js_error)?;
    let compiled: Value = serde_json::from_str(&compiled).map_err(js_error)?;
    let definition_kore = compiled
        .get("definitionKore")
        .and_then(Value::as_str)
        .ok_or_else(|| JsError::new("compiler output did not contain definitionKore"))?;
    let inner = backend(
        definition_kore,
        &module_name,
        None,
        BackendOptions::default(),
    )
    .map_err(|error| JsError::new(&error))?;
    Ok(WasmBackend { inner })
}

/// The backend of the module `module_name` of the KORE definition `definition_kore`, evaluated
/// with this instance's hook table ([`hooks::registered_hook_table`]), its rewrite rules of each
/// priority in `rewrite_order` when one is given (`order_rewrites_as_shipped`).
///
/// # Errors
///
/// A definition that does not parse or internalize, a malformed order, or a table that refuses
/// a registered module.
pub fn backend(
    definition_kore: &str,
    module_name: &str,
    rewrite_order: Option<&[String]>,
    solver: BackendOptions,
) -> Result<Backend, String> {
    let syntax = parse_definition(definition_kore)
        .map_err(|error| format!("could not parse KORE definition: {error}"))?;
    // This route answers without reading the text, so an axiom the load sets aside and no reader
    // reads is refused here, before either load (`Backend::refuse_unread_set_aside`).
    Backend::refuse_unread_set_aside(&syntax, module_name).map_err(display_error)?;
    let table = hooks::registered_hook_table()?;
    let Some(order) = rewrite_order else {
        // A session over the syntax evaluates every definition it internalizes with the table:
        // the selected module's, the other modules' and those `addModule` adds.
        return Backend::from_definition_with_hook_table(syntax, module_name, table, solver)
            .map_err(display_error);
    };
    let mut internalized =
        Backend::internalize_definition_with_hook_table(&syntax, module_name, table)
            .map_err(display_error)?;
    order_rewrites_as_shipped(&mut internalized, order)?;
    Backend::from_internalized(internalized, solver).map_err(display_error)
}

/// Orders the rewrite rules of each priority of `definition` as `order` lists them: a rule whose
/// `UNIQUE_ID` is `order[i]` is keyed `(i, UNIQUE_ID)`, any other `(usize::MAX, UNIQUE_ID)`, and
/// [`BackendDefinition::order_rewrites_by`] sorts each index bucket stably by that key.
///
/// `order` is what `krs bundle` ships: the identifiers of the rules a KRS item writes, in the
/// order of the items (`krs_exec::CompiledStage::item_rewrite_order`). The desktop sorts by the
/// key `(no item, item, UNIQUE_ID)` (`krs-exec`'s `choice_key`), and this key orders any two
/// rules as that one does: two rules a KRS item writes compare by their places in `order`, which
/// is sorted by that key; a rule a KRS item writes precedes one no item writes, the first keyed
/// below `usize::MAX`; two rules no item writes compare by `UNIQUE_ID`, as there; and two rules
/// with one `UNIQUE_ID` get one key on both hosts, so both keep their order. So one definition
/// takes the same path on both hosts where several rules of one priority apply.
///
/// # Errors
///
/// An order that names one identifier twice, which no order `krs bundle` writes gives.
fn order_rewrites_as_shipped(
    definition: &mut BackendDefinition,
    order: &[String],
) -> Result<(), String> {
    let mut ranks = BTreeMap::new();
    for (rank, unique_id) in order.iter().enumerate() {
        if ranks.insert(unique_id.as_str(), rank).is_some() {
            return Err(format!(
                "the rewrite order names the rule {unique_id:?} more than once"
            ));
        }
    }
    definition.order_rewrites_by(|rule| shipped_order_key(&ranks, &rule.attributes.unique_id));
    Ok(())
}

/// The key [`order_rewrites_as_shipped`] sorts a rule by.
fn shipped_order_key(ranks: &BTreeMap<&str, usize>, unique_id: &str) -> (usize, String) {
    (
        ranks.get(unique_id).copied().unwrap_or(usize::MAX),
        unique_id.to_owned(),
    )
}

/// Compile an in-memory K definition into backend-facing KORE artifacts.
#[wasm_bindgen(js_name = compileDefinitionWasm)]
pub fn compile_definition_wasm(options: &str) -> Result<String, JsError> {
    compile_definition(options).map_err(js_error)
}

fn compile_definition(options: &str) -> Result<String, String> {
    let options: CompileDefinitionOptions = serde_json::from_str(options).map_err(display_error)?;
    let backend = options
        .backend
        .as_deref()
        .unwrap_or("rust")
        .parse::<CompilationBackend>()?;
    let source_name = options
        .source_name
        .unwrap_or_else(|| "definition.k".to_owned());
    let mut resolver =
        VirtualResolver::new(options.sources.unwrap_or_default(), options.include_prelude);
    let loaded = load_with_options(
        ResolvedSource::new(source_name, options.definition),
        &options.module_name,
        &mut resolver,
        &LoadOptions {
            markdown_selector: options.markdown_selector.unwrap_or_else(|| "k".to_owned()),
            implicit_sources: implicit_sources(options.include_prelude)?,
            excluded_module_attributes: vec![backend.excluded_module_attribute().to_owned()],
            configuration_module: None,
            project_root: None,
            diagnostics: Default::default(),
        },
    )
    .map_err(display_error)?;
    let artifacts = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend,
            kore_width: options.kore_width.unwrap_or(100) as usize,
            ..CompileOptions::default()
        },
    )
    .map_err(format_compile_error)?;
    serialize(&CompiledDefinition {
        definition_kore: artifacts.definition_kore,
        syntax_definition_kore: artifacts.syntax_definition_kore,
        macros_kore: artifacts.macros_kore,
        diagnostics: artifacts.diagnostics.into_iter().map(Into::into).collect(),
    })
}

/// The sources loaded before the user's definition: the embedded standard prelude when
/// `includePrelude` is true, nothing otherwise (the default).
fn implicit_sources(include_prelude: Option<bool>) -> Result<Vec<ResolvedSource>, String> {
    if !include_prelude.unwrap_or(false) {
        return Ok(Vec::new());
    }
    embedded("prelude.md")
        .map(|prelude| vec![prelude])
        .ok_or_else(|| "the embedded prelude is unavailable".to_owned())
}

/// Load an in-memory K definition and parse one concrete program.
#[wasm_bindgen(js_name = parseProgramWasm)]
pub fn parse_program_wasm(options: &str) -> Result<String, JsError> {
    parse_program(options).map_err(js_error)
}

fn parse_program(options: &str) -> Result<String, String> {
    let options: ParseProgramOptions = serde_json::from_str(options).map_err(display_error)?;
    let source_name = options
        .source_name
        .unwrap_or_else(|| "definition.k".to_owned());
    let mut resolver =
        VirtualResolver::new(options.sources.unwrap_or_default(), options.include_prelude);
    let loaded = load_with_options(
        ResolvedSource::new(source_name, options.definition),
        &options.module_name,
        &mut resolver,
        &LoadOptions {
            markdown_selector: options.markdown_selector.unwrap_or_else(|| "k".to_owned()),
            implicit_sources: implicit_sources(options.include_prelude)?,
            excluded_module_attributes: Vec::new(),
            configuration_module: None,
            project_root: None,
            diagnostics: Default::default(),
        },
    )
    .map_err(display_error)?;

    let mut diagnostics = loaded.diagnostics().to_vec();
    diagnostics.extend(
        DiagnosticPolicy::default()
            .apply(check_definition(loaded.resolved()).map_err(display_error)?),
    );
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error)
    {
        return Err(format_diagnostics(&diagnostics));
    }

    let sort = parse_sort(&options.sort).map_err(display_error)?;
    let parser = ProgramParser::from_resolved(loaded.resolved(), &options.module_name)
        .map_err(display_error)?;
    let program = parser
        .parse_for_presentation(&sort, &options.program)
        .map_err(display_error)?;
    serialize(&ParsedProgram {
        text: program.to_kast_text(),
        kast: raw_json(program.to_kast_json().map_err(display_error)?)?,
        diagnostics: diagnostics.into_iter().map(Into::into).collect(),
    })
}

/// Convert textual KAST into canonical text and KAST JSON v4.
#[wasm_bindgen(js_name = parseKastWasm)]
pub fn parse_kast_wasm(source: &str) -> Result<String, JsError> {
    parse_kast(source).map_err(js_error)
}

fn parse_kast(source: &str) -> Result<String, String> {
    let term = parse_term(source).map_err(display_error)?;
    serialize(&SerializedKast {
        text: KastPrinter::new()
            .try_print_term(&term)
            .map_err(display_error)?,
        kast: raw_json(kast_json::to_string(&term).map_err(display_error)?)?,
    })
}

/// Convert KAST JSON v4 into canonical textual KAST.
#[wasm_bindgen(js_name = printKastWasm)]
pub fn print_kast_wasm(json: &str) -> Result<String, JsError> {
    let term = kast_json::from_str(json).map_err(js_error)?;
    KastPrinter::new().try_print_term(&term).map_err(js_error)
}

/// Convert a textual KORE pattern into canonical text and KORE JSON v1.
#[wasm_bindgen(js_name = parseKoreWasm)]
pub fn parse_kore_wasm(source: &str, width: Option<u32>) -> Result<String, JsError> {
    parse_kore(source, width).map_err(js_error)
}

fn parse_kore(source: &str, width: Option<u32>) -> Result<String, String> {
    let pattern = pattern_from_text(source).map_err(display_error)?;
    serialize(&SerializedKore {
        text: kore_printer(width).print_pattern(&pattern),
        kore: raw_json(kore_json::to_string(&pattern).map_err(display_error)?)?,
    })
}

/// Convert KORE JSON v1 into canonical textual KORE.
#[wasm_bindgen(js_name = printKoreWasm)]
pub fn print_kore_wasm(json: &str, width: Option<u32>) -> Result<String, JsError> {
    print_kore(json, width).map_err(js_error)
}

fn print_kore(json: &str, width: Option<u32>) -> Result<String, String> {
    let pattern = kore_json::from_str(json).map_err(display_error)?;
    Ok(kore_printer(width).print_pattern(&pattern))
}

/// Parse and consistently pretty-print a complete textual KORE definition.
#[wasm_bindgen(js_name = formatKoreDefinitionWasm)]
pub fn format_kore_definition_wasm(source: &str, width: Option<u32>) -> Result<String, JsError> {
    let definition = parse_definition(source).map_err(js_error)?;
    Ok(kore_printer(width).print_definition(&definition))
}

/// Run one `krust fuzz` campaign on in-memory definitions and return its report's canonical
/// JSON. The safety limit and the solve proposer are refused: this build has no clock, threads or
/// solver ([`fuzz`]).
#[wasm_bindgen(js_name = runFuzzCampaignWasm)]
pub fn run_fuzz_campaign_wasm(options: &str) -> Result<String, JsError> {
    fuzz::run_fuzz_campaign(options).map_err(js_error)
}

fn kore_printer(width: Option<u32>) -> KorePrinter {
    KorePrinter::pretty(width.unwrap_or(100) as usize)
}

fn serialize(value: &impl Serialize) -> Result<String, String> {
    serde_json::to_string(value).map_err(display_error)
}

/// Decodes a backend request with the facade's reader: KORE fields are decoded iteratively and
/// serde's recursion limit stays on, so input of any depth is an error or a request, never a
/// trap on the WebAssembly stack.
fn deserialize_backend_request<T: serde::de::DeserializeOwned>(json: &str) -> Result<T, String> {
    deserialize_request(json).map_err(display_error)
}

/// Embeds JSON text that k-rust wrote as a member of a response without rebuilding it as a
/// JSON value, whose construction, serialization, and destruction would recurse per level.
fn raw_json(json: String) -> Result<Box<RawValue>, String> {
    RawValue::from_string(json).map_err(display_error)
}

fn display_error(error: impl std::fmt::Display) -> String {
    error.to_string()
}

fn js_error(error: impl std::fmt::Display) -> JsError {
    JsError::new(&error.to_string())
}

fn format_compile_error(error: CompileError) -> String {
    let diagnostics = format_diagnostics(&error.diagnostics);
    if diagnostics.is_empty() {
        error.to_string()
    } else {
        format!("{error}\n{diagnostics}")
    }
}

fn format_diagnostics(diagnostics: &[Diagnostic]) -> String {
    diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| {
            let location = match (&diagnostic.source, diagnostic.location) {
                (Some(source), Some(location)) => format!(
                    "{source}:{}:{}: ",
                    location.start_line, location.start_column
                ),
                (Some(source), None) => format!("{source}: "),
                _ => String::new(),
            };
            format!("{location}{}: {}", diagnostic.code, diagnostic.message)
        })
        .collect::<Vec<_>>()
        .join("\n")
}

impl From<Diagnostic> for WasmDiagnostic {
    fn from(diagnostic: Diagnostic) -> Self {
        let (start_line, start_column, end_line, end_column) = diagnostic
            .location
            .map(|location| {
                (
                    Some(location.start_line),
                    Some(location.start_column),
                    Some(location.end_line),
                    Some(location.end_column),
                )
            })
            .unwrap_or((None, None, None, None));
        Self {
            severity: diagnostic.severity.as_str().to_owned(),
            code: diagnostic.code.as_str().to_owned(),
            message: diagnostic.message,
            source: diagnostic.source,
            start_line,
            start_column,
            end_line,
            end_column,
            input_addresses: diagnostic
                .input_addresses
                .into_iter()
                .map(|address| WasmInputAddress {
                    input: address.input.as_str().to_owned(),
                    module: address.module,
                    index: address.index,
                })
                .collect(),
        }
    }
}

/// Resolves `requires` against `options.sources`. When the embedded prelude is part of the
/// definition, a name no source provides falls back to the embedded builtin of that name, which is
/// how the prelude's own `requires` resolve and how a user definition names a builtin the prelude
/// already loads.
struct VirtualResolver {
    sources: BTreeMap<String, ResolvedSource>,
    builtins: bool,
}

impl VirtualResolver {
    fn new(sources: Vec<Source>, include_prelude: Option<bool>) -> Self {
        Self {
            builtins: include_prelude.unwrap_or(false),
            sources: sources
                .into_iter()
                .map(|source| {
                    let name = normalize_virtual_path(Path::new(&source.name));
                    (name.clone(), ResolvedSource::new(name, source.text))
                })
                .collect(),
        }
    }
}

impl SourceResolver for VirtualResolver {
    fn resolve(
        &mut self,
        requiring_source: &str,
        required: &str,
    ) -> Result<ResolvedSource, String> {
        let relative = Path::new(requiring_source)
            .parent()
            .map(|parent| normalize_virtual_path(&parent.join(required)));
        for candidate in relative.into_iter().chain([required.to_owned()]) {
            if let Some(source) = self.sources.get(&candidate) {
                return Ok(source.clone());
            }
        }
        if self.builtins {
            return embedded(required).ok_or_else(|| {
                format!("{required:?} was not provided in options.sources and is not a builtin")
            });
        }
        Err(format!("{required:?} was not provided in options.sources"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEEP_LEVELS: usize = 200_000;
    const PRETTY_LEVELS: usize = 2_000;

    /// KORE JSON for a `\not` chain `depth` deep, built without a JSON value.
    fn deeply_nested_kore_json(depth: usize) -> String {
        let sort = r#"{"tag":"SortApp","name":"SortK","args":[]}"#;
        let mut json = String::from(r#"{"format":"KORE","version":1,"term":"#);
        for _ in 0..depth {
            json.push_str(&format!(r#"{{"tag":"Not","sort":{sort},"arg":"#));
        }
        json.push_str(&format!(r#"{{"tag":"Top","sort":{sort}}}"#));
        json.push_str(&"}".repeat(depth + 1));
        json
    }

    fn deeply_nested_backend_request(depth: usize) -> String {
        let prefix = r#"{"tag":"App","name":"wrap","sorts":[],"args":["#;
        let suffix = "]}";
        let term = format!(
            "{}{}{}",
            prefix.repeat(depth),
            r#"{"tag":"App","name":"value","sorts":[],"args":[]}"#,
            suffix.repeat(depth)
        );
        format!(r#"{{"state":{{"format":"KORE","version":1,"term":{term}}},"maxDepth":0}}"#)
    }

    /// The options object's solver fields give units when they name none, a clock for
    /// `smtTimeoutMs` alone, units for `smtResourceLimit` alone, and are refused when they name
    /// both.
    #[test]
    #[expect(
        clippy::disallowed_methods,
        reason = "the expected options of `smtTimeoutMs`"
    )]
    fn the_solver_fields_give_units_unless_a_clock_is_asked_for() {
        use k_rust::backend::SmtBudget;
        let solver = |fields: &str| {
            serde_json::from_str::<CreateBackendOptions>(&format!(
                r#"{{"definitionKore": "", "moduleName": "M"{fields}}}"#
            ))
            .unwrap()
            .solver()
        };
        assert_eq!(solver(""), Ok(BackendOptions::DEFAULT));
        assert_eq!(
            solver(r#", "smtResourceLimit": 9"#).unwrap().smt_budget,
            SmtBudget::Units(std::num::NonZeroU32::new(9).unwrap())
        );
        assert_eq!(
            solver(r#", "smtTimeoutMs": 40, "smtRetryLimit": 1"#),
            Ok(BackendOptions {
                smt_budget: SmtBudget::clock(40),
                smt_retry_limit: 1,
            })
        );
        assert!(solver(r#", "smtTimeoutMs": 40, "smtResourceLimit": 9"#).is_err());
        assert!(solver(r#", "smtResourceLimit": 0"#).is_err());
    }

    const TEST_DEFINITION: &str = r#"[]
            module TEST
              sort SortK{} []
              symbol value{}() : SortK{} [constructor{}()]
              symbol wrap{}(SortK{}) : SortK{} [constructor{}()]
            endmodule []"#;

    fn test_backend() -> WasmBackend {
        let inner = Backend::new(TEST_DEFINITION, "TEST", BackendOptions::default()).unwrap();
        WasmBackend { inner }
    }

    /// A shipped order puts the rules it lists first, in its order, and the others after them by
    /// `UNIQUE_ID`; two rules with one `UNIQUE_ID` share a key, so a stable sort keeps their order.
    #[test]
    fn a_shipped_order_lists_its_rules_first_and_the_rest_by_unique_id() {
        let ranks = BTreeMap::from([("b", 0), ("a", 1)]);
        let mut rules = ["d", "a", "c", "b", "UNKNOWN", "a"];
        rules.sort_by_cached_key(|unique_id| shipped_order_key(&ranks, unique_id));
        assert_eq!(rules, ["b", "a", "a", "UNKNOWN", "c", "d"]);
    }

    #[test]
    fn a_shipped_order_naming_a_rule_twice_is_refused() {
        let syntax = parse_definition(TEST_DEFINITION).unwrap();
        let mut definition = Backend::internalize_definition(&syntax, "TEST").unwrap();
        let twice = ["a".to_owned(), "b".to_owned(), "a".to_owned()];
        assert!(order_rewrites_as_shipped(&mut definition, &twice).is_err());
        assert!(order_rewrites_as_shipped(&mut definition, &twice[..2]).is_ok());
    }

    /// With no hook module registered, a backend's table is the default one.
    #[test]
    fn the_table_without_a_registered_module_is_the_default() {
        let table = hooks::registered_hook_table().unwrap();
        assert!(
            table
                .namespaces()
                .eq(k_rust::k_rust_backend::hook_table::default_table_namespaces())
        );
        backend(
            TEST_DEFINITION,
            "TEST",
            Some(&[]),
            BackendOptions::default(),
        )
        .unwrap();
    }

    /// The text of `TEST`, with `value` and `pair` and the `constructor{}()` `\or` whose `pair`
    /// operand is `generator`.
    fn no_junk_text(generator: &str) -> String {
        format!(
            r"[]
            module TEST
              sort SortK{{}} []
              symbol value{{}}() : SortK{{}} [constructor{{}}()]
              symbol pair{{}}(SortK{{}}, SortK{{}}) : SortK{{}} [constructor{{}}()]
              axiom{{}} \or{{SortK{{}}}} (value{{}}(), {generator}, \bottom{{SortK{{}}}}()) [constructor{{}}()]
            endmodule []"
        )
    }

    /// NJROUTES (k-rust-a8's ruling of 2026-12-05): this route answers without reading the text,
    /// so an axiom the load sets aside and no reader reads, the `\or` listing `pair`'s diagonal
    /// alone, is refused before the load on both of its branches, with the whole text's ticket
    /// and form (`Backend::refuse_unread_set_aside`); the listing of `pair`'s whole image loads.
    #[test]
    fn an_unread_set_aside_axiom_is_refused_on_both_branches() {
        let diagonal = no_junk_text(r"\exists{SortK{}} (X:SortK{}, pair{}(X:SortK{}, X:SortK{}))");
        let listing = no_junk_text(
            r"\exists{SortK{}} (X:SortK{}, \exists{SortK{}} (Y:SortK{}, pair{}(X:SortK{}, Y:SortK{})))",
        );
        for order in [None, Some(&[][..])] {
            let Err(refused) = backend(&diagonal, "TEST", order, BackendOptions::default()) else {
                panic!("{order:?}: the diagonal loads");
            };
            assert!(
                refused.contains(k_rust::direct_answer::tickets::UNREAD_CONSTRUCTOR_AXIOM)
                    && refused.ends_with("(constructor-axiom-unread)"),
                "{order:?}: {refused}"
            );
            backend(&listing, "TEST", order, BackendOptions::default()).unwrap();
        }
    }

    /// Printing and reparsing go through the pretty printer, which indents every nesting level,
    /// so its output grows with the square of the depth, about 2 bytes per level squared:
    /// 2,000 levels print about 8 MB, while 200,000 levels would print about 80 GB. The JSON
    /// readers and writers around it are depth-independent, which the small stack checks: the
    /// whole test takes under 50 KiB of it, while serializing the pattern's JSON value
    /// recursively takes about 258 KiB in the `dev` profile (opt-level 1) and 1.8 MiB
    /// unoptimized.
    #[test]
    fn prints_and_reencodes_deep_kore_json_on_a_small_thread() {
        std::thread::Builder::new()
            .stack_size(128 << 10)
            .spawn(|| {
                let json = deeply_nested_kore_json(PRETTY_LEVELS);
                let printed = print_kore(&json, None).unwrap();
                assert_eq!(printed.matches(r"\not{").count(), PRETTY_LEVELS);

                let parsed = parse_kore(&printed, None).unwrap();
                assert_eq!(parsed.matches(r#""tag":"Not""#).count(), PRETTY_LEVELS);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// The KORE JSON of a response is embedded as text, so a pattern of any depth is written
    /// without native recursion. The 200,000-level pattern and its 14 MB of JSON are the test's
    /// whole footprint.
    #[test]
    fn embeds_deep_kore_json_in_responses_on_the_test_thread() {
        let json = deeply_nested_kore_json(DEEP_LEVELS);
        let pattern = kore_json::from_str(&json).unwrap();
        let response = serialize(&SerializedKore {
            text: String::new(),
            kore: raw_json(kore_json::to_string(&pattern).unwrap()).unwrap(),
        })
        .unwrap();
        drop(pattern);
        assert_eq!(response.matches(r#""tag":"Not""#).count(), DEEP_LEVELS);
    }

    #[test]
    fn prints_deep_kast_json_without_the_default_recursion_limit() {
        let source =
            include_str!("../../k-rust/tests/fixtures/reference/kast/json/deep-70/ref-p2.json");
        let printed = print_kast_wasm(source).unwrap();
        assert_eq!(printed.matches("g(_)_TEST-SYNTAX_Exp_Exp").count(), 70);
    }

    /// A 200,000-level request decodes into a pattern and malformed ones of that depth are
    /// errors, on the test thread; each input is at most 10 MB and the pattern about 40 MB.
    #[test]
    fn deep_backend_requests_decode_and_deep_malformed_ones_are_errors() {
        let request = deserialize_backend_request::<ExecuteRequest>(
            &deeply_nested_backend_request(DEEP_LEVELS),
        )
        .unwrap();
        assert_eq!(request.max_depth, Some(0));
        drop(request);

        let state = deeply_nested_kore_json(1);
        for (malformed, expected) in [
            (format!(r#"{{"state":{}"#, "[".repeat(DEEP_LEVELS)), "EOF"),
            (
                format!(r#"{{"state":{}"#, "{\"a\":".repeat(DEEP_LEVELS)),
                "EOF",
            ),
            (
                format!(
                    r#"{{"state":{state},"moduleName":{}"#,
                    "[".repeat(DEEP_LEVELS)
                ),
                "invalid type",
            ),
        ] {
            let error = deserialize_backend_request::<ExecuteRequest>(&malformed).unwrap_err();
            assert!(error.contains(expected), "{error}");
        }
    }

    /// Execution's backend passes over the state still recurse per level, so this runs on a
    /// larger stack than a test thread's; the request reader itself is depth-independent.
    #[test]
    fn backend_requests_deeper_than_the_default_recursion_limit_execute() {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| {
                test_backend()
                    .execute(&deeply_nested_backend_request(200))
                    .unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn serializes_portable_kast_and_kore_results() {
        assert!(
            parse_kast(r#"#token("x","Id")"#)
                .unwrap()
                .contains("KToken")
        );
        assert!(parse_kore("X:S", None).unwrap().contains("EVar"));
    }

    /// `parseKore` reads KORE text, so the string literal grammar holds of it
    /// (`kore-syntax.md`:17-29): a literal that writes U+00E9 as itself makes it no KORE text,
    /// refused naming the entry, the literal's node and the character. The contrast is the code
    /// point written as an escape, which is read.
    #[test]
    fn parse_kore_refuses_a_raw_non_ascii_literal_and_reads_its_escape() {
        let raw = format!(r#"\dv{{SortString{{}}}}("caf{}")"#, '\u{e9}');
        let error = parse_kore(&raw, None).expect_err("a raw U+00E9 is no KORE text");
        for part in [
            "invalid KORE (kk:t492-raw-non-ascii-literal): pattern node 1:",
            "U+00E9",
            "kore-syntax.md:17-29",
            "kore-syntax.md:323",
        ] {
            assert!(error.contains(part), "{error:?} does not contain {part:?}");
        }
        assert!(
            parse_kore(r#"\dv{SortString{}}("caf\xe9")"#, None)
                .unwrap()
                .contains("DV")
        );
    }

    #[test]
    fn parses_programs_through_virtual_requires() {
        let result = parse_program(
            r#"{
                "definition": "requires \"../base.k\"\nmodule MAIN\n imports BASE\n syntax Exp ::= Int\nendmodule",
                "moduleName": "MAIN",
                "sort": "Exp",
                "program": "42",
                "sourceName": "definitions/nested/main.k",
                "sources": [{
                    "name": "definitions/base.k",
                    "text": "module BASE\n syntax Int ::= r\"[0-9]+\" [token]\nendmodule"
                }],
                "includePrelude": false
            }"#,
        )
        .unwrap();
        assert!(result.contains(r#"#token(\"42\",\"Int\")"#));
    }

    #[test]
    fn loads_equivalent_duplicate_modules_through_virtual_requires() {
        let mut resolver = VirtualResolver::new(
            vec![
                Source {
                    name: "definitions/left/shared.k".to_owned(),
                    text: "module SHARED endmodule".to_owned(),
                },
                Source {
                    name: "definitions/right/shared.k".to_owned(),
                    text: "module SHARED endmodule\n\nmodule SIBLING endmodule".to_owned(),
                },
            ],
            None,
        );
        let loaded = load_with_options(
            ResolvedSource::new(
                "definitions/main.k",
                r#"requires "left/shared.k"
requires "right/shared.k"
module MAIN
  imports SHARED
  imports SIBLING
endmodule"#,
            ),
            "MAIN",
            &mut resolver,
            &LoadOptions::default(),
        )
        .unwrap();

        assert_eq!(
            loaded
                .definition()
                .modules
                .iter()
                .filter(|module| module.name == "SHARED")
                .count(),
            1
        );
        let siblings = loaded
            .definition()
            .modules
            .iter()
            .filter(|module| module.name == "SIBLING")
            .collect::<Vec<_>>();
        assert_eq!(siblings.len(), 1);
        assert_eq!(
            siblings[0].attributes.source(),
            Some("definitions/right/shared.k")
        );
        assert_eq!(
            loaded
                .files()
                .iter()
                .map(|file| file.source.as_str())
                .collect::<Vec<_>>(),
            [
                "definitions/left/shared.k",
                "definitions/right/shared.k",
                "definitions/main.k",
            ]
        );
    }

    #[test]
    fn presents_inferred_parametric_labels_without_parameters_in_kast() {
        let result = parse_program(
            r#"{
                "definition": "module MAIN\n syntax Int ::= r\"[0-9]+\" [token]\n syntax K ::= Int\n syntax {S} Int ::= \"take(\" S \")\" [function, symbol(take)]\nendmodule",
                "moduleName": "MAIN",
                "sort": "Int",
                "program": "take(1)",
                "includePrelude": false
            }"#,
        )
        .unwrap();
        let result: serde_json::Value = serde_json::from_str(&result).unwrap();

        assert_eq!(result["text"], r#"take(#token("1","Int"))"#);
        assert_eq!(
            result["kast"]["term"]["label"]["params"],
            serde_json::json!([])
        );
    }

    /// A definition importing INT, shared with `test/bindings.test.mjs`, which compiles it in
    /// WebAssembly and checks the same digests.
    const PRELUDE_FIXTURE: &str = include_str!("../test/fixtures/prelude-int.json");

    fn sha256_hex(text: &str) -> String {
        use sha2::Digest;
        sha2::Sha256::digest(text.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    #[test]
    fn compiles_a_definition_importing_the_embedded_prelude() {
        let fixture: Value = serde_json::from_str(PRELUDE_FIXTURE).unwrap();
        let definition = fixture["definition"].as_str().unwrap();
        let module_name = fixture["moduleName"].as_str().unwrap();
        for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
            let name = backend.to_string();
            let compiled = compile_definition(
                &serde_json::json!({
                    "definition": definition,
                    "moduleName": module_name,
                    "backend": name,
                    "includePrelude": true,
                })
                .to_string(),
            )
            .unwrap_or_else(|error| panic!("{name}: {error}"));
            let compiled: Value = serde_json::from_str(&compiled).unwrap();
            let definition_kore = compiled["definitionKore"].as_str().unwrap();

            // The same load and compilation as a native host with the embedded prelude.
            let loaded = load_with_options(
                ResolvedSource::new("definition.k", definition),
                module_name,
                &mut VirtualResolver::new(Vec::new(), Some(true)),
                &LoadOptions {
                    implicit_sources: vec![embedded("prelude.md").unwrap()],
                    excluded_module_attributes: vec![
                        backend.excluded_module_attribute().to_owned(),
                    ],
                    ..LoadOptions::default()
                },
            )
            .unwrap();
            let native = compile_loaded_definition(
                &loaded,
                CompileOptions {
                    backend,
                    ..CompileOptions::default()
                },
            )
            .unwrap();
            assert_eq!(definition_kore, native.definition_kore, "{name}");

            // Recorded once and asserted by every build: the portable engine (`cargo test -p
            // k-rust-wasm`), the z3-inference engine (the workspace suite), and WebAssembly.
            assert_eq!(
                sha256_hex(definition_kore),
                fixture["definitionKoreSha256"][&name].as_str().unwrap(),
                "{name}: definition.kore digest"
            );
        }
    }

    #[test]
    fn parses_a_program_with_the_embedded_prelude() {
        let result = parse_program(
            r#"{
                "definition": "requires \"domains.md\"\nmodule MAIN\n imports INT\n syntax Exp ::= Int | Exp \"+\" Exp [symbol(plus)]\nendmodule",
                "moduleName": "MAIN",
                "sort": "Exp",
                "program": "1 + 2",
                "includePrelude": true
            }"#,
        )
        .unwrap();
        let result: Value = serde_json::from_str(&result).unwrap();
        assert_eq!(
            result["text"],
            r#"plus(#token("1","Int"),#token("2","Int"))"#
        );
    }

    #[test]
    fn resolves_builtin_requires_only_with_the_prelude() {
        let error = parse_program(
            r#"{
                "definition": "requires \"domains.md\"\nmodule MAIN\nendmodule",
                "moduleName": "MAIN",
                "sort": "K",
                "program": ".K",
                "includePrelude": false
            }"#,
        )
        .unwrap_err();
        assert!(
            error.contains("was not provided in options.sources"),
            "{error}"
        );
    }

    #[test]
    fn compiles_a_portable_definition() {
        let result = compile_definition(
            r#"{
                "definition": "module MAIN\n syntax Int ::= r\"[0-9]+\" [token]\n syntax Exp ::= Int\nendmodule",
                "moduleName": "MAIN",
                "includePrelude": false
            }"#,
        )
        .unwrap();
        assert!(result.contains("definitionKore"));
        assert!(result.contains("module MAIN"));
    }
}
