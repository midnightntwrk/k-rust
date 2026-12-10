//! WebAssembly bindings for the portable, host-independent `k-rust` frontend.

mod campaign;
mod fuzz;
pub mod hooks;

use std::{collections::BTreeMap, path::Path};

use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, ImplicationRequest, ObservedRequest,
        PatternRequest, ProveRequest, SearchPatternRequest, SearchRequest, SimplifyRequest,
        deserialize_request,
    },
    builtin::embedded,
    definition::{checks::check_definition, json as definition_json},
    diagnostic::{Diagnostic, DiagnosticPolicy, Severity},
    inner::{
        BuiltinLayoutKind, LayoutObservation, ParseProvenance, ParsedProgram as InnerParsedProgram,
        ProductionMetadata, ProgramParser,
    },
    k_rust_backend::definition::BackendDefinition,
    kast::{
        Label, Sort, json as kast_json,
        parser::{parse_sort, parse_term},
        printer::Printer as KastPrinter,
    },
    kompile::{
        CompilationBackend, CompileError, CompileOptions, ConfigurationAssembler, ProgramGrammar,
        SortInjector, compile_loaded_definition, retain_runtime_frontend_sentences,
        term_to_kore_from_resolved_with_token_module,
    },
    kore::{
        ast::{Pattern as KorePattern, Sort as KoreSort},
        json as kore_json, parser::parse_definition, printer::Printer as KorePrinter,
        validity::pattern_from_text,
    },
    names::BuiltinSort,
    outer::{
        LoadOptions, ResolvedSource, SourceResolver, load_with_options, normalize_virtual_path,
    },
    provenance::SourceId,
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
    include_provenance: Option<bool>,
    include_layout: Option<bool>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CompileFrontendOptions {
    definition: String,
    module_name: String,
    syntax_module: Option<String>,
    backend: Option<String>,
    source_name: Option<String>,
    sources: Option<Vec<Source>>,
    markdown_selector: Option<String>,
    include_prelude: Option<bool>,
    kore_width: Option<u32>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CreateFrontendFromJsonOptions {
    frontend_json: String,
    main_module: String,
    syntax_module: Option<String>,
    configuration_variables: BTreeMap<String, String>,
    syntax_definition_kore: Option<String>,
    macros_kore: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct FrontendUnparseOptions {
    kore: Option<Box<RawValue>>,
    kore_text: Option<String>,
    kast: Option<Box<RawValue>>,
    mode: Option<String>,
    sort: Option<String>,
    module_name: Option<String>,
    color: Option<bool>,
    reverse_aliases: Option<bool>,
    sort_collections: Option<bool>,
    list_spelling: Option<String>,
    strict: Option<bool>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmUnparseWarning {
    kind: &'static str,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbols: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sorts: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbol: Option<String>,
}

impl From<&krs_unparse::Warning> for WasmUnparseWarning {
    fn from(warning: &krs_unparse::Warning) -> Self {
        let message = warning.to_string();
        match warning {
            krs_unparse::Warning::Unprintable(symbols) => Self {
                kind: "unprintable",
                message,
                symbols: Some(symbols.clone()),
                sorts: None,
                symbol: None,
            },
            krs_unparse::Warning::ShortColors(symbols) => Self {
                kind: "short-colors",
                message,
                symbols: Some(symbols.clone()),
                sorts: None,
                symbol: None,
            },
            krs_unparse::Warning::InvalidFormat(symbols) => Self {
                kind: "invalid-format",
                message,
                symbols: Some(symbols.clone()),
                sorts: None,
                symbol: None,
            },
            krs_unparse::Warning::ReversalBound(symbol) => Self {
                kind: "reversal-bound",
                message,
                symbols: None,
                sorts: None,
                symbol: Some(symbol.clone()),
            },
            krs_unparse::Warning::RegexTerminal(symbols) => Self {
                kind: "regex-terminal",
                message,
                symbols: Some(symbols.clone()),
                sorts: None,
                symbol: None,
            },
            krs_unparse::Warning::Instance(symbols) => Self {
                kind: "instance",
                message,
                symbols: Some(symbols.clone()),
                sorts: None,
                symbol: None,
            },
            krs_unparse::Warning::Ungrouped(sorts) => Self {
                kind: "ungrouped",
                message,
                symbols: None,
                sorts: Some(sorts.clone()),
                symbol: None,
            },
            krs_unparse::Warning::Grouped(sorts) => Self {
                kind: "grouped",
                message,
                symbols: None,
                sorts: Some(sorts.clone()),
                symbol: None,
            },
            krs_unparse::Warning::EmptyList(sorts) => Self {
                kind: "empty-list",
                message,
                symbols: None,
                sorts: Some(sorts.clone()),
                symbol: None,
            },
        }
    }
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmUnparsedTerm {
    text: String,
    warnings: Vec<WasmUnparseWarning>,
    grouped: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verified: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    read_back_error: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct FrontendParseProgramOptions {
    sort: String,
    program: String,
    module_name: Option<String>,
    include_provenance: Option<bool>,
    include_layout: Option<bool>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct WasmConfigBinding {
    text: Option<String>,
    kast: Option<Box<RawValue>>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct AssembleConfigurationOptions {
    program: Option<WasmConfigBinding>,
    sort: Option<String>,
    variables: Option<BTreeMap<String, WasmConfigBinding>>,
    stdin: Option<String>,
    io: Option<bool>,
    kore_width: Option<u32>,
}

#[derive(Deserialize, Default)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct FrontendBackendOptions {
    rewrite_order: Option<Vec<String>>,
    smt_timeout_ms: Option<u32>,
    smt_resource_limit: Option<u32>,
    smt_retry_limit: Option<u32>,
}

impl FrontendBackendOptions {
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
struct WasmKastSort {
    node: &'static str,
    name: String,
    params: Vec<WasmKastSort>,
}

impl From<&Sort> for WasmKastSort {
    fn from(sort: &Sort) -> Self {
        Self {
            node: "KSort",
            name: sort.name.clone(),
            params: sort.parameters.iter().map(Self::from).collect(),
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmKastLabel {
    node: &'static str,
    name: String,
    params: Vec<WasmKastSort>,
}

impl From<&Label> for WasmKastLabel {
    fn from(label: &Label) -> Self {
        Self {
            node: "KLabel",
            name: label.name.clone(),
            params: label.parameters.iter().map(WasmKastSort::from).collect(),
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmProductionField {
    index: usize,
    name: Option<String>,
    sort: WasmKastSort,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmProductionMetadata {
    id: String,
    sort: WasmKastSort,
    parameters: Vec<WasmKastSort>,
    label: Option<WasmKastLabel>,
    token: bool,
    fields: Vec<WasmProductionField>,
}

impl From<&ProductionMetadata> for WasmProductionMetadata {
    fn from(meta: &ProductionMetadata) -> Self {
        Self {
            id: meta.id.to_hex(),
            sort: WasmKastSort::from(&meta.sort),
            parameters: meta.parameters.iter().map(WasmKastSort::from).collect(),
            label: meta.label.as_ref().map(WasmKastLabel::from),
            token: meta.token,
            fields: meta
                .fields
                .iter()
                .map(|field| WasmProductionField {
                    index: field.index,
                    name: field.name.clone(),
                    sort: WasmKastSort::from(&field.sort),
                })
                .collect(),
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmTermOccurrence {
    index: usize,
    parent: Option<usize>,
    child_index: Option<usize>,
    start: Option<usize>,
    end: Option<usize>,
    production: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmParseProvenance {
    occurrences: Vec<WasmTermOccurrence>,
    productions: BTreeMap<String, WasmProductionMetadata>,
}

impl From<ParseProvenance> for WasmParseProvenance {
    fn from(provenance: ParseProvenance) -> Self {
        let occurrences = provenance
            .occurrences
            .into_iter()
            .map(|occ| WasmTermOccurrence {
                index: occ.index,
                parent: occ.parent,
                child_index: occ.child_index,
                start: occ.start,
                end: occ.end,
                production: occ.production.map(|id| id.to_hex()),
            })
            .collect();
        let productions = provenance
            .productions
            .iter()
            .map(|(id, meta)| (id.to_hex(), WasmProductionMetadata::from(meta)))
            .collect();
        Self {
            occurrences,
            productions,
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmLayoutPatternInfo {
    index: usize,
    canonical: String,
    source: String,
    builtin_kind: Option<&'static str>,
    production: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmLayoutSpan {
    start: usize,
    end: usize,
    patterns: Vec<usize>,
    tied: bool,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmLayoutObservation {
    patterns: Vec<WasmLayoutPatternInfo>,
    spans: Vec<WasmLayoutSpan>,
    observed_extent: usize,
    input_length: usize,
    complete: bool,
}

impl From<LayoutObservation> for WasmLayoutObservation {
    fn from(obs: LayoutObservation) -> Self {
        Self {
            patterns: obs
                .patterns
                .into_iter()
                .map(|pattern| WasmLayoutPatternInfo {
                    index: pattern.index,
                    canonical: pattern.canonical,
                    source: pattern.source,
                    builtin_kind: pattern.builtin_kind.map(|kind| match kind {
                        BuiltinLayoutKind::BlockComment => "block-comment",
                        BuiltinLayoutKind::LineComment => "line-comment",
                        BuiltinLayoutKind::Whitespace => "whitespace",
                    }),
                    production: pattern.production.map(|id| id.to_hex()),
                })
                .collect(),
            spans: obs
                .spans
                .into_iter()
                .map(|span| WasmLayoutSpan {
                    start: span.start,
                    end: span.end,
                    patterns: span.patterns,
                    tied: span.tied,
                })
                .collect(),
            observed_extent: obs.observed_extent,
            input_length: obs.input_length,
            complete: obs.complete,
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmStartReading {
    parameter: String,
    reading: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct AssembledConfiguration {
    text: String,
    kore: Box<RawValue>,
    start_readings: Vec<WasmStartReading>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ParsedProgram {
    text: String,
    kast: Box<RawValue>,
    diagnostics: Vec<WasmDiagnostic>,
    #[serde(skip_serializing_if = "Option::is_none")]
    provenance: Option<WasmParseProvenance>,
    #[serde(skip_serializing_if = "Option::is_none")]
    layout: Option<WasmLayoutObservation>,
}

#[derive(Clone, Serialize)]
#[serde(rename_all = "camelCase")]
struct CompiledDefinition {
    definition_kore: String,
    syntax_definition_kore: String,
    macros_kore: String,
    diagnostics: Vec<WasmDiagnostic>,
}

#[derive(Clone, Serialize)]
#[serde(rename_all = "camelCase")]
struct WasmInputAddress {
    input: String,
    module: String,
    index: u32,
}

#[derive(Clone, Serialize)]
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
        let request = deserialize_backend_request::<SimplifyRequest>(options).map_err(js_error)?;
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
    parse_with_parser(
        &parser,
        &sort,
        &options.program,
        diagnostics.into_iter().map(Into::into).collect(),
        options.include_provenance.unwrap_or(false),
        options.include_layout.unwrap_or(false),
    )
}

fn parse_with_parser(
    parser: &ProgramParser,
    sort: &Sort,
    source: &str,
    diagnostics: Vec<WasmDiagnostic>,
    include_provenance: bool,
    include_layout: bool,
) -> Result<String, String> {
    let (program, provenance) = if include_provenance {
        let parsed = parser
            .parse_with_provenance(sort, source, SourceId(0))
            .map_err(display_error)?;
        let presented = parser.present(parsed);
        let provenance = WasmParseProvenance::from(parser.extract_provenance(presented.term()));
        (presented, Some(provenance))
    } else {
        let presented = parser
            .parse_for_presentation(sort, source)
            .map_err(display_error)?;
        (presented, None)
    };
    let layout = include_layout.then(|| WasmLayoutObservation::from(parser.observe_layout(source)));
    serialize(&ParsedProgram {
        text: program.to_kast_text(),
        kast: raw_json(program.to_kast_json().map_err(display_error)?)?,
        diagnostics,
        provenance,
        layout,
    })
}

/// Persistent portable frontend holding a compiled/loaded [`ProgramGrammar`], cached program
/// parsers, and configuration variable metadata for repeated parsing and configuration assembly
/// (including typed KAST term bindings matching [`ConfigurationAssembler::program_term`] and
/// [`ConfigurationAssembler::bind_term`]).
#[wasm_bindgen]
pub struct WasmFrontend {
    grammar: ProgramGrammar,
    main_module: String,
    syntax_module: String,
    configuration_variables: BTreeMap<String, Sort>,
    compiled: Option<CompiledDefinition>,
    unparser_kore: Option<(String, String)>,
    unparser: Option<krs_unparse::Unparser>,
    parsers: BTreeMap<String, ProgramParser>,
}

/// Compile an in-memory K definition once and return a reusable [`WasmFrontend`] handle.
#[wasm_bindgen(js_name = compileFrontendWasm)]
pub fn compile_frontend_wasm(options: &str) -> Result<WasmFrontend, JsError> {
    compile_frontend(options).map_err(js_error)
}

/// Construct a [`WasmFrontend`] handle from precompiled frontend JSON (`KRUST-PROVENANCE` or
/// `Definition` JSON) and declared configuration variable sorts, without recompiling K source.
#[wasm_bindgen(js_name = createFrontendFromJsonWasm)]
pub fn create_frontend_from_json_wasm(options: &str) -> Result<WasmFrontend, JsError> {
    create_frontend_from_json(options).map_err(js_error)
}

fn compile_frontend(options: &str) -> Result<WasmFrontend, String> {
    let options: CompileFrontendOptions = serde_json::from_str(options).map_err(display_error)?;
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
    let mut frontend = loaded.into_definition();
    retain_runtime_frontend_sentences(&mut frontend);
    let grammar = ProgramGrammar::new(&frontend).map_err(display_error)?;
    let syntax_module = options
        .syntax_module
        .unwrap_or_else(|| options.module_name.clone());
    if grammar.resolved().module_id(&syntax_module).is_none() {
        return Err(format!(
            "syntax module {syntax_module:?} was not found in the loaded definition"
        ));
    }
    let unparser_kore = Some((
        artifacts.syntax_definition_kore.clone(),
        artifacts.macros_kore.clone(),
    ));
    let compiled = CompiledDefinition {
        definition_kore: artifacts.definition_kore,
        syntax_definition_kore: artifacts.syntax_definition_kore,
        macros_kore: artifacts.macros_kore,
        diagnostics: artifacts.diagnostics.into_iter().map(Into::into).collect(),
    };
    Ok(WasmFrontend {
        grammar,
        main_module: options.module_name,
        syntax_module,
        configuration_variables: artifacts.configuration_variables,
        compiled: Some(compiled),
        unparser_kore,
        unparser: None,
        parsers: BTreeMap::new(),
    })
}

fn create_frontend_from_json(options: &str) -> Result<WasmFrontend, String> {
    let options: CreateFrontendFromJsonOptions =
        serde_json::from_str(options).map_err(display_error)?;
    let unparser_kore_input = match (options.syntax_definition_kore, options.macros_kore) {
        (Some(syntax_definition_kore), macros_kore) => {
            Some((syntax_definition_kore, macros_kore.unwrap_or_default()))
        }
        (None, Some(_)) => {
            return Err("'macrosKore' requires 'syntaxDefinitionKore'".to_owned());
        }
        (None, None) => None,
    };
    let mut definition = match definition_json::from_provenance_str(&options.frontend_json) {
        Ok(provenance) => provenance.definition,
        Err(prov_error) => definition_json::from_str(&options.frontend_json).map_err(|def_error| {
            format!("could not decode frontend JSON as provenance ({prov_error}) or definition ({def_error})")
        })?,
    };
    retain_runtime_frontend_sentences(&mut definition);
    let grammar = ProgramGrammar::new(&definition).map_err(display_error)?;
    if grammar.resolved().module_id(&options.main_module).is_none() {
        return Err(format!(
            "main module {:?} was not found in the frontend definition",
            options.main_module
        ));
    }
    let syntax_module = options
        .syntax_module
        .unwrap_or_else(|| options.main_module.clone());
    if grammar.resolved().module_id(&syntax_module).is_none() {
        return Err(format!(
            "syntax module {syntax_module:?} was not found in the frontend definition"
        ));
    }
    let mut configuration_variables = BTreeMap::new();
    for (raw_name, sort_text) in options.configuration_variables {
        let name = raw_name.strip_prefix('$').unwrap_or(&raw_name).to_owned();
        if name.is_empty() {
            return Err(format!(
                "configuration variable name {raw_name:?} must not be empty"
            ));
        }
        let sort = parse_sort(&sort_text).map_err(display_error)?;
        if configuration_variables.insert(name.clone(), sort).is_some() {
            return Err(format!(
                "configuration variable ${name} was declared more than once"
            ));
        }
    }
    let unparser = match unparser_kore_input {
        Some((syntax_definition_kore, macros_kore)) => {
            let unparser = krs_unparse::Unparser::from_kore(&syntax_definition_kore, &macros_kore)
                .map_err(display_error)?
                .with_program_grammar(grammar.definition());
            Some(unparser)
        }
        None => None,
    };
    Ok(WasmFrontend {
        grammar,
        main_module: options.main_module,
        syntax_module,
        configuration_variables,
        compiled: None,
        unparser_kore: None,
        unparser,
        parsers: BTreeMap::new(),
    })
}

enum DecodedBinding {
    Text(String),
    Term(k_rust::kast::Term),
}

fn decode_binding(binding: WasmConfigBinding) -> Result<DecodedBinding, String> {
    match (binding.text, binding.kast) {
        (Some(text), None) => Ok(DecodedBinding::Text(text)),
        (None, Some(raw)) => {
            let term = kast_json::from_str(raw.get()).map_err(display_error)?;
            k_rust::kompile::validate_concrete_kast_input(&term)?;
            Ok(DecodedBinding::Term(term))
        }
        _ => Err("each configuration binding must set exactly one of 'text' or 'kast'".to_owned()),
    }
}

fn default_program_start_sort(variables: &BTreeMap<String, Sort>) -> Sort {
    match variables.get("PGM") {
        Some(sort) if sort.is_builtin(BuiltinSort::K) => Sort::builtin(BuiltinSort::KItem),
        Some(sort) => sort.clone(),
        None => Sort::builtin(BuiltinSort::KItem),
    }
}

#[wasm_bindgen]
impl WasmFrontend {
    #[wasm_bindgen(getter, js_name = mainModule)]
    pub fn main_module(&self) -> String {
        self.main_module.clone()
    }

    #[wasm_bindgen(getter, js_name = syntaxModule)]
    pub fn syntax_module(&self) -> String {
        self.syntax_module.clone()
    }

    #[wasm_bindgen(getter, js_name = configurationVariables)]
    pub fn configuration_variables(&self) -> Result<String, JsError> {
        let map: BTreeMap<&str, String> = self
            .configuration_variables
            .iter()
            .map(|(name, sort)| (name.as_str(), sort.to_string()))
            .collect();
        serialize(&map).map_err(js_error)
    }

    /// Return the compiled KORE artifacts if this frontend was created from K source, else `null`.
    #[wasm_bindgen(js_name = compiledDefinition)]
    pub fn compiled_definition(&self) -> Result<String, JsError> {
        serialize(&self.compiled).map_err(js_error)
    }

    /// Create a [`WasmBackend`] from the definition already compiled by this frontend without
    /// compiling the K source a second time.
    #[wasm_bindgen(js_name = createBackend)]
    pub fn create_backend(&self, options: Option<String>) -> Result<WasmBackend, JsError> {
        let compiled = self.compiled.as_ref().ok_or_else(|| {
            JsError::new(
                "createBackend requires a frontend created with compileFrontendWasm (no compiled KORE is attached)",
            )
        })?;
        let options = match options {
            Some(text) => serde_json::from_str::<FrontendBackendOptions>(&text).map_err(js_error)?,
            None => FrontendBackendOptions::default(),
        };
        let solver = options.solver().map_err(js_error)?;
        let inner = backend(
            &compiled.definition_kore,
            &self.main_module,
            options.rewrite_order.as_deref(),
            solver,
        )
        .map_err(|error| JsError::new(&error))?;
        Ok(WasmBackend { inner })
    }

    /// Parse one concrete program using a cached [`ProgramParser`], optionally returning
    /// per-occurrence provenance (`includeProvenance`) and scanner layout observations
    /// (`includeLayout`).
    #[wasm_bindgen(js_name = parseProgram)]
    pub fn parse_program(&mut self, options: &str) -> Result<String, JsError> {
        self.parse_program_inner(options).map_err(js_error)
    }

    /// Assemble `initGeneratedTopCell` from text or typed KAST JSON v4 configuration variable
    /// bindings (matching [`ConfigurationAssembler::program_term`] and
    /// [`ConfigurationAssembler::bind_term`]).
    #[wasm_bindgen(js_name = assembleConfiguration)]
    pub fn assemble_configuration(&self, options: &str) -> Result<String, JsError> {
        self.assemble_configuration_inner(options).map_err(js_error)
    }

    /// Unparse a KORE term (KORE JSON v1 or textual KORE) or a KAST AST (KAST JSON v4) back to
    /// surface syntax using `krs-unparse`.
    ///
    /// Supports `"pretty"` mode (`Mode::Pretty`, like `krun --output pretty`) and `"program"` mode
    /// (`Mode::Program`, mirroring `krs-exec::Semantics::unparse_program` with strict brackets,
    /// alias/list disambiguation, and `parseProgram` read-back verification).
    #[wasm_bindgen(js_name = unparse)]
    pub fn unparse(&mut self, options: &str) -> Result<String, JsError> {
        self.unparse_inner(options).map_err(js_error)
    }
}

impl WasmFrontend {
    fn parse_program_inner(&mut self, options: &str) -> Result<String, String> {
        let options: FrontendParseProgramOptions =
            serde_json::from_str(options).map_err(display_error)?;
        let module_name = options
            .module_name
            .unwrap_or_else(|| self.syntax_module.clone());
        let sort = parse_sort(&options.sort).map_err(display_error)?;
        if !self.parsers.contains_key(&module_name) {
            let parser = ProgramParser::from_resolved(self.grammar.resolved(), &module_name)
                .map_err(display_error)?;
            self.parsers.insert(module_name.clone(), parser);
        }
        let parser = &self.parsers[&module_name];
        parse_with_parser(
            parser,
            &sort,
            &options.program,
            Vec::new(),
            options.include_provenance.unwrap_or(false),
            options.include_layout.unwrap_or(false),
        )
    }

    fn assemble_configuration_inner(&self, options: &str) -> Result<String, String> {
        let options: AssembleConfigurationOptions =
            serde_json::from_str(options).map_err(display_error)?;
        let mut assembler = ConfigurationAssembler::new(
            &self.grammar,
            self.main_module.clone(),
            self.syntax_module.clone(),
            &self.configuration_variables,
        );
        let mut program = options.program.map(decode_binding).transpose()?;
        let program_from_field = program.is_some();
        let mut has_kast_binding = matches!(program, Some(DecodedBinding::Term(_)));
        let mut variables = BTreeMap::new();
        for (raw_name, binding) in options.variables.unwrap_or_default() {
            let name = raw_name.strip_prefix('$').unwrap_or(&raw_name).to_owned();
            if name.is_empty() {
                return Err(format!(
                    "configuration variable name {raw_name:?} must not be empty"
                ));
            }
            let decoded = decode_binding(binding)?;
            if matches!(decoded, DecodedBinding::Term(_)) {
                has_kast_binding = true;
            }
            if name == "PGM" {
                if program.is_some() {
                    return Err(if program_from_field {
                        "configuration variable $PGM was supplied in both 'program' and 'variables'"
                            .to_owned()
                    } else {
                        "configuration variable $PGM was supplied more than once".to_owned()
                    });
                }
                program = Some(decoded);
            } else if variables.insert(name.clone(), decoded).is_some() {
                return Err(format!(
                    "configuration variable ${name} was supplied more than once"
                ));
            }
        }
        match program {
            Some(DecodedBinding::Text(source)) => {
                let start_sort = match options.sort.as_deref() {
                    Some(sort_text) => parse_sort(sort_text).map_err(display_error)?,
                    None => default_program_start_sort(&self.configuration_variables),
                };
                assembler
                    .program(&start_sort, &source)
                    .map_err(display_error)?;
            }
            Some(DecodedBinding::Term(term)) => {
                if options.sort.is_some() {
                    return Err(
                        "'sort' applies only when 'program' is supplied as surface 'text'"
                            .to_owned(),
                    );
                }
                assembler.program_term(term).map_err(display_error)?;
            }
            None => {
                if options.sort.is_some() {
                    return Err(
                        "'sort' applies only when 'program' is supplied as surface 'text'"
                            .to_owned(),
                    );
                }
            }
        }
        let io_enabled = options.io.unwrap_or(false);
        if options.io.is_some() && variables.contains_key("IO") {
            return Err(
                "configuration variable $IO was supplied in both 'io' and 'variables'".to_owned(),
            );
        }
        if options.stdin.is_some() && io_enabled {
            return Err("'stdin' cannot be combined with 'io: true'".to_owned());
        }
        if options.stdin.is_some() && variables.contains_key("STDIN") {
            return Err(
                "configuration variable $STDIN was supplied in both 'stdin' and 'variables'"
                    .to_owned(),
            );
        }
        for (name, binding) in variables {
            match binding {
                DecodedBinding::Text(source) => {
                    assembler.bind(&name, &source).map_err(display_error)?;
                }
                DecodedBinding::Term(term) => {
                    assembler.bind_term(&name, term).map_err(display_error)?;
                }
            }
        }
        let stdin_empty = options.stdin.is_none();
        let stdin_bytes = options.stdin.map(String::into_bytes).unwrap_or_default();
        assembler
            .bind_stream_defaults(io_enabled, stdin_empty, || {
                Ok::<_, k_rust::kompile::ConfigurationError>(stdin_bytes)
            })
            .map_err(display_error)?;
        let start = assembler.finish().map_err(display_error)?;
        if has_kast_binding {
            k_rust::kompile::validate_concrete_kore_pattern(&start.pattern)?;
        }
        let mut start_readings: Vec<WasmStartReading> = Vec::new();
        for reading in &start.content_readings {
            let entry = WasmStartReading {
                parameter: reading.parameter.to_owned(),
                reading: reading.reading.to_owned(),
            };
            if !start_readings
                .iter()
                .any(|existing| existing.parameter == entry.parameter && existing.reading == entry.reading)
            {
                start_readings.push(entry);
            }
        }
        serialize(&AssembledConfiguration {
            text: kore_printer(options.kore_width).print_pattern(&start.pattern),
            kore: raw_json(kore_json::to_string(&start.pattern).map_err(display_error)?)?,
            start_readings,
        })
    }

    fn ensure_unparser(&mut self) -> Result<(), String> {
        if self.unparser.is_some() {
            return Ok(());
        }
        let Some((syntax_definition_kore, macros_kore)) = self.unparser_kore.as_ref() else {
            return Err(
                "unparse requires syntaxDefinitionKore (create the frontend with compileFrontendWasm or pass syntaxDefinitionKore to createFrontendFromJsonWasm)"
                    .to_owned(),
            );
        };
        let unparser = krs_unparse::Unparser::from_kore(syntax_definition_kore, macros_kore)
            .map_err(display_error)?
            .with_program_grammar(self.grammar.definition());
        self.unparser = Some(unparser);
        self.unparser_kore = None;
        Ok(())
    }

    fn ensure_parser(&mut self, module_name: &str) -> Result<(), String> {
        if !self.parsers.contains_key(module_name) {
            let parser = ProgramParser::from_resolved(self.grammar.resolved(), module_name)
                .map_err(display_error)?;
            self.parsers.insert(module_name.to_owned(), parser);
        }
        Ok(())
    }

    fn unparse_inner(&mut self, options: &str) -> Result<String, String> {
        let options: FrontendUnparseOptions =
            serde_json::from_str(options).map_err(display_error)?;

        let input_count = usize::from(options.kore.is_some())
            + usize::from(options.kore_text.is_some())
            + usize::from(options.kast.is_some());
        if input_count != 1 {
            return Err(
                "unparse requires exactly one of 'kore', 'koreText', or 'kast'".to_owned(),
            );
        }

        let mode = match options.mode.as_deref().unwrap_or("pretty") {
            "pretty" => krs_unparse::Mode::Pretty,
            "program" => krs_unparse::Mode::Program,
            other => {
                return Err(format!(
                    "unparse 'mode' must be 'program' or 'pretty', got {other:?}"
                ));
            }
        };

        let explicit_list_spelling = match options.list_spelling.as_deref() {
            None => None,
            Some("program") => Some(krs_unparse::ListSpelling::Program),
            Some("k") => Some(krs_unparse::ListSpelling::K),
            Some(other) => {
                return Err(format!(
                    "unparse 'listSpelling' must be 'program' or 'k', got {other:?}"
                ));
            }
        };

        let module_name = options
            .module_name
            .unwrap_or_else(|| self.syntax_module.clone());
        if self.grammar.resolved().module_id(&module_name).is_none() {
            return Err(format!(
                "syntax module {module_name:?} was not found in the frontend definition"
            ));
        }

        self.ensure_unparser()?;

        let (pattern, input_kast) = if let Some(raw) = options.kore {
            let pattern = kore_json::from_str(raw.get()).map_err(display_error)?;
            (pattern, None)
        } else if let Some(text) = options.kore_text {
            let pattern = pattern_from_text(&text).map_err(display_error)?;
            (pattern, None)
        } else {
            let raw = options.kast.expect("checked input_count == 1");
            let term = kast_json::from_str(raw.get()).map_err(display_error)?;
            let hint_sort = options
                .sort
                .as_deref()
                .map(parse_unparse_sort)
                .transpose()?;
            #[cfg(target_family = "wasm")]
            {
                check_kast_term_depth(&term, krs_unparse::DEFAULT_WASM_MAX_DEPTH)?;
                if let Some(sort) = hint_sort.as_ref() {
                    check_kast_sort_depth(sort, krs_unparse::DEFAULT_WASM_MAX_DEPTH)?;
                }
            }
            let pattern = self.kast_to_injected_kore(&term, hint_sort.as_ref(), &module_name)?;
            (pattern, Some(term))
        };

        self.unparser
            .as_ref()
            .expect("initialized")
            .check_depth(&pattern)
            .map_err(display_error)?;

        let color = options.color.unwrap_or(false);
        let sort_collections = options
            .sort_collections
            .unwrap_or(mode == krs_unparse::Mode::Pretty);
        let strict = options.strict.unwrap_or(false);

        if mode == krs_unparse::Mode::Pretty {
            let unparser = self.unparser.as_ref().expect("initialized");
            let printed = unparser
                .try_print_kore(
                    &pattern,
                    &krs_unparse::Options {
                        mode: krs_unparse::Mode::Pretty,
                        color,
                        reverse_aliases: options.reverse_aliases.unwrap_or(true),
                        sort_collections,
                        list_spelling: explicit_list_spelling
                            .unwrap_or(krs_unparse::ListSpelling::Program),
                    },
                )
                .map_err(display_error)?;
            let warnings: Vec<WasmUnparseWarning> =
                printed.warnings.iter().map(Into::into).collect();
            if strict && !warnings.is_empty() {
                let messages = warnings
                    .iter()
                    .map(|warning| warning.message.as_str())
                    .collect::<Vec<_>>()
                    .join("; ");
                return Err(format!("strict unparse failed with warnings: {messages}"));
            }
            return serialize(&WasmUnparsedTerm {
                text: printed.text,
                warnings,
                grouped: printed.grouped,
                verified: None,
                read_back_error: None,
            });
        }

        // Program mode: resolve target sort, mirror `krs-exec::Semantics::unparse_program`'s
        // candidate schedule (`reversed`, `unreversed`, `stated`), and verify read-back via
        // `ProgramParser` so `parseProgram(unparse(term)) == term` is checked explicitly.
        let target_sort = self.resolve_program_unparse_sort(
            options.sort.as_deref(),
            &module_name,
            &pattern,
        )?;
        self.ensure_parser(&module_name)?;

        let expected_expanded = input_kast.as_ref().and_then(|term| {
            let expander = self.grammar.macro_definition().ok()?;
            let expanded = expander
                .expand_program(
                    &self.main_module,
                    InnerParsedProgram::from_term(term.clone()),
                    &target_sort,
                )
                .ok()?;
            self.kast_to_injected_kore(expanded.term(), Some(&target_sort), &module_name)
                .ok()
        });

        let candidates: Vec<(bool, krs_unparse::ListSpelling)> =
            match (options.reverse_aliases, explicit_list_spelling) {
                (None, None) => vec![
                    (true, krs_unparse::ListSpelling::Program),
                    (false, krs_unparse::ListSpelling::Program),
                    (false, krs_unparse::ListSpelling::K),
                ],
                (Some(rev), None) => {
                    let mut list = vec![(rev, krs_unparse::ListSpelling::Program)];
                    list.push((rev, krs_unparse::ListSpelling::K));
                    list
                }
                (None, Some(spelling)) => vec![(true, spelling), (false, spelling)],
                (Some(rev), Some(spelling)) => vec![(rev, spelling)],
            };

        let unparser = self.unparser.as_ref().expect("initialized");
        let mut printed_candidates = Vec::with_capacity(candidates.len());
        let mut first_print_error: Option<String> = None;
        for &(reverse_aliases, list_spelling) in &candidates {
            match unparser.try_print_kore(
                &pattern,
                &krs_unparse::Options {
                    mode: krs_unparse::Mode::Program,
                    color: false,
                    reverse_aliases,
                    sort_collections,
                    list_spelling,
                },
            ) {
                Ok(printed) => printed_candidates.push((reverse_aliases, list_spelling, printed)),
                Err(error) => {
                    if options.reverse_aliases.is_some() {
                        return Err(display_error(error));
                    }
                    if first_print_error.is_none() {
                        first_print_error = Some(display_error(error));
                    }
                }
            }
        }
        if printed_candidates.is_empty() {
            return Err(first_print_error.expect("nonempty candidates"));
        }

        let mut verified_choice: Option<(bool, krs_unparse::ListSpelling, krs_unparse::Printed)> =
            None;
        let mut first_read_back_error: Option<String> = None;

        for (index, (reverse_aliases, list_spelling, printed)) in
            printed_candidates.iter().enumerate()
        {
            // Skip duplicate candidate text (e.g. when no alias reversed).
            if index > 0 && printed_candidates[..index].iter().any(|(_, _, prev)| prev.text == printed.text) {
                continue;
            }
            match self.verify_program_read_back(
                &module_name,
                &target_sort,
                &printed.text,
                &pattern,
                input_kast.as_ref(),
                expected_expanded.as_ref(),
            ) {
                Ok(()) => {
                    let mut clean = printed.clone();
                    clean
                        .warnings
                        .retain(|warning| !matches!(warning, krs_unparse::Warning::Ungrouped(_)));
                    verified_choice = Some((*reverse_aliases, *list_spelling, clean));
                    break;
                }
                Err(error) => {
                    if first_read_back_error.is_none() {
                        first_read_back_error = Some(error);
                    }
                }
            }
        }

        let (chosen_rev, chosen_list, chosen_printed, verified, read_back_error) =
            if let Some((rev, list, printed)) = verified_choice {
                (rev, list, printed, true, None)
            } else {
                // Mirror `krs-exec::Semantics::program_print` fallback selection: prefer unreversed
                // (or K list spelling if unreversed had no EmptyList warning and differs).
                let unreversed = printed_candidates
                    .iter()
                    .find(|(rev, list, _)| !*rev && *list == krs_unparse::ListSpelling::Program)
                    .or_else(|| printed_candidates.first())
                    .expect("nonempty candidates");
                let stated = printed_candidates.iter().find(|(rev, list, _)| {
                    *rev == unreversed.0 && *list == krs_unparse::ListSpelling::K
                });
                let states_lists = unreversed.2.warnings.iter().any(|warning| {
                    matches!(warning, krs_unparse::Warning::EmptyList(_))
                });
                let picked = match stated {
                    Some(stated) if !states_lists && stated.2.text != unreversed.2.text => stated,
                    _ => unreversed,
                };
                (
                    picked.0,
                    picked.1,
                    picked.2.clone(),
                    false,
                    first_read_back_error,
                )
            };

        let final_text = if color {
            let unparser = self.unparser.as_ref().expect("initialized");
            unparser
                .try_print_kore(
                    &pattern,
                    &krs_unparse::Options {
                        mode: krs_unparse::Mode::Program,
                        color: true,
                        reverse_aliases: chosen_rev,
                        sort_collections,
                        list_spelling: chosen_list,
                    },
                )
                .map_err(display_error)?
                .text
        } else {
            chosen_printed.text
        };

        let warnings: Vec<WasmUnparseWarning> =
            chosen_printed.warnings.iter().map(Into::into).collect();
        if strict && (!verified || !warnings.is_empty()) {
            let mut reasons = Vec::new();
            if let Some(error) = &read_back_error {
                reasons.push(error.clone());
            }
            for warning in &warnings {
                reasons.push(warning.message.clone());
            }
            return Err(format!(
                "strict program unparse failed: {}",
                reasons.join("; ")
            ));
        }

        serialize(&WasmUnparsedTerm {
            text: final_text,
            warnings,
            grouped: chosen_printed.grouped,
            verified: Some(verified),
            read_back_error,
        })
    }

    fn resolve_program_unparse_sort(
        &self,
        explicit: Option<&str>,
        module_name: &str,
        pattern: &KorePattern,
    ) -> Result<Sort, String> {
        let resolved = self.grammar.resolved();
        let module_id = resolved.module_id(module_name).ok_or_else(|| {
            format!("syntax module {module_name:?} was not found in the frontend definition")
        })?;
        let views = resolved.views();
        let module_sorts = views.sort_catalog(module_id).all_sorts();

        if let Some(sort_text) = explicit {
            let sort = parse_unparse_sort(sort_text)?;
            if !module_sorts.contains(&sort) && !sort.is_builtin(BuiltinSort::KItem) {
                return Err(format!(
                    "sort {sort} is not declared in syntax module {module_name:?}"
                ));
            }
            return Ok(sort);
        }

        let unparser = self.unparser.as_ref().expect("initialized");
        // If `pattern` is wrapped in a cell/computation injection to KItem/K, inspect the inner
        // injected term's sort first so extracted execution cells unparse at their AST sort.
        if let Some(inferred) = infer_program_sort_from_pattern(pattern, unparser, module_sorts) {
            return Ok(inferred);
        }

        let default = default_program_start_sort(&self.configuration_variables);
        if module_sorts.contains(&default) || default.is_builtin(BuiltinSort::KItem) {
            return Ok(default);
        }
        Err(format!(
            "could not infer a target program sort in syntax module {module_name:?}; pass 'sort' explicitly"
        ))
    }

    fn kast_to_injected_kore(
        &self,
        term: &k_rust::kast::Term,
        expected_sort: Option<&Sort>,
        token_module: &str,
    ) -> Result<KorePattern, String> {
        let injector =
            SortInjector::new(self.grammar.resolved(), &self.main_module).map_err(display_error)?;
        let injected = match expected_sort {
            Some(sort) => injector.inject(term, sort).map_err(display_error)?,
            None => injector.inject_at_top(term).map_err(display_error)?,
        };
        term_to_kore_from_resolved_with_token_module(
            self.grammar.resolved(),
            &self.main_module,
            token_module,
            &injected,
        )
        .map_err(display_error)
    }

    fn verify_program_read_back(
        &self,
        module_name: &str,
        target_sort: &Sort,
        printed_text: &str,
        input_kore: &KorePattern,
        input_kast: Option<&k_rust::kast::Term>,
        expected_expanded: Option<&KorePattern>,
    ) -> Result<(), String> {
        let parser = &self.parsers[module_name];
        let parsed_back = parser.parse(target_sort, printed_text).map_err(|error| {
            format!(
                "printed text {printed_text:?} did not parse at sort {target_sort}: {error}"
            )
        })?;
        if let Some(expected_kast) = input_kast
            && parsed_back.typed_term() == expected_kast
        {
            return Ok(());
        }
        let read_kore = self
            .kast_to_injected_kore(parsed_back.typed_term(), Some(target_sort), module_name)
            .map_err(|error| {
                format!("read-back term for {printed_text:?} failed KORE lowering: {error}")
            })?;
        if strip_outer_injs(&read_kore) == strip_outer_injs(input_kore) {
            return Ok(());
        }
        if let Ok(expander) = self.grammar.macro_definition()
            && let Ok(expanded) = expander.expand_program(&self.main_module, parsed_back, target_sort)
            && let Ok(expanded_kore) =
                self.kast_to_injected_kore(expanded.term(), Some(target_sort), module_name)
        {
            let target = expected_expanded.unwrap_or(input_kore);
            if strip_outer_injs(&expanded_kore) == strip_outer_injs(target) {
                return Ok(());
            }
        }
        Err(format!(
            "printed text {printed_text:?} parsed back to a different term at sort {target_sort}"
        ))
    }
}

fn strip_outer_injs(mut pattern: &KorePattern) -> &KorePattern {
    while let KorePattern::Application { symbol, arguments } = pattern {
        if symbol.name == "inj" && arguments.len() == 1 {
            pattern = &arguments[0];
        } else {
            break;
        }
    }
    pattern
}

fn kore_sort_to_k_sort(sort: &KoreSort) -> Option<Sort> {
    kore_sort_to_k_sort_at(sort, 1, krs_unparse::DEFAULT_WASM_MAX_DEPTH)
}

/// Iteratively checks that raw KAST sort syntax (`Name{Param{...}}`) does not exceed `max_depth`
/// levels of `{...}` nesting before recursive `parse_sort` runs on `wasm32`.
#[cfg_attr(not(target_family = "wasm"), allow(dead_code))]
fn check_kast_sort_text_depth(sort_text: &str, max_depth: usize) -> Result<(), String> {
    let mut depth = 1usize;
    if depth > max_depth {
        return Err(format!(
            "KAST sort nesting depth ({depth}) exceeds maximum unparse depth ({max_depth})"
        ));
    }
    for byte in sort_text.bytes() {
        match byte {
            b'{' => {
                depth = depth.saturating_add(1);
                if depth > max_depth {
                    return Err(format!(
                        "KAST sort nesting depth ({depth}) exceeds maximum unparse depth ({max_depth})"
                    ));
                }
            }
            b'}' => {
                depth = depth.saturating_sub(1).max(1);
            }
            _ => {}
        }
    }
    Ok(())
}

/// Parses a KAST sort string for `unparse`, checking `{...}` nesting depth first on `wasm32`.
fn parse_unparse_sort(sort_text: &str) -> Result<Sort, String> {
    #[cfg(target_family = "wasm")]
    check_kast_sort_text_depth(sort_text, krs_unparse::DEFAULT_WASM_MAX_DEPTH)?;
    parse_sort(sort_text).map_err(display_error)
}

/// Iteratively checks that a KAST `Sort`'s nesting depth does not exceed `max_depth`.
#[cfg_attr(not(target_family = "wasm"), allow(dead_code))]
fn check_kast_sort_depth(sort: &Sort, max_depth: usize) -> Result<(), String> {
    let mut stack = vec![(sort, 1usize)];
    while let Some((current, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(format!(
                "KAST sort nesting depth ({depth}) exceeds maximum unparse depth ({max_depth})"
            ));
        }
        for param in &current.parameters {
            stack.push((param, depth + 1));
        }
    }
    Ok(())
}

/// Iteratively checks that a KAST `Term` (including right-nested `KSequence` spines and embedded
/// `Sort`s) fits within `max_depth` before `SortInjector` / `term_to_kore` recurse on `wasm32`.
#[cfg_attr(not(target_family = "wasm"), allow(dead_code))]
fn check_kast_term_depth(term: &k_rust::kast::Term, max_depth: usize) -> Result<(), String> {
    use k_rust::kast::Term;
    let mut stack = vec![(term, 1usize)];
    while let Some((current, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(format!(
                "KAST term nesting depth ({depth}) exceeds maximum unparse depth ({max_depth})"
            ));
        }
        match current {
            Term::InjectedLabel(label) => {
                for param in &label.parameters {
                    check_kast_sort_depth(param, max_depth)?;
                }
            }
            Term::Token { sort, .. } => {
                check_kast_sort_depth(sort, max_depth)?;
            }
            Term::Variable { sort, .. } => {
                if let Some(sort) = sort {
                    check_kast_sort_depth(sort, max_depth)?;
                }
            }
            Term::Rewrite { left, right } => {
                stack.push((left, depth + 1));
                stack.push((right, depth + 1));
            }
            Term::As { pattern, alias } => {
                stack.push((pattern, depth + 1));
                stack.push((alias, depth + 1));
            }
            Term::Annotated { term, metadata } => {
                if let Some(sort) = &metadata.sort {
                    check_kast_sort_depth(sort, max_depth)?;
                }
                stack.push((term, depth + 1));
            }
            Term::Apply { label, arguments } => {
                for param in &label.parameters {
                    check_kast_sort_depth(param, max_depth)?;
                }
                for argument in arguments {
                    stack.push((argument, depth + 1));
                }
            }
            Term::Sequence(items) => {
                // `term_to_kore` lowers `Sequence` to a right-nested `kseq` spine of depth
                // `items.len()`, with item `i` nested at `depth + 1 + i`.
                let spine_depth = depth.saturating_add(items.len());
                if spine_depth > max_depth {
                    return Err(format!(
                        "KAST term nesting depth ({spine_depth}) exceeds maximum unparse depth ({max_depth})"
                    ));
                }
                for (index, item) in items.iter().enumerate() {
                    stack.push((item, depth.saturating_add(index + 1)));
                }
            }
        }
    }
    Ok(())
}

fn kore_sort_to_k_sort_at(sort: &KoreSort, depth: usize, max_depth: usize) -> Option<Sort> {
    if depth > max_depth {
        return None;
    }
    let KoreSort::Application { name, arguments } = sort else {
        return None;
    };
    let k_name = krs_unparse::decode_kore(name.strip_prefix("Sort")?);
    let mut params = Vec::with_capacity(arguments.len());
    for arg in arguments {
        params.push(kore_sort_to_k_sort_at(arg, depth + 1, max_depth)?);
    }
    Some(Sort {
        name: k_name,
        parameters: params,
    })
}

fn infer_program_sort_from_pattern(
    pattern: &KorePattern,
    unparser: &krs_unparse::Unparser,
    module_sorts: &std::collections::BTreeSet<Sort>,
) -> Option<Sort> {
    let candidate = |pat: &KorePattern| {
        let kore_sort = unparser.result_sort_of_pattern(pat)?;
        let k_sort = kore_sort_to_k_sort(&kore_sort)?;
        module_sorts.contains(&k_sort).then_some(k_sort)
    };
    if let Some(sort) = candidate(pattern)
        && !sort.is_builtin(BuiltinSort::K)
        && !sort.is_builtin(BuiltinSort::KItem)
    {
        return Some(sort);
    }
    let stripped = strip_outer_injs(pattern);
    if !std::ptr::eq(stripped, pattern)
        && let Some(sort) = candidate(stripped)
        && !sort.is_builtin(BuiltinSort::K)
        && !sort.is_builtin(BuiltinSort::KItem)
    {
        return Some(sort);
    }
    candidate(pattern)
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

    #[test]
    fn wasm_parse_provenance_and_layout_are_purely_observational_and_exact() {
        let definition = r#"
module BLOCKS
  syntax Id ::= r"[a-z]+" [token]
  syntax Stmt ::= Id
                | "{" body:Stmts "}" [symbol(block)]
  syntax Stmts ::= NeList{Stmt, ""} [symbol(stmts)]
endmodule
"#;
        let run = |program: &str, include_provenance: bool, include_layout: bool| -> Value {
            let req = serde_json::json!({
                "definition": definition,
                "moduleName": "BLOCKS",
                "sort": "Stmt",
                "program": program,
                "includePrelude": false,
                "includeProvenance": include_provenance,
                "includeLayout": include_layout,
            });
            let raw = parse_program(&req.to_string()).unwrap();
            serde_json::from_str(&raw).unwrap()
        };

        let source = "{ { x } }";
        let base = run(source, false, false);
        let prov_only = run(source, true, false);
        let prov_and_layout = run(source, true, true);
        let layout_only = run(source, false, true);

        // Pure observational invariance: text, kast, diagnostics never move.
        for variant in [&prov_only, &prov_and_layout, &layout_only] {
            assert_eq!(base["text"], variant["text"]);
            assert_eq!(base["kast"], variant["kast"]);
            assert_eq!(base["diagnostics"], variant["diagnostics"]);
        }
        assert!(base.get("provenance").is_none());
        assert!(base.get("layout").is_none());
        assert!(layout_only.get("provenance").is_none());
        assert!(prov_only.get("layout").is_none());
        // Existing occurrence & production data is byte-for-byte identical whether includeLayout is on or off.
        assert_eq!(
            serde_json::to_string(&prov_only["provenance"]).unwrap(),
            serde_json::to_string(&prov_and_layout["provenance"]).unwrap()
        );

        // Exact byte spans on nested closing braces + named field metadata.
        let occurrences = prov_only["provenance"]["occurrences"].as_array().unwrap();
        assert_eq!((&occurrences[0]["start"], &occurrences[0]["end"]), (&serde_json::json!(0), &serde_json::json!(9)));
        let outer_prod_id = occurrences[0]["production"].as_str().unwrap();
        let outer_prod = &prov_only["provenance"]["productions"][outer_prod_id];
        assert_eq!(outer_prod["label"]["name"], "block");
        assert_eq!(outer_prod["fields"][0]["name"], "body");
        assert!(occurrences.iter().any(|o| o["start"] == 2 && o["end"] == 7));
        assert!(occurrences.iter().any(|o| o["start"] == 4 && o["end"] == 5));

        // Equal-width whitespace vs block comment vs line comment layout observations.
        let pair_def = r#"
module PAIR
  syntax Id ::= r"[a-z]+" [token]
  syntax Pair ::= Id Id [symbol(pair)]
endmodule
"#;
        let pair_layout = |program: &str| -> Value {
            let req = serde_json::json!({
                "definition": pair_def,
                "moduleName": "PAIR",
                "sort": "Pair",
                "program": program,
                "includePrelude": false,
                "includeLayout": true,
            });
            let v: Value = serde_json::from_str(&parse_program(&req.to_string()).unwrap()).unwrap();
            v["layout"].clone()
        };
        let ws = pair_layout("a    b");
        let block = pair_layout("a/**/b");
        let line = pair_layout("a//x\nb");
        assert_eq!(ws["complete"], true);
        assert_eq!(ws["observedExtent"], 6);
        assert_eq!(block["complete"], true);
        assert_eq!(block["observedExtent"], 6);
        assert_eq!(line["complete"], true);
        assert_eq!(line["observedExtent"], 6);
        assert_ne!(ws["spans"], block["spans"]);
        assert_ne!(ws["spans"], line["spans"]);
        assert_ne!(block["spans"], line["spans"]);
        assert_eq!(block["spans"][0]["start"], 1);
        assert_eq!(block["spans"][0]["end"], 5);
        let block_pat = block["spans"][0]["patterns"][0].as_u64().unwrap() as usize;
        assert_eq!(block["patterns"][block_pat]["builtinKind"], "block-comment");
    }

    #[test]
    fn wasm_frontend_round_trips_decorated_typed_kast_into_execution() {
        let definition = r#"
requires "domains.md"

module ORIG-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int
               | "{" Exp "}" [symbol(brace)]
endmodule

module ORIG
  imports ORIG-SYNTAX
  imports INT
  syntax LocatedExp ::= Exp
                      | origin(Int, Int, Exp) [symbol(origin)]
  configuration <k> $PGM:LocatedExp </k> <extra> $EXTRA:Int </extra> <out> 0 </out>
  rule <k> origin(S, E, brace(N:Int)) => .K </k>
       <extra> X:Int </extra>
       <out> _ => (S *Int 1000) +Int (E *Int 10) +Int N +Int X </out>
endmodule
"#;
        let mut frontend = compile_frontend(
            &serde_json::json!({
                "definition": definition,
                "moduleName": "ORIG",
                "syntaxModule": "ORIG-SYNTAX",
                "includePrelude": true,
            })
            .to_string(),
        )
        .unwrap();

        let parsed: Value = serde_json::from_str(
            &frontend
                .parse_program_inner(
                    &serde_json::json!({
                        "sort": "Exp",
                        "program": "  { 7 } ",
                        "includeProvenance": true,
                        "includeLayout": true,
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        let root_occ = &parsed["provenance"]["occurrences"][0];
        let start = root_occ["start"].as_u64().unwrap();
        let end = root_occ["end"].as_u64().unwrap();
        assert_eq!((start, end), (2, 7));

        // Decorate the parsed KAST term with the semantics-only `origin(start, end, ast)` constructor.
        let decorated = serde_json::json!({
            "format": "KAST",
            "version": 4,
            "term": {
                "node": "KApply",
                "label": { "node": "KLabel", "name": "origin", "params": [] },
                "arity": 3,
                "args": [
                    { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": start.to_string() },
                    { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": end.to_string() },
                    parsed["kast"]["term"].clone(),
                ]
            }
        });
        let extra_kast = serde_json::json!({
            "format": "KAST",
            "version": 4,
            "term": { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "100" }
        });

        let assembled: Value = serde_json::from_str(
            &frontend
                .assemble_configuration_inner(
                    &serde_json::json!({
                        "program": { "kast": decorated },
                        "variables": { "EXTRA": { "kast": extra_kast } },
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();

        // Execute the assembled KORE state in the backend created from the same frontend.
        let compiled_kore = frontend.compiled.as_ref().unwrap().definition_kore.clone();
        let mut backend = backend(&compiled_kore, "ORIG", None, BackendOptions::default()).unwrap();
        let exec_req: ExecuteRequest = deserialize_backend_request(
            &serde_json::json!({
                "state": assembled["kore"],
                "startReadings": assembled["startReadings"],
            })
            .to_string(),
        )
        .unwrap();
        let result: Value =
            serde_json::from_str(&backend.execute_json(exec_req).unwrap()).unwrap();
        // (2 * 1000) + (7 * 10) + 7 + 100 = 2177.
        let result_text = kore_json::from_str(&result["leaves"][0]["state"].to_string())
            .map(|p| KorePrinter::pretty(100).print_pattern(&p))
            .unwrap();
        assert!(
            result_text.contains(r#"\dv{SortInt{}}("2177")"#),
            "expected out=2177 in final state:\n{result_text}"
        );

        // Also verify `create_frontend_from_json` works identically on precompiled frontend JSON
        // (both `Definition` JSON and `KRUST-PROVENANCE` JSON).
        let frontend_json = definition_json::to_string(frontend.grammar.definition()).unwrap();
        let from_json = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "ORIG",
                "syntaxModule": "ORIG-SYNTAX",
                "configurationVariables": { "PGM": "LocatedExp", "EXTRA": "Int" },
            })
            .to_string(),
        )
        .unwrap();
        let reassembled: Value = serde_json::from_str(
            &from_json
                .assemble_configuration_inner(
                    &serde_json::json!({
                        "program": { "kast": decorated },
                        "variables": { "EXTRA": { "kast": extra_kast } },
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(assembled["text"], reassembled["text"]);

        let loaded = load_with_options(
            ResolvedSource::new("orig.k", definition),
            "ORIG",
            &mut VirtualResolver::new(Vec::new(), Some(true)),
            &LoadOptions {
                implicit_sources: implicit_sources(Some(true)).unwrap(),
                ..LoadOptions::default()
            },
        )
        .unwrap();
        let provenance_json =
            definition_json::to_provenance_string(loaded.definition(), loaded.source_table())
                .unwrap();
        let from_prov_json = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": provenance_json,
                "mainModule": "ORIG",
                "syntaxModule": "ORIG-SYNTAX",
                "configurationVariables": { "PGM": "LocatedExp", "EXTRA": "Int" },
            })
            .to_string(),
        )
        .unwrap();
        let reassembled_prov: Value = serde_json::from_str(
            &from_prov_json
                .assemble_configuration_inner(
                    &serde_json::json!({
                        "program": { "kast": decorated },
                        "variables": { "EXTRA": { "kast": extra_kast } },
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(assembled["text"], reassembled_prov["text"]);

        // Error paths: non-ground / matching-logic / internal-label KAST terms, sort with kast,
        // io: true with stdin, duplicate $X/X, empty variable name, unknown option field.
        for bad_term in [
            serde_json::json!({ "node": "KVariable", "name": "X", "sort": { "node": "KSort", "name": "LocatedExp", "params": [] } }),
            serde_json::json!({ "node": "KVariable", "name": "X" }),
            serde_json::json!({ "node": "KRewrite", "lhs": { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" }, "rhs": { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "2" } }),
            serde_json::json!({ "node": "KAs", "pattern": { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" }, "alias": { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "2" } }),
            serde_json::json!({ "node": "InjectedKLabel", "label": { "node": "KLabel", "name": "origin", "params": [] } }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#Bottom", "params": [{ "node": "KSort", "name": "LocatedExp", "params": [] }] }, "arity": 0, "args": [] }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#Top", "params": [{ "node": "KSort", "name": "LocatedExp", "params": [] }] }, "arity": 0, "args": [] }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#Or", "params": [{ "node": "KSort", "name": "Int", "params": [] }] }, "arity": 2, "args": [
                { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" },
                { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "2" }
            ] }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#Equals", "params": [{ "node": "KSort", "name": "Int", "params": [] }, { "node": "KSort", "name": "LocatedExp", "params": [] }] }, "arity": 2, "args": [
                { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" },
                { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" }
            ] }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#SemanticCastToLocatedExp", "params": [] }, "arity": 1, "args": [
                { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" }
            ] }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#EmptyK", "params": [] }, "arity": 0, "args": [] }),
            serde_json::json!({ "node": "KApply", "label": { "node": "KLabel", "name": "#KSequence", "params": [] }, "arity": 2, "args": [
                { "node": "KToken", "sort": { "node": "KSort", "name": "Int", "params": [] }, "token": "1" },
                { "node": "KSequence", "arity": 0, "items": [] }
            ] }),
        ] {
            let err = frontend
                .assemble_configuration_inner(
                    &serde_json::json!({
                        "program": { "kast": { "format": "KAST", "version": 4, "term": bad_term } },
                        "variables": { "EXTRA": { "kast": extra_kast } },
                    })
                    .to_string(),
                )
                .unwrap_err();
            assert!(
                err.contains("must be ground")
                    || err.contains("must be a concrete term")
                    || err.contains("does not support injected label"),
                "{err}"
            );
        }
        let dup_pgm_vars = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "variables": {
                        "PGM": { "kast": decorated },
                        "$PGM": { "kast": decorated },
                        "EXTRA": { "kast": extra_kast },
                    },
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(dup_pgm_vars.contains("supplied more than once"), "{dup_pgm_vars}");

        let empty_assemble_var = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": { "kast": decorated },
                    "variables": { "$": { "kast": extra_kast } },
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(
            empty_assemble_var.contains("must not be empty"),
            "{empty_assemble_var}"
        );

        let io_conflict = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": { "kast": decorated },
                    "variables": {
                        "EXTRA": { "kast": extra_kast },
                        "IO": { "text": "\"off\"" },
                    },
                    "io": true,
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(io_conflict.contains("both 'io' and 'variables'"), "{io_conflict}");
        let sort_with_kast = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": { "kast": decorated },
                    "sort": "LocatedExp",
                    "variables": { "EXTRA": { "kast": extra_kast } },
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(sort_with_kast.contains("surface 'text'"), "{sort_with_kast}");

        let io_with_stdin = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": { "kast": decorated },
                    "variables": { "EXTRA": { "kast": extra_kast } },
                    "io": true,
                    "stdin": "hello",
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(io_with_stdin.contains("io: true"), "{io_with_stdin}");

        let unknown_field = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": { "kast": decorated },
                    "startSort": "LocatedExp",
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(unknown_field.contains("unknown field"), "{unknown_field}");

        let dup_var = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "ORIG",
                "configurationVariables": { "PGM": "LocatedExp", "$PGM": "LocatedExp" },
            })
            .to_string(),
        )
        .err()
        .expect("duplicate variable should fail");
        assert!(dup_var.contains("more than once"), "{dup_var}");

        let empty_var = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "ORIG",
                "configurationVariables": { "$": "LocatedExp" },
            })
            .to_string(),
        )
        .err()
        .expect("empty variable name should fail");
        assert!(empty_var.contains("must not be empty"), "{empty_var}");

        // Post-macro-expansion symbolic terms (e.g., a `[macro]` expanding a concrete KAST
        // constructor into `#Or`) are rejected after macro expansion too.
        let macro_def = r#"
requires "domains.md"
module MACRO-ML
  imports INT
  syntax Exp ::= Int | "badMacro()" [macro, symbol(badMacro)]
  configuration <k> $PGM:Exp </k>
  rule badMacro() => 1 #Or 2
endmodule
"#;
        let macro_frontend = compile_frontend(
            &serde_json::json!({
                "definition": macro_def,
                "moduleName": "MACRO-ML",
                "includePrelude": true,
            })
            .to_string(),
        )
        .unwrap();
        let macro_err = macro_frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": {
                        "kast": {
                            "format": "KAST",
                            "version": 4,
                            "term": {
                                "node": "KApply",
                                "label": { "node": "KLabel", "name": "badMacro", "params": [] },
                                "arity": 0,
                                "args": []
                            }
                        }
                    }
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(
            macro_err.contains("matching-logic connective"),
            "expected post-macro ML rejection, got: {macro_err}"
        );

        // Standalone KORE validator rejects sort variables, modalities, and compiler-internal symbols.
        for bad_kore in [
            r#"Lbl'Hash'SemanticCastToInt{}(\dv{SortInt{}}("1"))"#,
            r#"Lbl'Hash'EmptyK{}()"#,
            r#"Lbl'Hash'KSequence{}(\dv{SortInt{}}("1"), dotk{}())"#,
            r#"allPathGlobally{SortInt{}}(\dv{SortInt{}}("1"))"#,
            r#"\dv{S}("1")"#,
            r#"f{S}()"#,
        ] {
            let pattern = pattern_from_text(bad_kore).unwrap();
            assert!(
                k_rust::kompile::validate_concrete_kore_pattern(&pattern).is_err(),
                "expected validate_concrete_kore_pattern to reject {bad_kore}"
            );
        }
    }

    #[test]
    fn wasm_frontend_unparse_program_pretty_round_trip_and_unicode_properties() {
        let definition = r#"
requires "domains.md"
module UNPARSE-SYNTAX
  imports INT-SYNTAX
  syntax Ident ::= r"[\\p{XID_Start}_]\\p{XID_Continue}*" [token]
  syntax Expr ::= Int
                | Ident
                | "(" Expr ")" [bracket]
                | "eval" "(" Expr ")" [symbol(evalWrap)]
                | "let" Ident "=" Expr "in" Expr [symbol(letIn)]
                > left: Expr "*" Expr [left, symbol(mul)]
                > left: Expr "+" Expr [left, symbol(add)]
endmodule

module UNPARSE
  imports UNPARSE-SYNTAX
  imports INT
  syntax InternalOnly ::= "secret" "(" Int ")" [symbol(secretNode)]
  configuration <k> $PGM:Expr </k> <out> 0:Expr </out>
  rule <k> eval(E:Expr) => .K </k> <out> _ => E </out>
endmodule
"#;
        let mut frontend = compile_frontend(
            &serde_json::json!({
                "definition": definition,
                "moduleName": "UNPARSE",
                "syntaxModule": "UNPARSE-SYNTAX",
                "includePrelude": true,
            })
            .to_string(),
        )
        .expect("frontend compiles");

        // 1. Unicode `\p{XID_Start}` / `\p{XID_Continue}` in Wasm scanner + keyword disambiguation
        //    (`letπ` is one Ident token; `let` is the keyword) + exact UTF-8 round-trip in program mode.
        for source in [
            "(1 + 2) * 3",
            "1 + 2 * 3",
            "let π = 42 in π + Élan",
            "letπ + 変数_1",
            "-7",
            "0",
        ] {
            let parsed_json = frontend
                .parse_program_inner(
                    &serde_json::json!({
                        "sort": "Expr",
                        "program": source,
                    })
                    .to_string(),
                )
                .unwrap_or_else(|err| panic!("parseProgram({source:?}): {err}"));
            let parsed: Value = serde_json::from_str(&parsed_json).unwrap();
            let unparsed_json = frontend
                .unparse_inner(
                    &serde_json::json!({
                        "kast": parsed["kast"],
                        "mode": "program",
                        "sort": "Expr",
                        "strict": true,
                    })
                    .to_string(),
                )
                .unwrap_or_else(|err| panic!("unparse({source:?}): {err}"));
            let unparsed: Value = serde_json::from_str(&unparsed_json).unwrap();
            assert_eq!(unparsed["verified"], true, "{source}: {unparsed}");
            assert_eq!(unparsed["warnings"], serde_json::json!([]), "{source}");
            let reparsed_json = frontend
                .parse_program_inner(
                    &serde_json::json!({
                        "sort": "Expr",
                        "program": unparsed["text"].as_str().unwrap(),
                    })
                    .to_string(),
                )
                .unwrap_or_else(|err| panic!("reparse({source:?}): {err}"));
            let reparsed: Value = serde_json::from_str(&reparsed_json).unwrap();
            assert_eq!(
                reparsed["kast"], parsed["kast"],
                "round-trip KAST mismatch for {source:?} -> {:?}",
                unparsed["text"]
            );
        }

        // Verify `letπ` scanned as a single Ident token (not keyword `let` + `π`).
        let let_pi: Value = serde_json::from_str(
            &frontend
                .parse_program_inner(
                    &serde_json::json!({ "sort": "Expr", "program": "letπ" }).to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(let_pi["kast"]["term"]["node"], "KToken");
        assert_eq!(let_pi["kast"]["term"]["token"], "letπ");
        assert!(
            frontend
                .parse_program_inner(
                    &serde_json::json!({ "sort": "Expr", "program": "let" }).to_string(),
                )
                .is_err(),
            "bare keyword `let` must not scan as an Ident"
        );

        // 2. KORE execution output: execute `eval((1 + 2) * 3)` through `WasmBackend`, pretty-print
        //    the whole execution state in `pretty` mode, and extract the emitted AST term from
        //    `<out>` to unparse in `program` mode (both with explicit `sort` and inferred `sort`).
        let assembled_json = frontend
            .assemble_configuration_inner(
                &serde_json::json!({
                    "program": { "text": "eval((1 + 2) * 3)" },
                    "sort": "Expr",
                })
                .to_string(),
            )
            .expect("assemble configuration");
        let assembled: Value = serde_json::from_str(&assembled_json).unwrap();
        let compiled = frontend.compiled.as_ref().expect("compiled artifacts");
        let mut backend_inst =
            backend(&compiled.definition_kore, "UNPARSE", None, BackendOptions::default()).unwrap();
        let exec_req: ExecuteRequest = deserialize_backend_request(
            &serde_json::json!({ "state": assembled["kore"] }).to_string(),
        )
        .unwrap();
        let exec_json = backend_inst.execute_json(exec_req).unwrap();
        let exec: Value = serde_json::from_str(&exec_json).unwrap();
        let final_state = &exec["leaves"][0]["state"];

        // Pretty mode on the full configuration state.
        let pretty_json = frontend
            .unparse_inner(
                &serde_json::json!({
                    "kore": final_state,
                    "mode": "pretty",
                })
                .to_string(),
            )
            .expect("pretty unparse of full state");
        let pretty: Value = serde_json::from_str(&pretty_json).unwrap();
        let pretty_text = pretty["text"].as_str().unwrap();
        assert!(
            pretty_text.contains("<out>") && pretty_text.contains("( 1 + 2 ) * 3"),
            "unexpected pretty configuration:\n{pretty_text}"
        );
        assert_eq!(pretty["warnings"], serde_json::json!([]));

        // Extract the `<out>` cell's Expr child directly from the KORE execution output.
        let out_cell_arg = &final_state["term"]["args"][1]["args"][0];
        let out_kore = serde_json::json!({
            "format": "KORE",
            "version": 1,
            "term": out_cell_arg,
        });
        let emitted_program_json = frontend
            .unparse_inner(
                &serde_json::json!({
                    "kore": out_kore,
                    "mode": "program",
                    "strict": true,
                })
                .to_string(),
            )
            .expect("program unparse of extracted KORE term with inferred sort");
        let emitted_program: Value = serde_json::from_str(&emitted_program_json).unwrap();
        assert_eq!(emitted_program["verified"], true);
        assert_eq!(emitted_program["warnings"], serde_json::json!([]));
        let reparsed_out: Value = serde_json::from_str(
            &frontend
                .parse_program_inner(
                    &serde_json::json!({
                        "sort": "Expr",
                        "program": emitted_program["text"].as_str().unwrap(),
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        let expected_out: Value = serde_json::from_str(
            &frontend
                .parse_program_inner(
                    &serde_json::json!({
                        "sort": "Expr",
                        "program": "(1 + 2) * 3",
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(reparsed_out["kast"], expected_out["kast"]);

        // 3. `createFrontendFromJson` with and without `syntaxDefinitionKore`.
        let frontend_json = definition_json::to_string(frontend.grammar.definition()).unwrap();
        let syntax_def_kore = frontend
            .compiled
            .as_ref()
            .unwrap()
            .syntax_definition_kore
            .clone();
        let macros_kore = frontend.compiled.as_ref().unwrap().macros_kore.clone();

        let mut from_json_no_unparse = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "UNPARSE",
                "syntaxModule": "UNPARSE-SYNTAX",
                "configurationVariables": { "PGM": "Expr" },
            })
            .to_string(),
        )
        .unwrap();
        let missing_err = from_json_no_unparse
            .unparse_inner(&serde_json::json!({ "kore": out_kore }).to_string())
            .unwrap_err();
        assert!(missing_err.contains("syntaxDefinitionKore"), "{missing_err}");

        let macros_only_err = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "UNPARSE",
                "syntaxModule": "UNPARSE-SYNTAX",
                "configurationVariables": { "PGM": "Expr" },
                "macrosKore": macros_kore,
            })
            .to_string(),
        )
        .err()
        .expect("macrosKore without syntaxDefinitionKore must fail");
        assert!(macros_only_err.contains("syntaxDefinitionKore"), "{macros_only_err}");

        let mut from_json_with_unparse = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "UNPARSE",
                "syntaxModule": "UNPARSE-SYNTAX",
                "configurationVariables": { "PGM": "Expr" },
                "syntaxDefinitionKore": syntax_def_kore,
                "macrosKore": macros_kore,
            })
            .to_string(),
        )
        .unwrap();
        let json_unparsed: Value = serde_json::from_str(
            &from_json_with_unparse
                .unparse_inner(
                    &serde_json::json!({
                        "kore": out_kore,
                        "mode": "program",
                        "sort": "Expr",
                        "strict": true,
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(json_unparsed["text"], emitted_program["text"]);
        assert_eq!(json_unparsed["verified"], true);

        // 4. Structured warnings and errors on unprintable symbols & invalid inputs.
        let unprintable_kore = serde_json::json!({
            "format": "KORE",
            "version": 1,
            "term": {
                "tag": "App",
                "name": "LblnoSuchSymbol",
                "sorts": [],
                "args": []
            }
        });
        let non_strict_unprintable: Value = serde_json::from_str(
            &frontend
                .unparse_inner(
                    &serde_json::json!({
                        "kore": unprintable_kore,
                        "mode": "program",
                        "sort": "Expr",
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(non_strict_unprintable["verified"], false);
        assert_eq!(non_strict_unprintable["warnings"][0]["kind"], "unprintable");
        assert!(
            non_strict_unprintable["readBackError"]
                .as_str()
                .is_some_and(|msg| msg.contains("did not parse")),
            "{non_strict_unprintable}"
        );
        let strict_err = frontend
            .unparse_inner(
                &serde_json::json!({
                    "kore": unprintable_kore,
                    "mode": "program",
                    "sort": "Expr",
                    "strict": true,
                })
                .to_string(),
            )
            .unwrap_err();
        assert!(strict_err.contains("strict program unparse failed"), "{strict_err}");

        // Invalid input combinations and unknown sorts produce clear errors.
        assert!(
            frontend
                .unparse_inner(&serde_json::json!({ "mode": "pretty" }).to_string())
                .unwrap_err()
                .contains("exactly one of")
        );
        assert!(
            frontend
                .unparse_inner(
                    &serde_json::json!({
                        "kore": out_kore,
                        "koreText": r#"\dv{SortInt{}}("1")"#,
                    })
                    .to_string(),
                )
                .unwrap_err()
                .contains("exactly one of")
        );
        assert!(
            frontend
                .unparse_inner(
                    &serde_json::json!({
                        "kore": out_kore,
                        "mode": "program",
                        "sort": "NoSuchSort",
                    })
                    .to_string(),
                )
                .unwrap_err()
                .contains("is not declared")
        );
        assert!(
            frontend
                .unparse_inner(
                    &serde_json::json!({
                        "koreText": "not valid kore {{{",
                    })
                    .to_string(),
                )
                .is_err()
        );

        // `create_frontend_from_json` eagerly validates malformed `syntaxDefinitionKore`.
        let frontend_json = definition_json::to_string(frontend.grammar.definition()).unwrap();
        let bad_syntax_err = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "UNPARSE",
                "syntaxModule": "UNPARSE-SYNTAX",
                "configurationVariables": { "PGM": "Expr" },
                "syntaxDefinitionKore": "not valid kore {{{",
            })
            .to_string(),
        )
        .err()
        .expect("malformed syntaxDefinitionKore must fail eagerly");
        assert!(
            bad_syntax_err.contains("syntaxDefinition.kore"),
            "expected syntaxDefinition.kore parse error, got: {bad_syntax_err}"
        );
    }

    #[test]
    fn create_frontend_from_json_attaches_program_grammar_for_user_lists() {
        let definition = r#"
            module LISTS-SYNTAX
              imports INT-SYNTAX
              syntax Ints ::= List{Int, ","}
              syntax Prog ::= "items(" Ints ")" [symbol(items)]
            endmodule

            module LISTS
              imports LISTS-SYNTAX
              imports INT
              configuration <k> $PGM:Prog </k>
            endmodule
        "#;
        let compiled = compile_frontend(
            &serde_json::json!({
                "definition": definition,
                "moduleName": "LISTS",
                "syntaxModule": "LISTS-SYNTAX",
                "includePrelude": true,
            })
            .to_string(),
        )
        .unwrap();
        let compiled_artifacts = compiled.compiled.as_ref().unwrap();
        let frontend_json = definition_json::to_string(compiled.grammar.definition()).unwrap();
        let mut from_json = create_frontend_from_json(
            &serde_json::json!({
                "frontendJson": frontend_json,
                "mainModule": "LISTS",
                "syntaxModule": "LISTS-SYNTAX",
                "configurationVariables": { "PGM": "Prog" },
                "syntaxDefinitionKore": compiled_artifacts.syntax_definition_kore,
                "macrosKore": compiled_artifacts.macros_kore,
            })
            .to_string(),
        )
        .unwrap();

        let parsed: Value = serde_json::from_str(
            &from_json
                .parse_program_inner(
                    &serde_json::json!({
                        "program": "items(1, 2, 3)",
                        "sort": "Prog",
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        let unparsed: Value = serde_json::from_str(
            &from_json
                .unparse_inner(
                    &serde_json::json!({
                        "kast": parsed["kast"],
                        "mode": "program",
                        "sort": "Prog",
                        "strict": true,
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(unparsed["verified"], true, "{unparsed}");
        assert_eq!(unparsed["text"], "items( 1 , 2 , 3 )");
        assert!(
            !unparsed["text"].as_str().unwrap().contains(".Ints"),
            "expected program list spelling without .Ints terminator: {unparsed}"
        );
    }

    #[test]
    fn wasm_frontend_unparse_program_preserves_unsorted_ac_collection_order_by_default() {
        let definition = r#"
            module AC-SYNTAX
              imports INT-SYNTAX
              syntax BagItem ::= "item(" Int ")" [symbol(item)]
              syntax MyBag ::= BagItem
                             | MyBag "," MyBag [assoc, comm, left, symbol(joinBag)]
            endmodule

            module AC
              imports AC-SYNTAX
              imports INT
              configuration <k> $PGM:MyBag </k>
            endmodule
        "#;
        let mut frontend = compile_frontend(
            &serde_json::json!({
                "definition": definition,
                "moduleName": "AC",
                "syntaxModule": "AC-SYNTAX",
                "includePrelude": true,
            })
            .to_string(),
        )
        .unwrap();
        let parsed: Value = serde_json::from_str(
            &frontend
                .parse_program_inner(
                    &serde_json::json!({
                        "program": "item(20) , item(3)",
                        "sort": "MyBag",
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        // Program mode defaults `sortCollections: false` so unsorted AC collections round-trip verbatim.
        let unparsed: Value = serde_json::from_str(
            &frontend
                .unparse_inner(
                    &serde_json::json!({
                        "kast": parsed["kast"],
                        "mode": "program",
                        "sort": "MyBag",
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(unparsed["verified"], true, "{unparsed}");
        assert_eq!(unparsed["text"], "item( 20 ) , item( 3 )");

        // Pretty mode still defaults `sortCollections: true` (alphanumeric sort: 3 before 20).
        let pretty: Value = serde_json::from_str(
            &frontend
                .unparse_inner(
                    &serde_json::json!({
                        "kast": parsed["kast"],
                        "mode": "pretty",
                        "sort": "MyBag",
                    })
                    .to_string(),
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(pretty["text"], "item( 3 ) , item( 20 )");
    }

    #[test]
    fn check_kast_term_depth_rejects_deep_terms_wide_sequences_and_deep_sorts() {
        use k_rust::kast::{Label, Term};

        let one = Term::Token {
            token: "1".to_owned(),
            sort: Sort::new("Int"),
        };
        assert!(check_kast_term_depth(&one, 8).is_ok());

        // Deep KApply chain.
        let mut deep = one.clone();
        for _ in 0..20 {
            deep = Term::Apply {
                label: Label::new("wrap"),
                arguments: vec![deep],
            };
        }
        let err = check_kast_term_depth(&deep, 16).unwrap_err();
        assert!(err.contains("exceeds maximum unparse depth"), "{err}");

        // Wide KSequence spine.
        let wide_seq = Term::Sequence(vec![one.clone(); 20]);
        let err = check_kast_term_depth(&wide_seq, 16).unwrap_err();
        assert!(err.contains("exceeds maximum unparse depth"), "{err}");

        // Deeply nested KSort inside KToken.
        let mut deep_sort = Sort::new("Int");
        for _ in 0..20 {
            deep_sort = Sort {
                name: "Wrap".to_owned(),
                parameters: vec![deep_sort],
            };
        }
        let deep_sort_tok = Term::Token {
            token: "1".to_owned(),
            sort: deep_sort,
        };
        let err = check_kast_term_depth(&deep_sort_tok, 16).unwrap_err();
        assert!(err.contains("exceeds maximum unparse depth"), "{err}");

        // Deeply nested raw KAST sort string rejected before `parse_sort`.
        let deep_sort_text = format!("{}Int{}", "Wrap{".repeat(32), "}".repeat(32));
        let err = check_kast_sort_text_depth(&deep_sort_text, 16).unwrap_err();
        assert!(err.contains("exceeds maximum unparse depth"), "{err}");
        assert!(check_kast_sort_text_depth("Wrap{Wrap{Int}}", 16).is_ok());
    }
}
