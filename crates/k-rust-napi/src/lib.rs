//! Node-API bindings for the user-facing parts of the `k-rust` frontend.

// The campaign specification reader, shared with `k-rust-wasm`, whose tests pin it to the fuzz
// library (this crate's Rust code has no test harness: it links against Node's symbols).
#[path = "../../k-rust-wasm/src/campaign.rs"]
mod campaign;
pub mod fuzz;

use std::{collections::BTreeMap, path::Path, sync::Mutex};

use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, ImplicationRequest, ObservedRequest,
        PatternRequest, ProveRequest, SearchPatternRequest, SearchRequest, deserialize_request,
    },
    builtin::embedded,
    definition::checks::check_definition,
    diagnostic::{Diagnostic, DiagnosticPolicy, Severity},
    inner::ProgramParser,
    kast::{
        json as kast_json,
        parser::{parse_sort, parse_term},
        printer::Printer as KastPrinter,
    },
    kompile::{CompilationBackend, CompileError, CompileOptions, compile_loaded_definition},
    kore::{
        json as kore_json,
        parser::{parse_definition, parse_pattern},
        printer::Printer as KorePrinter,
    },
    outer::{
        LoadOptions, ResolvedSource, SourceResolver, load_with_options, normalize_virtual_path,
    },
};
use k_rust::kore::query;
use napi::{Error, Result};
use napi_derive::napi;

#[napi(object)]
pub struct NativeSource {
    /// Stable virtual filename used for `requires` resolution and diagnostics.
    pub name: String,
    pub text: String,
}

#[napi(object)]
pub struct NativeParseProgramOptions {
    pub definition: String,
    pub module_name: String,
    pub sort: String,
    pub program: String,
    pub source_name: Option<String>,
    pub sources: Option<Vec<NativeSource>>,
    pub markdown_selector: Option<String>,
    pub include_prelude: Option<bool>,
}

#[napi(object)]
pub struct NativeCompileDefinitionOptions {
    pub definition: String,
    pub module_name: String,
    pub backend: Option<String>,
    pub source_name: Option<String>,
    pub sources: Option<Vec<NativeSource>>,
    pub markdown_selector: Option<String>,
    pub include_prelude: Option<bool>,
    pub kore_width: Option<u32>,
}

#[napi(object)]
pub struct NativeInputAddress {
    pub input: String,
    pub module: String,
    pub index: u32,
}

#[napi(object)]
pub struct NativeDiagnostic {
    pub severity: String,
    /// Stable diagnostic identifier from `DiagnosticCode::as_str`.
    pub code: String,
    pub message: String,
    pub source: Option<String>,
    pub start_line: Option<u32>,
    pub start_column: Option<u32>,
    pub end_line: Option<u32>,
    pub end_column: Option<u32>,
    pub input_addresses: Vec<NativeInputAddress>,
}

#[napi(object)]
pub struct NativeParsedProgram {
    /// Canonical textual KAST.
    pub text: String,
    /// KAST JSON v4 encoded as a string. The TypeScript wrapper parses this into `Kast`.
    pub json: String,
    pub diagnostics: Vec<NativeDiagnostic>,
}

#[napi(object)]
pub struct NativeSerializedTerm {
    pub text: String,
    pub json: String,
}

#[napi(object)]
pub struct NativeCompiledDefinition {
    pub definition_kore: String,
    pub syntax_definition_kore: String,
    pub macros_kore: String,
    pub diagnostics: Vec<NativeDiagnostic>,
}

#[napi(object)]
pub struct NativeCreateBackendOptions {
    pub definition_kore: String,
    pub module_name: String,
    /// A wall-clock bound of each solver query's first attempt, in milliseconds, in place of
    /// resource units; never with `smt_resource_limit`.
    pub smt_timeout_ms: Option<u32>,
    /// The Z3 resource units of each solver query's first attempt (default 370,000).
    pub smt_resource_limit: Option<u32>,
    pub smt_retry_limit: Option<u32>,
}

/// A persistent, Z3-enabled in-process backend.
#[napi]
pub struct NativeBackend {
    inner: Mutex<Backend>,
}

#[napi]
impl NativeBackend {
    #[napi(getter)]
    pub fn capabilities(&self) -> Result<String> {
        serialize_native(&self.lock()?.capabilities())
    }

    #[napi(js_name = "ruleCatalog")]
    pub fn rule_catalog(&self, module_name: Option<String>) -> Result<String> {
        serialize_native(
            &self
                .lock()?
                .rule_catalog(module_name.as_deref())
                .map_err(napi_error)?,
        )
    }

    #[napi]
    pub fn execute(&self, options: String) -> Result<String> {
        let request = read_request::<ExecuteRequest>(&options)?;
        self.lock()?.execute_json(request).map_err(napi_error)
    }

    #[napi(js_name = "executeObserved")]
    pub fn execute_observed(&self, options: String) -> Result<String> {
        let request = read_request::<ObservedRequest<ExecuteRequest>>(&options)?;
        self.lock()?
            .execute_observed_json(request)
            .map_err(napi_error)
    }

    #[napi]
    pub fn search(&self, options: String) -> Result<String> {
        let request = read_request::<SearchRequest>(&options)?;
        self.lock()?.search_json(request).map_err(napi_error)
    }

    #[napi(js_name = "searchPaths")]
    pub fn search_paths(&self, options: String) -> Result<String> {
        let request = read_request::<SearchRequest>(&options)?;
        self.lock()?.search_paths_json(request).map_err(napi_error)
    }

    #[napi(js_name = "searchPattern")]
    pub fn search_pattern(&self, options: String) -> Result<String> {
        let request = read_request::<SearchPatternRequest>(&options)?;
        self.lock()?
            .search_pattern_json(request)
            .map_err(napi_error)
    }

    #[napi(js_name = "searchPatternPaths")]
    pub fn search_pattern_paths(&self, options: String) -> Result<String> {
        let request = read_request::<SearchPatternRequest>(&options)?;
        self.lock()?
            .search_pattern_paths_json(request)
            .map_err(napi_error)
    }

    #[napi(js_name = "searchObserved")]
    pub fn search_observed(&self, options: String) -> Result<String> {
        let request = read_request::<ObservedRequest<SearchRequest>>(&options)?;
        self.lock()?
            .search_observed_json(request)
            .map_err(napi_error)
    }

    #[napi(js_name = "searchPathsObserved")]
    pub fn search_paths_observed(&self, options: String) -> Result<String> {
        let request = read_request::<ObservedRequest<SearchRequest>>(&options)?;
        self.lock()?
            .search_paths_observed_json(request)
            .map_err(napi_error)
    }

    #[napi(js_name = "searchPatternObserved")]
    pub fn search_pattern_observed(&self, options: String) -> Result<String> {
        let request = read_request::<ObservedRequest<SearchPatternRequest>>(&options)?;
        self.lock()?
            .search_pattern_observed_json(request)
            .map_err(napi_error)
    }

    #[napi(js_name = "searchPatternPathsObserved")]
    pub fn search_pattern_paths_observed(&self, options: String) -> Result<String> {
        let request = read_request::<ObservedRequest<SearchPatternRequest>>(&options)?;
        self.lock()?
            .search_pattern_paths_observed_json(request)
            .map_err(napi_error)
    }

    #[napi]
    pub fn simplify(&self, options: String) -> Result<String> {
        let request = read_request::<PatternRequest>(&options)?;
        self.lock()?.simplify_json(request).map_err(napi_error)
    }

    #[napi]
    pub fn implies(&self, options: String) -> Result<String> {
        let request = read_request::<ImplicationRequest>(&options)?;
        self.lock()?.implies_json(request).map_err(napi_error)
    }

    #[napi(js_name = "getModel")]
    pub fn get_model(&self, options: String) -> Result<String> {
        let request = read_request::<PatternRequest>(&options)?;
        self.lock()?.get_model_json(request).map_err(napi_error)
    }

    #[napi]
    pub fn prove(&self, options: String) -> Result<String> {
        let request = read_request::<ProveRequest>(&options)?;
        self.lock()?.prove_json(request).map_err(napi_error)
    }

    #[napi(js_name = "addModule")]
    pub fn add_module(&self, module: String, name_as_id: Option<bool>) -> Result<String> {
        self.lock()?
            .add_module(&module, name_as_id.unwrap_or(false))
            .map_err(napi_error)
    }
}

impl NativeBackend {
    fn lock(&self) -> Result<std::sync::MutexGuard<'_, Backend>> {
        self.inner
            .lock()
            .map_err(|_| Error::from_reason("backend session lock was poisoned"))
    }
}

/// Create a persistent backend from an already compiled textual KORE definition.
#[napi]
pub fn create_backend_native(options: NativeCreateBackendOptions) -> Result<NativeBackend> {
    #[expect(
        clippy::disallowed_methods,
        reason = "the napi binding's `smtTimeoutMs` asks for the clock"
    )]
    let solver = BackendOptions::requested(
        options.smt_timeout_ms,
        options.smt_resource_limit,
        options.smt_retry_limit,
    )
    .map_err(Error::from_reason)?;
    let backend =
        Backend::new(&options.definition_kore, options.module_name, solver).map_err(napi_error)?;
    Ok(NativeBackend {
        inner: Mutex::new(backend),
    })
}

/// Compile an in-memory K definition and immediately create its persistent backend.
#[napi]
pub fn compile_backend_native(options: NativeCompileDefinitionOptions) -> Result<NativeBackend> {
    let module_name = options.module_name.clone();
    let compiled = compile_definition_native(options)?;
    create_backend_native(NativeCreateBackendOptions {
        definition_kore: compiled.definition_kore,
        module_name,
        smt_timeout_ms: None,
        smt_resource_limit: None,
        smt_retry_limit: None,
    })
}

/// Compile an in-memory K definition into backend-facing KORE artifacts.
#[napi]
pub fn compile_definition_native(
    options: NativeCompileDefinitionOptions,
) -> Result<NativeCompiledDefinition> {
    let backend = options
        .backend
        .as_deref()
        .unwrap_or("rust")
        .parse::<CompilationBackend>()
        .map_err(napi_error)?;
    let source_name = options
        .source_name
        .unwrap_or_else(|| "definition.k".to_owned());
    let mut resolver = VirtualResolver::new(options.sources.unwrap_or_default());
    let implicit_sources = if options.include_prelude.unwrap_or(true) {
        vec![
            embedded("prelude.md")
                .ok_or_else(|| Error::from_reason("embedded prelude is unavailable"))?,
        ]
    } else {
        Vec::new()
    };
    let loaded = load_with_options(
        ResolvedSource::new(source_name, options.definition),
        &options.module_name,
        &mut resolver,
        &LoadOptions {
            markdown_selector: options.markdown_selector.unwrap_or_else(|| "k".to_owned()),
            implicit_sources,
            excluded_module_attributes: vec![backend.excluded_module_attribute().to_owned()],
            configuration_module: None,
            project_root: None,
            diagnostics: Default::default(),
        },
    )
    .map_err(napi_error)?;
    let artifacts = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend,
            kore_width: options.kore_width.unwrap_or(100) as usize,
            ..CompileOptions::default()
        },
    )
    .map_err(compile_error)?;
    Ok(NativeCompiledDefinition {
        definition_kore: artifacts.definition_kore,
        syntax_definition_kore: artifacts.syntax_definition_kore,
        macros_kore: artifacts.macros_kore,
        diagnostics: artifacts.diagnostics.into_iter().map(Into::into).collect(),
    })
}

/// Load a K definition from virtual sources and parse one concrete program.
#[napi]
pub fn parse_program_native(options: NativeParseProgramOptions) -> Result<NativeParsedProgram> {
    let source_name = options
        .source_name
        .unwrap_or_else(|| "definition.k".to_owned());
    let mut resolver = VirtualResolver::new(options.sources.unwrap_or_default());
    let implicit_sources = if options.include_prelude.unwrap_or(true) {
        vec![
            embedded("prelude.md")
                .ok_or_else(|| Error::from_reason("embedded prelude is unavailable"))?,
        ]
    } else {
        Vec::new()
    };
    let loaded = load_with_options(
        ResolvedSource::new(source_name, options.definition),
        &options.module_name,
        &mut resolver,
        &LoadOptions {
            markdown_selector: options.markdown_selector.unwrap_or_else(|| "k".to_owned()),
            implicit_sources,
            excluded_module_attributes: Vec::new(),
            configuration_module: None,
            project_root: None,
            diagnostics: Default::default(),
        },
    )
    .map_err(napi_error)?;

    let mut diagnostics = loaded.diagnostics().to_vec();
    diagnostics.extend(
        DiagnosticPolicy::default().apply(check_definition(loaded.resolved()).map_err(napi_error)?),
    );
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error)
    {
        return Err(Error::from_reason(format_diagnostics(&diagnostics)));
    }

    let sort = parse_sort(&options.sort).map_err(napi_error)?;
    let parser = ProgramParser::from_resolved(loaded.resolved(), &options.module_name)
        .map_err(napi_error)?;
    let program = parser
        .parse_for_presentation(&sort, &options.program)
        .map_err(napi_error)?;
    Ok(NativeParsedProgram {
        text: program.to_kast_text(),
        json: program.to_kast_json().map_err(napi_error)?,
        diagnostics: diagnostics.into_iter().map(Into::into).collect(),
    })
}

/// Convert textual KAST into canonical text and KAST JSON v4.
#[napi]
pub fn parse_kast_native(source: String) -> Result<NativeSerializedTerm> {
    let term = parse_term(&source).map_err(napi_error)?;
    Ok(NativeSerializedTerm {
        text: KastPrinter::new()
            .try_print_term(&term)
            .map_err(napi_error)?,
        json: kast_json::to_string(&term).map_err(napi_error)?,
    })
}

/// Convert KAST JSON v4 into canonical textual KAST.
#[napi]
pub fn print_kast_native(json: String) -> Result<String> {
    let term = kast_json::from_str(&json).map_err(napi_error)?;
    KastPrinter::new().try_print_term(&term).map_err(napi_error)
}

/// Convert a textual KORE pattern into canonical text and KORE JSON v1.
#[napi]
pub fn parse_kore_native(source: String, width: Option<u32>) -> Result<NativeSerializedTerm> {
    let pattern = parse_pattern(&source).map_err(napi_error)?;
    Ok(NativeSerializedTerm {
        text: kore_printer(width).print_pattern(&pattern),
        json: kore_json::to_string(&pattern).map_err(napi_error)?,
    })
}

/// Convert KORE JSON v1 into canonical textual KORE.
#[napi]
pub fn print_kore_native(json: String, width: Option<u32>) -> Result<String> {
    let pattern = kore_json::from_str(&json).map_err(napi_error)?;
    Ok(kore_printer(width).print_pattern(&pattern))
}

/// Parse and consistently pretty-print a complete textual KORE definition.
#[napi]
pub fn format_kore_definition_native(source: String, width: Option<u32>) -> Result<String> {
    let definition = parse_definition(&source).map_err(napi_error)?;
    Ok(kore_printer(width).print_definition(&definition))
}

/// A KORE definition held natively, read once: its JSON form and every query are calls on it,
/// so a large definition crosses the binding once, not per question.
#[napi]
pub struct NativeKoreDefinition {
    definition: k_rust::kore::ast::Definition,
}

/// The sentences `sentences` selects; each given condition must hold (`kore::query::Filter`).
#[derive(serde::Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct NativeSentenceFilter {
    kind: Option<String>,
    module: Option<String>,
    attribute: Option<String>,
    hook: Option<String>,
    label: Option<String>,
}

#[napi]
impl NativeKoreDefinition {
    /// The definition as KORE definition JSON v1 (`kore::definition_json`), which is lossless.
    #[napi(js_name = "toJson")]
    pub fn to_json(&self, pretty: Option<bool>) -> String {
        k_rust::kore::definition_json::definition_to_string(
            &self.definition,
            pretty.unwrap_or(false),
        )
    }

    /// The definition as KORE text.
    #[napi]
    pub fn print(&self, width: Option<u32>) -> String {
        kore_printer(width).print_definition(&self.definition)
    }

    /// The names of the definition's modules, in order.
    #[napi(js_name = "moduleNames")]
    pub fn module_names(&self) -> Vec<String> {
        self.definition
            .modules
            .iter()
            .map(|module| module.name.clone())
            .collect()
    }

    /// The sentences a filter selects (`kore::query::sentences`), as JSON.
    #[napi]
    pub fn sentences(&self, filter: Option<String>) -> Result<String> {
        let filter: NativeSentenceFilter = match filter {
            Some(json) => serde_json::from_str(&json).map_err(napi_error)?,
            None => NativeSentenceFilter::default(),
        };
        let kind = filter
            .kind
            .as_deref()
            .map(|tag| {
                query::SentenceKind::from_tag(tag)
                    .ok_or_else(|| Error::from_reason(format!("unknown sentence kind {tag:?}")))
            })
            .transpose()?;
        let answer = query::sentences(
            &self.definition,
            query::Filter {
                kind,
                module: filter.module.as_deref(),
                attribute: filter.attribute.as_deref(),
                hook: filter.hook.as_deref(),
                label: filter.label.as_deref(),
            },
        );
        Ok(k_rust::json_tree::to_string(&query::sentences_node(&answer), false))
    }

    /// The cell symbols the text declares (`kore::query::cells`), as JSON.
    #[napi]
    pub fn cells(&self) -> String {
        let answer = query::cells(&self.definition);
        k_rust::json_tree::to_string(&query::cells_node(&answer), false)
    }

    /// The collection sorts the text declares (`kore::query::collections`), as JSON.
    #[napi]
    pub fn collections(&self) -> String {
        let answer = query::collections(&self.definition);
        k_rust::json_tree::to_string(&query::collections_node(&answer), false)
    }

    /// Whether the sort declared as `sort` is a cell collection's sort by kk:t405-hook-attribute
    /// [ruling.kore] (5)'s reader test (`kore::query::cell_collection_sort`).
    #[napi]
    pub fn cell_collection_sort(&self, sort: String) -> bool {
        query::cell_collection_sort(&self.definition, &sort)
    }
}

/// The collection sorts' hooks and their roles' hooks (`kore::query::COLLECTION_HOOKS`), as JSON.
#[napi]
pub fn collection_hooks_native() -> String {
    k_rust::json_tree::to_string(&query::collection_hooks_node(), false)
}

/// Read a textual KORE definition into a native handle.
#[napi]
pub fn parse_kore_definition_native(source: String) -> Result<NativeKoreDefinition> {
    Ok(NativeKoreDefinition {
        definition: parse_definition(&source).map_err(napi_error)?,
    })
}

/// Read KORE definition JSON v1 into a native handle.
#[napi]
pub fn kore_definition_from_json_native(json: String) -> Result<NativeKoreDefinition> {
    Ok(NativeKoreDefinition {
        definition: k_rust::kore::definition_json::definition_from_str(&json)
            .map_err(napi_error)?,
    })
}

/// The K label a KORE symbol name encodes (`kast::identifier::decode_label`).
#[napi]
pub fn decode_kore_label_native(symbol: String) -> Result<String> {
    k_rust::kast::identifier::decode_label(&symbol).map_err(napi_error)
}

fn kore_printer(width: Option<u32>) -> KorePrinter {
    KorePrinter::pretty(width.unwrap_or(100) as usize)
}

fn napi_error(error: impl std::fmt::Display) -> Error {
    Error::from_reason(error.to_string())
}

/// Decodes a backend request with the facade's reader: KORE fields are decoded iteratively and
/// serde's recursion limit stays on, so input of any depth is an error or a request, never a
/// stack overflow on Node's main thread.
fn read_request<T: serde::de::DeserializeOwned>(json: &str) -> Result<T> {
    deserialize_request(json).map_err(napi_error)
}

fn serialize_native(value: &impl serde::Serialize) -> Result<String> {
    serde_json::to_string(value).map_err(napi_error)
}

fn compile_error(error: CompileError) -> Error {
    let diagnostics = format_diagnostics(&error.diagnostics);
    if diagnostics.is_empty() {
        Error::from_reason(error.to_string())
    } else {
        Error::from_reason(format!("{error}\n{diagnostics}"))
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

impl From<Diagnostic> for NativeDiagnostic {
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
                .map(|address| NativeInputAddress {
                    input: address.input.as_str().to_owned(),
                    module: address.module,
                    index: address.index,
                })
                .collect(),
        }
    }
}

struct VirtualResolver {
    sources: BTreeMap<String, ResolvedSource>,
}

impl VirtualResolver {
    fn new(sources: Vec<NativeSource>) -> Self {
        Self {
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
    ) -> std::result::Result<ResolvedSource, String> {
        let relative = Path::new(requiring_source)
            .parent()
            .map(|parent| normalize_virtual_path(&parent.join(required)));
        for candidate in relative.into_iter().chain([required.to_owned()]) {
            if let Some(source) = self.sources.get(&candidate) {
                return Ok(source.clone());
            }
        }
        embedded(required).ok_or_else(|| {
            format!("{required:?} was not provided in options.sources and is not a builtin")
        })
    }
}
