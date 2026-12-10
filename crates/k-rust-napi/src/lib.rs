//! Node-API bindings for the user-facing parts of the `k-rust` frontend.

mod boundary;
mod build_identity;
// The campaign specification reader, shared with `k-rust-wasm`, whose tests pin it to the fuzz
// library (this crate's Rust code has no test harness: it links against Node's symbols).
#[path = "../../k-rust-wasm/src/campaign.rs"]
mod campaign;
pub mod direct_answer;
pub mod end_form;
mod erratum_sentences;
mod expected_ends;
mod float_text;
mod form_rewrites;
pub mod fuzz;
mod kompiled_start;
mod kore_sections;
mod lexical_census;
mod llvm_end;
mod nomodel_term;
pub mod pattern_reading;
mod ruling_status;
mod stated_facts;
mod text_answer;

use std::{
    collections::{BTreeMap, HashMap},
    path::Path,
    sync::{Arc, Mutex, OnceLock},
};

use k_rust::k_rust_backend::definition::BackendDefinition;

use k_rust::canonical_term::TermCanonicalizer;
use k_rust::definition::ResolvedDefinition;
use k_rust::kast::{
    Term as KastTerm,
    convert::{Converter, sort_hooks},
    query::{self as kast_query, CellCatalog},
};
use k_rust::kompile::{
    CompileSearchPatternError, ConfigurationAssembler, ProgramGrammar, compile_search_pattern,
    inline_pattern_attributes,
};
use k_rust::kore::ast::{Pattern as KorePattern, Sentence as KoreSentence};
use k_rust::kore::query;
use k_rust::native::{RunnableArtifact, load_runnable_artifact};
use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, ImplicationRequest, ObservedRequest,
        PatternRequest, ProveRequest, SearchPatternRequest, SearchRequest, SimplifyRequest,
        deserialize_request,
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
        json as kore_json, parser::parse_definition, printer::Printer as KorePrinter,
        validity::pattern_from_text,
    },
    outer::{
        LoadOptions, ResolvedSource, SourceResolver, load_with_options, normalize_virtual_path,
    },
};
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

/// A KAST term converted from KORE: its JSON, and its text where textual KAST can spell it.
#[napi(object)]
pub struct NativeConvertedKast {
    pub text: Option<String>,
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
    /// The whole text's answer of each module definition `textAnswer` was asked of, in each
    /// reading mode ([`text_answer::document`]), read the first time and kept for the session:
    /// the read covers the whole theory. The definition is held with it, so an entry is never
    /// matched by a later definition at its address.
    text_answers: Mutex<
        Vec<(
            Arc<BackendDefinition>,
            k_rust::k_rust_backend::open_point::ReadingMode,
            String,
        )>,
    >,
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
        let request = read_request::<SimplifyRequest>(&options)?;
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

    /// The whole text's answer of `module_name` (the backend's main module when absent) to a
    /// request whose answer presumes a model, as `krun`, `kprove` and the RPC server apply it
    /// (`k_rust::backend::execution::TextAnswer`, [`text_answer::document`]), as JSON, in the
    /// reading mode `reading_mode` (`"default"`, the default, or `"strict"`): the theory's no
    /// model that rests on a reading is "no model" recording those readings in default mode, and
    /// a strict request stops at their point (`k_rust::direct_answer::theory_no_model`). Throws
    /// where the module cannot be selected, where the backend holds no text of it (its
    /// sentences are not read, which is not that none stands), and at another mode.
    #[napi(js_name = "textAnswer")]
    pub fn text_answer(
        &self,
        module_name: Option<String>,
        reading_mode: Option<String>,
    ) -> Result<String> {
        let mode = match reading_mode.as_deref() {
            None | Some("default") => k_rust::k_rust_backend::open_point::ReadingMode::Default,
            Some("strict") => k_rust::k_rust_backend::open_point::ReadingMode::Strict,
            Some(other) => {
                return Err(Error::from_reason(format!(
                    "readingMode is {other:?}, not \"default\" or \"strict\""
                )));
            }
        };
        let mut backend = self.lock()?;
        let definition = backend
            .select_definition(module_name.as_deref())
            .map_err(napi_error)?;
        let mut answers = self
            .text_answers
            .lock()
            .map_err(|_| Error::from_reason("text answer cache lock was poisoned"))?;
        if let Some((_, _, found)) = answers
            .iter()
            .find(|(held, held_mode, _)| Arc::ptr_eq(held, &definition) && *held_mode == mode)
        {
            return Ok(found.clone());
        }
        // The binding's `textAnswer` takes no named readings and no start, so this is the
        // answer of the text's own sentences and its theory in `mode`, naming no reading, with
        // the readings it took (a8 RPCSTART ruling 3): a host must not take it as the answer of
        // a run (the start's symbols and the bounds the run meets, `execution::met_in`).
        // Carrying them is an API change the binding's hosts (kink, KRS) have not asked for yet.
        let found = serialize_native(
            &text_answer::of_backend(&backend, module_name.as_deref(), mode).map_err(napi_error)?,
        )?;
        answers.push((definition, mode, found.clone()));
        Ok(found)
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
        text_answers: Mutex::new(Vec::new()),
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

/// The application of the K label `label` to `arguments` (each KAST JSON v4), as KAST JSON v4:
/// a term built from parts by the binding, so a caller never writes K text to build one. The
/// label is taken as given; whether the definition declares it is a question for the
/// definition that reads the term.
#[napi]
pub fn kast_apply_native(label: String, arguments: Vec<String>) -> Result<String> {
    let arguments = arguments
        .iter()
        .map(|json| kast_json::from_str(json))
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(napi_error)?;
    let term = KastTerm::Apply {
        label: k_rust::kast::Label::new(label),
        arguments,
    };
    kast_json::to_string(&term).map_err(napi_error)
}

/// The token `text` of the K sort `sort` (a sort name as KAST writes one, `KoreId` or `Map`),
/// as KAST JSON v4.
#[napi]
pub fn kast_token_native(text: String, sort: String) -> Result<String> {
    let term = KastTerm::Token {
        token: text,
        sort: parse_sort(&sort).map_err(napi_error)?,
    };
    kast_json::to_string(&term).map_err(napi_error)
}

/// The value of a K `String` token given as KAST JSON v4, its escapes decoded by k-rust's decoder
/// of K's `String` literals (`k_rust::kast::string_value`). A term that is no token, a token of
/// another sort than K's `String`, and an undecodable literal throw, each naming its cause.
#[napi]
pub fn kast_string_value_native(token: String) -> Result<String> {
    let term = kast_json::from_str(&token).map_err(napi_error)?;
    k_rust::kast::string_value(&term).map_err(napi_error)
}

/// Convert KAST JSON v4 into canonical textual KAST.
#[napi]
pub fn print_kast_native(json: String) -> Result<String> {
    let term = kast_json::from_str(&json).map_err(napi_error)?;
    KastPrinter::new().try_print_term(&term).map_err(napi_error)
}

/// Convert a textual KORE pattern into canonical text and KORE JSON v1. A text that is no KORE
/// text (a string literal that writes a character outside printable ASCII as itself) is refused
/// (`kore::validity::pattern_from_text`), as JSON, which keeps no spelling, could not refuse it.
#[napi]
pub fn parse_kore_native(source: String, width: Option<u32>) -> Result<NativeSerializedTerm> {
    let pattern = pattern_from_text(&source).map_err(napi_error)?;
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
    /// The lines each sentence is written on, when the definition was read from KORE text.
    lines: Option<k_rust::kore::parser::SentenceLines>,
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
    #[serde(rename = "labelUnqualified")]
    label_unqualified: Option<String>,
    name: Option<String>,
}

/// The K label a KORE symbol name decodes to (`kast::identifier::decode_label`), the decoder
/// `kore::query::SymbolNameFilter` takes.
fn decoded_label(name: &str) -> Option<String> {
    k_rust::kast::identifier::decode_label(name).ok()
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
                label_unqualified: filter.label_unqualified.as_deref(),
                name: filter.name.as_deref().map(|name| query::SymbolNameFilter {
                    name,
                    decode_label: Some(decoded_label),
                }),
            },
        );
        Ok(k_rust::json_tree::to_string(
            &query::sentences_node(&answer, self.lines.as_ref()),
            false,
        ))
    }

    /// The first place the text breaks a condition of `kore-syntax.md`'s validity
    /// (`kore::validity::first_violation`), as JSON, or `null` for a valid text: its
    /// `condition`, `citation`, `entry` (the catalogue entry that rules such a text, where one
    /// does), `module`, `modulePosition`, `sentence`, `message`, and, for a definition read from
    /// KORE text, the sentence's `span`.
    #[napi]
    pub fn validity(&self) -> Option<String> {
        let violation = k_rust::kore::validity::first_violation(&self.definition)?;
        let mut node = k_rust::kore::validity::violation_node(&violation);
        if let (Some(lines), Some(index), k_rust::json_tree::Node::Object(members)) =
            (&self.lines, violation.sentence, &mut node)
            && let Some(span) = lines.get(violation.module_position, index)
        {
            members.push((
                "span".to_owned(),
                k_rust::json_tree::Node::Object(vec![
                    (
                        "startLine".to_owned(),
                        k_rust::json_tree::Node::Number(span.start_line.to_string()),
                    ),
                    (
                        "endLine".to_owned(),
                        k_rust::json_tree::Node::Number(span.end_line.to_string()),
                    ),
                ]),
            ));
        }
        Some(k_rust::json_tree::to_string(&node, false))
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

    /// Where the sort declared as `sort` passes kk:t405-hook-attribute [ruling.kore] (2)'s test of
    /// a library collection sort (`kore::query::library_collection_sort`), as JSON: its `hook`, the
    /// encoded name of the symbol its `element{}()` attribute names (`element`), and that symbol's
    /// own `hook` attribute string (`elementHook`, `null` where it writes none). `null` where the
    /// sort fails the test.
    #[napi]
    pub fn library_collection_sort(&self, sort: String) -> Option<String> {
        query::library_collection_sort(&self.definition, &sort).map(|answer| {
            let element = match answer.element {
                KoreSentence::SymbolDeclaration { symbol, .. } => Some(symbol.name.as_str()),
                _ => None,
            };
            serde_json::json!({
                "hook": answer.hook,
                "element": element,
                "elementHook": query::attribute_string(query::sentence_attributes(answer.element), "hook"),
            })
            .to_string()
        })
    }

    /// Whether the sort declared as `sort` is a cell collection's sort by kk:t405-hook-attribute
    /// [ruling.kore] (5)'s reader test (`kore::query::cell_collection_sort`).
    #[napi]
    pub fn cell_collection_sort(&self, sort: String) -> bool {
        query::cell_collection_sort(&self.definition, &sort)
    }

    /// The textual KORE pattern `pattern` with every collection of this definition's LIST, SET and
    /// MAP sorts written in one form (`kore::canonical::order_collections`), every associative
    /// application of one operand first replaced by its operand (kk:t691-assoc-chain (1)(e)),
    /// printed at `width` (100 by default).
    #[napi]
    pub fn order_collections(&self, pattern: String, width: Option<u32>) -> Result<String> {
        let mut pattern = pattern_from_text(&pattern).map_err(napi_error)?;
        let laws = k_rust::kore::canonical::CollectionLaws::of(&self.definition);
        k_rust::kore::canonical::order_collections(&mut pattern, &laws);
        Ok(kore_printer(width).print_pattern(&pattern))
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
    let (definition, spans) =
        k_rust::kore::parser::parse_definition_with_spans(&source).map_err(napi_error)?;
    Ok(NativeKoreDefinition {
        definition,
        lines: Some(spans.lines(&source)),
    })
}

/// Read KORE definition JSON v1 into a native handle.
#[napi]
pub fn kore_definition_from_json_native(json: String) -> Result<NativeKoreDefinition> {
    Ok(NativeKoreDefinition {
        definition: k_rust::kore::definition_json::definition_from_str(&json)
            .map_err(napi_error)?,
        lines: None,
    })
}

fn line_span_members(
    lines: k_rust::kore::parser::LineSpan,
) -> Vec<(String, k_rust::json_tree::Node)> {
    use k_rust::json_tree::Node;
    vec![
        (
            "startLine".to_owned(),
            Node::Number(lines.start_line.to_string()),
        ),
        (
            "endLine".to_owned(),
            Node::Number(lines.end_line.to_string()),
        ),
    ]
}

/// Read a bare sequence of KORE sentences, as a `kore.txt` excerpt writes them (KB-5), as JSON:
/// `sentences`, each its KORE definition JSON v1 `sentence` and its `span`, and `comments`, each
/// its exact `text` (delimiters included) and `startLine` and `endLine`, in text order.
#[napi]
pub fn parse_kore_sentences_native(source: String) -> Result<String> {
    use k_rust::json_tree::Node;
    let read = k_rust::kore::parser::parse_sentences_with_spans(&source).map_err(napi_error)?;
    let sentences = read
        .sentences
        .iter()
        .zip(read.sentence_lines(&source))
        .map(|(sentence, lines)| {
            Node::Object(vec![
                (
                    "sentence".to_owned(),
                    k_rust::kore::definition_json::sentence_node(sentence),
                ),
                ("span".to_owned(), Node::Object(line_span_members(lines))),
            ])
        })
        .collect();
    let comments = read
        .comments
        .iter()
        .zip(read.comment_lines(&source))
        .map(|(range, lines)| {
            let mut members = vec![(
                "text".to_owned(),
                Node::String(source[range.clone()].into()),
            )];
            members.extend(line_span_members(lines));
            Node::Object(members)
        })
        .collect();
    Ok(k_rust::json_tree::to_string(
        &Node::Object(vec![
            ("sentences".to_owned(), Node::Array(sentences)),
            ("comments".to_owned(), Node::Array(comments)),
        ]),
        false,
    ))
}

/// The expected ends of the catalogue entry in `entry_dir`, read from its `entry.toml`
/// (`krs/semantics/kore/SCHEMA.md` 2.3), as a JSON list: the strict end, `[ruling.kore.end]`,
/// with `assignment` null, and where `[ruling.kore.default_end]` stands, the default-mode end with
/// its readings as `assignment`. Each record has `kind`, `ids`, `finals`, the number of patterns,
/// and `patterns`, each final in written order as read by k-rust's KORE parser, given as
/// `{text, kore}`: its canonical text and its KORE JSON v1 document (empty for an end of another
/// kind). A final the parser does not read is refused, naming the end and the index. An entry
/// that states no `[ruling.kore.end]` gives `null`, never a list: a stated empty end
/// (`finals = []`) is one record with `finals` 0.
#[napi]
pub fn entry_expected_ends_native(entry_dir: String) -> Result<String> {
    expected_ends::read_entry_dir(Path::new(&entry_dir)).map_err(napi_error)
}

/// The `status` of the `[ruling]` table of the catalogue entry or case in `entry_dir`, read from
/// its `entry.toml`, as written: `None` where there is no `[ruling]` table or it has no `status`.
/// A missing or invalid `entry.toml`, a `[ruling]` that is no table and a `status` that is no
/// string are errors, naming the entry.
#[napi]
pub fn entry_ruling_status_native(entry_dir: String) -> Result<Option<String>> {
    ruling_status::read_entry_dir(Path::new(&entry_dir)).map_err(napi_error)
}

/// The end the native control in `control_dir` states in its `end.toml`
/// (`krs/semantics/kore/native/README.md`, "Controls") under the set of hypotheses `readings`
/// (none, the strict run, where absent), read by the reader of `entry_expected_ends_native`: the
/// one `[[end]]` block whose `readings` are that set, compared as sets, as a JSON record:
/// `hypotheses`, the block's `readings` in written order (`null` where it has none), and its
/// end's `kind`, `ids` and `finals`. A set no block names is an error naming the control and the
/// set.
#[napi]
pub fn control_expected_end_native(
    control_dir: String,
    readings: Option<Vec<String>>,
) -> Result<String> {
    expected_ends::read_control_dir(Path::new(&control_dir), &readings.unwrap_or_default())
        .map_err(napi_error)
}

/// The ends of the native control in `control_dir` in the shape of an entry's
/// (`entry_expected_ends_native`), read from its `end.toml`: the strict `[[end]]` block's end,
/// `assignment` `null`, then, where the control states a `[default_end]` (`README.md`, "A
/// control's default-mode end"), its end in default mode, `assignment` its `defaults`. The JSON
/// list of records is `entry_expected_ends_native`'s.
#[napi]
pub fn control_expected_ends_native(control_dir: String) -> Result<String> {
    expected_ends::read_control_dir_ends(Path::new(&control_dir)).map_err(napi_error)
}

/// The string the attribute `key` of one sentence, as KORE definition JSON v1's `Sentence`,
/// holds, where it is written with one UTF-8 string argument (`kore::query::attribute_string`):
/// a `Source` attribute's path, a `label`'s name.
#[napi]
pub fn kore_sentence_attribute_string_native(
    sentence: String,
    key: String,
) -> Result<Option<String>> {
    let sentence = read_sentence_json(&sentence)?;
    Ok(query::attribute_string(query::sentence_attributes(&sentence), &key).map(str::to_owned))
}

/// The K source span one sentence, as KORE definition JSON v1's `Sentence`, states in its
/// `Source` and `Location` attributes (`kore::query::source_location`), as JSON, or `None` where
/// its `Location` attribute is absent or written otherwise than kompile writes it.
#[napi]
pub fn kore_sentence_location_native(sentence: String) -> Result<Option<String>> {
    let sentence = read_sentence_json(&sentence)?;
    Ok(
        query::source_location(query::sentence_attributes(&sentence)).map(|location| {
            k_rust::json_tree::to_string(&query::source_location_node(&location), false)
        }),
    )
}

/// How `print_kore_sentence_native` prints a sentence.
#[napi(object)]
pub struct NativeSentencePrintOptions {
    /// Attribute keys left out (`kore::canonical::drop_attributes`).
    pub drop_attributes: Option<Vec<String>>,
    /// Whether the generated variables are renumbered by first occurrence
    /// (`kore::canonical::renumber_generated_variables`).
    pub renumber_generated: Option<bool>,
    /// The pretty print's width, 100 by default; ignored by the compact print.
    pub width: Option<u32>,
    /// Whether the sentence is printed on one line.
    pub compact: Option<bool>,
}

fn read_sentence_json(json: &str) -> Result<k_rust::kore::ast::Sentence> {
    k_rust::kore::definition_json::sentence_from_str(json).map_err(napi_error)
}

fn attribute_keys(keys: Option<&[String]>) -> Vec<&str> {
    keys.unwrap_or_default()
        .iter()
        .map(String::as_str)
        .collect()
}

/// Print one sentence, given as KORE definition JSON v1's `Sentence`, leaving out the attribute
/// keys `options.dropAttributes` names (KB-1), after renumbering its generated variables where
/// `options.renumberGenerated` holds (KB-2).
#[napi]
pub fn print_kore_sentence_native(
    sentence: String,
    options: Option<NativeSentencePrintOptions>,
) -> Result<String> {
    let mut sentence = read_sentence_json(&sentence)?;
    let options = options.unwrap_or(NativeSentencePrintOptions {
        drop_attributes: None,
        renumber_generated: None,
        width: None,
        compact: None,
    });
    k_rust::kore::canonical::drop_attributes(
        &mut sentence,
        &attribute_keys(options.drop_attributes.as_deref()),
    );
    if options.renumber_generated.unwrap_or(false) {
        k_rust::kore::canonical::renumber_generated_variables(&mut sentence);
    }
    let printer = if options.compact.unwrap_or(false) {
        KorePrinter::compact()
    } else {
        kore_printer(options.width)
    };
    Ok(printer.print_sentence(&sentence))
}

/// One sentence, as KORE definition JSON v1's `Sentence`, with its generated variables
/// renumbered by first occurrence (KB-2, `kore::canonical::renumber_generated_variables`).
#[napi]
pub fn renumber_generated_variables_native(sentence: String) -> Result<String> {
    let mut sentence = read_sentence_json(&sentence)?;
    k_rust::kore::canonical::renumber_generated_variables(&mut sentence);
    Ok(k_rust::kore::definition_json::sentence_to_string(
        &sentence, false,
    ))
}

/// One sentence, as KORE definition JSON v1's `Sentence`, with the operands of each `\and` and
/// `\or` of its pattern flattened and ordered (KB-6, `kore::canonical::order_connective_operands`).
/// Both connectives are associative and commutative, so the sentence keeps its theory. Every
/// associative application of one operand is its operand (kk:t691-assoc-chain (1)(e)), replaced
/// before the order reads it.
#[napi]
pub fn order_connective_operands_native(sentence: String) -> Result<String> {
    let mut sentence = read_sentence_json(&sentence)?;
    k_rust::kore::canonical::order_connective_operands(&mut sentence);
    Ok(k_rust::kore::definition_json::sentence_to_string(
        &sentence, false,
    ))
}

/// Whether two sentences, as KORE definition JSON v1's `Sentence`, are equal once each leaves
/// out the attribute keys `drop_attributes` names and has its generated variables renumbered
/// (KB-3, `kore::canonical::equal_modulo`); nothing else is identified.
#[napi]
pub fn kore_sentences_equal_native(
    left: String,
    right: String,
    drop_attributes: Option<Vec<String>>,
) -> Result<bool> {
    Ok(k_rust::kore::canonical::equal_modulo(
        &read_sentence_json(&left)?,
        &read_sentence_json(&right)?,
        &attribute_keys(drop_attributes.as_deref()),
    ))
}

/// The K label a KORE symbol name encodes (`kast::identifier::decode_label`).
#[napi]
pub fn decode_kore_label_native(symbol: String) -> Result<String> {
    k_rust::kast::identifier::decode_label(&symbol).map_err(napi_error)
}

/// A runnable compiled definition (a `krust kcompile` directory) held natively, opened once: K
/// terms are read against it as `krust kast --definition DIR` and `krun --definition DIR` read
/// them, and KORE results are read back as KAST as krun reads them.
#[napi]
pub struct NativeRunnableDefinition {
    artifact: RunnableArtifact,
    grammar: ProgramGrammar,
    cells: CellCatalog,
    /// The parser of the syntax module, built on the first program read.
    parser: OnceLock<std::result::Result<ProgramParser, String>>,
    /// The execution definition, decoded on the first pattern compiled.
    execution: OnceLock<std::result::Result<ResolvedDefinition, String>>,
    /// The sort hooks of `definition.kore` (`kast::convert::sort_hooks`), read on the first
    /// KORE term converted.
    sort_hooks: OnceLock<std::result::Result<HashMap<String, String>, String>>,
    /// The canonical form of `definition.kore`'s terms, read on the first term canonicalized.
    canonicalizer: OnceLock<std::result::Result<TermCanonicalizer, String>>,
}

#[napi]
impl NativeRunnableDefinition {
    #[napi(getter)]
    pub fn main_module(&self) -> String {
        self.artifact.main_module.clone()
    }

    #[napi(getter)]
    pub fn syntax_module(&self) -> String {
        self.artifact.syntax_module.clone()
    }

    /// The program parser of the syntax module, built on first use.
    fn program_parser(&self) -> Result<&ProgramParser> {
        self.parser
            .get_or_init(|| {
                ProgramParser::from_resolved(self.grammar.resolved(), &self.artifact.syntax_module)
                    .map_err(|error| error.to_string())
            })
            .as_ref()
            .map_err(napi_error)
    }

    /// A program text at `sort`, parsed with the syntax module, as KAST.
    #[napi]
    pub fn parse_program(
        &self,
        text: String,
        sort: String,
        source_name: Option<String>,
    ) -> Result<NativeSerializedTerm> {
        let parser = self.program_parser()?;
        let sort = parse_sort(&sort).map_err(napi_error)?;
        let file = source_name.unwrap_or_else(|| PROGRAM_SOURCE.to_owned());
        let program = parser.present(parser.parse_file(&sort, &text, &file).map_err(napi_error)?);
        Ok(NativeSerializedTerm {
            text: program.to_kast_text(),
            json: program.to_kast_json().map_err(napi_error)?,
        })
    }

    /// The KORE pattern a KAST JSON v4 term at `sort` spells as text of the syntax module's
    /// grammar (`k_rust::unparse::kore_pattern_of`): the term written back through that grammar's
    /// productions, read back by the program parser as the same term, and parsed as KORE. For a
    /// definition whose syntax module is `kore-syntax.k`'s, at `KorePattern`, this is the KORE
    /// pattern a native kore.k answer's element encodes. Not the `$PGM` conversion
    /// ([`Self::program_kore`]), which is the term's own KORE.
    #[napi]
    pub fn kore_pattern_of(
        &self,
        kast: String,
        sort: String,
        width: Option<u32>,
    ) -> Result<NativeSerializedTerm> {
        let parser = self.program_parser()?;
        let sort = parse_sort(&sort).map_err(napi_error)?;
        let term = kast_json::from_str(&kast).map_err(napi_error)?;
        let pattern =
            k_rust::unparse::kore_pattern_of(self.grammar.resolved(), parser, &term, &sort)
                .map_err(napi_error)?;
        serialized_kore(&pattern, width)
    }

    /// The KORE pattern a program text at `sort` denotes, typed and converted as krun converts
    /// `$PGM`.
    #[napi]
    pub fn program_kore(
        &self,
        text: String,
        sort: String,
        source_name: Option<String>,
        width: Option<u32>,
    ) -> Result<NativeSerializedTerm> {
        let sort = parse_sort(&sort).map_err(napi_error)?;
        let file = source_name.unwrap_or_else(|| PROGRAM_SOURCE.to_owned());
        let mut assembler = ConfigurationAssembler::new(
            &self.grammar,
            self.artifact.main_module.clone(),
            self.artifact.syntax_module.clone(),
            &self.artifact.configuration_variables,
        );
        let pattern = assembler
            .program_kore(&sort, &text, &file)
            .map_err(napi_error)?;
        serialized_kore(&pattern, width)
    }

    /// The KORE target of a pattern text, compiled as `krun --pattern` compiles one.
    #[napi]
    pub fn pattern_kore(
        &self,
        text: String,
        source_name: Option<String>,
        width: Option<u32>,
    ) -> Result<NativeSerializedTerm> {
        let execution = self
            .execution
            .get_or_init(|| {
                self.artifact
                    .execution
                    .decode()
                    .map_err(|error| error.to_string())
                    .and_then(|definition| {
                        ResolvedDefinition::resolve(&definition).map_err(|error| error.to_string())
                    })
            })
            .as_ref()
            .map_err(napi_error)?;
        let source = source_name.unwrap_or_else(|| PATTERN_SOURCE.to_owned());
        let compiled = compile_search_pattern(
            self.grammar.resolved(),
            execution,
            &self.artifact.main_module,
            &text,
            inline_pattern_attributes(&source, &text),
        )
        .map_err(|error| match &error {
            CompileSearchPatternError::CellConcretization(cell_error) => Error::from_reason(
                format!("{error}\n{}", format_diagnostics(&cell_error.diagnostics)),
            ),
            _ => napi_error(error),
        })?;
        // The KORE given carries no list of readings, so a pattern that is its text's only under
        // a macro rule's reading is refused rather than given under it.
        if let Some(reading) = compiled.readings.first() {
            return Err(Error::from_reason(format!(
                "the pattern is its macro expansion only under the reading {}={} a macro rule's \
                 parse took, and this KORE records no reading: it is refused rather than given \
                 under that reading unrecorded",
                reading.parameter, reading.reading
            )));
        }
        serialized_kore(&compiled.pattern, width)
    }

    /// A KORE JSON v1 pattern over this definition, such as a krun or kprove result, as KAST.
    #[napi]
    pub fn kore_to_kast(&self, kore: String) -> Result<NativeConvertedKast> {
        let hooks = self
            .sort_hooks
            .get_or_init(|| definition_sort_hooks(&self.artifact.definition_kore))
            .as_ref()
            .map_err(napi_error)?;
        let pattern = kore_json::from_str(&kore).map_err(napi_error)?;
        let term = Converter::new(hooks)
            .convert(&pattern)
            .map_err(napi_error)?;
        Ok(NativeConvertedKast {
            // A pattern's variables carry sorts, which textual KAST cannot spell.
            text: KastPrinter::new().try_print_term(&term).ok(),
            json: kast_json::to_string(&term).map_err(napi_error)?,
        })
    }

    /// A KAST JSON v4 term of this definition in the one form k-rust compares terms in
    /// (`k_rust::canonical_term`): read into the KORE pattern it denotes, its collections ordered
    /// by `kore::canonical::order_collections` under the laws of `definition.kore`'s hook
    /// attributes, and read back as KAST. Two terms are equal by the collection laws exactly where
    /// their canonical texts are equal.
    #[napi]
    pub fn canonical_term(&self, kast: String, width: Option<u32>) -> Result<NativeCanonicalTerm> {
        let canonicalizer = self
            .canonicalizer
            .get_or_init(|| {
                parse_definition(&self.artifact.definition_kore)
                    .map(|definition| TermCanonicalizer::of(&definition))
                    .map_err(|error| error.to_string())
            })
            .as_ref()
            .map_err(napi_error)?;
        let term = kast_json::from_str(&kast).map_err(napi_error)?;
        let (pattern, term) = canonicalizer
            .canonical(self.grammar.resolved(), &self.artifact.main_module, &term)
            .map_err(napi_error)?;
        Ok(NativeCanonicalTerm {
            text: KastPrinter::new()
                .try_print_term(&term)
                .map_err(napi_error)?,
            json: kast_json::to_string(&term).map_err(napi_error)?,
            kore: kore_printer(width).print_pattern(&pattern),
        })
    }

    /// The cells of a KAST JSON v4 term, in pre-order, as JSON `[{name, path, term}]`; with
    /// `name`, only that cell's. A cell is an application of a label the definition declares a
    /// cell.
    #[napi]
    pub fn cells(&self, kast: String, name: Option<String>) -> Result<String> {
        let term = kast_json::from_str(&kast).map_err(napi_error)?;
        let found = kast_query::cells(&term, &self.cells, name.as_deref());
        let mut answer = Vec::with_capacity(found.len());
        for cell in found {
            answer.push(serde_json::json!({
                "name": cell.name,
                "path": cell.located.path,
                "term": kast_value(cell.located.term)?,
            }));
        }
        Ok(serde_json::Value::Array(answer).to_string())
    }
}

/// A term in canonical form (`NativeRunnableDefinition::canonical_term`).
#[napi(object)]
pub struct NativeCanonicalTerm {
    /// The canonical term as textual KAST.
    pub text: String,
    /// The canonical term as KAST JSON v4.
    pub json: String,
    /// The KORE pattern the term denotes, its collections ordered, printed.
    pub kore: String,
}

/// The source name a program read without one is given.
const PROGRAM_SOURCE: &str = "<program>";
/// The source name a pattern read without one is given.
const PATTERN_SOURCE: &str = "<pattern>";

/// Open a runnable compiled directory, as `krust kast --definition DIR` opens it.
#[napi]
pub fn open_runnable_definition_native(directory: String) -> Result<NativeRunnableDefinition> {
    let artifact = load_runnable_artifact(Path::new(&directory)).map_err(napi_error)?;
    let grammar = ProgramGrammar::new(&artifact.frontend_definition).map_err(napi_error)?;
    let cells = CellCatalog::of(&artifact.frontend_definition);
    Ok(NativeRunnableDefinition {
        artifact,
        grammar,
        cells,
        parser: OnceLock::new(),
        execution: OnceLock::new(),
        sort_hooks: OnceLock::new(),
        canonicalizer: OnceLock::new(),
    })
}

/// The path, in pre-order, of the first place where two KAST JSON v4 terms differ, or `null`
/// when they are equal (annotations aside).
#[napi]
pub fn kast_first_difference_native(left: String, right: String) -> Result<Option<Vec<u32>>> {
    let left = kast_json::from_str(&left).map_err(napi_error)?;
    let right = kast_json::from_str(&right).map_err(napi_error)?;
    Ok(kast_query::first_difference(&left, &right))
}

/// The items of a KAST JSON v4 term read as a computation, as JSON `[{path, term}]`.
#[napi]
pub fn kast_sequence_items_native(kast: String) -> Result<String> {
    let term = kast_json::from_str(&kast).map_err(napi_error)?;
    let mut answer = Vec::new();
    for item in kast_query::sequence_items(&term) {
        answer.push(serde_json::json!({ "path": item.path, "term": kast_value(item.term)? }));
    }
    Ok(serde_json::Value::Array(answer).to_string())
}

/// The tokens of a KAST JSON v4 term in pre-order, as JSON `[{path, token, sort}]`; with `sort`,
/// only that sort's.
#[napi]
pub fn kast_tokens_native(kast: String, sort: Option<String>) -> Result<String> {
    let term = kast_json::from_str(&kast).map_err(napi_error)?;
    let sort = sort
        .as_deref()
        .map(parse_sort)
        .transpose()
        .map_err(napi_error)?;
    let answer = kast_query::tokens(&term, sort.as_ref())
        .into_iter()
        .map(|found| {
            let KastTerm::Token { token, sort } = found.term.unannotated() else {
                unreachable!("kast::query::tokens finds tokens only")
            };
            serde_json::json!({ "path": found.path, "token": token, "sort": sort.to_string() })
        })
        .collect();
    Ok(serde_json::Value::Array(answer).to_string())
}

/// The sort hooks of a textual KORE definition, as `kast::convert::Converter` takes them.
fn definition_sort_hooks(
    definition_kore: &str,
) -> std::result::Result<HashMap<String, String>, String> {
    let definition = parse_definition(definition_kore).map_err(|error| error.to_string())?;
    let sorts = query::sentences(
        &definition,
        query::Filter {
            kind: Some(query::SentenceKind::Sort),
            ..query::Filter::default()
        },
    );
    Ok(sort_hooks(sorts.iter().filter_map(|located| {
        let KoreSentence::SortDeclaration {
            name, attributes, ..
        } = located.sentence
        else {
            return None;
        };
        Some((name.as_str(), query::attribute_string(attributes, "hook")?))
    })))
}

/// One KAST term as its KAST JSON v4 document, a JSON value to place in an answer.
fn kast_value(term: &KastTerm) -> Result<serde_json::Value> {
    serde_json::from_str(&kast_json::to_string(term).map_err(napi_error)?).map_err(napi_error)
}

fn serialized_kore(pattern: &KorePattern, width: Option<u32>) -> Result<NativeSerializedTerm> {
    Ok(NativeSerializedTerm {
        text: kore_printer(width).print_pattern(pattern),
        json: kore_json::to_string(pattern).map_err(napi_error)?,
    })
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

/// A hook attribute's value split into its namespace and name, as krust's dispatch splits it,
/// with whether the dispatch evaluates it (`k_rust::hook_parts`).
#[napi(object)]
pub struct NativeHookParts {
    pub namespace: String,
    pub name: String,
    pub dispatched: bool,
}

/// The namespace and name of the hook string `hook` (`INT.add`), and whether krust's evaluator
/// takes a step at it under the default hook table; `null` where krust's code names no namespace
/// for it (`k_rust::hook_parts::hook_parts`).
#[napi]
pub fn hook_parts_native(hook: String) -> Option<NativeHookParts> {
    k_rust::hook_parts::hook_parts(&hook).map(|parts| NativeHookParts {
        namespace: parts.namespace.to_owned(),
        name: parts.name.to_owned(),
        dispatched: parts.dispatched,
    })
}

/// The lexical census of the KORE text `text`, as JSON: each escape sequence's count in its string
/// literals, and its line and block comments, counted by k-rust-kore's lexer
/// (`lexical_census::census`).
#[napi]
pub fn kore_lexical_census_native(text: String) -> Result<String> {
    lexical_census::census(&text).map_err(napi_error)
}

/// The section headers of the K file at `path`, as JSON: its path, git blob id and headers
/// (`kore_sections::of_file`).
#[napi]
pub fn kore_sections_native(path: String) -> Result<String> {
    kore_sections::of_file(&path).map_err(napi_error)
}

/// The section headers of the K text `text`, named `path`, as JSON (`kore_sections::of_text`).
#[napi]
pub fn kore_sections_of_text_native(path: String, text: String) -> Result<String> {
    kore_sections::of_text(&path, &text).map_err(napi_error)
}

/// A sentence k-rust-kore's errata matcher (`kore::errata::matching`) names.
#[napi(object)]
pub struct NativeErratumSentence {
    /// The id of the catalogue entry that rules the erratum.
    pub entry: String,
    /// The module that writes the sentence.
    pub module: String,
    /// The sentence's position among its module's sentences, from 0, every kind counted.
    pub sentence_index: u32,
    /// The sentence as `printKore`'s printer prints it.
    pub text: String,
}

/// The sentences of the module `module_name` of the KORE definition `definition_text`, and of
/// every module it imports, transitively, that the errata matcher names, in the text's order
/// (`erratum_sentences::erratum_sentences`). A text that does not parse, a module name it does not
/// declare, and an import of a module it does not declare are errors.
#[napi]
pub fn erratum_sentences_native(
    definition_text: String,
    module_name: String,
) -> Result<Vec<NativeErratumSentence>> {
    erratum_sentences::erratum_sentences(&definition_text, &module_name, kore_printer(None))
        .map_err(napi_error)?
        .into_iter()
        .map(|found| {
            Ok(NativeErratumSentence {
                entry: found.entry.to_owned(),
                module: found.module,
                sentence_index: u32::try_from(found.sentence_index).map_err(napi_error)?,
                text: found.text,
            })
        })
        .collect()
}

/// One replacement of `replace_kore_attributes_native`: which list, and its new attributes.
#[napi(object)]
pub struct NativeAttributeEdit {
    /// The module whose list, or one of whose sentences' list, is replaced; absent for the
    /// definition's own list.
    pub module: Option<String>,
    /// The sentence at this position among the module's sentences, from 0, every kind counted.
    pub index: Option<u32>,
    /// With `name`, the kind of the sentence that declares it (a `KoreSentence` tag).
    pub kind: Option<String>,
    /// The sentence that declares this name: a sort, a symbol, an alias, or an import's module.
    pub name: Option<String>,
    /// The new attributes as a JSON array of KORE JSON version 1 terms, as a KORE definition JSON
    /// document writes a list's `attributes`.
    pub attributes: String,
}

/// The KORE definition `definition_text` with each edit's attribute list replaced by its
/// attributes, printed by k-rust-kore's printer, and every byte outside the replaced lists
/// unchanged (`kore::splice::replace_attributes_many`). A text that does not parse, an edit naming
/// a module or sentence the text does not have, or naming no single list, two edits of one list,
/// and attributes that are not KORE JSON terms are errors.
#[napi]
pub fn replace_kore_attributes_native(
    definition_text: String,
    edits: Vec<NativeAttributeEdit>,
) -> Result<String> {
    use k_rust::kore::splice::{AttributeEdit, AttributeTarget, SentenceSelector};
    let edits = edits
        .iter()
        .map(|edit| {
            let kind = edit
                .kind
                .as_deref()
                .map(|tag| {
                    query::SentenceKind::from_tag(tag)
                        .ok_or_else(|| Error::from_reason(format!("unknown sentence kind {tag:?}")))
                })
                .transpose()?;
            let target = match (edit.module.as_deref(), edit.index, edit.name.as_deref()) {
                (None, None, None) if kind.is_none() => AttributeTarget::Definition,
                (Some(module), None, None) if kind.is_none() => AttributeTarget::Module(module),
                (Some(module), Some(index), None) if kind.is_none() => AttributeTarget::Sentence {
                    module,
                    sentence: SentenceSelector::Index(index as usize),
                },
                (Some(module), None, Some(name)) => AttributeTarget::Sentence {
                    module,
                    sentence: SentenceSelector::Named { kind, name },
                },
                _ => {
                    return Err(Error::from_reason(
                        "an attribute edit names the definition (no module), a module, a \
                         module's sentence by index, or a module's sentence by name and \
                         optional kind",
                    ));
                }
            };
            let attributes = k_rust::kore::definition_json::attributes_from_str(&edit.attributes)
                .map_err(|error| {
                Error::from_reason(format!("the attributes for the {target}: {error}"))
            })?;
            Ok(AttributeEdit { target, attributes })
        })
        .collect::<Result<Vec<_>>>()?;
    k_rust::kore::splice::replace_attributes_many(&definition_text, &edits).map_err(napi_error)
}

/// The KORE definition `definition_text` with each side `φ` of each rewrite axiom written
/// `\and{S}(\top{S}(), φ)`, `S` the rewrite's sort, which denotes what `φ` denotes in every model,
/// and every other byte unchanged; as JSON `{ text, applied }`, one `applied` entry per rewrite
/// reached (`form_rewrites::wrap_rewrite_sides`). A side already of that form is left as is. A
/// left side `\and{S}(L, Q)` holding a requires clause `Q` (`\equals{T,S}(c, \dv{T}("true"))`) is
/// written `\and{S}(Q, L)` instead (`requires-moved-first`; already so: `requires-first`), of the
/// same denotation since `\and` is commutative. A text that does not parse, and an axiom with a
/// `\rewrites` off its spine, are errors.
#[napi]
pub fn wrap_rewrite_sides_native(definition_text: String) -> Result<String> {
    form_rewrites::wrap_rewrite_sides(&definition_text).map_err(napi_error)
}

/// The KORE definition `definition_text` with each `\top{S}()` argument of an application on a
/// rule's left side written as a fresh element variable, and each two-operand `\and` with a `\top`
/// operand at such an argument written as its other operand, every other byte unchanged; as JSON
/// `{ text, applied }`, each `applied` entry naming its identity
/// (`form_rewrites::name_left_side_tops`).
#[napi]
pub fn name_left_side_tops_native(definition_text: String) -> Result<String> {
    form_rewrites::name_left_side_tops(&definition_text).map_err(napi_error)
}

/// The KORE definition `definition_text` with each bare `\in` that ends a function equation's
/// argument conjunction written `\and{R}(\in…, \top{R}())`, every other byte unchanged; as JSON
/// `{ text, applied }` (`form_rewrites::terminate_equation_arguments`).
#[napi]
pub fn terminate_equation_arguments_native(definition_text: String) -> Result<String> {
    form_rewrites::terminate_equation_arguments(&definition_text).map_err(napi_error)
}

/// The KORE definition `definition_text` with each `\in{S, R}(X, P)` of a function equation's
/// argument conjunction whose element variable `X` is named on the equation's right or in its
/// requires written `\in{S, R}(X, \and{S}(P, X))`, every other byte unchanged; as JSON
/// `{ text, applied }` (`form_rewrites::bind_membership_variables`).
#[napi]
pub fn bind_membership_variables_native(definition_text: String) -> Result<String> {
    form_rewrites::bind_membership_variables(&definition_text).map_err(napi_error)
}

/// The KORE definition `definition_text` without each alias declaration that holds a `\mu`,
/// `\nu` or `\next` and that no pattern of the text or of `also` (pattern texts read with it,
/// such as a start) applies, every other byte unchanged; as JSON `{ text, applied }`
/// (`form_rewrites::drop_unapplied_aliases`).
#[napi]
pub fn drop_unapplied_aliases_native(definition_text: String, also: Vec<String>) -> Result<String> {
    let also: Vec<&str> = also.iter().map(String::as_str).collect();
    form_rewrites::drop_unapplied_aliases(&definition_text, &also).map_err(napi_error)
}

/// The KORE definition `definition_text` with `hasDomainValues{}()` added to each sort
/// declaration that carries a `hook` attribute and lacks it, and every other byte unchanged; as
/// JSON `{ text, applied }`, one `applied` entry per sort given the attribute
/// (`form_rewrites::add_has_domain_values`). A hookless sort is never touched.
#[napi]
pub fn add_has_domain_values_native(definition_text: String) -> Result<String> {
    form_rewrites::add_has_domain_values(&definition_text).map_err(napi_error)
}

/// The one-module KORE definition `definition_text` with the emitted prelude's declarations of
/// `SortK`, `SortKItem` and `inj` and `inj`'s `simplification` axiom written at the start of its
/// module, except those it already holds identically, and every other byte unchanged; as JSON
/// `{ text, applied }`, one `applied` entry per sentence written and one, kind `reused`, per
/// sentence held (`form_rewrites::add_k_prelude`). A text declaring `inj`, `kseq`, `dotk`, `SortK`
/// or `SortKItem` other than by one sentence equal to the prelude's, or with other than one module,
/// is refused.
#[napi]
pub fn add_k_prelude_native(definition_text: String) -> Result<String> {
    form_rewrites::add_k_prelude(&definition_text).map_err(napi_error)
}

/// The KORE definition `definition_text` with those of `constructor{}()`, `functional{}()` and
/// `injective{}()` it lacks, in that order, added to each symbol declaration marked neither
/// `function` nor `constructor` whose own marks show no evaluation, and every other byte
/// unchanged; as JSON `{ text, hypothesis, applied, left }`
/// (`form_rewrites::mark_free_constructors`). This takes the named hypothesis
/// "every-non-function-symbol-is-a-free-constructor": `hypothesis` names it exactly when a symbol
/// was marked. A text that does not parse, an unmarked declaration with an attribute the
/// classification does not know, and a symbol to be marked that an axiom's `\equals` equates,
/// are errors.
#[napi]
pub fn mark_free_constructors_native(definition_text: String) -> Result<String> {
    form_rewrites::mark_free_constructors(&definition_text).map_err(napi_error)
}

/// The one-module KORE definition `definition_text` converted into the control kompile writes
/// for the same declarations as far as their constructors and total functions go: each
/// constructor's missing marks, and its functional, injectivity, no-confusion and no-junk axioms,
/// each total function's `functional{}()` mark and functional axiom, every input byte kept; as
/// JSON `{ text, applied, skipped, left, contradictions, readings }`
/// (`form_rewrites::kompile_shape`). The text written states what was added, so no hypothesis is
/// taken beyond the t397 default reading, which `readings` records by its catalogue id where a
/// symbol left at a hooked sort gets its functional axiom; `applied` lists every mark and axiom
/// added, `contradictions` each pair of the control's axioms that deny each other where their
/// sorts are inhabited (an overload equation and a no-confusion axiom), on every run. A text
/// of other than one module, a symbol of another class than function or constructor, and an
/// axiom equating a constructor's applications, are errors.
#[napi]
pub fn kompile_shape_native(definition_text: String) -> Result<String> {
    form_rewrites::kompile_shape(&definition_text).map_err(napi_error)
}

/// The boundary checker's verdict on the part of the KORE definition `definition_text` reached
/// from `main_module` by its imports, as JSON `{ verdict, outside, unjudged, repairs, scope }`
/// (`boundary::kompile_boundary`). A text that does not parse is an error.
#[napi]
pub fn kompile_boundary_native(definition_text: String, main_module: String) -> Result<String> {
    boundary::kompile_boundary(&definition_text, &main_module).map_err(napi_error)
}

/// Each axiom holding no `\rewrites` of the KORE definition `definition_text`, with what the
/// stated-fact reader recognises it as, as a JSON array (`stated_facts::stated_fact_axioms`). A
/// text that does not parse is an error.
#[napi]
pub fn stated_fact_axioms_native(definition_text: String) -> Result<String> {
    stated_facts::stated_fact_axioms(&definition_text).map_err(napi_error)
}

/// The end `end_text` the LLVM backend wrote for the case `definition_text`, read as the set of
/// finals it denotes with each Float domain value in its canonical text, as JSON `{ finals,
/// floats }` (`llvm_end::normalize_llvm_end`). `sort_json`, when given, is the end's sort (the
/// start's) as a KORE JSON v1 sort: a final whose own sort LLVM wrote as `(null)` is read at it.
/// An end it cannot read is an error naming why.
#[napi]
pub fn normalize_llvm_end_native(
    definition_text: String,
    end_text: String,
    sort_json: Option<String>,
) -> Result<String> {
    llvm_end::normalize_llvm_end(&definition_text, &end_text, sort_json.as_deref())
        .map_err(napi_error)
}

/// [`normalize_llvm_end_native`] with each Float domain value in kore.k's spelling, a NaN or an
/// infinity kept as written (`llvm_end::normalize_llvm_end_kore_spelling`).
#[napi]
pub fn normalize_llvm_end_kore_spelling_native(
    definition_text: String,
    end_text: String,
    sort_json: Option<String>,
) -> Result<String> {
    llvm_end::normalize_llvm_end_kore_spelling(&definition_text, &end_text, sort_json.as_deref())
        .map_err(napi_error)
}

/// kore.k's spelling of the value of the Float literal `literal` (a `\dv`'s string, suffix
/// included), as JSON `{ text }`, or `{ refused, reason }` with `refused` one of `nan`,
/// `infinity` and `unreadable` (`float_text::kore_k_float_text`); an above-range literal is a
/// `text`, its rational's exact decimal and `pNxM`. It never throws; writing the above-range text
/// adds no size bound, so a huge exponent meets the process's memory bound.
#[napi]
pub fn kore_k_float_text_native(literal: String) -> String {
    float_text::kore_k_float_text(&literal)
}

/// The build identity of the k-rust this binding links (`k_rust::build_identity`):
/// `<version>+src.<digest>`, or `<version>+unverified` outside the workspace layout. It never
/// throws.
#[napi]
#[must_use]
pub fn build_identity_native() -> String {
    build_identity::build_identity()
}

/// The source digest of the k-rust in the checkout whose root is `checkout_root`, computed by
/// k-rust's own build-script code (`build_identity::checkout_source_digest`): equal to the
/// suffix of `build_identity_native` after `+src.` when this binding was built from such a
/// checkout. `None` when the checkout has no workspace layout or its registry cannot be read
/// (an unverified build). It never throws.
#[napi]
#[must_use]
pub fn source_digest_of_native(checkout_root: String) -> Option<String> {
    build_identity::checkout_source_digest(Path::new(&checkout_root))
}
