//! The `krust` command line: option parsing, file and stream I/O, printing, timings, and process status. Every backend operation goes through `k_rust::backend::Backend`; the kompile pipeline belongs to `k_rust::kompile`.
//!
//! ```toml algorithm-site
//! id = "kompile.kore.declarations"
//! role = "part"
//! sites = ["kcompile"]
//! produces = [{ type = "k_rust::PreparedDefinitionManifest", role = "prepared definition manifest" }]
//! ```
//!
//! ```toml algorithm-site
//! id = "definition.outer.requires"
//! role = "variant"
//! sites = ["load_definition_against_prepared", "load_prepared_manifest"]
//! consumes = [{ type = "k_rust::PreparedDefinitionManifest", role = "prepared definition manifest" }]
//! constrains = [{ id = "kompile.kore.declarations", site = "load_definition_against_prepared", via = "the SyntaxModule attribute, the base definition with the source table its spans index, and PreparedDefinitionManifest module digests cross the process boundary in the KRUST-PROVENANCE parsed definition and krust.json" }]
//! ```
//!
//! ```toml algorithm-contract
//! id = "contract.counters.krust_writer_order"
//! name = "stable KRUST_COUNTERS key order"
//! sites = ["write_counters_if_requested"]
//! constrains = [{ id = "Counter::ALL", site = "write_counters_if_requested", via = "Snapshot::iter preserves Counter::ALL declaration order for the hand-written JSON object" }]
//! ```

use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    error::Error,
    fmt, fs,
    io::{self, IsTerminal, Read, Write},
    num::{NonZeroU32, NonZeroUsize},
    path::{Path, PathBuf},
    process::ExitCode,
    time::{Duration, Instant},
};

use clap::{ArgGroup, Args, Parser, Subcommand, ValueEnum};
use k_rust::backend::search::*;
use k_rust::{
    backend::{
        Backend, BackendError, BackendOptions, SmtBudget, SolverReport,
        execution::{BackendRunOptions, SearchRunOptions},
        proving::{
            ClaimFilter, ClaimSettlement, ProofDependence, ProvidedHook, ProvidedHooks,
            ProviderIdentity, SavedProofs, filter_claims,
        },
        simplification::model_substitution,
    },
    definition::{
        AttributeKey, Attributes, CheckMode, checks::check_definition, json as definition_json,
    },
    diagnostic::{Diagnostic, DiagnosticPolicy, Severity, WarningLevel},
    inner::ProgramParser,
    kast::{Sort as KastSort, WellKnownModule, parser::parse_sort},
    kompile::{
        CompilationBackend, CompileOptions, CompileSearchPatternError, CompiledSearchPattern,
        ConfigurationError, compile_loaded_definition_for_proof,
        compile_loaded_definition_with_timings, compile_search_pattern,
        pipeline::{emission_phase, load_phase},
    },
    kore::{
        ast::{Definition as KoreDefinition, Pattern as KorePattern, Sentence as KoreSentence},
        codec as kore_codec, json as kore_json,
        node::PatternSource,
        parser::{parse_definition as parse_kore_definition, parse_module as parse_kore_module},
        printer::Printer as KorePrinter,
        validity as kore_validity,
        walk::for_each_post_order,
    },
    krun::{InitialTerm, KrunDefinition, ProgramText, with_initial_term},
    names::KoreAttribute,
    native::{
        ExecutionPayload, FileResolver, load_runnable_artifact, unpublish_runnable_artifact,
        write_runnable_artifact,
    },
    outer::{
        LoadOptions, PreparedModuleDeclaration, SourceResolver, SyntaxModule,
        load_for_compilation_timed, load_import_closure_timed, load_with_prepared_base_timed,
        prepared_module_declarations, resolve_syntax_module,
    },
    timings::{PhaseTiming, PhaseTimings, TIMINGS_SCHEMA_VERSION},
};
use k_rust_backend::{
    definition::Admission,
    externalize::{self, External},
    proof::{ProofError, ProofLeafOutcome, ProofOptions, ProofSearchOrder, ProofStatus},
    rewrite::ExecutionMode,
    search::SearchType,
    simplify::DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
    smt::ModelResult,
    stop::{PreludeFailure, StopCause},
    term::Sort as BackendSort,
    transition::DescriptorTranscriptEntry,
};
use serde::{Deserialize, Serialize};
use tracing_subscriber::prelude::*;

mod hook_modules;
mod rpc;
mod trace_aggregate;

use hook_modules::{HookModuleReport, HookModules};

#[cfg(feature = "measure")]
#[global_allocator]
static ALLOCATOR: k_rust_kore::measure::CountingAllocator = k_rust_kore::measure::CountingAllocator;

struct TraceRecorder {
    default: Option<tracing::dispatcher::DefaultGuard>,
    flush: Option<tracing_chrome::FlushGuard>,
    aggregate: Option<trace_aggregate::AggregateOutput>,
}

impl Drop for TraceRecorder {
    fn drop(&mut self) {
        // Stop routing new spans to the writer before asking it to finish the JSON document.
        drop(self.default.take());
        drop(self.flush.take());
        if let Some(aggregate) = self.aggregate.take()
            && let Err(error) = aggregate.write()
        {
            eprintln!("warning: trace aggregate not written: {error}");
        }
    }
}

/// How `--trace` spans are aggregated; `algo-graph join` applies this rule to either output.
const TRACE_AGGREGATION_RULE: &str = "per algorithm id: invocation count, total and self duration; counter deltas summed across invocations";

fn start_trace(
    path: Option<&Path>,
    aggregate: Option<&Path>,
) -> Result<Option<TraceRecorder>, Box<dyn Error>> {
    if path.is_none() && aggregate.is_none() {
        return Ok(None);
    }
    #[cfg(feature = "measure")]
    k_rust_kore::measure::set_output_counting_enabled(true);
    let (chrome, flush) = match path {
        Some(path) => {
            let writer = fs::File::create(path).map_err(|error| {
                io::Error::new(
                    error.kind(),
                    format!("could not create trace file `{}`: {error}", path.display()),
                )
            })?;
            let (layer, flush) = tracing_chrome::ChromeLayerBuilder::new()
                .writer(writer)
                .include_args(true)
                .build();
            (Some(layer), Some(flush))
        }
        None => (None, None),
    };
    let (aggregate_layer, aggregate) = match aggregate {
        Some(path) => {
            let (layer, output) = trace_aggregate::layer(path, TRACE_AGGREGATION_RULE)?;
            (Some(layer), Some(output))
        }
        None => (None, None),
    };
    let subscriber = tracing_subscriber::registry()
        .with(chrome)
        .with(aggregate_layer);
    let default = tracing::subscriber::set_default(subscriber);
    tracing::info!(
        target: "algo_graph",
        aggregation_rule = tracing::field::display(TRACE_AGGREGATION_RULE),
        "trace_metadata"
    );
    Ok(Some(TraceRecorder {
        default: Some(default),
        flush,
        aggregate,
    }))
}

fn main() -> ExitCode {
    #[cfg(feature = "measure")]
    k_rust_kore::measure::set_output_counting_enabled(env::var_os("KRUST_COUNTERS").is_some());
    #[cfg(feature = "measure")]
    k_rust_kore::measure::set_stage_sentences_enabled(env::var_os("KRUST_COUNTERS").is_some());
    // A measurement of the condition memo's share: `KRUST_CONDITION_MEMO=off` turns it off for
    // the run (measure builds only; it changes the work and no output).
    #[cfg(feature = "measure")]
    k_rust_backend::simplify::set_condition_memo_off_for_measurement(
        env::var_os("KRUST_CONDITION_MEMO").is_some_and(|value| value == "off"),
    );
    let outcome = run(Cli::parse());
    #[cfg(feature = "measure")]
    write_counters_if_requested();
    match outcome {
        Ok(exit_code) => exit_code,
        Err(error) => {
            eprintln!("error: {error}");
            // A run whose path the definition contradicts itself on, or over a text that states
            // a sentence of its own krust decides false of every model, answers "no model", and
            // one whose path it may contradict itself on "possibly no model"; one over a text
            // that states a sentence krust does not decide is refused at the text (as are an
            // implication's countermodel, a predicate's model and a claim's counterexample).
            // None is a failure of krust's, and each has its own status.
            if let Some(no_model) = error.downcast_ref::<k_rust::backend::execution::NoModel>() {
                ExitCode::from(no_model.exit())
            } else if let Some(undecided) =
                error.downcast_ref::<k_rust::backend::execution::UndecidedText>()
            {
                // A strict run's stop at the points such a text's count rests on ends as every
                // open-point halt does (`UndecidedText::exit`).
                ExitCode::from(undecided.exit())
            } else {
                ExitCode::from(1)
            }
        }
    }
}

/// Write the main thread's `k_rust_kore::measure` counters to the file named by
/// `KRUST_COUNTERS`, on success and on failure alike. Only `measure` builds read the variable;
/// a write failure is reported on stderr and never changes the exit code. The document is
/// written by hand so the keys keep `Counter::ALL` order, which `serde_json` maps do not.
#[cfg(feature = "measure")]
fn write_counters_if_requested() {
    let Some(path) = env::var_os("KRUST_COUNTERS") else {
        return;
    };
    let mut text = format!(
        "{{\n  \"format\": \"krust-counters\",\n  \"version\": {},\n  \"counters\": {{\n",
        k_rust_kore::measure::COUNTER_SCHEMA_VERSION
    );
    let mut snapshot = k_rust_kore::measure::process_snapshot();
    k_rust_kore::measure::set_allocation_counters(&mut snapshot);
    let mut counters = snapshot.iter().peekable();
    while let Some((name, value)) = counters.next() {
        let separator = if counters.peek().is_some() { "," } else { "" };
        text.push_str(&format!("    \"{name}\": {value}{separator}\n"));
    }
    // The per-stage sentence table (`StageSentences`), one line per kompile stage in the order
    // the stages first ran; empty for a command that runs no kompile stage.
    text.push_str("  },\n  \"stages\": {\n");
    let mut stages = k_rust_kore::measure::stage_sentences()
        .into_iter()
        .peekable();
    while let Some((stage, row)) = stages.next() {
        let fields = k_rust_kore::measure::StageSentences::FIELDS
            .iter()
            .zip(row.values())
            .map(|(field, value)| format!("\"{field}\": {value}"))
            .collect::<Vec<_>>()
            .join(", ");
        let separator = if stages.peek().is_some() { "," } else { "" };
        let stage = serde_json::Value::from(stage);
        text.push_str(&format!("    {stage}: {{{fields}}}{separator}\n"));
    }
    text.push_str("  }\n}\n");
    if let Err(error) = fs::write(&path, text) {
        eprintln!(
            "warning: could not write counters to {}: {error}",
            path.to_string_lossy()
        );
    }
}

fn run(cli: Cli) -> Result<ExitCode, Box<dyn Error>> {
    // `krust fuzz` forwards before anything else: `krust-fuzz` reads the same environment and
    // refuses it with its own status for errors (2), where krust's would be its "no witness"
    // status (1).
    let command = match cli.command {
        Command::Fuzz(options) => return Ok(fuzz(options)),
        command => command,
    };
    k_rust::inner::DiagnosticWork::environment()?;
    match command {
        Command::Kcompile(options) => kcompile(options.into()).map(|()| ExitCode::SUCCESS),
        Command::Kast(options) => if options.compiled_definition.is_some() {
            kast_compiled(options.into())
        } else {
            kast(options.into())
        }
        .map(|()| ExitCode::SUCCESS),
        Command::Krun(options) => {
            with_readings_report("krun", options.report.target(), || krun(options.into()))
        }
        Command::KoreExec(options) => {
            with_readings_report("kore-exec", options.report.target(), || {
                run_kore_measured(
                    "kore-exec",
                    options.timings.clone(),
                    options.trace_aggregate.clone(),
                    move || kore_exec(options),
                )
            })
        }
        Command::KoreSimplify(options) => {
            with_readings_report("kore-simplify", options.report.target(), || {
                run_kore_measured(
                    "kore-simplify",
                    options.timings.clone(),
                    options.trace_aggregate.clone(),
                    move || kore_simplify(options).map(|()| ExitCode::SUCCESS),
                )
            })
        }
        Command::KoreGetModel(options) => kore_get_model(options).map(|()| ExitCode::SUCCESS),
        Command::KoreImplies(options) => {
            with_readings_report("kore-implies", options.report.target(), || {
                run_kore_measured(
                    "kore-implies",
                    options.timings.clone(),
                    options.trace_aggregate.clone(),
                    move || kore_implies(options).map(|()| ExitCode::SUCCESS),
                )
            })
        }
        Command::KoreRpc(options) => run_kore_measured(
            "kore-rpc",
            options.timings.clone(),
            options.trace_aggregate.clone(),
            move || kore_rpc(options).map(|()| ExitCode::SUCCESS),
        ),
        Command::KoreMatchDisjunction(options) => {
            kore_match_disjunction_command(options).map(|()| ExitCode::SUCCESS)
        }
        Command::Kprove(options) => with_readings_report("kprove", options.report.target(), || {
            kprove(options.into()).map(|()| ExitCode::SUCCESS)
        }),
        Command::CheckHookLaws(options) => {
            check_hook_laws(options.into()).map(|()| ExitCode::SUCCESS)
        }
        Command::CheckReadings(options) => check_readings(options),
        Command::Fuzz(options) => Ok(fuzz(options)),
    }
}

/// `krust fuzz ARGS`: run the `krust-fuzz` executable with `ARGS`, as `cargo` runs `cargo-NAME`.
///
/// The fuzz engine is the `k-rust-fuzz` package, which depends on this one, so `krust` cannot
/// link it. The executable is looked up beside krust first and then on `PATH`, skipping files
/// that are not executable, as a shell does. It receives the arguments after `fuzz` exactly as
/// given, a leading `--` included, and this build's identity in
/// [`k_rust::native::FUZZ_PARENT_BUILD_ENV`]; it refuses to run when it was built from other
/// k-rust sources, so a stale `krust-fuzz` on `PATH` cannot answer for this krust. On Unix krust
/// replaces itself with it, so its exit status and signals are krust's.
///
/// When no executable is found or it cannot be started, krust exits with status 2, which
/// `krust-fuzz` uses for errors; its status 1 means that no witness was found.
fn fuzz(options: FuzzArgs) -> ExitCode {
    const FUZZ_ERROR: u8 = 2;
    let name = format!("krust-fuzz{}", env::consts::EXE_SUFFIX);
    let beside = env::current_exe()
        .ok()
        .and_then(|krust| krust.parent().map(|directory| directory.join(&name)));
    let on_path: Vec<PathBuf> = env::var_os("PATH")
        .map(|path| {
            env::split_paths(&path)
                .map(|directory| directory.join(&name))
                .collect()
        })
        .unwrap_or_default();
    let Some(executable) = beside
        .into_iter()
        .chain(on_path)
        .find(|path| is_executable(path))
    else {
        eprintln!(
            "error: `krust fuzz` runs the `{name}` executable, which is neither beside krust nor \
             on PATH; install it from the release krust came from (k-rust-fuzz-installer.sh), \
             or build it with `cargo build -p k-rust-fuzz --features cli,z3-gh-release --bin \
             krust-fuzz`"
        );
        return ExitCode::from(FUZZ_ERROR);
    };
    // clap drops a leading `--` from the trailing arguments; the raw arguments keep it.
    let mut raw = env::args_os();
    let arguments: Vec<std::ffi::OsString> = match (raw.next(), raw.next()) {
        (Some(_), Some(subcommand)) if subcommand == "fuzz" => raw.collect(),
        _ => options.args,
    };
    let mut command = std::process::Command::new(&executable);
    command.args(&arguments).env(
        k_rust::native::FUZZ_PARENT_BUILD_ENV,
        k_rust::build_identity(),
    );
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        let error = command.exec();
        eprintln!("error: could not run `{}`: {error}", executable.display());
        ExitCode::from(FUZZ_ERROR)
    }
    #[cfg(not(unix))]
    {
        match command.status() {
            Ok(status) => ExitCode::from(
                status
                    .code()
                    .and_then(|code| u8::try_from(code).ok())
                    .unwrap_or(FUZZ_ERROR),
            ),
            Err(error) => {
                eprintln!("error: could not run `{}`: {error}", executable.display());
                ExitCode::from(FUZZ_ERROR)
            }
        }
    }
}

/// Whether `path` is a file this process may execute (on Unix: some execute bit is set).
fn is_executable(path: &Path) -> bool {
    let Ok(metadata) = fs::metadata(path) else {
        return false;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        metadata.is_file() && metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        metadata.is_file()
    }
}

fn run_kore_measured<T>(
    name: &'static str,
    timings: Option<PathBuf>,
    trace_aggregate: Option<PathBuf>,
    work: impl FnOnce() -> Result<T, Box<dyn Error>>,
) -> Result<T, Box<dyn Error>> {
    let _trace = start_trace(None, trace_aggregate.as_deref())?;
    let started = Instant::now();
    let result = work();
    if let Some(path) = timings {
        let timing = serde_json::json!({
            "version": TIMINGS_SCHEMA_VERSION,
            "total_wall_seconds": started.elapsed().as_secs_f64(),
            "phases": [{"name": name, "seconds": started.elapsed().as_secs_f64(), "depth": 0}],
        });
        fs::write(path, k_rust_kore::json_tree::to_string_pretty(&timing)?)?;
    }
    result
}

#[derive(Debug, Parser)]
#[command(
    name = "krust",
    version,
    about = "Rust frontend for the K Framework",
    arg_required_else_help = true
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Compile a K definition to backend-facing KORE files.
    ///
    /// With KRUST_TYPE_INFERENCE_MODE=list in the environment, loading parses every rule-like
    /// sentence and, if any needs Z3 sort inference, fails listing each one: its location and
    /// label, every ambiguous node the portable inference leaves undecided, the result sort of
    /// each alternative, and the alternative Z3 picks (unknown in a build without Z3 inference).
    Kcompile(KcompileArgs),
    /// Parse a program using a K definition and print its KAST.
    Kast(KastArgs),
    /// Compile and execute a program with the in-process Rust backend.
    Krun(KrunArgs),
    /// Execute an already compiled KORE definition with the in-process Rust backend.
    KoreExec(KoreExecArgs),
    /// Simplify an arbitrary KORE pattern with the in-process Rust backend.
    KoreSimplify(KoreSimplifyArgs),
    /// Obtain a satisfying model for the predicate portion of a KORE pattern.
    KoreGetModel(KoreGetModelArgs),
    /// Check implication between two constrained KORE patterns.
    KoreImplies(KoreImpliesArgs),
    /// Serve the in-process backend over KORE's raw-socket JSON-RPC protocol.
    KoreRpc(KoreRpcArgs),
    /// Match a constrained KORE pattern against a disjunction of configurations.
    KoreMatchDisjunction(KoreMatchDisjunctionArgs),
    /// Compile and prove modal reachability claims with the in-process Rust backend.
    ///
    /// Exit status: 0 when every claim is proved. 3 ("no model") when the text has no model, by
    /// a sentence of its own decided false of every model or by the theory's no model resting on
    /// a reading the run takes (listed in the readings report): every claim holds vacuously
    /// there, so the run answers it before any proof, printing `error: no model: ...` and no
    /// claim line. 6 when a disproof is refused at a sentence of the text that krust does not
    /// decide. 1 otherwise: a claim disproved or not proved, a strict run's stop, or an error. A
    /// `--load-only` run proves no claim and answers no model of the text.
    Kprove(KproveArgs),
    /// Sample the equations a definition states about its provided hooks against the providers
    /// that serve them, and report each instance that refutes one.
    CheckHookLaws(CheckHookLawsArgs),
    /// Check a conformance run's readings.tsv: every reading names a registry row and one of
    /// that row's readings (exits 1 naming each line that does not).
    #[command(hide = true)]
    CheckReadings(CheckReadingsArgs),
    /// Craft input values that make a program reach a target, with the `krust-fuzz` executable
    /// installed beside krust (`krust fuzz --help` shows its options).
    #[command(disable_help_flag = true)]
    Fuzz(FuzzArgs),
}

#[derive(Debug, Args)]
struct CheckReadingsArgs {
    /// The `readings.tsv` a conformance run wrote (`<log>\t<parameter>\t<reading>` lines).
    #[arg(value_name = "READINGS_TSV")]
    readings: PathBuf,
}

/// `krust check-readings READINGS_TSV`: the problems of a conformance run's readings
/// (`k_rust_backend::registry_rows::readings_tsv_problems`), one per line on standard error, and
/// status 1 when there is one.
fn check_readings(options: CheckReadingsArgs) -> Result<ExitCode, Box<dyn Error>> {
    let text = fs::read_to_string(&options.readings)
        .map_err(|error| format!("{}: {error}", options.readings.display()))?;
    let problems = k_rust_backend::registry_rows::readings_tsv_problems(&text);
    for problem in &problems {
        eprintln!("{}: {problem}", options.readings.display());
    }
    Ok(if problems.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

#[derive(Debug, Args)]
struct FuzzArgs {
    /// The arguments `krust-fuzz` receives, unchanged.
    #[arg(
        trailing_var_arg = true,
        allow_hyphen_values = true,
        value_name = "ARGS"
    )]
    args: Vec<std::ffi::OsString>,
}

#[derive(Clone, Debug, Args)]
struct SourceArgs {
    /// Add a directory to the definition source search path.
    #[arg(short = 'I', long = "include", value_name = "DIR")]
    includes: Vec<PathBuf>,

    /// Select Markdown code blocks using this expression.
    #[arg(long = "md-selector", default_value = "k", value_name = "EXPR")]
    markdown_selector: String,

    /// Resolve K builtin sources from this directory instead of the embedded copies.
    #[arg(long, value_name = "DIR")]
    builtin_directory: Option<PathBuf>,

    /// Do not load the standard K prelude implicitly.
    #[arg(long)]
    no_prelude: bool,
}

#[derive(Clone, Copy, Debug, Args)]
struct WarningArgs {
    /// Warning level: all, normal, or none.
    #[arg(
        short = 'w',
        long = "warnings",
        value_enum,
        default_value_t,
        value_name = "LEVEL"
    )]
    warnings: WarningLevelArg,

    /// Treat every reported warning as an error.
    #[arg(long = "warnings-to-errors")]
    warnings_to_errors: bool,
}

#[derive(Debug, Args)]
struct KcompileArgs {
    /// K definition file to compile.
    #[arg(value_name = "DEFINITION")]
    definition: PathBuf,

    /// Main module of the definition.
    #[arg(short = 'm', long = "main-module", value_name = "MODULE")]
    module: String,

    /// Backend for which KORE should be generated.
    #[arg(long, value_enum, default_value_t)]
    backend: CompilationBackendArg,

    /// Module whose grammar parses programs (defaults to MAIN-MODULE-SYNTAX when present).
    #[arg(long, value_name = "MODULE")]
    syntax_module: Option<String>,

    /// Generate an executable deterministic Bison parser for the $PGM configuration variable.
    #[arg(long)]
    gen_bison_parser: bool,

    /// Generate an executable GLR Bison parser for the $PGM configuration variable.
    #[arg(long)]
    gen_glr_bison_parser: bool,

    /// Maximum size of the generated Bison parser stack.
    #[arg(long, default_value_t = 10_000, value_name = "SIZE")]
    bison_stack_max_depth: u64,

    /// Generate the requested Bison parser as a shared library instead of an executable.
    #[arg(long)]
    bison_parser_library: bool,

    /// Plugin hook namespaces (for example `KRYPTO`) emitted as hooked symbols. K's form is one
    /// whitespace-separated list; commas and repeated flags are accepted too. Defaults to the
    /// namespaces the Rust backend implements, or to none for other backends.
    #[arg(
        long,
        value_name = "NAMESPACES",
        action = clap::ArgAction::Append
    )]
    hook_namespaces: Option<Vec<String>>,

    /// Load this hook module (a WebAssembly module of the hook-module ABI) and admit the
    /// namespaces it serves as hooked symbols, besides the default ones or those
    /// `--hook-namespaces` names. A module the loader refuses fails the compilation. May be
    /// repeated; requires `--backend rust`.
    #[arg(long = "hook-module", value_name = "PATH")]
    hook_modules: Vec<PathBuf>,

    /// Directory in which generated KORE files are written.
    #[arg(short = 'o', long, default_value = ".", value_name = "DIR")]
    output_directory: PathBuf,

    /// Also write the parsed outer definition as KAST JSON v4.
    #[arg(long)]
    emit_json: bool,

    /// Emit bare claims as all-path reachability claims consumable by `kprove`.
    #[arg(long)]
    for_proving: bool,

    /// Semantics module whose configuration parses proof claims (defaults to MAIN-MODULE).
    #[arg(long, requires = "for_proving", value_name = "MODULE")]
    definition_module: Option<String>,

    /// Compile this specification against a prepared semantics directory.
    #[arg(long, requires = "for_proving", value_name = "PATH")]
    compiled_definition: Option<PathBuf>,

    /// Write phase timings in seconds as JSON (excludes process startup and teardown). A run
    /// that fails from compilation on still writes the file, with the phases that ran; the exit
    /// status says whether the run succeeded.
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,

    /// Write algorithm and phase spans as Chrome trace-event JSON.
    #[arg(long, value_name = "FILE")]
    trace: Option<PathBuf>,

    /// Write only the per-algorithm and per-phase aggregate of the spans `--trace` would write,
    /// as JSON that `algo-graph join --trace` reads in place of the trace.
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,

    #[command(flatten)]
    warnings: WarningArgs,

    #[command(flatten)]
    source: SourceArgs,
}

#[derive(Debug, Args)]
struct KastArgs {
    /// K definition file whose grammar should parse the program. Only MODULE, the modules
    /// `kcompile` keeps for any main module, and their imports are loaded past the module
    /// structure, so an error in another module is not reported. With `--definition`, the one
    /// positional argument is the program file.
    #[arg(
        value_name = "DEFINITION",
        required_unless_present = "compiled_definition"
    )]
    definition: Option<PathBuf>,

    /// Module whose grammar should parse the program.
    #[arg(
        short = 'm',
        long,
        value_name = "MODULE",
        required_unless_present = "compiled_definition",
        conflicts_with = "compiled_definition"
    )]
    module: Option<String>,

    /// Runnable directory produced by `krust kcompile`, read in place of a source DEFINITION and
    /// MODULE: a program is parsed with its syntax module, and `--output kore` prints the KORE
    /// `krun --definition DIR` reads the input as.
    #[arg(
        long = "definition",
        value_name = "DIR",
        conflicts_with_all = ["gen_parser", "gen_glr_parser", "batch_case", "batch_reject_case"]
    )]
    compiled_definition: Option<PathBuf>,

    /// What the input is: a `program`, parsed at `--sort` as `krun` parses `$PGM`, or a
    /// `pattern`, a configuration pattern in rule syntax as `krun --pattern` reads it, which
    /// requires `--definition` and `--output kore`.
    #[arg(long, value_enum, default_value_t)]
    input: KastInputArg,

    /// Backend whose module view parses the program (the same default as `kcompile`, so the
    /// grammar always matches the compiled artifact).
    #[arg(long, value_enum, default_value_t)]
    backend: CompilationBackendArg,

    /// Start sort for the program parser.
    #[arg(
        short = 's',
        long,
        value_name = "SORT",
        required_unless_present_any = ["batch_case", "batch_reject_case", "compiled_definition"],
        conflicts_with_all = ["batch_case", "batch_reject_case"]
    )]
    sort: Option<String>,

    /// Parse one named case in a shared frontend session; may be repeated.
    #[arg(
        long,
        num_args = 3,
        value_names = ["NAME", "SORT", "PROGRAM"],
        action = clap::ArgAction::Append,
        allow_hyphen_values = true,
        conflicts_with_all = ["expression", "program_file"]
    )]
    batch_case: Vec<String>,

    /// Require one named case to be rejected in the shared frontend session; may be repeated.
    #[arg(
        long,
        num_args = 3,
        value_names = ["NAME", "SORT", "PROGRAM"],
        action = clap::ArgAction::Append,
        allow_hyphen_values = true,
        conflicts_with_all = ["expression", "program_file"]
    )]
    batch_reject_case: Vec<String>,

    /// Parse this program text instead of reading a file or standard input.
    #[arg(
        short = 'e',
        long,
        conflicts_with = "program_file",
        allow_hyphen_values = true,
        value_name = "PROGRAM"
    )]
    expression: Option<String>,

    /// Generate a standalone deterministic Bison parser at PROGRAM_FILE.
    #[arg(
        long,
        conflicts_with_all = ["gen_glr_parser", "expression", "batch_case", "batch_reject_case", "output"]
    )]
    gen_parser: bool,

    /// Generate a standalone GLR Bison parser at PROGRAM_FILE.
    #[arg(
        long,
        conflicts_with_all = ["gen_parser", "expression", "batch_case", "batch_reject_case", "output"]
    )]
    gen_glr_parser: bool,

    /// Maximum size of the generated Bison parser stack.
    #[arg(long, default_value_t = 10_000, value_name = "SIZE")]
    bison_stack_max_depth: u64,

    /// Program file to parse, or `-` for standard input.
    #[arg(
        value_name = "PROGRAM_FILE",
        conflicts_with_all = ["batch_case", "batch_reject_case"]
    )]
    program_file: Option<PathBuf>,

    /// KAST output format.
    #[arg(short = 'o', long, value_enum, default_value_t)]
    output: OutputFormat,

    #[command(flatten)]
    warnings: WarningArgs,

    #[command(flatten)]
    source: SourceArgs,
}

#[derive(Debug, Args)]
#[command(group(
    ArgGroup::new("search_mode")
        .args([
            "search_final",
            "search_all",
            "search_one_step",
            "search_one_or_more_steps",
        ])
        .multiple(false)
))]
struct SearchArgs {
    /// Return only irreducible reachable configurations.
    #[arg(long, group = "search_mode")]
    search_final: bool,

    /// Return every reachable configuration, including the initial one.
    #[arg(long, group = "search_mode")]
    search_all: bool,

    /// Return configurations reached in exactly one rewrite step.
    #[arg(long, group = "search_mode")]
    search_one_step: bool,

    /// Return configurations reached in one or more rewrite steps.
    #[arg(long, group = "search_mode")]
    search_one_or_more_steps: bool,

    /// Match search results against this text, JSON v1, or binary KORE pattern file.
    #[arg(long, requires = "search_mode", value_name = "KORE_FILE")]
    search_pattern: Option<PathBuf>,

    /// Stop after finding this many distinct search solutions.
    #[arg(long, requires = "search_mode", value_name = "COUNT")]
    search_bound: Option<usize>,
}

/// How a run, search, proof or simplification (`kore-simplify`) reads the parameters of KCore's
/// registry (`k_rust_backend::open_point`).
#[derive(Debug, Args)]
struct ReadingArgs {
    /// Take no default reading of a parameter of KCore's registry: the run (or simplification)
    /// stops at a step depending on one, taking no reading of it, instead. Without it, a step takes
    /// the parameter's default (or its policy's pick), a decided reading, which is the semantics'
    /// answer there and warns of nothing; `--report-readings` lists the readings taken. The
    /// conformance gates and reference differentials run in default mode and compare its
    /// answers; they pass it only to check that a program halts at a parameter its
    /// decided-readings table lists.
    /// Without the flag, the environment variable `KRUST_READING_MODE` (`strict` or `default`)
    /// chooses; the flag takes precedence.
    #[arg(long = "strict-readings")]
    strict_readings: bool,
}

/// The environment variable that chooses the reading mode when `--strict-readings` is not given:
/// `strict` or `default`. A gate whose driver may not change (the conformance driver) sets it for
/// every krust it spawns.
const READING_MODE_VARIABLE: &str = "KRUST_READING_MODE";

/// The reading mode `KRUST_READING_MODE` names: `None` when it is unset or empty, an error naming
/// the value when it is neither `strict` nor `default`.
fn reading_mode_from_environment(
    value: Option<std::ffi::OsString>,
) -> Result<Option<k_rust_backend::open_point::ReadingMode>, String> {
    match value.as_ref().map(|value| value.to_str()) {
        None => Ok(None),
        Some(Some("")) => Ok(None),
        Some(Some("strict")) => Ok(Some(k_rust_backend::open_point::ReadingMode::Strict)),
        Some(Some("default")) => Ok(Some(k_rust_backend::open_point::ReadingMode::Default)),
        Some(_) => Err(format!(
            "{READING_MODE_VARIABLE} is {value:?}: it must be `strict` or `default`"
        )),
    }
}

impl ReadingArgs {
    fn mode(&self) -> k_rust_backend::open_point::ReadingMode {
        if self.strict_readings {
            return k_rust_backend::open_point::ReadingMode::Strict;
        }
        match reading_mode_from_environment(std::env::var_os(READING_MODE_VARIABLE)) {
            Ok(mode) => mode.unwrap_or(k_rust_backend::open_point::ReadingMode::Default),
            Err(message) => {
                eprintln!("error: {message}");
                std::process::exit(2);
            }
        }
    }
}

/// Where a run, search, proof or simplification reports the readings of KCore's parameters it
/// took (`k_rust::backend::readings`).
#[derive(Debug, Args)]
struct ReportReadingsArgs {
    /// Write the readings of KCore's open parameters the command took, decided or not, to FILE:
    /// a JSON array of `{"parameter": P, "reading": R, "entry": "kk:<dir>"}`, one per distinct
    /// reading, sorted, `[]` when none; a row of krust's own pick at a row whose choice gives
    /// `rest` also carries `"pick": true`. It is written on failure too. When FILE is an existing
    /// directory, the command writes a file of its own in it, `<command>-<process id>.json`.
    /// Without the flag, the environment variable `KRUST_REPORT_READINGS` names the file; the
    /// flag takes precedence.
    #[arg(long = "report-readings", value_name = "FILE")]
    report_readings: Option<PathBuf>,
}

impl ReportReadingsArgs {
    fn target(&self) -> Option<PathBuf> {
        k_rust::backend::readings::report_target(self.report_readings.clone())
    }
}

/// Run `command`, the subcommand `name`, and then write the readings it took to `target` when
/// one is asked for, whether it succeeded or failed. A report that cannot be written fails a
/// command that succeeded; a failed command keeps its own error, and the report's is a warning.
fn with_readings_report(
    name: &str,
    target: Option<PathBuf>,
    command: impl FnOnce() -> Result<ExitCode, Box<dyn Error>>,
) -> Result<ExitCode, Box<dyn Error>> {
    let outcome = command();
    let Some(target) = target else {
        return outcome;
    };
    let readings =
        k_rust::backend::readings::reported(outcome.as_ref().err().map(|failure| &**failure));
    match (
        k_rust::backend::readings::write_report(&target, name, &readings),
        outcome,
    ) {
        (Ok(_), outcome) => outcome,
        (Err(error), Ok(_)) => Err(format!(
            "could not write the readings report {}: {error}",
            target.display()
        )
        .into()),
        (Err(error), Err(failure)) => {
            eprintln!(
                "warning: could not write the readings report {}: {error}",
                target.display()
            );
            Err(failure)
        }
    }
}

#[derive(Debug, Args)]
struct ExecutionTimeoutArgs {
    /// Cancel a semantic rewrite step after this many milliseconds.
    #[arg(long = "step-timeout", value_name = "MILLISECONDS")]
    step_timeout: Option<NonZeroUsize>,

    /// Dynamically limit each step to twice the moving average of prior steps.
    #[arg(long = "moving-average-step-timeout")]
    moving_average: bool,
}

impl ExecutionTimeoutArgs {
    fn timeout(&self) -> Option<Duration> {
        self.step_timeout
            .map(|milliseconds| Duration::from_millis(milliseconds.get() as u64))
    }
}

/// How each Z3 query is bounded. By default its first attempt has 370,000 Z3 resource units,
/// so whether a query is decided depends neither on the machine's speed nor on its load.
#[derive(Clone, Copy, Debug, Args)]
struct SmtArgs {
    /// Bound each Z3 query's first attempt by this many Z3 resource units instead of the
    /// default 370,000, doubled on each retry, with no clock.
    #[arg(
        long = "smt-resource-limit",
        value_name = "UNITS",
        conflicts_with = "timeout"
    )]
    resource_limit: Option<NonZeroU32>,

    /// Bound each Z3 query by the clock instead: this many milliseconds for the first attempt,
    /// and 100,000 Z3 resource units per millisecond as a backstop (at most 2^32 - 1, reached at
    /// about 43 seconds). Whether a query is decided then depends on the machine's speed and
    /// load.
    #[arg(long = "smt-timeout", value_name = "MILLISECONDS")]
    timeout: Option<NonZeroU32>,

    /// Retry an unknown Z3 result this many times, doubling the attempt's bound each time.
    #[arg(long = "smt-retry-limit", default_value_t = 3, value_name = "COUNT")]
    retry_limit: u32,
}

impl SmtArgs {
    #[expect(
        clippy::disallowed_methods,
        reason = "krust's `--smt-timeout` asks for the clock"
    )]
    fn options(self) -> BackendOptions {
        let smt_budget =
            SmtBudget::requested(self.timeout.map(NonZeroU32::get), self.resource_limit)
                .expect("clap refuses --smt-timeout with --smt-resource-limit");
        BackendOptions {
            smt_budget,
            smt_retry_limit: self.retry_limit,
        }
    }
}

#[derive(Debug, Args)]
struct KrunArgs {
    /// Runnable directory produced by `krust kcompile`.
    #[arg(long = "definition", value_name = "DIR")]
    compiled_definition: Option<PathBuf>,

    /// Main module of the definition.
    #[arg(short = 'm', long = "main-module", value_name = "MODULE")]
    module: Option<String>,

    /// Module whose grammar should parse the program (defaults to the main module).
    #[arg(long, value_name = "MODULE")]
    syntax_module: Option<String>,

    /// Start sort for the program parser.
    #[arg(short = 's', long, value_name = "SORT")]
    sort: String,

    /// Execute this program text instead of reading a file or standard input.
    #[arg(short = 'e', long, allow_hyphen_values = true, value_name = "PROGRAM")]
    expression: Option<String>,

    /// Source definition followed by an optional program file. With `--definition`, this is only
    /// the optional program file. Of a source definition, only the main module, the syntax
    /// module, the modules `kcompile` keeps for any main module, and their imports are loaded past
    /// the module structure, so an error in another module is not reported.
    #[arg(value_names = ["SOURCE_DEFINITION", "PROGRAM_FILE"], num_args = 0..=2)]
    inputs: Vec<PathBuf>,

    /// Set a configuration variable (for example `-c ENV=.Map`). May be repeated.
    #[arg(short = 'c', long = "config-var", value_name = "NAME=VALUE")]
    config_vars: Vec<String>,

    /// Set a configuration variable to the contents of a file (for example
    /// `--config-file INIT=init.txt`), for a value too long for one command-line argument. The
    /// file's whole contents are the value: its bytes, which must be UTF-8, with nothing trimmed
    /// or added. The value is parsed as a `-c NAME=VALUE` value is. May be repeated; a name set
    /// more than once, by this flag or by `-c`, is an error.
    #[arg(long = "config-file", value_name = "NAME=PATH", value_parser = parse_config_file)]
    config_files: Vec<ConfigFile>,

    /// Match results against this K surface rule-content pattern.
    #[arg(
        long = "pattern",
        value_name = "K_TEXT",
        conflicts_with = "search_pattern",
        allow_hyphen_values = true
    )]
    surface_pattern: Option<String>,

    /// Enable real input/output for stream cells. `off` buffers standard input to end of file
    /// into `$STDIN`, with its trailing newlines replaced by exactly one, which ends its last line.
    /// Defaults to `on` for execution and `off` for search.
    #[arg(long, value_enum, value_name = "on|off")]
    io: Option<IoArg>,

    /// Select KORE result rendering (`kore`, the default), emit the one terminal buffered stdout
    /// stream (`captured`), or suppress result rendering (`none`). Captured output uses `--io off`
    /// semantics. Live `--io on` console output requires `none` when it writes stdout.
    #[arg(long, value_enum, default_value_t = KrunOutputArg::Kore)]
    output: KrunOutputArg,

    /// Maximum number of semantic rewrite steps per execution branch.
    #[arg(long, value_name = "STEPS")]
    depth: Option<u64>,

    /// Maximum simplifier iterations per rewrite step.
    #[arg(long, value_name = "ITERATIONS")]
    max_simplification_iterations: Option<usize>,

    /// Maximum number of live execution or search branches.
    #[arg(long = "breadth", value_name = "BRANCHES")]
    breadth_limit: Option<usize>,

    /// Stop and return the current configuration when execution first branches.
    #[arg(long)]
    execute_to_branch: bool,

    /// Stop before applying a rule with this label or unique ID. May be repeated.
    #[arg(long = "cut-point-rule", value_name = "LABEL_OR_ID")]
    cut_point_rules: Vec<String>,

    /// Stop after applying a rule with this label or unique ID. May be repeated.
    #[arg(long = "terminal-rule", value_name = "LABEL_OR_ID")]
    terminal_rules: Vec<String>,

    /// Follow one successor per step (`any`, the default: the first rule, by priority then
    /// definition order, that gives the configuration a defined result, where a rule whose result
    /// is undefined still blocks the lower priorities; the choice among equal-priority rules is
    /// unspecified) or explore every applicable rule (`all`, kore-exec's default).
    #[arg(long, value_enum, default_value_t = ExecutionStrategyArg::Any)]
    strategy: ExecutionStrategyArg,

    /// Serve the hooks of this hook module (a WebAssembly module of the hook-module ABI) beside
    /// the default ones. A source definition is compiled with its namespaces admitted; a
    /// `--definition` directory must have been compiled with them (`kcompile --hook-module`).
    /// `--timings` names each module by its digest. A module the loader refuses fails the run.
    /// May be repeated.
    #[arg(long = "hook-module", value_name = "PATH")]
    hook_modules: Vec<PathBuf>,

    #[command(flatten)]
    search: SearchArgs,

    #[command(flatten)]
    timeout: ExecutionTimeoutArgs,

    #[command(flatten)]
    readings: ReadingArgs,

    /// Grant the run a named reading of a parameter of KCore's registry, a reading id
    /// `kk:<entry>#<reading>` (`kk:<entry>/<point>#<reading>` at an entry of several points),
    /// the vocabulary of krust-direct's named readings: e.g.
    /// `--reading kk:t439-kompiled-start#initializer-value`, start-counter's
    /// `initializer-value`. Repeatable, one reading per parameter. At a point it names, the run,
    /// its search and its `--pattern` match take that reading in either mode, so a
    /// `--strict-readings` run takes it there and goes on, stopping only at a point no grant
    /// names; every result records the granted readings (`--report-readings`). An id that names
    /// no registry row, or no reading of its row, two readings of one row, a reading krust has
    /// no code path for, or one the definition's load contradicts is refused before the run,
    /// naming the problem.
    #[arg(long = "reading", value_name = "READING_ID")]
    granted_readings: Vec<String>,

    #[command(flatten)]
    report: ReportReadingsArgs,

    #[command(flatten)]
    smt: SmtArgs,

    /// Write phase timings in seconds as JSON (excludes process startup and teardown). A run
    /// whose compilation fails still writes the file, with the load and compile phases that ran
    /// and every execution field zero; the exit status says whether the run succeeded.
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,

    /// Write algorithm and phase spans as Chrome trace-event JSON.
    #[arg(long, value_name = "FILE")]
    trace: Option<PathBuf>,

    /// Write only the per-algorithm and per-phase aggregate of the spans `--trace` would write,
    /// as JSON that `algo-graph join --trace` reads in place of the trace.
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,

    #[command(flatten)]
    warnings: WarningArgs,

    #[command(flatten)]
    source: SourceArgs,
}

#[derive(Debug, Args)]
struct KoreExecArgs {
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,
    /// Compiled textual KORE definition.
    #[arg(value_name = "DEFINITION_KORE")]
    definition: PathBuf,

    /// Module to verify and execute.
    #[arg(short = 'm', long, value_name = "MODULE")]
    module: String,

    /// Rule-only textual KORE module to add before execution. May be repeated.
    #[arg(long = "add-module", value_name = "MODULE_KORE")]
    added_modules: Vec<PathBuf>,

    /// Initial constrained text, JSON v1, or binary KORE pattern.
    #[arg(short = 'p', long, value_name = "PATTERN_KORE")]
    pattern: PathBuf,

    /// Maximum number of semantic rewrite steps per execution branch.
    #[arg(long, value_name = "STEPS")]
    depth: Option<u64>,

    /// Maximum simplifier iterations per rewrite step.
    #[arg(long, value_name = "ITERATIONS")]
    max_simplification_iterations: Option<usize>,

    /// Write the resulting KORE pattern to this file instead of standard output.
    #[arg(short, long, value_name = "OUTPUT_KORE")]
    output: Option<PathBuf>,

    /// Write the depth-bounded execution leaves as a KORE disjunction for differential tests.
    #[arg(long, value_name = "OUTPUT_KORE")]
    stop_leaves: Option<PathBuf>,

    /// Maximum number of live execution or search branches.
    #[arg(long = "breadth", value_name = "BRANCHES")]
    breadth_limit: Option<usize>,

    /// Stop and return the current configuration when execution first branches.
    #[arg(long)]
    execute_to_branch: bool,

    /// Stop before applying a rule with this label or unique ID. May be repeated.
    #[arg(long = "cut-point-rule", value_name = "LABEL_OR_ID")]
    cut_point_rules: Vec<String>,

    /// Stop after applying a rule with this label or unique ID. May be repeated.
    #[arg(long = "terminal-rule", value_name = "LABEL_OR_ID")]
    terminal_rules: Vec<String>,

    /// Choose all rewrites or ordered first-applicable rewriting.
    #[arg(long, value_enum, default_value_t = ExecutionStrategyArg::All)]
    strategy: ExecutionStrategyArg,

    #[command(flatten)]
    search: SearchArgs,

    #[command(flatten)]
    timeout: ExecutionTimeoutArgs,

    #[command(flatten)]
    readings: ReadingArgs,

    /// The readings of KCore's registry the initial pattern's own content rests on: a JSON file
    /// holding an array of `{"parameter": NAME, "reading": NAME}` as the registry names them,
    /// the shape of the `readings` a configure step returns beside its pattern (the napi
    /// binding's `kompiledStart`, `k_rust::kompile::program_start`). A pattern krust configured
    /// is that term only under those readings, so it is executed with them; absent, the pattern
    /// is as written and rests on no reading. The run takes each at its start: a default-mode
    /// run records it on every path, a `--strict-readings` run stops at the start, at
    /// `open(<parameter>)`, unless `--reading` grants it. A pair that names no reading of a
    /// registry parameter is refused before the run, naming it.
    #[arg(long, value_name = "JSON_FILE")]
    start_readings: Option<PathBuf>,

    /// Grant the run a named reading of a parameter of KCore's registry, a reading id
    /// `kk:<entry>#<reading>` (`kk:<entry>/<point>#<reading>` at an entry of several points),
    /// as `krun --reading` takes it: at a point it names, the run takes that reading in either
    /// mode, so a `--strict-readings` run takes it there and goes on, and every result records
    /// it. Repeatable, one reading per parameter. An id that names no reading krust can take,
    /// or one the definition's load contradicts, is refused before the run, naming it.
    #[arg(long = "reading", value_name = "READING_ID")]
    granted_readings: Vec<String>,

    #[command(flatten)]
    report: ReportReadingsArgs,

    #[command(flatten)]
    smt: SmtArgs,
}

#[derive(Debug, Args)]
struct KoreSimplifyArgs {
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,
    /// Compiled textual KORE definition.
    #[arg(value_name = "DEFINITION_KORE")]
    definition: PathBuf,

    /// Module to verify and use for simplification.
    #[arg(short = 'm', long, value_name = "MODULE")]
    module: String,

    /// Text, JSON v1, or binary KORE pattern to simplify.
    #[arg(short = 'p', long, value_name = "PATTERN_KORE")]
    pattern: PathBuf,

    /// Write the simplified KORE pattern to this file instead of standard output.
    #[arg(short, long, value_name = "OUTPUT_KORE")]
    output: Option<PathBuf>,

    #[command(flatten)]
    readings: ReadingArgs,

    #[command(flatten)]
    report: ReportReadingsArgs,

    #[command(flatten)]
    smt: SmtArgs,
}

#[derive(Debug, Args)]
struct KoreGetModelArgs {
    /// Compiled textual KORE definition.
    #[arg(value_name = "DEFINITION_KORE")]
    definition: PathBuf,

    /// Module to verify and use for model extraction.
    #[arg(short = 'm', long, value_name = "MODULE")]
    module: String,

    /// Text, JSON v1, or binary KORE pattern whose predicate should be solved.
    #[arg(short = 'p', long, value_name = "PATTERN_KORE")]
    pattern: PathBuf,

    /// Write the JSON result to this file instead of standard output.
    #[arg(short, long, value_name = "OUTPUT_JSON")]
    output: Option<PathBuf>,

    #[command(flatten)]
    smt: SmtArgs,
}

#[derive(Debug, Args)]
struct KoreImpliesArgs {
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,
    /// Compiled textual KORE definition.
    #[arg(value_name = "DEFINITION_KORE")]
    definition: PathBuf,

    /// Module to verify and use for implication.
    #[arg(short = 'm', long, value_name = "MODULE")]
    module: String,

    /// Antecedent text, JSON v1, or binary KORE pattern.
    #[arg(long, value_name = "PATTERN_KORE")]
    antecedent: PathBuf,

    /// Consequent text, JSON v1, or binary KORE pattern.
    #[arg(long, value_name = "PATTERN_KORE")]
    consequent: PathBuf,

    /// Write the JSON result to this file instead of standard output.
    #[arg(short, long, value_name = "OUTPUT_JSON")]
    output: Option<PathBuf>,

    #[command(flatten)]
    readings: ReadingArgs,

    #[command(flatten)]
    report: ReportReadingsArgs,

    #[command(flatten)]
    smt: SmtArgs,
}

#[derive(Debug, Args)]
struct KoreRpcArgs {
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,
    /// Compiled textual KORE definition.
    #[arg(value_name = "DEFINITION_KORE")]
    definition: PathBuf,

    /// Default module used by requests that do not select one.
    #[arg(short = 'm', long, value_name = "MODULE")]
    module: String,

    /// TCP port on which the raw JSON-RPC server listens. Use 0 for an ephemeral port.
    #[arg(long = "server-port", value_name = "PORT")]
    port: u16,

    /// Interface on which the server listens.
    #[arg(long, default_value = "127.0.0.1", value_name = "ADDRESS")]
    host: String,

    /// The floor of every `execute` request's reading mode: with `--strict-readings` every
    /// request is answered strictly, whatever its `reading-mode` names.
    #[command(flatten)]
    readings: ReadingArgs,

    #[command(flatten)]
    smt: SmtArgs,
}

#[derive(Debug, Args)]
struct KoreMatchDisjunctionArgs {
    /// Compiled textual KORE definition.
    #[arg(value_name = "DEFINITION_KORE")]
    definition: PathBuf,

    /// Module to verify and use for matching.
    #[arg(short = 'm', long, value_name = "MODULE")]
    module: String,

    /// KORE file containing a disjunction of constrained configurations.
    #[arg(long, value_name = "DISJUNCTION_KORE")]
    disjunction: PathBuf,

    /// Constrained KORE pattern to match against each configuration.
    #[arg(long = "match", value_name = "PATTERN_KORE")]
    pattern: PathBuf,

    /// Write the resulting KORE predicate to this file instead of standard output.
    #[arg(short, long, value_name = "OUTPUT_KORE")]
    output: Option<PathBuf>,

    #[command(flatten)]
    smt: SmtArgs,
}

#[derive(Debug, Args)]
#[command(group(
    ArgGroup::new("kprove_input")
        .args(["definition", "compiled_definition"])
        .required(true)
        .multiple(true)
))]
struct KproveArgs {
    /// K definition or specification containing the claims to prove. Only the main module, the
    /// definition module, the modules `kcompile` keeps for any main module, and their imports are
    /// loaded past the module structure, so an error in another module is not reported.
    #[arg(value_name = "DEFINITION")]
    definition: Option<PathBuf>,

    /// Proof-ready KORE file or `kcompile --for-proving` output directory.
    #[arg(long, value_name = "PATH")]
    compiled_definition: Option<PathBuf>,

    /// Main specification module.
    #[arg(short = 'm', long = "main-module", value_name = "MODULE")]
    module: String,

    /// Semantics module that owns the configuration; defaults to the specification module.
    #[arg(long, visible_alias = "def-module", value_name = "MODULE")]
    definition_module: Option<String>,

    /// Load and validate the prepared definition without running any claims.
    #[arg(long, requires = "compiled_definition", conflicts_with = "definition")]
    load_only: bool,

    /// Write phase timings in seconds as JSON (excludes process startup and teardown).
    #[arg(long, value_name = "FILE")]
    timings: Option<PathBuf>,

    /// Write algorithm and phase spans as Chrome trace-event JSON.
    #[arg(long, value_name = "FILE")]
    trace: Option<PathBuf>,

    /// Write only the per-algorithm and per-phase aggregate of the spans `--trace` would write,
    /// as JSON that `algo-graph join --trace` reads in place of the trace.
    #[arg(long, value_name = "FILE")]
    trace_aggregate: Option<PathBuf>,

    /// Prove only claims with one of these labels. May be repeated.
    #[arg(long = "claim", value_name = "LABEL")]
    claims: Vec<String>,

    /// Exclude claims with these labels from obligations and circularities. May be repeated.
    #[arg(long = "exclude", value_name = "LABEL")]
    excluded_claims: Vec<String>,

    /// Keep claims with these labels only as trusted circularities. May be repeated.
    #[arg(long = "trusted", value_name = "LABEL")]
    trusted_claims: Vec<String>,

    /// Maximum number of rewrite or circularity steps per proof branch.
    #[arg(long, value_name = "STEPS")]
    depth: Option<u64>,

    /// Maximum simplifier iterations per proof step.
    #[arg(long, value_name = "ITERATIONS")]
    max_simplification_iterations: Option<usize>,

    /// Maximum number of live parallel proof branches.
    #[arg(long = "breadth", value_name = "BRANCHES")]
    breadth_limit: Option<usize>,

    /// End a proof once it has explored every state as deep as its COUNT-th shallowest leaf that
    /// is not proven (depth-first: at its COUNT-th such leaf), and print at most COUNT such
    /// leaves.
    #[arg(long, default_value = "1", value_name = "COUNT")]
    max_counterexamples: NonZeroUsize,

    /// Load and update a KORE checkpoint containing previously proven claims.
    #[arg(long, value_name = "FILE")]
    save_proofs: Option<PathBuf>,

    /// Load additional SMT-LIB declarations and assertions before proving.
    #[arg(long, value_name = "FILE")]
    smt_prelude: Option<PathBuf>,

    /// Do not attempt implication closure before this depth.
    #[arg(long, default_value_t = 0, value_name = "STEPS")]
    min_depth: u64,

    /// Accept branches whose left-hand side simplifies to bottom.
    #[arg(long)]
    allow_vacuous: bool,

    /// Select breadth-first or depth-first proof graph traversal. Depth-first is a first-found
    /// strategy: the proof ends at its first leaves that are not proven, so a status other than
    /// proven or disproved depends on the order the rules are tried in.
    #[arg(long, value_enum, default_value_t = GraphSearchArg::BreadthFirst)]
    graph_search: GraphSearchArg,

    /// Cancel a proof step after this many seconds.
    #[arg(long = "set-step-timeout", value_name = "SECONDS")]
    step_timeout: Option<NonZeroUsize>,

    /// Dynamically limit each step to twice the moving average of prior steps.
    #[arg(long)]
    moving_average: bool,

    /// Serve the hooks of this hook module (a WebAssembly module of the hook-module ABI) beside
    /// the default ones. A source definition is compiled with its namespaces admitted; a
    /// `--compiled-definition` must have been compiled with them (`kcompile --hook-module`).
    /// The output and `--timings` name each module by its digest, and `--save-proofs` reuses
    /// only proofs made with the same modules. A module the loader refuses fails the run. May
    /// be repeated.
    #[arg(long = "hook-module", value_name = "PATH")]
    hook_modules: Vec<PathBuf>,

    /// Fail the run when a claim depends on a provided hook's value (a hook a provider of the
    /// hook table computes, such as KRYPTO's): its proof, or a claim it may apply as a
    /// circularity, evaluated one, so it holds for that provider's function only. The output
    /// names each such claim's hooks and providers either way.
    #[arg(long)]
    require_implementation_independent: bool,

    #[command(flatten)]
    readings: ReadingArgs,

    /// Grant the proofs a named reading of a parameter of KCore's registry, a reading id
    /// `kk:<entry>#<reading>` (`kk:<entry>/<point>#<reading>` at an entry of several points), as
    /// krun's `--reading` takes: e.g. `--reading
    /// kk:t230-claim-reading/claim-modality#claim-all-path`, the modality of a claim with no
    /// path attribute. Repeatable, one reading per parameter. At a point it names, a proof takes
    /// that reading in either mode, so a `--strict-readings` proof takes it there and goes on,
    /// stopping only at a point no grant names; every proof lists the granted readings
    /// (`--report-readings`), and `--save-proofs` reuses only proofs made under the same
    /// grants. An id krun's `--reading` refuses is refused before any proof, naming the problem.
    #[arg(long = "reading", value_name = "READING_ID")]
    granted_readings: Vec<String>,

    #[command(flatten)]
    report: ReportReadingsArgs,

    #[command(flatten)]
    smt: SmtArgs,

    #[command(flatten)]
    warnings: WarningArgs,

    #[command(flatten)]
    source: SourceArgs,
}

/// `krust check-hook-laws`: the equation checker (`k_rust_backend::hook_laws`) over a definition
/// loaded as `kprove` loads it, with the hook table its hook modules give.
#[derive(Debug, Args)]
#[command(group(
    ArgGroup::new("check_hook_laws_input")
        .args(["definition", "compiled_definition"])
        .required(true)
        .multiple(true)
))]
struct CheckHookLawsArgs {
    /// K definition or specification whose equations are checked. It is compiled for the Rust
    /// backend as `kprove` compiles it, so the lemmas of a specification module are checked with
    /// those of the semantics it imports.
    #[arg(value_name = "DEFINITION")]
    definition: Option<PathBuf>,

    /// Compiled KORE file or `kcompile` output directory (its `definition.kore`) to check; with
    /// DEFINITION, the `kcompile --for-proving` directory the specification is loaded against.
    #[arg(long, value_name = "PATH")]
    compiled_definition: Option<PathBuf>,

    /// Module whose equations are checked: every equation it has, its imports' included.
    #[arg(short = 'm', long = "main-module", value_name = "MODULE")]
    module: String,

    /// Semantics module that owns the configuration; defaults to the main module.
    #[arg(long, visible_alias = "def-module", value_name = "MODULE")]
    definition_module: Option<String>,

    /// Serve the hooks of this hook module (a WebAssembly module of the hook-module ABI) beside
    /// the default ones, so the equations about its hooks are checked against it. A source
    /// definition is compiled with its namespaces admitted; a `--compiled-definition` must have
    /// been compiled with them (`kcompile --hook-module`). The report names each module by its
    /// digest. A module the loader refuses fails the command. May be repeated.
    #[arg(long = "hook-module", value_name = "PATH")]
    hook_modules: Vec<PathBuf>,

    /// The most assignments of generated values tried per equation, and per symbol declared
    /// `total` over a partial entry. When its variables' (or arguments') values give no more,
    /// every assignment is tried; otherwise those giving variables of one sort equal values
    /// first, then pseudorandom ones.
    #[arg(long, default_value = "512", value_name = "COUNT")]
    max_assignments: NonZeroUsize,

    /// The most counterexamples, and provider failures, printed per equation, and the most
    /// `ParamsTotal` counterexamples printed per symbol; every one is counted.
    #[arg(long, default_value_t = 8, value_name = "COUNT")]
    max_counterexamples: usize,

    /// Seed of the pseudorandom assignments; the same seed gives the same report. Defaults to a
    /// fixed seed.
    #[arg(long, value_name = "SEED")]
    seed: Option<u64>,

    #[command(flatten)]
    warnings: WarningArgs,

    #[command(flatten)]
    source: SourceArgs,
}

#[derive(Debug)]
struct CheckHookLawsOptions {
    input: KproveInput,
    module: String,
    definition_module: String,
    hook_modules: Vec<PathBuf>,
    laws: k_rust_backend::hook_laws::LawCheckOptions,
}

impl From<CheckHookLawsArgs> for CheckHookLawsOptions {
    fn from(arguments: CheckHookLawsArgs) -> Self {
        let module = arguments.module;
        let definition_module = arguments
            .definition_module
            .unwrap_or_else(|| module.clone());
        let policy = arguments.warnings.policy();
        let input = match (arguments.definition, arguments.compiled_definition) {
            (Some(definition), Some(compiled)) => KproveInput::SourceWithCompiled {
                source: arguments.source.common(definition, module.clone(), policy),
                compiled,
            },
            (Some(definition), None) => {
                KproveInput::Source(arguments.source.common(definition, module.clone(), policy))
            }
            (None, Some(compiled)) => KproveInput::Compiled(compiled),
            (None, None) => unreachable!("clap requires an input"),
        };
        let defaults = k_rust_backend::hook_laws::LawCheckOptions::default();
        Self {
            input,
            module,
            definition_module,
            hook_modules: arguments.hook_modules,
            laws: k_rust_backend::hook_laws::LawCheckOptions {
                max_assignments: arguments.max_assignments.get(),
                max_counterexamples: arguments.max_counterexamples,
                seed: arguments.seed.unwrap_or(defaults.seed),
            },
        }
    }
}

#[derive(Debug)]
struct CommonOptions {
    definition: PathBuf,
    module: String,
    includes: Vec<PathBuf>,
    markdown_selector: String,
    builtin_directory: Option<PathBuf>,
    no_prelude: bool,
    diagnostics: DiagnosticPolicy,
}

impl CommonOptions {
    fn configured_builtin_directory(&self) -> Option<PathBuf> {
        self.builtin_directory
            .clone()
            .or_else(|| env::var_os("KRUST_BUILTIN_DIRECTORY").map(PathBuf::from))
    }

    fn builtin_source_prefixes(&self) -> Vec<String> {
        let mut prefixes = vec!["krust-builtin://".into()];
        if let Some(directory) = self.configured_builtin_directory()
            && let Ok(canonical) = fs::canonicalize(directory)
        {
            let mut prefix = canonical.to_string_lossy().into_owned();
            if !prefix.ends_with(std::path::MAIN_SEPARATOR) {
                prefix.push(std::path::MAIN_SEPARATOR);
            }
            prefixes.push(prefix);
        }
        prefixes
    }
}

#[derive(Debug)]
struct KcompileOptions {
    common: CommonOptions,
    backend: CompilationBackend,
    hook_namespaces: Option<Vec<String>>,
    hook_modules: Vec<PathBuf>,
    syntax_module: Option<String>,
    gen_bison_parser: bool,
    gen_glr_bison_parser: bool,
    bison_stack_max_depth: u64,
    bison_parser_library: bool,
    output_directory: PathBuf,
    emit_json: bool,
    for_proving: bool,
    definition_module: Option<String>,
    compiled_definition: Option<PathBuf>,
    timings: Option<PathBuf>,
    trace: Option<PathBuf>,
    trace_aggregate: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum CompilationBackendArg {
    #[default]
    #[value(alias = "haskell")]
    Rust,
    Llvm,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum WarningLevelArg {
    All,
    #[default]
    Normal,
    None,
}

impl From<WarningLevelArg> for WarningLevel {
    fn from(level: WarningLevelArg) -> Self {
        match level {
            WarningLevelArg::All => Self::All,
            WarningLevelArg::Normal => Self::Normal,
            WarningLevelArg::None => Self::None,
        }
    }
}

impl From<CompilationBackendArg> for CompilationBackend {
    fn from(backend: CompilationBackendArg) -> Self {
        match backend {
            CompilationBackendArg::Rust => Self::Rust,
            CompilationBackendArg::Llvm => Self::Llvm,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum OutputFormat {
    #[default]
    Text,
    Json,
    /// The KORE pattern the input denotes in the compiled definition (`kast --definition DIR`
    /// only).
    Kore,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum KastInputArg {
    #[default]
    Program,
    Pattern,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum ExecutionStrategyArg {
    #[default]
    All,
    Any,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
enum IoArg {
    On,
    Off,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum KrunOutputArg {
    #[default]
    Kore,
    Captured,
    None,
}

impl From<ExecutionStrategyArg> for ExecutionMode {
    fn from(strategy: ExecutionStrategyArg) -> Self {
        match strategy {
            ExecutionStrategyArg::All => Self::All,
            ExecutionStrategyArg::Any => Self::Any,
        }
    }
}

#[derive(Debug)]
struct KastOptions {
    common: CommonOptions,
    input: KastInputArg,
    backend: CompilationBackend,
    sort: Option<String>,
    batch_cases: Vec<KastBatchCase>,
    batch_reject_cases: Vec<KastBatchCase>,
    expression: Option<String>,
    program_file: Option<PathBuf>,
    output: OutputFormat,
    gen_parser: bool,
    gen_glr_parser: bool,
    bison_stack_max_depth: u64,
}

/// `kast --definition DIR`: the input read against a runnable artifact.
#[derive(Debug)]
struct KastCompiledOptions {
    directory: PathBuf,
    input: KastInputArg,
    sort: Option<String>,
    expression: Option<String>,
    program_file: Option<PathBuf>,
    output: OutputFormat,
}

impl From<KastArgs> for KastCompiledOptions {
    fn from(arguments: KastArgs) -> Self {
        Self {
            directory: arguments
                .compiled_definition
                .expect("dispatched only with --definition"),
            input: arguments.input,
            sort: arguments.sort,
            expression: arguments.expression,
            // With `--definition`, the one positional argument clap reads is the program file.
            program_file: arguments.definition.or(arguments.program_file),
            output: arguments.output,
        }
    }
}

#[derive(Debug)]
struct KastBatchCase {
    name: String,
    sort: String,
    expression: String,
}

#[derive(Debug)]
struct KrunOptions {
    source: Option<CommonOptions>,
    compiled_definition: Option<PathBuf>,
    requested_main_module: Option<String>,
    syntax_module: Option<String>,
    sort: String,
    expression: Option<String>,
    program_file: Option<PathBuf>,
    extra_input: Option<PathBuf>,
    config_vars: Vec<String>,
    config_files: Vec<ConfigFile>,
    surface_pattern: Option<String>,
    io: Option<bool>,
    output: KrunOutputArg,
    depth: u64,
    max_simplification_iterations: usize,
    breadth_limit: Option<usize>,
    execute_to_branch: bool,
    cut_point_rules: BTreeSet<String>,
    terminal_rules: BTreeSet<String>,
    strategy: ExecutionMode,
    search: Option<SearchRunOptions>,
    step_timeout: Option<Duration>,
    moving_average_timeout: bool,
    reading_mode: k_rust_backend::open_point::ReadingMode,
    /// `--reading`: the reading ids the run is granted, read before the run
    /// ([`k_rust::backend::named_readings`]).
    granted_readings: Vec<String>,
    smt: BackendOptions,
    hook_modules: Vec<PathBuf>,
    timings: Option<PathBuf>,
    trace: Option<PathBuf>,
    trace_aggregate: Option<PathBuf>,
}

struct KrunCompiledInput {
    main_module: String,
    syntax_module: String,
    frontend_definition: k_rust::definition::Definition,
    execution_definition: KrunExecutionDefinition,
    configuration_variables: BTreeMap<String, KastSort>,
    execution_rewrite_order: Vec<String>,
    definition_kore: String,
    timings: CompileTimings,
}

/// The execution definition krun reads only to compile a `--pattern`: built in-process from a
/// source definition, or still encoded in a runnable artifact.
enum KrunExecutionDefinition {
    Built(k_rust::definition::Definition),
    Artifact(ExecutionPayload),
}

impl KrunExecutionDefinition {
    fn resolve(&self) -> Result<k_rust::definition::ResolvedDefinition, Box<dyn Error>> {
        Ok(match self {
            Self::Built(definition) => k_rust::definition::ResolvedDefinition::resolve(definition)?,
            Self::Artifact(payload) => {
                k_rust::definition::ResolvedDefinition::resolve(&payload.decode()?)?
            }
        })
    }
}

#[derive(Debug)]
enum MatchTargetSource {
    KoreFile(PathBuf),
    Surface(CompiledSearchPattern),
}

#[derive(Debug)]
struct KproveOptions {
    input: KproveInput,
    module: String,
    definition_module: String,
    claims: Vec<String>,
    excluded_claims: Vec<String>,
    trusted_claims: Vec<String>,
    depth: u64,
    max_simplification_iterations: usize,
    breadth_limit: Option<usize>,
    max_counterexamples: usize,
    save_proofs: Option<PathBuf>,
    smt_prelude: Option<PathBuf>,
    min_depth: u64,
    allow_vacuous: bool,
    graph_search: ProofSearchOrder,
    step_timeout: Option<Duration>,
    moving_average_timeout: bool,
    reading_mode: k_rust_backend::open_point::ReadingMode,
    /// `--reading`: the reading ids the proofs are granted, read before any work.
    granted_readings: Vec<String>,
    smt: BackendOptions,
    hook_modules: Vec<PathBuf>,
    /// `--require-implementation-independent`.
    require_implementation_independent: bool,
    load_only: bool,
    timings: Option<PathBuf>,
    trace: Option<PathBuf>,
    trace_aggregate: Option<PathBuf>,
}

/// `kprove --timings` output: the phases, each claim's time and status, and the solver the
/// statuses were decided with (`solver`, k-rust's solver record).
#[derive(Serialize)]
struct ProofTimings {
    version: u32,
    input_seconds: f64,
    internalize_seconds: f64,
    proof_setup_seconds: f64,
    proof_seconds: f64,
    claims: Vec<ClaimTiming>,
    solver: SolverReport,
    /// The hook modules the proofs were made with, by digest; absent when none was given.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    hook_modules: Vec<HookModuleReport>,
}

impl ProofTimings {
    fn new(solver: BackendOptions) -> Self {
        Self {
            version: TIMINGS_SCHEMA_VERSION,
            input_seconds: 0.0,
            internalize_seconds: 0.0,
            proof_setup_seconds: 0.0,
            proof_seconds: 0.0,
            claims: Vec::new(),
            solver: SolverReport::of(solver),
            hook_modules: Vec::new(),
        }
    }
}

#[derive(Serialize)]
struct ClaimTiming {
    label: String,
    seconds: f64,
    status: String,
}

impl ProofTimings {
    fn write(&self, path: Option<&Path>) -> Result<(), Box<dyn Error>> {
        if let Some(path) = path {
            fs::write(path, k_rust_kore::json_tree::to_string_pretty(self)?)?;
        }
        Ok(())
    }
}

/// `kcompile --timings` output: every load, compile, and artifact-write phase in execution order,
/// with the three group totals.
#[derive(Serialize)]
struct CompileTimings {
    version: u32,
    load_seconds: f64,
    compile_seconds: f64,
    write_seconds: f64,
    load_wall_seconds: f64,
    compile_wall_seconds: f64,
    write_wall_seconds: f64,
    load_unattributed_seconds: f64,
    compile_unattributed_seconds: f64,
    write_unattributed_seconds: f64,
    total_wall_seconds: f64,
    phases: Vec<PhaseTiming>,
}

impl CompileTimings {
    fn new(load: PhaseTimings, compile: PhaseTimings, write: PhaseTimings) -> Self {
        let load_seconds = load.total_seconds();
        let compile_seconds = compile.total_seconds();
        let write_seconds = write.total_seconds();
        let load_wall_seconds = load.measured_span_seconds();
        let compile_wall_seconds = compile.measured_span_seconds();
        let write_wall_seconds = write.measured_span_seconds();
        let load_unattributed_seconds = (load_wall_seconds - load_seconds).max(0.0);
        let compile_unattributed_seconds = (compile_wall_seconds - compile_seconds).max(0.0);
        let write_unattributed_seconds = (write_wall_seconds - write_seconds).max(0.0);
        let total_wall_seconds = load_wall_seconds + compile_wall_seconds + write_wall_seconds;
        let mut phases = load;
        phases.extend(compile);
        phases.extend(write);
        Self {
            version: TIMINGS_SCHEMA_VERSION,
            load_seconds,
            compile_seconds,
            write_seconds,
            load_wall_seconds,
            compile_wall_seconds,
            write_wall_seconds,
            load_unattributed_seconds,
            compile_unattributed_seconds,
            write_unattributed_seconds,
            total_wall_seconds,
            phases: phases.phases,
        }
    }

    fn write(&self, path: Option<&Path>) -> Result<(), Box<dyn Error>> {
        if let Some(path) = path {
            fs::write(path, k_rust_kore::json_tree::to_string_pretty(self)?)?;
        }
        Ok(())
    }
}

/// `krun --timings` output: the in-process compilation, then each execution phase.
#[derive(Serialize)]
struct KrunTimings {
    compile: CompileTimings,
    program_parse_seconds: f64,
    config_vars_parse_seconds: f64,
    internalize_seconds: f64,
    execute_seconds: f64,
    output_seconds: f64,
    /// The hook modules the run's definition was loaded with, by digest; absent when none was
    /// given.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    hook_modules: Vec<HookModuleReport>,
}

impl KrunTimings {
    fn write(&self, path: Option<&Path>) -> Result<(), Box<dyn Error>> {
        if let Some(path) = path {
            fs::write(path, k_rust_kore::json_tree::to_string_pretty(self)?)?;
        }
        Ok(())
    }
}

#[derive(Debug)]
enum KproveInput {
    Source(CommonOptions),
    Compiled(PathBuf),
    SourceWithCompiled {
        source: CommonOptions,
        compiled: PathBuf,
    },
}

const PREPARED_MANIFEST: &str = "krust.json";
const PREPARED_FORMAT: &str = "krust-prepared-definition";
/// Version 2 names the KRUST-PROVENANCE parsed definition in `definition`. Version 1 bundles
/// carried only the KAST JSON `parsed.json`, which cannot denote every definition, and are not read.
const PREPARED_VERSION: u32 = 2;
/// File name, in the prepared directory, of the parsed definition encoded as KRUST-PROVENANCE.
const PREPARED_DEFINITION: &str = "parsed.provenance.json";

#[derive(Debug, Deserialize, Serialize)]
struct PreparedDefinitionManifest {
    format: String,
    version: u32,
    /// The prepared directory's lossless parsed definition; absent before version 2.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    definition: Option<String>,
    sources: Vec<String>,
    #[serde(default)]
    modules: Vec<PreparedModuleDeclaration>,
}

/// A prepared semantics directory that cannot serve as the base of a new specification.
#[derive(Debug)]
enum PreparedDefinitionError {
    UnsupportedManifest {
        manifest: PathBuf,
        format: String,
        version: u32,
    },
    /// The manifest names no lossless parsed definition, or names one the directory lacks.
    MissingDefinition { directory: PathBuf, file: PathBuf },
    /// The manifest names a definition outside the prepared directory.
    InvalidDefinitionName { manifest: PathBuf, name: String },
    /// The named definition resolves, through symbolic links, outside the prepared directory.
    DefinitionOutsideDirectory {
        file: PathBuf,
        resolved: PathBuf,
        directory: PathBuf,
    },
}

impl fmt::Display for PreparedDefinitionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedManifest {
                manifest,
                format,
                version,
            } => write!(
                formatter,
                "unsupported prepared definition manifest format {format:?} version {version} in {}",
                manifest.display()
            ),
            Self::MissingDefinition { directory, file } => write!(
                formatter,
                "prepared definition directory {} lacks its lossless parsed definition {}; \
                 prepare the semantics again with `kcompile --for-proving`",
                directory.display(),
                file.display()
            ),
            Self::InvalidDefinitionName { manifest, name } => write!(
                formatter,
                "prepared definition manifest {} names definition {name:?}, which is not a file \
                 name in its directory",
                manifest.display()
            ),
            Self::DefinitionOutsideDirectory {
                file,
                resolved,
                directory,
            } => write!(
                formatter,
                "prepared definition {} resolves to {}, outside the prepared directory {}",
                file.display(),
                resolved.display(),
                directory.display()
            ),
        }
    }
}

impl Error for PreparedDefinitionError {}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum GraphSearchArg {
    #[default]
    BreadthFirst,
    DepthFirst,
}

impl From<GraphSearchArg> for ProofSearchOrder {
    fn from(order: GraphSearchArg) -> Self {
        match order {
            GraphSearchArg::BreadthFirst => Self::BreadthFirst,
            GraphSearchArg::DepthFirst => Self::DepthFirst,
        }
    }
}

impl SourceArgs {
    fn common(
        self,
        definition: PathBuf,
        module: String,
        diagnostics: DiagnosticPolicy,
    ) -> CommonOptions {
        CommonOptions {
            definition,
            module,
            includes: self.includes,
            markdown_selector: self.markdown_selector,
            builtin_directory: self.builtin_directory,
            no_prelude: self.no_prelude,
            diagnostics,
        }
    }
}

impl WarningArgs {
    fn policy(self) -> DiagnosticPolicy {
        DiagnosticPolicy {
            level: self.warnings.into(),
            warnings_to_errors: self.warnings_to_errors,
        }
    }
}

impl SearchArgs {
    fn into_options(self) -> Option<SearchRunOptions> {
        let search_type = if self.search_final {
            Some(SearchType::Final)
        } else if self.search_all {
            Some(SearchType::Star)
        } else if self.search_one_step {
            Some(SearchType::One)
        } else if self.search_one_or_more_steps {
            Some(SearchType::Plus)
        } else {
            None
        };
        search_type.map(|search_type| SearchRunOptions {
            search_type,
            pattern: self.search_pattern,
            bound: self.search_bound,
        })
    }
}

impl From<KcompileArgs> for KcompileOptions {
    fn from(arguments: KcompileArgs) -> Self {
        Self {
            common: arguments.source.common(
                arguments.definition,
                arguments.module,
                arguments.warnings.policy(),
            ),
            backend: arguments.backend.into(),
            hook_namespaces: arguments
                .hook_namespaces
                .map(|values| split_hook_namespaces(&values)),
            hook_modules: arguments.hook_modules,
            syntax_module: arguments.syntax_module,
            gen_bison_parser: arguments.gen_bison_parser,
            gen_glr_bison_parser: arguments.gen_glr_bison_parser,
            bison_stack_max_depth: arguments.bison_stack_max_depth,
            bison_parser_library: arguments.bison_parser_library,
            output_directory: arguments.output_directory,
            emit_json: arguments.emit_json,
            for_proving: arguments.for_proving,
            definition_module: arguments.definition_module,
            compiled_definition: arguments.compiled_definition,
            timings: arguments.timings,
            trace: arguments.trace,
            trace_aggregate: arguments.trace_aggregate,
        }
    }
}

/// K's `StringListConverter` semantics plus comma separators retained for krust compatibility.
fn split_hook_namespaces(values: &[String]) -> Vec<String> {
    let mut namespaces = Vec::new();
    for value in values {
        let mut namespace = String::new();
        let mut characters = value.chars().peekable();
        while let Some(character) = characters.next() {
            match character {
                '\\' if characters.peek().is_some_and(|next| next.is_whitespace()) => {
                    namespace.push(characters.next().expect("peeked character must exist"));
                }
                character if character.is_whitespace() || character == ',' => {
                    if !namespace.is_empty() {
                        namespaces.push(std::mem::take(&mut namespace));
                    }
                }
                character => namespace.push(character),
            }
        }
        if !namespace.is_empty() {
            namespaces.push(namespace);
        }
    }
    namespaces
}

impl From<KastArgs> for KastOptions {
    fn from(arguments: KastArgs) -> Self {
        let collect_cases = |values: Vec<String>| {
            values
                .as_chunks::<3>()
                .0
                .iter()
                .map(|case| KastBatchCase {
                    name: case[0].clone(),
                    sort: case[1].clone(),
                    expression: case[2].clone(),
                })
                .collect()
        };
        let batch_cases = collect_cases(arguments.batch_case);
        let batch_reject_cases = collect_cases(arguments.batch_reject_case);
        Self {
            common: arguments.source.common(
                arguments
                    .definition
                    .expect("clap requires DEFINITION without --definition"),
                arguments
                    .module
                    .expect("clap requires --module without --definition"),
                arguments.warnings.policy(),
            ),
            input: arguments.input,
            backend: arguments.backend.into(),
            sort: arguments.sort,
            batch_cases,
            batch_reject_cases,
            expression: arguments.expression,
            program_file: arguments.program_file,
            output: arguments.output,
            gen_parser: arguments.gen_parser,
            gen_glr_parser: arguments.gen_glr_parser,
            bison_stack_max_depth: arguments.bison_stack_max_depth,
        }
    }
}

impl From<KrunArgs> for KrunOptions {
    fn from(arguments: KrunArgs) -> Self {
        let mut inputs = arguments.inputs.into_iter();
        let definition = arguments
            .compiled_definition
            .is_none()
            .then(|| inputs.next())
            .flatten();
        let program_file = inputs.next();
        let extra_input = inputs.next();
        let source = definition.map(|definition| {
            arguments.source.common(
                definition,
                arguments.module.clone().unwrap_or_default(),
                arguments.warnings.policy(),
            )
        });
        Self {
            source,
            compiled_definition: arguments.compiled_definition,
            requested_main_module: arguments.module,
            syntax_module: arguments.syntax_module,
            sort: arguments.sort,
            expression: arguments.expression,
            program_file,
            extra_input,
            config_vars: arguments.config_vars,
            config_files: arguments.config_files,
            surface_pattern: arguments.surface_pattern,
            io: arguments.io.map(|io| io == IoArg::On),
            output: arguments.output,
            depth: arguments.depth.unwrap_or(u64::MAX),
            max_simplification_iterations: arguments
                .max_simplification_iterations
                .unwrap_or(DEFAULT_MAX_SIMPLIFICATION_ITERATIONS),
            breadth_limit: arguments.breadth_limit,
            execute_to_branch: arguments.execute_to_branch,
            cut_point_rules: arguments.cut_point_rules.into_iter().collect(),
            terminal_rules: arguments.terminal_rules.into_iter().collect(),
            strategy: arguments.strategy.into(),
            search: arguments.search.into_options(),
            step_timeout: arguments.timeout.timeout(),
            moving_average_timeout: arguments.timeout.moving_average,
            reading_mode: arguments.readings.mode(),
            granted_readings: arguments.granted_readings,
            smt: arguments.smt.options(),
            hook_modules: arguments.hook_modules,
            timings: arguments.timings,
            trace: arguments.trace,
            trace_aggregate: arguments.trace_aggregate,
        }
    }
}

fn select_match_target_source(
    search: Option<&SearchRunOptions>,
    surface: Option<CompiledSearchPattern>,
) -> Option<MatchTargetSource> {
    if let Some(surface) = surface {
        return Some(MatchTargetSource::Surface(surface));
    }
    search.and_then(|search| {
        search
            .pattern
            .as_ref()
            .map(|path| MatchTargetSource::KoreFile(path.clone()))
    })
}

fn command_line_pattern_attributes(contents: &str) -> Attributes {
    k_rust::kompile::inline_pattern_attributes("<command line>", contents)
}

impl From<KproveArgs> for KproveOptions {
    fn from(arguments: KproveArgs) -> Self {
        let module = arguments.module;
        let definition_module = arguments
            .definition_module
            .clone()
            .unwrap_or_else(|| module.clone());
        let input = match (arguments.definition, arguments.compiled_definition) {
            (Some(definition), Some(compiled)) => KproveInput::SourceWithCompiled {
                source: arguments.source.common(
                    definition,
                    module.clone(),
                    arguments.warnings.policy(),
                ),
                compiled,
            },
            (Some(definition), None) => KproveInput::Source(arguments.source.common(
                definition,
                module.clone(),
                arguments.warnings.policy(),
            )),
            (None, Some(compiled)) => KproveInput::Compiled(compiled),
            (None, None) => unreachable!("clap requires an input"),
        };
        Self {
            input,
            module,
            definition_module,
            claims: arguments.claims,
            excluded_claims: arguments.excluded_claims,
            trusted_claims: arguments.trusted_claims,
            depth: arguments.depth.unwrap_or(u64::MAX),
            max_simplification_iterations: arguments
                .max_simplification_iterations
                .unwrap_or(DEFAULT_MAX_SIMPLIFICATION_ITERATIONS),
            breadth_limit: arguments.breadth_limit,
            max_counterexamples: arguments.max_counterexamples.get(),
            save_proofs: arguments.save_proofs,
            smt_prelude: arguments.smt_prelude,
            min_depth: arguments.min_depth,
            allow_vacuous: arguments.allow_vacuous,
            graph_search: arguments.graph_search.into(),
            step_timeout: arguments
                .step_timeout
                .map(|seconds| Duration::from_secs(seconds.get() as u64)),
            moving_average_timeout: arguments.moving_average,
            reading_mode: arguments.readings.mode(),
            granted_readings: arguments.granted_readings,
            smt: arguments.smt.options(),
            hook_modules: arguments.hook_modules,
            require_implementation_independent: arguments.require_implementation_independent,
            load_only: arguments.load_only,
            timings: arguments.timings,
            trace: arguments.trace,
            trace_aggregate: arguments.trace_aggregate,
        }
    }
}

/// Which modules of a source definition a command keeps past the outer syntax.
#[derive(Clone, Copy)]
enum SourceLoad<'a> {
    /// A fresh compilation with this syntax module (`None`: the default one), as
    /// [`load_for_compilation_timed`] selects.
    Compilation { syntax_module: Option<&'a str> },
    /// The import closure of the main module, the configuration module and these modules, as
    /// [`load_import_closure_timed`] selects. A command lists every module it reads by name, so no
    /// module outside the closure contributes to what it computes.
    Closure(&'a [&'a str]),
}

/// Load the import closure of the main module and the configuration module (see
/// [`SourceLoad::Closure`]).
fn load_definition(
    options: &CommonOptions,
    backend: Option<CompilationBackend>,
    configuration_module: Option<&str>,
) -> Result<k_rust::outer::LoadedDefinition, Box<dyn Error>> {
    load_definition_impl(
        options,
        backend,
        configuration_module,
        SourceLoad::Closure(&[]),
    )
    .map(|(loaded, _, _)| loaded)
}

/// Load a definition from the command line, recording entry-source resolution and every loader
/// phase in the returned timings. The syntax module is returned for a compilation load.
fn load_definition_impl(
    options: &CommonOptions,
    backend: Option<CompilationBackend>,
    configuration_module: Option<&str>,
    selection: SourceLoad<'_>,
) -> Result<
    (
        k_rust::outer::LoadedDefinition,
        Option<String>,
        PhaseTimings,
    ),
    Box<dyn Error>,
> {
    let span_started = Instant::now();
    let mut timings = PhaseTimings::default();
    let (mut resolver, entry, load_options) =
        timings.time(load_phase::RESOLVE_ENTRY_SOURCE, || {
            let builtin_directory = options.configured_builtin_directory();
            let mut resolver = FileResolver::from_current_directory(options.includes.clone())?;
            if let Some(directory) = builtin_directory {
                resolver = resolver.with_builtin_directory(directory);
            }
            let entry = resolver.load_entry(&options.definition)?;
            let implicit_sources = if options.no_prelude {
                Vec::new()
            } else {
                vec![
                    resolver
                        .resolve(&entry.source, "prelude.md")
                        .map_err(|message| io::Error::new(io::ErrorKind::NotFound, message))?,
                ]
            };
            let load_options = LoadOptions {
                markdown_selector: options.markdown_selector.clone(),
                implicit_sources,
                configuration_module: configuration_module.map(str::to_owned),
                diagnostics: options.diagnostics,
                ..backend.map_or_else(LoadOptions::default, CompilationBackend::load_options)
            };
            Ok::<_, Box<dyn Error>>((resolver, entry, load_options))
        })?;
    let loaded = match selection {
        SourceLoad::Compilation { syntax_module } => {
            let cache = env::var_os("KRUST_RULE_PARSE_CACHE")
                .filter(|path| !path.is_empty())
                .and_then(|path| {
                    let settings =
                        format!("{options:?} {backend:?} {syntax_module:?} {load_options:?}");
                    k_rust::inner::BubbleParseCache::for_kcompile(path.into(), &settings)
                });
            let load = || {
                load_for_compilation_timed(
                    entry,
                    &options.module,
                    syntax_module,
                    &mut resolver,
                    &load_options,
                )
            };
            match cache {
                Some(cache) => k_rust::inner::with_bubble_parse_cache(&cache.into(), load),
                None => load(),
            }
            .map(|(loaded, syntax, timings)| (loaded, Some(syntax), timings))
        }
        SourceLoad::Closure(roots) => {
            load_import_closure_timed(entry, &options.module, roots, &mut resolver, &load_options)
                .map(|(loaded, timings)| (loaded, None, timings))
        }
    };
    let (loaded, syntax, loader_timings) = loaded.inspect_err(|error| {
        if let k_rust::outer::LoadError::SourceDiagnostics(diagnostics) = error {
            emit_diagnostics(diagnostics);
        }
    })?;
    timings.extend(loader_timings);
    timings.set_span_seconds(span_started.elapsed().as_secs_f64());
    Ok((loaded, syntax, timings))
}

fn kcompile(options: KcompileOptions) -> Result<(), Box<dyn Error>> {
    let _trace = start_trace(options.trace.as_deref(), options.trace_aggregate.as_deref())?;
    if options.for_proving && options.backend != CompilationBackend::Rust {
        return Err("--for-proving requires --backend rust".into());
    }
    if options.bison_parser_library && !options.gen_bison_parser && !options.gen_glr_bison_parser {
        return Err(
            "--bison-parser-library requires --gen-bison-parser or --gen-glr-bison-parser".into(),
        );
    }
    // The modules are loaded before the definition, so a refused one ends the run first.
    let hook_modules = HookModules::load(&options.hook_modules)?;
    let hook_namespaces =
        hook_modules.hook_namespaces(options.backend, options.hook_namespaces.clone())?;
    let configuration_module = options.for_proving.then(|| {
        options
            .definition_module
            .as_deref()
            .unwrap_or(&options.common.module)
    });
    let (mut loaded, syntax_module, load_timings) = if let Some(prepared) =
        &options.compiled_definition
    {
        let (loaded, load_timings) = load_definition_against_prepared(
            &options.common,
            configuration_module.expect("--compiled-definition requires --for-proving"),
            prepared,
        )?;
        let syntax = resolve_syntax_module(loaded.resolved(), options.syntax_module.as_deref())?;
        (loaded, syntax, load_timings)
    } else {
        let (loaded, syntax, load_timings) = load_definition_impl(
            &options.common,
            Some(options.backend),
            configuration_module,
            SourceLoad::Compilation {
                syntax_module: options.syntax_module.as_deref(),
            },
        )?;
        (
            loaded,
            SyntaxModule {
                name: syntax.expect("fresh compilation selects syntax"),
                fallback_warning: None,
            },
            load_timings,
        )
    };
    let builtin_source_prefixes = options.common.builtin_source_prefixes();
    if let Some(warning) = syntax_module.fallback_warning {
        loaded.extend_diagnostics(options.common.diagnostics.apply(vec![warning]));
    }
    // From the compile on, every exit writes the timings of the phases that ran: the run's
    // outcome is its result, and the file records where the time went up to that outcome.
    let mut compile_timings = PhaseTimings::default();
    let mut write_timings = PhaseTimings::default();
    let compiled = kcompile_after_load(
        &options,
        &hook_modules,
        &loaded,
        &syntax_module.name,
        CompileOptions {
            backend: options.backend,
            hook_namespaces,
            default_claims_to_all_path: options.for_proving,
            check_mode: configuration_module.map_or(CheckMode::Definition, |module| {
                CheckMode::Proof {
                    definition_module: module.to_owned(),
                }
            }),
            diagnostics: options.common.diagnostics,
            builtin_source_prefixes,
            ..CompileOptions::default()
        },
        &mut compile_timings,
        &mut write_timings,
    );
    let written = CompileTimings::new(load_timings, compile_timings, write_timings)
        .write(options.timings.as_deref());
    finish_with_timings(compiled, written)
}

/// Report the outcome of a run that wrote its `--timings` file on every exit: a failed run keeps
/// its own error, and a failure to write the timings is then reported on stderr; a run that
/// succeeded fails only when its timings could not be written.
fn finish_with_timings<T>(
    run: Result<T, Box<dyn Error>>,
    timings_written: Result<(), Box<dyn Error>>,
) -> Result<T, Box<dyn Error>> {
    match (run, timings_written) {
        (Ok(value), Ok(())) => Ok(value),
        (Ok(_), Err(error)) => Err(error),
        (Err(error), Ok(())) => Err(error),
        (Err(error), Err(timings_error)) => {
            eprintln!("warning: the timings of the failed run were not written: {timings_error}");
            Err(error)
        }
    }
}

/// The phase of `kcompile --timings` that records [`value_claim_diagnostics`]: the load of the
/// emitted `definition.kore` and the checks on it, which a Rust compilation that is not for
/// proving runs after the library's last emission phase, as the compile group's last phase.
const LOAD_TIME_CHECKS_PHASE: &str = "load-time checks";

/// The body of `kcompile` from the compile on: compile the loaded definition, check it, and write
/// its artifacts, recording the compile phases and the load-time checks in `compile_timings` and
/// the Bison and write phases in `write_timings` whatever the outcome.
fn kcompile_after_load(
    options: &KcompileOptions,
    hook_modules: &HookModules,
    loaded: &k_rust::outer::LoadedDefinition,
    syntax_module: &str,
    compile_options: CompileOptions,
    compile_timings: &mut PhaseTimings,
    write_timings: &mut PhaseTimings,
) -> Result<(), Box<dyn Error>> {
    // The load-time checks read the compiled definition only, so they are part of the compile
    // group: its span covers them, and `--timings` shows their cost.
    let checked = compile_timings.span(|timings| {
        compile_loaded_definition_with_timings(loaded, compile_options, timings).map(|artifacts| {
            let findings = (options.backend == CompilationBackend::Rust && !options.for_proving)
                .then(|| {
                    timings.time(LOAD_TIME_CHECKS_PHASE, || {
                        options.common.diagnostics.apply(value_claim_diagnostics(
                            &artifacts,
                            &options.common.module,
                            hook_modules,
                        ))
                    })
                });
            (artifacts, findings)
        })
    });
    let (artifacts, findings) = match checked {
        Ok(checked) => checked,
        Err(error) => {
            emit_diagnostics(&error.diagnostics);
            return Err(error.into());
        }
    };
    emit_diagnostics(&artifacts.diagnostics);
    if let Some(findings) = findings {
        emit_diagnostics(&findings);
        if findings
            .iter()
            .any(|diagnostic| diagnostic.severity == Severity::Error)
        {
            return Err(
                "the load-time checks of the compiled definition (the critical-pair check and \
                 the ill-formed uses) reported warnings promoted to errors"
                    .into(),
            );
        }
    }
    fs::create_dir_all(&options.output_directory)?;
    // A directory is runnable only after its new Rust manifest is published. Removing an older
    // marker first prevents both interrupted recompilation and LLVM output written over a prior
    // Rust directory from appearing runnable.
    unpublish_runnable_artifact(&options.output_directory)?;
    // Bison generation and the artifact writes are the write group; its span is measured on
    // every outcome, as the compile group's is.
    write_timings.span(|write_timings| {
        write_kcompile_artifacts(options, loaded, syntax_module, &artifacts, write_timings)
    })
}

/// Generate the Bison parser when one is asked for and write `kcompile`'s artifacts, recording
/// each phase in `write_timings`.
fn write_kcompile_artifacts(
    options: &KcompileOptions,
    loaded: &k_rust::outer::LoadedDefinition,
    syntax_module: &str,
    artifacts: &k_rust::kompile::CompiledKoreArtifacts,
    write_timings: &mut PhaseTimings,
) -> Result<(), Box<dyn Error>> {
    let bison_mode = if options.gen_glr_bison_parser {
        Some(k_rust::bison::Mode::Glr)
    } else if options.gen_bison_parser {
        Some(k_rust::bison::Mode::Lr)
    } else {
        None
    };
    if let Some(mode) = bison_mode
        && let Some(start_sort) = artifacts.configuration_variables.get("PGM")
    {
        let start_sort = k_rust::kompile::program_start_position(start_sort);
        write_timings.time(emission_phase::GENERATE_BISON_PARSER, || {
            k_rust::bison::generate_program_parser(
                loaded.resolved(),
                syntax_module,
                &start_sort,
                &options.output_directory,
                k_rust::bison::Options {
                    mode,
                    stack_max_depth: options.bison_stack_max_depth,
                    artifact: if options.bison_parser_library {
                        k_rust::bison::Artifact::SharedLibrary
                    } else {
                        k_rust::bison::Artifact::Executable
                    },
                },
            )
        })?;
    }
    // Writing walks the loaded and the compiled definitions (their JSON and provenance): it runs
    // on a stack that holds their deepest term.
    let written = k_rust::kompile::on_definitions_stack(
        [loaded.definition(), &artifacts.execution_definition],
        emission_phase::WRITE_ARTIFACTS,
        || {
            write_timings.time(emission_phase::WRITE_ARTIFACTS, || {
                if options.emit_json || options.for_proving {
                    let definition = if options.compiled_definition.is_some() {
                        parsed_definition_for_json(loaded, syntax_module)?
                    } else {
                        // Fresh compilation already selected its modules before parsing. Keep that exact
                        // graph, including any distinct configuration root, in the parsed artifact.
                        let mut definition = loaded.definition().clone();
                        definition.attributes.set(
                            AttributeKey::SyntaxModule,
                            serde_json::Value::String(syntax_module.to_owned()),
                        );
                        definition
                    };
                    definition_json::write_pretty_file(
                        &definition,
                        &options.output_directory.join("parsed.json"),
                    )?;
                    // `parsed.json` is the KAST interchange artifact and marks sentences that vocabulary
                    // cannot hold, such as context aliases, as `badsentence`. A later specification
                    // compiles against this definition, so the bundle also carries it losslessly, with
                    // the source table its spans and origin receipts index.
                    if options.for_proving {
                        fs::write(
                            options.output_directory.join(PREPARED_DEFINITION),
                            definition_json::to_provenance_string(
                                &definition,
                                loaded.source_table(),
                            )?,
                        )?;
                    }
                }
                if options.for_proving {
                    let (mut sources, mut modules) =
                        if let Some(prepared) = &options.compiled_definition {
                            let manifest = load_prepared_manifest(prepared)?;
                            (manifest.sources, manifest.modules)
                        } else {
                            (Vec::new(), Vec::new())
                        };
                    sources.extend(loaded.files().iter().map(|file| file.source.clone()));
                    sources.sort();
                    sources.dedup();
                    modules.extend(prepared_module_declarations(
                        loaded.files(),
                        loaded.definition(),
                    ));
                    modules.sort();
                    modules.dedup();
                    let manifest = PreparedDefinitionManifest {
                        format: PREPARED_FORMAT.into(),
                        version: PREPARED_VERSION,
                        definition: Some(PREPARED_DEFINITION.into()),
                        sources,
                        modules,
                    };
                    fs::write(
                        options.output_directory.join(PREPARED_MANIFEST),
                        k_rust_kore::json_tree::to_string_pretty(&manifest)?,
                    )?;
                }
                // Only ordinary Rust definitions publish a runnable artifact. Its atomic
                // writer owns definition.kore. Keep the old write-access check on an
                // existing file, since permission to rename over it need not imply that.
                let runnable = options.backend == CompilationBackend::Rust && !options.for_proving;
                let definition_path = options.output_directory.join("definition.kore");
                if !runnable {
                    fs::write(definition_path, &artifacts.definition_kore)?;
                } else if let Err(error) = fs::File::options().write(true).open(definition_path)
                    && error.kind() != io::ErrorKind::NotFound
                {
                    return Err(error.into());
                }
                fs::write(
                    options.output_directory.join("syntaxDefinition.kore"),
                    &artifacts.syntax_definition_kore,
                )?;
                fs::write(
                    options.output_directory.join("macros.kore"),
                    &artifacts.macros_kore,
                )?;
                if runnable {
                    write_runnable_artifact(
                        &options.output_directory,
                        &options.common.module,
                        syntax_module,
                        loaded.definition(),
                        loaded.source_table(),
                        &artifacts.execution_definition,
                        &artifacts.configuration_variables,
                        &artifacts.execution_rewrite_order,
                        &artifacts.definition_kore,
                    )?;
                }
                Ok::<_, Box<dyn Error>>(())
            })
        },
    );
    match written {
        Ok(written) => written,
        Err(error) => {
            emit_diagnostics(&error.diagnostics);
            Err(error.into())
        }
    }
}

fn parsed_definition_for_json(
    loaded: &k_rust::outer::LoadedDefinition,
    syntax_module: &str,
) -> Result<k_rust::definition::Definition, Box<dyn Error>> {
    // The module set compilation works on (`kompile_checks::parsed_definition_modules`, which
    // states why), plus the syntax module's closure: the semantic and syntax import closures, the
    // utility modules compilation reads without an import, and entry modules whose visible
    // sentences contained no bubbles before backend-tag filtering.
    let main = loaded.resolved().main_module();

    let mut seeds = BTreeSet::from([
        main.name.clone(),
        syntax_module.to_owned(),
        WellKnownModule::KReflection.as_str().into(),
        WellKnownModule::StdinStream.as_str().into(),
        WellKnownModule::StdoutStream.as_str().into(),
        WellKnownModule::Map.as_str().into(),
    ]);
    let source_modules = loaded
        .files()
        .iter()
        .flat_map(|file| &file.modules)
        .collect::<Vec<_>>();
    let mut modules_with_visible_bubbles = source_modules
        .iter()
        .filter(|module| {
            module
                .sentences
                .iter()
                .any(|sentence| matches!(sentence, k_rust::outer::Sentence::Bubble(_)))
        })
        .map(|module| module.name.as_str())
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    loop {
        let before = modules_with_visible_bubbles.len();
        for module in &source_modules {
            if module
                .imports
                .iter()
                .any(|import| modules_with_visible_bubbles.contains(&import.module))
            {
                modules_with_visible_bubbles.insert(module.name.clone());
            }
        }
        if modules_with_visible_bubbles.len() == before {
            break;
        }
    }
    for module in source_modules {
        if !modules_with_visible_bubbles.contains(&module.name) {
            seeds.insert(module.name.clone());
        }
    }

    let mut retained = BTreeSet::new();
    for seed in seeds {
        let Some(module) = loaded.resolved().module_id(&seed) else {
            continue;
        };
        retained.insert(loaded.resolved().module(module).name.clone());
        retained.extend(
            loaded
                .resolved()
                .transitive_imports(module)
                .into_iter()
                .map(|import| loaded.resolved().module(import).name.clone()),
        );
    }
    let mut definition = loaded.definition().clone();
    definition
        .modules
        .retain(|module| retained.contains(&module.name));
    definition.attributes.set(
        AttributeKey::SyntaxModule,
        serde_json::Value::String(syntax_module.into()),
    );
    Ok(definition)
}

fn kast(options: KastOptions) -> Result<(), Box<dyn Error>> {
    if options.output == OutputFormat::Kore || options.input == KastInputArg::Pattern {
        return Err("--output kore and --input pattern read the compiled definition: pass --definition DIR, a runnable directory of `krust kcompile`, in place of DEFINITION and --module".into());
    }
    let loaded = load_definition(&options.common, Some(options.backend), None)?;
    let mut diagnostics = loaded.diagnostics().to_vec();
    diagnostics.extend(
        options
            .common
            .diagnostics
            .apply(check_definition(loaded.resolved())?),
    );
    emit_diagnostics(&diagnostics);
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error)
    {
        return Err("definition checks failed".into());
    }
    let bison_mode = if options.gen_glr_parser {
        Some(k_rust::bison::Mode::Glr)
    } else if options.gen_parser {
        Some(k_rust::bison::Mode::Lr)
    } else {
        None
    };
    if let Some(mode) = bison_mode {
        let output = options
            .program_file
            .as_deref()
            .ok_or("--gen-parser and --gen-glr-parser require an output path")?;
        let sort = parse_sort(options.sort.as_deref().expect("clap requires --sort"))?;
        return k_rust::bison::generate_parser(
            loaded.resolved(),
            &options.common.module,
            &sort,
            output,
            k_rust::bison::Options {
                mode,
                stack_max_depth: options.bison_stack_max_depth,
                artifact: k_rust::bison::Artifact::Executable,
            },
        )
        .map_err(Into::into);
    }
    let parser = ProgramParser::from_resolved(loaded.resolved(), &options.common.module)?;
    if !options.batch_cases.is_empty() || !options.batch_reject_cases.is_empty() {
        if options.output != OutputFormat::Json {
            return Err("KAST batch mode requires --output json".into());
        }
        let mut accepted = Vec::with_capacity(options.batch_cases.len());
        for case in options.batch_cases {
            let sort = parse_sort(&case.sort)
                .map_err(|error| format!("KAST batch case {:?}: {error}", case.name))?;
            let program = parser
                .parse_for_presentation(&sort, &case.expression)
                .map_err(|error| format!("KAST batch case {:?}: {error}", case.name))?;
            accepted.push((case.name, program));
        }
        let output = k_rust::kast::json::batch_to_string_pretty(
            accepted
                .iter()
                .map(|(name, program)| (name.as_str(), program.term())),
        )?;
        for case in options.batch_reject_cases {
            let sort = parse_sort(&case.sort)
                .map_err(|error| format!("KAST rejection batch case {:?}: {error}", case.name))?;
            if parser.parse(&sort, &case.expression).is_ok() {
                return Err(format!(
                    "KAST rejection batch case {:?} was unexpectedly accepted",
                    case.name
                )
                .into());
            }
        }
        println!("{output}");
        return Ok(());
    }
    let (file, source) = read_program_source(options.expression, options.program_file)?;
    let sort = parse_sort(options.sort.as_deref().expect("clap requires --sort"))?;
    let program = parser.present(parser.parse_file(&sort, &source, &file)?);
    match options.output {
        OutputFormat::Text => println!("{}", program.to_kast_text()),
        OutputFormat::Json => println!("{}", program.to_kast_json_pretty()?),
        OutputFormat::Kore => unreachable!("refused above without --definition"),
    }
    Ok(())
}

/// `kast --definition DIR`: the input read against the runnable artifact's compiled definition,
/// as `krun --definition DIR` reads it.
///
/// A program is parsed with the artifact's syntax module at `--sort`; `--output kore` prints the
/// KORE pattern it denotes at that sort, typed and converted as krun converts `$PGM`
/// (`ConfigurationAssembler::program_kore`), and `text` or `json` its KAST. A pattern is compiled
/// as `krun --pattern` compiles one, and its KORE target is printed.
fn kast_compiled(options: KastCompiledOptions) -> Result<(), Box<dyn Error>> {
    let artifact = load_runnable_artifact(&options.directory)?;
    let grammar = k_rust::kompile::ProgramGrammar::new(&artifact.frontend_definition)?;
    let (file, source) = read_program_source(options.expression, options.program_file)?;
    let pattern = match options.input {
        KastInputArg::Program => {
            let sort = parse_sort(
                options
                    .sort
                    .as_deref()
                    .ok_or("--input program requires --sort")?,
            )?;
            if options.output != OutputFormat::Kore {
                let parser =
                    ProgramParser::from_resolved(grammar.resolved(), &artifact.syntax_module)?;
                let program = parser.present(parser.parse_file(&sort, &source, &file)?);
                match options.output {
                    OutputFormat::Text => println!("{}", program.to_kast_text()),
                    OutputFormat::Json => println!("{}", program.to_kast_json_pretty()?),
                    OutputFormat::Kore => unreachable!("handled below"),
                }
                return Ok(());
            }
            let mut assembler = k_rust::kompile::ConfigurationAssembler::new(
                &grammar,
                artifact.main_module.clone(),
                artifact.syntax_module.clone(),
                &artifact.configuration_variables,
            );
            assembler
                .program_kore(&sort, &source, &file)
                .map_err(krun_configuration_error)?
        }
        KastInputArg::Pattern => {
            if options.output != OutputFormat::Kore {
                return Err("--input pattern is printed only as --output kore".into());
            }
            if options.sort.is_some() {
                return Err("--sort does not apply to --input pattern: a pattern is read as a configuration, as `krun --pattern` reads it".into());
            }
            let execution =
                k_rust::definition::ResolvedDefinition::resolve(&artifact.execution.decode()?)?;
            match compile_search_pattern(
                grammar.resolved(),
                &execution,
                &artifact.main_module,
                &source,
                command_line_pattern_attributes(&source),
            ) {
                // The KORE printed carries no list of readings, so a pattern that is its text's
                // only under a macro rule's reading is refused rather than printed under it.
                Ok(compiled) => match compiled.readings.first() {
                    Some(reading) => {
                        return Err(format!(
                            "the pattern is its macro expansion only under the reading {}={} a \
                             macro rule's parse took, and --output kore records no reading: it \
                             is refused rather than printed under that reading unrecorded",
                            reading.parameter, reading.reading
                        )
                        .into());
                    }
                    None => compiled.pattern,
                },
                Err(error) => {
                    if let CompileSearchPatternError::CellConcretization(cell_error) = &error {
                        emit_diagnostics(&cell_error.diagnostics);
                    }
                    return Err(error.into());
                }
            }
        }
    };
    println!("{}", KorePrinter::pretty(100).print_pattern(&pattern));
    Ok(())
}

fn krun(options: KrunOptions) -> Result<ExitCode, Box<dyn Error>> {
    let _trace = start_trace(options.trace.as_deref(), options.trace_aggregate.as_deref())?;
    if options.source.is_none() && options.compiled_definition.is_none() {
        return Err("a source definition or --definition DIR is required".into());
    }
    // The granted readings are read before any work: an id that is no reading of a registry
    // row, or one krust cannot take, refuses the run, naming it.
    let granted_readings = k_rust::backend::named_readings(&options.granted_readings)
        .map_err(|error| format!("--reading: {error}"))?;
    if let Some(extra) = &options.extra_input {
        return Err(format!(
            "unexpected positional argument `{}` with --definition; pass only the program file",
            extra.display()
        )
        .into());
    }
    if options.expression.is_some() && options.program_file.is_some() {
        return Err("--expression cannot be used with a program file".into());
    }
    let io = match options.output {
        KrunOutputArg::Captured => false,
        KrunOutputArg::Kore | KrunOutputArg::None => options.io.unwrap_or(options.search.is_none()),
    };
    if options.search.is_some() && options.io == Some(true) {
        return Err("--io on is supported only for ordinary execution, not search".into());
    }
    if options.output == KrunOutputArg::Captured {
        if options.io == Some(true) {
            return Err(
                "--output captured uses buffered stream semantics and cannot be combined with --io on"
                    .into(),
            );
        }
        if options.search.is_some() {
            return Err(
                "--output captured is supported only for ordinary execution, not search".into(),
            );
        }
        if options.surface_pattern.is_some() {
            return Err("--output captured cannot be combined with --pattern".into());
        }
        let names_io = |name: &str| name.strip_prefix('$').unwrap_or(name) == "IO";
        if options.config_vars.iter().any(|assignment| {
            assignment
                .split_once('=')
                .is_some_and(|(name, _)| names_io(name))
        }) || options.config_files.iter().any(|file| names_io(&file.name))
        {
            return Err(
                "--output captured owns the buffered $IO setting and cannot be combined with -c IO=VALUE or --config-file IO=PATH"
                    .into(),
            );
        }
    }
    // Read before the definition is loaded, so an unreadable file ends the run first.
    let config_file_values = read_config_files(&options.config_files)?;
    if io && options.strategy != ExecutionMode::Any {
        return Err(
            "--io on requires --strategy any; console output from alternatives is not combined"
                .into(),
        );
    }
    // The modules are loaded before the definition, so a refused one ends the run first.
    let hook_modules = HookModules::load(&options.hook_modules)?;
    let compiled = if let Some(directory) = &options.compiled_definition {
        let started = Instant::now();
        let artifact = load_runnable_artifact(directory)?;
        if let Some(requested) = &options.requested_main_module
            && requested != &artifact.main_module
        {
            return Err(format!(
                "runnable artifact main module is `{}`, not requested `{requested}`",
                artifact.main_module
            )
            .into());
        }
        if let Some(requested) = &options.syntax_module
            && requested != &artifact.syntax_module
        {
            return Err(format!(
                "runnable artifact syntax module is `{}`, not requested `{requested}`",
                artifact.syntax_module
            )
            .into());
        }
        let mut load_timings = PhaseTimings::default();
        load_timings.phases.push(PhaseTiming {
            name: "read runnable artifact",
            seconds: started.elapsed().as_secs_f64(),
            depth: 0,
        });
        KrunCompiledInput {
            main_module: artifact.main_module,
            syntax_module: artifact.syntax_module,
            frontend_definition: artifact.frontend_definition,
            execution_definition: KrunExecutionDefinition::Artifact(artifact.execution),
            configuration_variables: artifact.configuration_variables,
            execution_rewrite_order: artifact.execution_rewrite_order,
            definition_kore: artifact.definition_kore,
            timings: CompileTimings::new(
                load_timings,
                PhaseTimings::default(),
                PhaseTimings::default(),
            ),
        }
    } else {
        let common = options
            .source
            .as_ref()
            .expect("clap requires a source or compiled definition");
        if common.module.is_empty() {
            return Err("--main-module is required with a source definition".into());
        }
        // The run reads the main module (its configuration and compiled theory) and the syntax
        // module (the program grammar). The syntax module is resolved after the load, against
        // the modules backend exclusion leaves; rooting the one name that resolution looks up
        // besides the main module keeps it in the load exactly when an unselected load would
        // have it, so resolution, its fallback warning and its errors are unchanged.
        let default_syntax_module = format!("{}-SYNTAX", common.module);
        let syntax_root = options
            .syntax_module
            .as_deref()
            .unwrap_or(&default_syntax_module);
        let (mut loaded, _, load_timings) = load_definition_impl(
            common,
            Some(CompilationBackend::Rust),
            None,
            SourceLoad::Closure(&[syntax_root]),
        )?;
        let syntax_module =
            resolve_syntax_module(loaded.resolved(), options.syntax_module.as_deref())?;
        if let Some(warning) = syntax_module.fallback_warning {
            loaded.extend_diagnostics(common.diagnostics.apply(vec![warning]));
        }
        let builtin_source_prefixes = common.builtin_source_prefixes();
        let hook_namespaces = hook_modules.hook_namespaces(CompilationBackend::Rust, None)?;
        let mut compile_timings = PhaseTimings::default();
        let artifacts = match compile_timings.span(|timings| {
            compile_loaded_definition_with_timings(
                &loaded,
                CompileOptions {
                    backend: CompilationBackend::Rust,
                    hook_namespaces: hook_namespaces.clone(),
                    diagnostics: common.diagnostics,
                    builtin_source_prefixes,
                    ..CompileOptions::default()
                },
                timings,
            )
        }) {
            Ok(artifacts) => artifacts,
            Err(error) => {
                emit_diagnostics(&error.diagnostics);
                // A failed compile ends the run: its timings document holds the phases that
                // ran, and every execution field is zero because nothing executed.
                let written = KrunTimings {
                    compile: CompileTimings::new(
                        load_timings,
                        compile_timings,
                        PhaseTimings::default(),
                    ),
                    program_parse_seconds: 0.0,
                    config_vars_parse_seconds: 0.0,
                    internalize_seconds: 0.0,
                    execute_seconds: 0.0,
                    output_seconds: 0.0,
                    hook_modules: hook_modules.reports().to_vec(),
                }
                .write(options.timings.as_deref());
                return finish_with_timings(Err(error.into()), written);
            }
        };
        emit_diagnostics(&artifacts.diagnostics);
        KrunCompiledInput {
            main_module: common.module.clone(),
            syntax_module: syntax_module.name,
            frontend_definition: loaded.into_definition(),
            execution_definition: KrunExecutionDefinition::Built(artifacts.execution_definition),
            configuration_variables: artifacts.configuration_variables,
            execution_rewrite_order: artifacts.execution_rewrite_order,
            definition_kore: artifacts.definition_kore,
            timings: CompileTimings::new(load_timings, compile_timings, PhaseTimings::default()),
        }
    };

    let program_parse_phase =
        tracing::info_span!("phase", name = tracing::field::display("program_parse")).entered();
    let started = Instant::now();
    // The program is the value of `$PGM`. A program that is passed (an expression or a file)
    // is parsed and checked whether or not the definition declares `$PGM`. When none is
    // passed, a definition that declares `$PGM` takes it from standard input, and one that
    // declares none has nothing for a program to bind: it runs from its configuration
    // variables alone and never reads standard input for a program.
    let program_supplied = options.expression.is_some() || options.program_file.is_some();
    let program_uses_stdin = options.expression.is_none()
        && options
            .program_file
            .as_deref()
            .is_none_or(|path| path == Path::new("-"));
    let definition = KrunDefinition {
        main_module: &compiled.main_module,
        syntax_module: &compiled.syntax_module,
        frontend_definition: &compiled.frontend_definition,
        configuration_variables: &compiled.configuration_variables,
        execution_rewrite_order: &compiled.execution_rewrite_order,
        definition_kore: &compiled.definition_kore,
    };
    // One resolution of the program grammar serves the search pattern and every input of the
    // initial configuration.
    let program_grammar = definition.program_grammar()?;
    let compiled_surface_pattern = if let Some(contents) = options.surface_pattern.as_deref() {
        let execution_resolved = compiled.execution_definition.resolve()?;
        let attributes = command_line_pattern_attributes(contents);
        match compile_search_pattern(
            program_grammar.resolved(),
            &execution_resolved,
            &compiled.main_module,
            contents,
            attributes,
        ) {
            Ok(pattern) => Some(pattern),
            Err(error) => {
                if let CompileSearchPatternError::CellConcretization(cell_error) = &error {
                    emit_diagnostics(&cell_error.diagnostics);
                }
                return Err(error.into());
            }
        }
    } else {
        None
    };
    let match_target_source =
        select_match_target_source(options.search.as_ref(), compiled_surface_pattern);
    // The binding steps below are `KrunAssembler::assemble`'s, in its order (`k_rust::krun`),
    // taken one by one around the timing phases and the `NAME=VALUE` split of each `-c`.
    let mut assembler = definition.assembler(&program_grammar);
    let program_bound = assembler.binds_program(program_supplied);
    if program_bound {
        let (file, source) = read_program_source(options.expression, options.program_file)?;
        let start_sort = parse_sort(&options.sort)?;
        let program = ProgramText {
            text: &source,
            file: &file,
            from_standard_input: program_uses_stdin,
        };
        assembler
            .program(&start_sort, &program)
            .map_err(krun_configuration_error)?;
    }
    let program_parse_seconds = started.elapsed().as_secs_f64();
    drop(program_parse_phase);
    let config_vars_parse_phase =
        tracing::info_span!("phase", name = tracing::field::display("config_vars_parse")).entered();
    let started = Instant::now();
    for assignment in &options.config_vars {
        let (name, source) = assignment.split_once('=').ok_or_else(|| {
            format!("invalid configuration variable `{assignment}`; expected NAME=VALUE")
        })?;
        assembler
            .bind(name, source)
            .map_err(krun_configuration_error)?;
    }
    // A `--config-file` value is bound as a `-c` value is, after every `-c`; a name bound twice,
    // by either flag, is the assembler's `Duplicate` error whatever the order.
    for (name, source) in &config_file_values {
        assembler
            .bind(name, source)
            .map_err(krun_configuration_error)?;
    }
    assembler
        .bind_stream_defaults(io, || {
            if std::io::stdin().is_terminal() {
                eprintln!(
                    "note: reading standard input into $STDIN until end of file (--io off); \
                     redirect from /dev/null or end the input with Ctrl-D"
                );
            }
            read_stdin_for_stream().map_err(Box::<dyn Error>::from)
        })
        .map_err(|error| match error.downcast::<ConfigurationError>() {
            Ok(error) => krun_configuration_error(*error),
            Err(error) => error,
        })?;
    let initial = assembler.finish().map_err(krun_configuration_error)?;
    let config_vars_parse_seconds = started.elapsed().as_secs_f64();
    drop(config_vars_parse_phase);

    let definition_parse_started = Instant::now();
    let syntax = {
        let _definition_parse_phase = tracing::info_span!(
            "phase",
            name = tracing::field::display("parse_kore_definition")
        )
        .entered();
        definition.parse_kore()?
    };
    let definition_parse_seconds = definition_parse_started.elapsed().as_secs_f64();
    // The console's input; `None` runs without a console (`--io off`). A run in which no
    // console read can occur takes no console input, so it is given none instead of waiting
    // for standard input to end (`docs/compatibility.md`, "Whenever a run takes console input").
    let execution_input = if !io {
        None
    } else if reads_console_input(&syntax, &initial.pattern) {
        if std::io::stdin().is_terminal() {
            eprintln!(
                "note: pre-buffering standard input until end of file (--io on batch mode); \
                 end the input with Ctrl-D"
            );
        }
        Some(read_stdin_for_stream()?)
    } else {
        Some(Vec::new())
    };

    #[cfg(any(debug_assertions, feature = "kompile-invariant-checks"))]
    {
        // Assembly has erased individual binding origins; this boundary identifies the
        // initial configuration as a whole. Keep the debug checker outside phase timings.
        let kore_main_module = definition.kore_main_module();
        k_rust::kompile::assert_frontend_pattern(
            &syntax,
            &kore_main_module,
            &initial.pattern,
            "krun initial configuration ($PGM and configuration bindings)",
        );
        if let Some(MatchTargetSource::Surface(surface)) = &match_target_source {
            k_rust::kompile::assert_frontend_pattern(
                &syntax,
                &kore_main_module,
                &surface.pattern,
                "krun surface pattern",
            );
        }
    }

    let internalize_phase =
        tracing::info_span!("phase", name = tracing::field::display("internalize")).entered();
    let started = Instant::now();
    let backend = definition.internalize_with_hook_table(&syntax, hook_modules.table())?;
    for warning in k_rust::backend::execution::value_claim_warnings(&backend) {
        eprintln!("{warning}");
    }
    // The sentences of the text's own that could leave it no model are read once, at the load,
    // from the text the definition was loaded from: one decided false answers "no model", and
    // otherwise the run refuses at the first not decided that refuses unless it decides that the
    // text has no model (`execution::withheld`).
    let main_module = backend.main_module().to_string();
    if !syntax
        .modules
        .iter()
        .any(|module| module.name == main_module)
    {
        return Err(format!("the compiled text has no module {main_module} to read").into());
    }
    // The start is read with them: a symbol it applies is applied as an axiom applies it.
    let text = k_rust::backend::execution::TextAnswer::of(k_rust::whole_text::read_sentences_from(
        &syntax,
        &main_module,
        &backend,
        Some(&initial.pattern),
    ))
    .in_mode(options.reading_mode, &granted_readings);
    // The theory's no model that rests on a reading, answered before the run whatever the
    // configuration holds and before a granted reading the load contradicts, as the direct route
    // answers it (`execution::TextAnswer::over_theory`).
    text.over_theory(k_rust::direct_answer::theory_no_model(
        &syntax,
        &main_module,
        &backend,
        k_rust::backend::ReadingModeArg::of(options.reading_mode),
        &granted_readings,
    )?)
    .map_err(|answer| answer as Box<dyn Error>)?;
    granted_readings_apply(&granted_readings, backend.load_readings(), || text.clone())?;
    // The initial configuration is prepared and run on the stack the backend measures for it.
    let (output, backend, internalize_seconds, execute_seconds) = with_initial_term(
        backend,
        &initial,
        options.reading_mode,
        |backend, term: InitialTerm| -> Result<_, Box<dyn Error>> {
            let match_target = match match_target_source {
                Some(MatchTargetSource::Surface(compiled)) => {
                    Some(prepare_backend_match_target(&backend, compiled)?)
                }
                Some(MatchTargetSource::KoreFile(path)) => {
                    debug_assert_eq!(
                        options
                            .search
                            .as_ref()
                            .and_then(|search| search.pattern.as_ref()),
                        Some(&path)
                    );
                    None
                }
                None => None,
            };
            let internalize_seconds = definition_parse_seconds + started.elapsed().as_secs_f64();
            drop(internalize_phase);
            let execute_phase =
                tracing::info_span!("phase", name = tracing::field::display("execute")).entered();
            let started = Instant::now();
            let mut backend = Backend::from_internalized(backend, options.smt)?;
            let start_readings = term.start_readings();
            let output = backend.run_cli(
                None,
                vec![term.pattern],
                BackendRunOptions {
                    depth: options.depth,
                    max_simplification_iterations: options.max_simplification_iterations,
                    breadth_limit: options.breadth_limit,
                    execute_to_branch: options.execute_to_branch,
                    cut_point_rules: options.cut_point_rules,
                    terminal_rules: options.terminal_rules,
                    strategy: options.strategy,
                    search: options.search,
                    match_target,
                    function_symbols: term.function_symbols,
                    stop_leaves: None,
                    step_timeout: options.step_timeout,
                    moving_average_timeout: options.moving_average_timeout,
                    capture_stdout: options.output == KrunOutputArg::Captured,
                    execution_input,
                    start_readings,
                    request_literals: term.request_literals,
                    reading_mode: options.reading_mode,
                    named_readings: granted_readings,
                    text,
                },
            )?;
            let execute_seconds = started.elapsed().as_secs_f64();
            drop(execute_phase);
            Ok((output, backend, internalize_seconds, execute_seconds))
        },
    )?;
    let output_phase =
        tracing::info_span!("phase", name = tracing::field::display("output")).entered();
    let started = Instant::now();
    if options.output == KrunOutputArg::Kore
        && output.live_transcript.as_ref().is_some_and(|transcript| {
            transcript
                .iter()
                .any(|entry| entry.descriptor == 1 && !entry.bytes.is_empty())
        })
    {
        return Err(
            "--io on produced console stdout; use --output none so program output remains separate from KORE result rendering"
                .into(),
        );
    }
    if let Some(transcript) = &output.live_transcript {
        deliver_console_transcript(transcript)?;
    }
    match options.output {
        KrunOutputArg::Kore => output
            .pattern
            .with_source(|source| write_kore_result(source, None))?,
        KrunOutputArg::Captured => {
            io::stdout().lock().write_all(
                output
                    .captured_stdout
                    .as_deref()
                    .expect("captured output was requested and validated"),
            )?;
        }
        KrunOutputArg::None => {}
    }
    let output_seconds = started.elapsed().as_secs_f64();
    drop(output_phase);
    KrunTimings {
        compile: compiled.timings,
        program_parse_seconds,
        config_vars_parse_seconds,
        internalize_seconds,
        execute_seconds,
        output_seconds,
        hook_modules: hook_modules.reports().to_vec(),
    }
    .write(options.timings.as_deref())?;
    let exit_code = ExitCode::from(output.exit_code);
    // The result and the timings are written, and the process exits once `main` returns.
    // `_trace` still drops normally: it finishes the trace and aggregate files.
    // Borrowers are released before what they borrow.
    release_at_exit(assembler);
    release_at_exit(program_grammar);
    release_at_exit((
        compiled.frontend_definition,
        compiled.execution_definition,
        compiled.definition_kore,
    ));
    release_at_exit(syntax);
    release_at_exit(backend);
    release_at_exit(output);
    Ok(exit_code)
}

/// Leave a value allocated until the process exits instead of dropping it.
///
/// The operating system reclaims all of a process's memory when it exits, so walking and freeing
/// a definition-sized structure just before that has no observable effect and only takes time.
/// Callers pass only values whose drop does nothing but free memory: no file, buffered writer,
/// child process, temporary directory, lock, or trace guard is reachable from them. A command
/// calls this only after writing all of its output, right before returning to `main`.
fn release_at_exit<T>(value: T) {
    std::mem::forget(value);
}

/// A `--config-file NAME=PATH` argument: the variable `NAME` (with or without its `$`) takes the
/// contents of the file at `PATH`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ConfigFile {
    name: String,
    path: PathBuf,
}

/// Split a `--config-file` argument at its first `=`: a name has no `=`, a path may.
fn parse_config_file(argument: &str) -> Result<ConfigFile, String> {
    let (name, path) = argument
        .split_once('=')
        .ok_or_else(|| format!("expected NAME=PATH, not `{argument}`"))?;
    Ok(ConfigFile {
        name: name.to_owned(),
        path: PathBuf::from(path),
    })
}

/// Each `--config-file` variable's name and value: the file's whole contents, which must be
/// UTF-8, unchanged.
fn read_config_files(files: &[ConfigFile]) -> Result<Vec<(String, String)>, Box<dyn Error>> {
    files
        .iter()
        .map(|file| {
            let bytes = fs::read(&file.path).map_err(|error| {
                format!(
                    "cannot read configuration file `{}` for `{}`: {error}",
                    file.path.display(),
                    file.name
                )
            })?;
            let value = String::from_utf8(bytes).map_err(|error| {
                format!(
                    "configuration file `{}` for `{}` is not UTF-8: {}",
                    file.path.display(),
                    file.name,
                    error.utf8_error()
                )
            })?;
            Ok((file.name.clone(), value))
        })
        .collect()
}

/// Phrase a configuration error in terms of krun's arguments: the program argument binds
/// `$PGM`, and `-c NAME=VALUE` (or `--config-file NAME=PATH`) binds every other variable.
fn krun_configuration_error(error: ConfigurationError) -> Box<dyn Error> {
    match error {
        ConfigurationError::ProgramVariable => {
            "$PGM is supplied by the program argument and cannot be set with -c or --config-file"
                .into()
        }
        ConfigurationError::Missing { names } => format!(
            "{}; pass {}",
            ConfigurationError::Missing {
                names: names.clone()
            },
            names
                .iter()
                .map(|name| match name.as_str() {
                    "$PGM" => "a program".to_owned(),
                    name => format!("`-c {}=VALUE`", name.trim_start_matches('$')),
                })
                .collect::<Vec<_>>()
                .join(" and ")
        )
        .into(),
        error => error.into(),
    }
}

/// Whether a run of `krun`, `kore-exec` or `kprove` takes its granted readings `granted` over a
/// load that read `load_readings`, over a text that answers as `text` says (read only where a
/// granted reading conflicts). A granted reading the load contradicts is refused before the run,
/// the load's verdicts resting on its own reading, unless the text answers first: the text's
/// sentences are read from the text by the load's own readings, and a sentence decided false of
/// every model leaves the text no model under every reading, the conflicting one included, while
/// one not decided whose form refuses refuses whatever the request asks
/// (`execution::TextAnswer::over_refusal`, which keeps the conflict as secondary information).
fn granted_readings_apply(
    granted: &k_rust_backend::open_point::NamedReadings,
    load_readings: &[k_rust_backend::open_point::ParameterReading],
    text: impl FnOnce() -> k_rust::backend::execution::TextAnswer,
) -> Result<(), Box<dyn Error>> {
    k_rust::backend::named_readings_apply(granted, load_readings)
        .map_err(|error| text().over_refusal(format!("--reading: {error}")) as Box<dyn Error>)
}

/// The theory's answer to a request of `kore-implies`, `kore-get-model` or `kprove`, before the
/// request's own work and whatever its own verdict would be, as `krun`'s and `kore-exec`'s run
/// answers it (`execution::TextAnswer::over_theory`): `theory` is what the theory answers in the
/// request's reading mode under its granted readings (`direct_answer::theory_no_model`). Where the theory has no model
/// every claim holds vacuously and no model exists: an `invalid` implication, a `Sat` model or
/// a disproof there is a wrong value, and a `valid` implication, an `Unsat` predicate or a proof
/// answered without saying "no model" loses the record of the readings that no model rests on
/// (k-rust-a8, THEORYROUTES, 2026-12-05). So "no model" stands, recording them, and a strict
/// request stops at the point they read. `text` is the text's answer as read
/// (`TextAnswer::of`), which this reads in `mode` under `named` only where the theory answers.
///
/// A sentence of the text's own decided false of every model answers "no model" first, whatever
/// the theory answers and whatever the verdict would be (`TextAnswer::decided_no_model`): a
/// `valid` implication, an `Unsat` predicate or a proof holds vacuously there, and "no model"
/// is the information the request is owed (k-rust-a8, THEORYROUTES-2 ruling 1, 2026-12-05). It
/// rests on no reading, so it is read before `in_mode`, which records none for it. `kprove`
/// calls this only where the theory answers, and reads the sentence decided false after a
/// granted reading the load contradicts, so its "no model" keeps that conflict as secondary
/// information (`granted_readings_apply`).
fn theory_answers(
    theory: Option<k_rust::direct_answer::DirectRecord>,
    text: &k_rust::backend::execution::TextAnswer,
    mode: k_rust_backend::open_point::ReadingMode,
    named: &k_rust_backend::open_point::NamedReadings,
) -> Result<(), Box<dyn Error>> {
    text.decided_no_model()
        .map_err(|answer| answer as Box<dyn Error>)?;
    if theory.is_none() {
        return Ok(());
    }
    text.clone()
        .in_mode(mode, named)
        .over_theory(theory)
        .map_err(|answer| answer as Box<dyn Error>)
}

/// The whole text's answer before a request that simplifies or matches over the theory of the
/// backend's main module in the reading mode `mode` (`kore-simplify`, `kore-match-disjunction`),
/// as it answers `kore-get-model` before its search ([`theory_answers`], then the text's
/// refusal). A step a sentence of the text supports stays a consequence of the theory where more
/// sentences hold, but a step taken because no sentence is read that says otherwise (t396's
/// apartness, "no equation covers so no value", an overload's clean side) is not, and neither
/// request says which steps it took. So a sentence not read, or a no-junk hazard, refuses the
/// request whatever it would answer (k-rust-a8's ruling (B) of 2026-12-05, lane FACADEWATCH, the
/// minimal form; keeping the monotonic steps and withholding only the absence-based ones is left
/// for later).
fn text_answers_simplification(
    backend: &Backend,
    mode: k_rust_backend::open_point::ReadingMode,
) -> Result<(), Box<dyn Error>> {
    let none = k_rust_backend::open_point::NamedReadings::default();
    let text = k_rust::backend::execution::TextAnswer::of(backend.text_sentences(None)?);
    theory_answers(
        backend.theory_no_model(None, mode, &none)?,
        &text,
        mode,
        &none,
    )?;
    text.in_mode(mode, &none)
        .presuming_a_model()
        .map_err(|withheld| -> Box<dyn Error> { withheld })
}

fn kore_exec(options: KoreExecArgs) -> Result<ExitCode, Box<dyn Error>> {
    // The readings the initial pattern rests on and the granted readings are read before any
    // work: a pair or an id that is no reading of a registry row refuses the run, naming it.
    let start_readings = match &options.start_readings {
        None => Vec::new(),
        Some(path) => {
            let text = fs::read_to_string(path).map_err(|error| {
                format!("--start-readings: cannot read {}: {error}", path.display())
            })?;
            let pairs: Vec<k_rust::backend::StartReadingArg> = serde_json::from_str(&text)
                .map_err(|error| {
                    format!(
                        "--start-readings: {} is no JSON array of {{\"parameter\", \"reading\"}} \
                         objects: {error}",
                        path.display()
                    )
                })?;
            k_rust::backend::request_start_readings(&pairs)
                .map_err(|error| format!("--start-readings: {error}"))?
        }
    };
    let granted_readings = k_rust::backend::named_readings(&options.granted_readings)
        .map_err(|error| format!("--reading: {error}"))?;
    let definition_source = fs::read_to_string(&options.definition)?;
    let definition = parse_kore_definition(&definition_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse KORE definition {}: {error}",
                options.definition.display()
            ),
        )
    })?;
    let construction_module = definition
        .modules
        .iter()
        .any(|module| module.name == options.module)
        .then(|| options.module.clone())
        .or_else(|| definition.modules.last().map(|module| module.name.clone()))
        .ok_or_else(|| io::Error::other("KORE definition has no modules"))?;
    let backend_options = options.smt.options();
    let mut backend = Backend::from_definition(definition, construction_module, backend_options)?;
    for path in &options.added_modules {
        let source = fs::read_to_string(path)?;
        parse_kore_module(&source).map_err(|error| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "could not parse added KORE module {}: {error}",
                    path.display()
                ),
            )
        })?;
        backend.add_module(&source, true)?;
    }
    let definition = backend.select_definition(Some(&options.module))?;
    // The sentences of the text's own (the added modules' included) that could leave it no
    // model, read once at the load: one decided false answers "no model", and otherwise the run
    // refuses at the first not decided that refuses unless it decides that the text has no
    // model (`execution::withheld`). The initial pattern is read with them, a symbol it applies
    // applied as an axiom applies it; one that does not decode is refused after them, as before.
    let initial = load_kore_syntax(&options.pattern, "initial");
    let text = k_rust::backend::execution::TextAnswer::of(
        backend.text_sentences_from(Some(&options.module), initial.as_ref().ok())?,
    )
    .in_mode(options.readings.mode(), &granted_readings);
    // The theory's no model that rests on a reading, answered before the run whatever the
    // pattern holds and before a granted reading the load contradicts, as the direct route
    // answers it (`execution::TextAnswer::over_theory`).
    text.over_theory(backend.theory_no_model(
        Some(&options.module),
        options.readings.mode(),
        &granted_readings,
    )?)
    .map_err(|answer| answer as Box<dyn Error>)?;
    granted_readings_apply(&granted_readings, definition.load_readings(), || {
        text.clone()
    })?;
    let function_symbols = definition.function_symbol_names();
    let search = options.search.into_options();
    // The input patterns are as deep as their files, which nothing bounds: verifying,
    // internalizing, executing and printing them recurse over them, and so do the drops of the
    // internal terms built from them. All of it runs on a stack the backend measures from the
    // patterns read so far and the definition, which refuses a pattern too deep for any stack
    // it provides. The initial pattern is verified before the search pattern is read, as each
    // is needed.
    let too_deep = |error| format!("the input patterns are too deep for the backend: {error}");
    let initial = initial?;
    let zone = definition.operation_depth(&[&initial]);
    k_rust_backend::nesting::with_stack(zone, || -> Result<ExitCode, Box<dyn Error>> {
        let (initial, request_literals) =
            backend.internalize_executable(Some(&options.module), &initial)?;
        let search_pattern = search
            .as_ref()
            .and_then(|search| search.pattern.as_deref())
            .map(|path| load_kore_syntax(path, "search"))
            .transpose()?;
        let zone = zone.max(definition.operation_depth(&search_pattern.iter().collect::<Vec<_>>()));
        drop(search_pattern);
        k_rust_backend::nesting::with_stack(zone, || -> Result<ExitCode, Box<dyn Error>> {
            let output = backend.run_cli(
                Some(&options.module),
                initial,
                BackendRunOptions {
                    depth: options.depth.unwrap_or(u64::MAX),
                    max_simplification_iterations: options
                        .max_simplification_iterations
                        .unwrap_or(DEFAULT_MAX_SIMPLIFICATION_ITERATIONS),
                    breadth_limit: options.breadth_limit,
                    execute_to_branch: options.execute_to_branch,
                    cut_point_rules: options.cut_point_rules.into_iter().collect(),
                    terminal_rules: options.terminal_rules.into_iter().collect(),
                    strategy: options.strategy.into(),
                    search,
                    match_target: None,
                    function_symbols,
                    stop_leaves: options.stop_leaves,
                    step_timeout: options.timeout.timeout(),
                    moving_average_timeout: options.timeout.moving_average,
                    capture_stdout: false,
                    execution_input: None,
                    request_literals,
                    // The readings the pattern's content rests on, as the caller states them
                    // (`--start-readings`); none when the pattern is as written.
                    start_readings,
                    reading_mode: options.readings.mode(),
                    named_readings: granted_readings,
                    text,
                },
            )?;
            output
                .pattern
                .with_source(|source| write_kore_result(source, options.output.as_deref()))?;
            Ok(ExitCode::from(output.exit_code))
        })
        .map_err(too_deep)?
    })
    .map_err(too_deep)?
}

fn kore_rpc(options: KoreRpcArgs) -> Result<(), Box<dyn Error>> {
    let definition_source = fs::read_to_string(&options.definition)?;
    let definition = parse_kore_definition(&definition_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse KORE definition {}: {error}",
                options.definition.display()
            ),
        )
    })?;
    let backend = Backend::from_definition(definition, options.module, options.smt.options())?;
    let reading_mode = match options.readings.mode() {
        k_rust_backend::open_point::ReadingMode::Strict => k_rust::backend::ReadingModeArg::Strict,
        k_rust_backend::open_point::ReadingMode::Default => {
            k_rust::backend::ReadingModeArg::Default
        }
    };
    rpc::serve(backend, (options.host.as_str(), options.port), reading_mode)
}

fn kore_simplify(options: KoreSimplifyArgs) -> Result<(), Box<dyn Error>> {
    let definition_source = fs::read_to_string(&options.definition)?;
    let definition = parse_kore_definition(&definition_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse KORE definition {}: {error}",
                options.definition.display()
            ),
        )
    })?;
    let mut backend = Backend::from_definition(definition, &options.module, options.smt.options())?;
    let syntax = load_kore_syntax(&options.pattern, "simplification")?;
    let mode = options.readings.mode();
    text_answers_simplification(&backend, mode)?;
    match backend.simplify_kore_reading(None, &syntax, Admission::Verified, mode)? {
        // The simplification took no reading of a parameter a step depends on (strict mode, or
        // an undecided parameter): no simplified form is the answer, so nothing is written.
        k_rust_backend::open_point::RequestAnswer::Open(points) => {
            Err(k_rust::backend::simplification::open_halt_message(points).into())
        }
        k_rust_backend::open_point::RequestAnswer::Answered { value, readings } => {
            // The output is the pattern alone, so the readings it rests on go to the readings
            // report (`--report-readings`), and a reading that is not decided is also a warning,
            // once per reading (`k_rust::backend::readings`).
            for reading in &readings {
                if !k_rust::backend::readings::take(*reading) {
                    continue;
                }
                eprintln!(
                    "warning: the simplification took the reading {} of the open parameter {}, its default; under another reading the result may differ (--strict-readings stops at a step depending on {}, taking no reading of it)",
                    reading.reading, reading.parameter, reading.parameter
                );
            }
            write_kore_result(&value, options.output.as_deref())
        }
    }
}

fn kore_get_model(options: KoreGetModelArgs) -> Result<(), Box<dyn Error>> {
    let definition_source = fs::read_to_string(&options.definition)?;
    let definition = parse_kore_definition(&definition_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse KORE definition {}: {error}",
                options.definition.display()
            ),
        )
    })?;
    let mut backend = Backend::from_definition(definition, &options.module, options.smt.options())?;
    let syntax = load_kore_syntax(&options.pattern, "model")?;
    // `kore-get-model` takes no reading mode and names no readings (no `--strict-readings`, no
    // `--reading`, and `KRUST_READING_MODE` is not read): its search for a model is a default
    // one by its contract, so the theory and the text answer it in default mode, as
    // `TextAnswer::in_mode` reads it there.
    let default = k_rust_backend::open_point::ReadingMode::Default;
    let none = k_rust_backend::open_point::NamedReadings::default();
    let text = k_rust::backend::execution::TextAnswer::of(backend.text_sentences(None)?);
    // A sentence of the text's own decided false, then the theory's no model that rests on a
    // reading, answer before the search, whatever its answer would be: `Unsat` there loses the
    // record of the no model (`theory_answers`).
    theory_answers(
        backend.theory_no_model(None, default, &none)?,
        &text,
        default,
        &none,
    )?;
    let model = backend.model_for(None, &syntax, Admission::Verified)?;
    // A `Sat` answer claims a model of the text in which the predicate holds: a sentence not
    // decided that refuses refuses it (`execution::TextAnswer`). `Unsat` and `Unknown` presume
    // no model, and stand over it.
    if matches!(model.0, ModelResult::Sat(_)) {
        text.in_mode(default, &none)
            .presuming_a_model()
            .map_err(|withheld| -> Box<dyn Error> { withheld })?;
    }
    let solver = SolverReport::of(options.smt.options());
    let output = model_output(model.0, model.1.as_ref(), &solver)?;
    if let Some(path) = options.output {
        fs::write(path, output)?;
    } else {
        println!("{output}");
    }
    Ok(())
}

/// `kore-get-model`'s document: the answer, the model when there is one, and the solver that
/// decided it (`solver`, k-rust's solver record).
fn model_output(
    result: ModelResult,
    result_sort: Option<&BackendSort>,
    solver: &SolverReport,
) -> Result<String, Box<dyn Error>> {
    let (satisfiable, substitution) = match result {
        ModelResult::Sat(substitution) => {
            let pattern = result_sort.and_then(|sort| model_substitution(&substitution, sort));
            ("Sat", pattern)
        }
        ModelResult::Unsat => ("Unsat", None),
        ModelResult::Unknown(_) => ("Unknown", None),
    };
    let mut output = serde_json::json!({ "satisfiable": satisfiable, "solver": solver });
    if let Some(substitution) = substitution {
        output["substitution"] = kore_json::to_value(&substitution)?;
    }
    Ok(k_rust_kore::json_tree::to_string_pretty(&output)?)
}

fn kore_implies(options: KoreImpliesArgs) -> Result<(), Box<dyn Error>> {
    // Real compiled configurations can contain patterns hundreds of nodes deep. Keep the entire
    // decode/verify/drop lifecycle on a suitably sized stack instead of overflowing the platform's
    // relatively small main-thread stack.
    #[cfg(feature = "measure")]
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    let worker = std::thread::Builder::new()
        .name("krust-kore-implies".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            #[cfg(feature = "measure")]
            let _merge = k_rust_kore::measure::MergeOnDrop;
            #[cfg(feature = "measure")]
            let result = tracing::dispatcher::with_default(&dispatch, || {
                kore_implies_inner(options).map_err(sendable_answer)
            });
            #[cfg(not(feature = "measure"))]
            let result = kore_implies_inner(options).map_err(sendable_answer);
            result
        })?;
    match worker.join() {
        Ok(Ok(())) => Ok(()),
        Ok(Err(error)) => Err(error),
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

/// An error of a command's worker thread, carried to `main`: the text's "no model" and its
/// refusal keep their types, by which `main` gives them their statuses; any other is its text.
fn sendable_answer(error: Box<dyn Error>) -> Box<dyn Error + Send + Sync> {
    match error.downcast::<k_rust::backend::execution::NoModel>() {
        Ok(no_model) => no_model,
        Err(error) => match error.downcast::<k_rust::backend::execution::UndecidedText>() {
            Ok(undecided) => undecided,
            Err(error) => error.to_string().into(),
        },
    }
}

fn kore_implies_inner(options: KoreImpliesArgs) -> Result<(), Box<dyn Error>> {
    let definition_source = fs::read_to_string(&options.definition)?;
    let definition = parse_kore_definition(&definition_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse KORE definition {}: {error}",
                options.definition.display()
            ),
        )
    })?;
    let mut backend = Backend::from_definition(definition, &options.module, options.smt.options())?;
    let antecedent_syntax = load_kore_syntax(&options.antecedent, "antecedent")?;
    let consequent_syntax = load_kore_syntax(&options.consequent, "consequent")?;
    // The text answers in the check's own reading mode (`TextAnswer::in_mode`): a strict check
    // stops where the text's answer rests on a reading it does not take. `kore-implies` names no
    // readings.
    let mode = options.readings.mode();
    let none = k_rust_backend::open_point::NamedReadings::default();
    let text = k_rust::backend::execution::TextAnswer::of(backend.text_sentences(None)?);
    // A sentence of the text's own decided false, then the theory's no model that rests on a
    // reading, answer before the check, whatever its verdict would be: `invalid` there is a
    // wrong value, and `valid` loses the record of the no model (`theory_answers`).
    theory_answers(
        backend.theory_no_model(None, mode, &none)?,
        &text,
        mode,
        &none,
    )?;
    let (verdict, result_sort) = match backend.implies_kore_reading(
        None,
        &antecedent_syntax,
        &consequent_syntax,
        Admission::Verified,
        options.readings.mode(),
    )? {
        // The check took no reading of a parameter a step depends on (strict mode, or an
        // undecided parameter): no verdict is the answer, so nothing is written.
        k_rust_backend::open_point::RequestAnswer::Open(points) => {
            return Err(match points.single() {
                Some(point) => format!(
                    "the implication check stopped at a step depending on {parameter}, taking no reading of it (open-point halt open({parameter}))",
                    parameter = point.parameter_name()
                ),
                None if points.is_joint() => format!(
                    "the implication check stopped at a step needing a reading of every one of {points}, taking no reading of any (open-point halt open({points}))"
                ),
                None => format!(
                    "the implication check stopped at a step depending on {points} together, taking no reading of any (open-point halt open({points}))"
                ),
            }
            .into());
        }
        k_rust_backend::open_point::RequestAnswer::Answered { value, readings } => {
            // The readings the verdict rests on go to the readings report (`--report-readings`),
            // and a reading that is not decided is also a warning, once per reading.
            for reading in &readings {
                if !k_rust::backend::readings::take(*reading) {
                    continue;
                }
                eprintln!(
                    "warning: the implication check took the reading {} of the open parameter {}, its default; under another reading the status may differ (--strict-readings stops at a step depending on {}, taking no reading of it)",
                    reading.reading, reading.parameter, reading.parameter
                );
            }
            value
        }
    };
    // An `invalid` verdict claims a countermodel: an instance of the antecedent outside the
    // consequent in a model of the text: a sentence of the text's own not decided that refuses
    // refuses it (`execution::TextAnswer`; a sentence decided false and the theory's no model
    // resting on a reading have answered above). A valid implication holds in every model,
    // vacuously where there is none, and an indeterminate one claims nothing, so both stand over
    // the refusal.
    if matches!(
        verdict,
        k_rust_backend::implication::ImplicationVerdict::Invalid { .. }
    ) {
        text.in_mode(mode, &none)
            .presuming_a_model()
            .map_err(|withheld| -> Box<dyn Error> { withheld })?;
    }
    let output = k_rust::backend::implication::cli_output(
        &antecedent_syntax,
        &consequent_syntax,
        &result_sort,
        verdict,
    )?;
    if let Some(path) = options.output {
        fs::write(path, output)?;
    } else {
        println!("{output}");
    }
    Ok(())
}

fn kore_match_disjunction_command(options: KoreMatchDisjunctionArgs) -> Result<(), Box<dyn Error>> {
    let definition_source = fs::read_to_string(&options.definition)?;
    let definition = parse_kore_definition(&definition_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse KORE definition {}: {error}",
                options.definition.display()
            ),
        )
    })?;
    let mut backend = Backend::from_definition(definition, &options.module, options.smt.options())?;
    // `kore-match-disjunction` takes no reading mode: its match is a default one.
    text_answers_simplification(&backend, k_rust_backend::open_point::ReadingMode::Default)?;
    let definition = backend.select_definition(None)?;
    let function_symbols = definition.function_symbol_names();

    let target_source = fs::read_to_string(&options.pattern)?;
    let target = kore_validity::pattern_from_text(&target_source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse match pattern {}: {error}",
                options.pattern.display()
            ),
        )
    })?;
    // As in `kore_exec`: each pattern, the internal terms built from it, the match and its
    // output run on a stack the backend measures from the patterns read so far and the
    // definition. The target is verified before the disjunction is read, as each is needed.
    let too_deep = |error| format!("the input patterns are too deep for the backend: {error}");
    let zone = definition.operation_depth(&[&target]);
    k_rust_backend::nesting::with_stack(zone, || -> Result<(), Box<dyn Error>> {
        let target = backend.with_solver(None, |definition, _| {
            definition
                .verify_standalone_pattern(&target, &[])
                .and_then(|admitted| admitted.as_match_target().internalize_pattern())
                .map_err(|error| BackendError::new(error.to_string()))
        })?;

        let disjunction_source = fs::read_to_string(&options.disjunction)?;
        let disjunction =
            kore_validity::pattern_from_text(&disjunction_source).map_err(|error| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "could not parse configuration disjunction {}: {error}",
                        options.disjunction.display()
                    ),
                )
            })?;
        let zone = zone.max(definition.operation_depth(&[&disjunction]));
        k_rust_backend::nesting::with_stack(zone, || -> Result<(), Box<dyn Error>> {
            let alternatives = backend.with_solver(None, |definition, _| {
                definition
                    .verify_standalone_pattern(&disjunction, &[])
                    .and_then(|admitted| admitted.internalize_disjunction())
                    .map_err(|error| BackendError::new(error.to_string()))
            })?;
            let matches = backend.match_patterns(None, &target, &alternatives)?;
            let output_sort = externalize::sort(&target.term.sort());
            let output = pattern_matches_output(
                &matches,
                &output_sort,
                &target.term.sort(),
                &BTreeSet::new(),
                &function_symbols,
            );
            output.with_source(|source| write_kore_result(source, options.output.as_deref()))
        })
        .map_err(too_deep)?
    })
    .map_err(too_deep)?
}

/// Write the pattern `source` denotes as `KorePrinter::pretty(100).print_pattern` prints it,
/// rendering as it goes so that neither the text nor the pattern is held whole: to the file
/// `path` as the text alone, or to standard output followed by a newline.
fn write_kore_result<'a>(
    source: impl PatternSource<'a>,
    path: Option<&Path>,
) -> Result<(), Box<dyn Error>> {
    const BUFFER_BYTES: usize = 1 << 20;
    let printer = KorePrinter::pretty(100);
    match path {
        Some(path) => {
            let mut file = io::BufWriter::with_capacity(BUFFER_BYTES, fs::File::create(path)?);
            printer.write_source(source, &mut file)?;
            file.into_inner().map_err(io::IntoInnerError::into_error)?;
        }
        None => {
            let mut stdout = io::BufWriter::with_capacity(BUFFER_BYTES, io::stdout().lock());
            printer.write_source(source, &mut stdout)?;
            stdout.write_all(b"\n")?;
            stdout.flush()?;
        }
    }
    Ok(())
}

/// A writer that writes each line of the text written through it to `inner` preceded by
/// `prefix` and followed by a newline, as `for line in text.lines() { writeln!(inner,
/// "{prefix}{line}") }` does once the text is complete, without holding the text.
///
/// `str::lines` splits at `\n` and at `\r\n`, drops those terminators, and yields no empty line
/// after a final terminator. So a `\r` is held back until the next byte shows whether it ends
/// the line, a line's prefix is written with its first byte (an empty line's with its `\n`),
/// and `finish` terminates a last line that has no `\n`, keeping a `\r` that no `\n` followed.
struct PrefixedLines<W: Write> {
    inner: W,
    prefix: &'static str,
    line_open: bool,
    pending_carriage_return: bool,
}

impl<W: Write> PrefixedLines<W> {
    fn new(inner: W, prefix: &'static str) -> Self {
        Self {
            inner,
            prefix,
            line_open: false,
            pending_carriage_return: false,
        }
    }

    /// Write the prefix if the current line has not started, and a held `\r` that a byte other
    /// than `\n` follows.
    fn continue_line(&mut self) -> io::Result<()> {
        if !self.line_open {
            self.inner.write_all(self.prefix.as_bytes())?;
            self.line_open = true;
        }
        if self.pending_carriage_return {
            self.inner.write_all(b"\r")?;
            self.pending_carriage_return = false;
        }
        Ok(())
    }

    fn finish(mut self) -> io::Result<W> {
        if self.line_open {
            if self.pending_carriage_return {
                self.inner.write_all(b"\r")?;
            }
            self.inner.write_all(b"\n")?;
        }
        Ok(self.inner)
    }
}

impl<W: Write> Write for PrefixedLines<W> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        let mut rest = buffer;
        // Invariant: the bytes of `buffer` before `rest` have been written, or held as the one
        // pending `\r`, as the line-by-line form writes them.
        while !rest.is_empty() {
            let end = rest
                .iter()
                .position(|byte| matches!(byte, b'\n' | b'\r'))
                .unwrap_or(rest.len());
            if end > 0 {
                self.continue_line()?;
                self.inner.write_all(&rest[..end])?;
            }
            match rest.get(end) {
                Some(b'\n') => {
                    if !self.line_open {
                        self.inner.write_all(self.prefix.as_bytes())?;
                    }
                    self.pending_carriage_return = false;
                    self.inner.write_all(b"\n")?;
                    self.line_open = false;
                }
                Some(_) => {
                    self.continue_line()?;
                    self.pending_carriage_return = true;
                }
                None => break,
            }
            rest = &rest[end + 1..];
        }
        Ok(buffer.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

#[cfg(test)]
mod prefixed_lines_tests {
    use std::io::Write;

    use proptest::prelude::*;

    use super::PrefixedLines;

    proptest! {
        /// Writing a text through `PrefixedLines` in arbitrary pieces gives the bytes that
        /// `writeln!` over `str::lines` gives on the whole text.
        #[test]
        fn prefixed_lines_match_str_lines(
            text in "[a\r\n ]{0,40}",
            cuts in prop::collection::vec(0usize..41, 0..6),
        ) {
            let mut expected = Vec::new();
            for line in text.lines() {
                writeln!(expected, "    {line}").unwrap();
            }
            let mut cuts = cuts
                .into_iter()
                .map(|cut| cut.min(text.len()))
                .collect::<Vec<_>>();
            cuts.push(0);
            cuts.push(text.len());
            cuts.sort_unstable();
            let mut lines = PrefixedLines::new(Vec::new(), "    ");
            for piece in cuts.windows(2) {
                lines.write_all(&text.as_bytes()[piece[0]..piece[1]]).unwrap();
            }
            prop_assert_eq!(lines.finish().unwrap(), expected);
        }
    }
}

fn deliver_console_transcript(transcript: &[DescriptorTranscriptEntry]) -> io::Result<()> {
    let stdout = io::stdout();
    let stderr = io::stderr();
    let mut stdout = stdout.lock();
    let mut stderr = stderr.lock();
    for entry in transcript {
        match entry.descriptor {
            1 => {
                stdout.write_all(&entry.bytes)?;
                stdout.flush()?;
            }
            2 => {
                stderr.write_all(&entry.bytes)?;
                stderr.flush()?;
            }
            descriptor => {
                return Err(io::Error::other(format!(
                    "execution produced output for unsupported console descriptor {descriptor}"
                )));
            }
        }
    }
    Ok(())
}

fn load_kore_syntax(path: &Path, purpose: &str) -> Result<KorePattern, Box<dyn Error>> {
    let input = fs::read(path)?;
    decode_kore_syntax(path, purpose, &input)
}

fn decode_kore_syntax(
    path: &Path,
    purpose: &str,
    input: &[u8],
) -> Result<KorePattern, Box<dyn Error>> {
    kore_codec::decode_bytes(input)
        .map_err(|error| invalid_kore_pattern(path, purpose, error.encoding, error.cause))
}

fn invalid_kore_pattern(
    path: &Path,
    purpose: &str,
    encoding: impl fmt::Display,
    error: impl fmt::Display,
) -> Box<dyn Error> {
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!(
            "could not decode {purpose} {encoding} KORE pattern {}: {error}",
            path.display()
        ),
    )
    .into()
}

fn compile_proof_source(
    common: &CommonOptions,
    definition_module: &str,
    prepared: Option<&Path>,
    hook_modules: &HookModules,
) -> Result<KoreDefinition, Box<dyn Error>> {
    let hook_namespaces = hook_modules.hook_namespaces(CompilationBackend::Rust, None)?;
    let loaded = if let Some(prepared) = prepared {
        load_definition_against_prepared(common, definition_module, prepared)?.0
    } else {
        load_definition(
            common,
            Some(CompilationBackend::Rust),
            Some(definition_module),
        )?
    };
    let builtin_source_prefixes = common.builtin_source_prefixes();
    let compiled = match compile_loaded_definition_for_proof(
        &loaded,
        CompileOptions {
            backend: CompilationBackend::Rust,
            default_claims_to_all_path: true,
            hook_namespaces,
            diagnostics: common.diagnostics,
            check_mode: CheckMode::Proof {
                definition_module: definition_module.to_owned(),
            },
            builtin_source_prefixes,
            ..CompileOptions::default()
        },
    ) {
        Ok(compiled) => compiled,
        Err(error) => {
            emit_diagnostics(&error.diagnostics);
            return Err(error.into());
        }
    };
    emit_diagnostics(&compiled.diagnostics);
    // The compiler's KORE value is what `definition.kore` prints for these options, and what
    // parsing that text gives back, so the prover reads it without the round trip.
    Ok(compiled.definition)
}

/// Load a specification against a prepared semantics directory, recording the prepared-artifact
/// read and every loader phase in the returned timings.
fn load_definition_against_prepared(
    options: &CommonOptions,
    definition_module: &str,
    prepared: &Path,
) -> Result<(k_rust::outer::LoadedDefinition, PhaseTimings), Box<dyn Error>> {
    let span_started = Instant::now();
    let mut timings = PhaseTimings::default();
    let (mut resolver, entry, manifest, base) =
        timings.time(load_phase::READ_PREPARED_DEFINITION, || {
            let manifest = load_prepared_manifest(prepared)?;
            let base = load_prepared_definition(prepared, &manifest)?;
            let builtin_directory = options
                .builtin_directory
                .clone()
                .or_else(|| env::var_os("KRUST_BUILTIN_DIRECTORY").map(PathBuf::from));
            let mut resolver = FileResolver::from_current_directory(options.includes.clone())?;
            if let Some(directory) = builtin_directory {
                resolver = resolver.with_builtin_directory(directory);
            }
            resolver = resolver.with_prepared_sources(manifest.sources.clone());
            let entry = resolver.load_entry(&options.definition)?;
            Ok::<_, Box<dyn Error>>((resolver, entry, manifest, base))
        })?;
    let (loaded, loader_timings) = load_with_prepared_base_timed(
        entry,
        &options.module,
        &mut resolver,
        &LoadOptions {
            markdown_selector: options.markdown_selector.clone(),
            implicit_sources: Vec::new(),
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            configuration_module: Some(definition_module.into()),
            project_root: None,
            diagnostics: options.diagnostics,
        },
        &base,
        &manifest.sources,
        &manifest.modules,
    )?;
    timings.extend(loader_timings);
    timings.set_span_seconds(span_started.elapsed().as_secs_f64());
    Ok((loaded, timings))
}

fn load_prepared_manifest(path: &Path) -> Result<PreparedDefinitionManifest, Box<dyn Error>> {
    let directory = prepared_artifact_directory(path);
    let path = directory.join(PREPARED_MANIFEST);
    let manifest: PreparedDefinitionManifest = serde_json::from_str(&fs::read_to_string(&path)?)?;
    if manifest.format == PREPARED_FORMAT && manifest.version == 1 {
        return Err(PreparedDefinitionError::MissingDefinition {
            file: directory.join(PREPARED_DEFINITION),
            directory,
        }
        .into());
    }
    if manifest.format != PREPARED_FORMAT || manifest.version != PREPARED_VERSION {
        return Err(PreparedDefinitionError::UnsupportedManifest {
            manifest: path,
            format: manifest.format,
            version: manifest.version,
        }
        .into());
    }
    Ok(manifest)
}

/// Read the parsed definition a prepared directory's manifest names, with the source table its
/// term spans and origin receipts index.
fn load_prepared_definition(
    path: &Path,
    manifest: &PreparedDefinitionManifest,
) -> Result<definition_json::ProvenanceDefinition, Box<dyn Error>> {
    let directory = prepared_artifact_directory(path);
    let Some(name) = &manifest.definition else {
        return Err(PreparedDefinitionError::MissingDefinition {
            file: directory.join(PREPARED_DEFINITION),
            directory,
        }
        .into());
    };
    let mut components = Path::new(name).components();
    if !matches!(
        (components.next(), components.next()),
        (Some(std::path::Component::Normal(_)), None)
    ) {
        return Err(PreparedDefinitionError::InvalidDefinitionName {
            manifest: directory.join(PREPARED_MANIFEST),
            name: name.clone(),
        }
        .into());
    }
    let file = directory.join(name);
    let resolved = match fs::canonicalize(&file) {
        Ok(resolved) => resolved,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Err(PreparedDefinitionError::MissingDefinition { directory, file }.into());
        }
        Err(error) => return Err(error.into()),
    };
    // The bundle is the directory: a symbolic link may not make it read a definition elsewhere.
    if !resolved.starts_with(fs::canonicalize(&directory)?) {
        return Err(PreparedDefinitionError::DefinitionOutsideDirectory {
            file,
            resolved,
            directory,
        }
        .into());
    }
    let text = fs::read_to_string(&resolved)?;
    definition_json::from_provenance_str(&text).map_err(|error| {
        let remedy = match error {
            // Written by another krust: the directory is sound, only older than this build.
            definition_json::Error::UnsupportedProvenanceVersion(_) => {
                "; prepare the semantics again with `kcompile --for-proving`"
            }
            _ => "",
        };
        format!("could not decode {}: {error}{remedy}", file.display()).into()
    })
}

fn prepared_artifact_directory(path: &Path) -> PathBuf {
    if path.is_dir() {
        path.to_owned()
    } else {
        path.parent().unwrap_or_else(|| Path::new(".")).to_owned()
    }
}

/// Why a claim's proof produced no result: the backend's error, or the stop of the proof's
/// operation, carried as its cause.
#[derive(Debug)]
enum KproveSolverError {
    Backend(BackendError),
    Stopped(StopCause),
}

impl From<BackendError> for KproveSolverError {
    fn from(error: BackendError) -> Self {
        Self::Backend(error)
    }
}

impl From<StopCause> for KproveSolverError {
    fn from(cause: StopCause) -> Self {
        Self::Stopped(cause)
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn kprove_solver_error(error: KproveSolverError) -> io::Error {
    io::Error::other(match error {
        KproveSolverError::Backend(error) => error.to_string(),
        KproveSolverError::Stopped(cause) => kprove_stop_message(cause),
    })
}

/// The message of a proof whose operation stopped. An inconsistent prelude means the
/// definition's axioms sent to the solver contradict each other, which `kprove` states in the
/// definition's terms; every other cause is reported by its own text.
#[deny(clippy::wildcard_enum_match_arm)]
fn kprove_stop_message(cause: StopCause) -> String {
    match cause {
        StopCause::SolverPrelude(PreludeFailure::Inconsistent) => {
            "the definitions sent to the solver are inconsistent".to_owned()
        }
        StopCause::SolverPrelude(PreludeFailure::Unknown(_) | PreludeFailure::Malformed(_))
        | StopCause::Cancelled
        | StopCause::PollBound(_)
        | StopCause::Deadline(_)
        | StopCause::StackExhausted(_)
        | StopCause::HookExhausted { .. } => cause.to_string(),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn kprove(options: KproveOptions) -> Result<(), Box<dyn Error>> {
    let _trace = start_trace(options.trace.as_deref(), options.trace_aggregate.as_deref())?;
    // The granted readings are read before any work, as krun's are: an id that is no reading of
    // a registry row, or one krust cannot take, refuses the run, naming it.
    let granted_readings = k_rust::backend::named_readings(&options.granted_readings)
        .map_err(|error| format!("--reading: {error}"))?;
    let started = Instant::now();
    // The modules are loaded before the definition, so a refused one ends the run first; their
    // load is part of the input phase.
    let hook_modules = HookModules::load(&options.hook_modules)?;
    let syntax = {
        let _phase =
            tracing::info_span!("phase", name = tracing::field::display("input")).entered();
        match &options.input {
            KproveInput::Source(common) => {
                compile_proof_source(common, &options.definition_module, None, &hook_modules)?
            }
            KproveInput::Compiled(path) => load_compiled_definition(path)?,
            KproveInput::SourceWithCompiled { source, compiled } => compile_proof_source(
                source,
                &options.definition_module,
                Some(compiled),
                &hook_modules,
            )?,
        }
    };
    let mut timings = ProofTimings {
        input_seconds: started.elapsed().as_secs_f64(),
        hook_modules: hook_modules.reports().to_vec(),
        ..ProofTimings::new(options.smt)
    };
    let started = Instant::now();
    // The phase also covers the reading of the text's own sentences and of the theory below, as
    // krun's internalize phase does: that work runs algorithms (the no-junk readers print the
    // sentences they name), and every algorithm of a trace sits in a named phase.
    let internalize_phase =
        tracing::info_span!("phase", name = tracing::field::display("internalize")).entered();
    let definition = Backend::internalize_definition_with_hook_table(
        &syntax,
        &options.module,
        hook_modules.table(),
    )?;
    timings.internalize_seconds = started.elapsed().as_secs_f64();
    for warning in k_rust::backend::execution::value_claim_warnings(&definition) {
        eprintln!("{warning}");
    }
    // A granted reading the definition's load contradicts is refused before any proof, the
    // load's verdicts resting on its own reading, unless the text answers first, as a run's does
    // (`granted_readings_apply`): every run ends at "no model" where the text has none, and that
    // answer says more than the conflict. It is not a matter of soundness: in matching logic a
    // text with no model entails every claim, so a claim proved there is true, and a proved
    // answer on such a text is a missing "no model", not a wrong verdict.
    // The text answers in the proofs' reading mode under their granted readings
    // (`TextAnswer::in_mode`), as at a disproof below.
    let read = || {
        k_rust::backend::execution::TextAnswer::of(k_rust::whole_text::read_sentences(
            &syntax,
            &options.module,
            &definition,
        ))
    };
    let in_mode = |text: k_rust::backend::execution::TextAnswer| {
        text.in_mode(options.reading_mode, &granted_readings)
    };
    // A `--load-only` run answers no claim, so neither the theory nor a sentence decided false
    // is read for it: only a granted reading the load contradicts refuses it.
    if options.load_only {
        granted_readings_apply(&granted_readings, definition.load_readings(), || {
            in_mode(read())
        })?;
        return timings.write(options.timings.as_deref());
    }
    let text = read();
    // The theory's no model that rests on a reading answers before any proof and before a
    // granted reading the load contradicts, as `krun`'s run does, whatever the claims' verdicts
    // would be: a disproof there is a wrong value, and a proof loses the record of the readings
    // (`theory_answers`). A sentence of the text's own decided false answers after the conflict,
    // which it keeps as secondary information, and before any proof, whatever the claims'
    // verdicts would be: a proof there holds vacuously, and "no model" is the information
    // (k-rust-a8, THEORYROUTES-2 ruling 1). Either ends the run with "no model" and its status,
    // naming no claim (THEORYROUTES-2 ruling 3).
    let theory = k_rust::direct_answer::theory_no_model(
        &syntax,
        &options.module,
        &definition,
        k_rust::backend::ReadingModeArg::of(options.reading_mode),
        &granted_readings,
    )?;
    if theory.is_some() {
        theory_answers(theory, &text, options.reading_mode, &granted_readings)?;
    }
    granted_readings_apply(&granted_readings, definition.load_readings(), || {
        in_mode(text.clone())
    })?;
    text.decided_no_model()
        .map_err(|answer| answer as Box<dyn Error>)?;
    drop(internalize_phase);
    let setup_phase =
        tracing::info_span!("phase", name = tracing::field::display("proof_setup")).entered();
    let setup_started = Instant::now();
    let spec_module = syntax
        .modules
        .iter()
        .find(|module| module.name == options.module)
        .ok_or_else(|| format!("compiled KORE has no module `{}`", options.module))?;
    // A proof is recorded, reused and saved only under an id that names one claim body.
    let reusable = k_rust::backend::proving::reusable_proof_ids(definition.reachability_claims());
    if definition.reachability_claims().is_empty() {
        return Err("the selected module contains no modal reachability claims".into());
    }
    let smt_prelude = options
        .smt_prelude
        .as_deref()
        .map(|path| {
            fs::read_to_string(path).map_err(|error| {
                io::Error::new(
                    error.kind(),
                    format!("could not read SMT prelude `{}`: {error}", path.display()),
                )
            })
        })
        .transpose()?;
    let kept = filter_claims(
        definition.reachability_claims(),
        &ClaimFilter {
            selected: options.claims,
            excluded: options.excluded_claims,
            trusted: options.trusted_claims,
        },
    )?;
    // An empty selection after filtering proves nothing; it means the claim filter or module names
    // no claim, which a vacuous success would hide.
    if kept.is_empty() {
        return Err("the selected module contains no modal reachability claims".into());
    }
    // Saved proofs are bound to the compiled definition and to the assumptions they were made
    // under: the claims the run trusts, the SMT prelude and the vacuity policy.
    let trusted_ids = kept
        .iter()
        .filter(|claim| claim.attributes.trusted)
        .map(|claim| claim.attributes.unique_id.clone())
        .collect::<BTreeSet<_>>();
    // The providers of the run's table, which a saved proof is bound to.
    let providers = hook_modules.provider_identities();
    let proofs_digest = options
        .save_proofs
        .as_ref()
        .map(|_| {
            k_rust::backend::proving::saved_proofs_digest(
                &syntax,
                &options.module,
                &k_rust::backend::proving::ProofAssumptions {
                    trusted: &trusted_ids,
                    smt_prelude: smt_prelude.as_deref(),
                    allow_vacuous: options.allow_vacuous,
                    providers: &providers,
                    reading_mode: options.reading_mode,
                    named_readings: granted_readings.readings(),
                },
            )
        })
        .unwrap_or_default();
    let saved_proofs = SavedProofs::load(options.save_proofs.as_deref(), &proofs_digest)?;
    // The claims proven by a saved proof, and those all of whose disjuncts this run proves, each
    // with the provided hooks it depends on; those this run proves get theirs once every claim
    // has been tried (`dependence_through_circularities`).
    let saved_ids = saved_proofs.proven_ids(spec_module, &reusable);
    let mut proven_ids = saved_ids.clone();
    // How each kept claim was settled, with its name in the output, for the provided hooks each
    // depends on; and the proof identities this run proves, with the claim that proved each.
    let mut settlements = Vec::with_capacity(kept.len());
    let mut proven_in_run_ids = Vec::new();
    let circularities = kept.iter().collect::<Vec<_>>();
    let mut backend = Backend::from_internalized_with_prelude(definition, options.smt, smt_prelude)
        .map_err(|error| kprove_solver_error(error.into()))?;

    timings.proof_setup_seconds = setup_started.elapsed().as_secs_f64();
    drop(setup_phase);
    let mut output = io::stdout().lock();
    // The verdicts below hold for the functions these modules compute, so the report names them.
    for module in hook_modules.reports() {
        writeln!(
            output,
            "hook module {}: {} ({}, serving {})",
            module.path,
            module.digest,
            module.provider,
            module.namespaces.join(", ")
        )?;
    }
    let mut all_proven = true;
    // The text's answer of a disproof (`execution::TextAnswer`), read at the first, and the first
    // disproof it withheld, which is the run's error.
    let mut text_answer: Option<k_rust::backend::execution::TextAnswer> = None;
    let mut text_withheld: Option<Box<dyn Error + Send + Sync>> = None;
    let proof_phase =
        tracing::info_span!("phase", name = tracing::field::display("proof")).entered();
    // A claim with a left-hand disjunction is one claim per disjunct, consecutive and with one
    // label, unique id and origin; it holds only if every disjunct does, so it is proven, and
    // saved, only when all its disjuncts are proven in this run.
    let positions = k_rust::backend::proving::disjunct_positions(&kept);
    let mut disjuncts_proven = 0;
    // The readings of open parameters the run's proven claims' proofs took: each claim proven
    // in this run may apply the others as circularities, so it rests on all of them.
    let mut run_readings = BTreeSet::<k_rust_backend::open_point::ParameterReading>::new();
    // The claims this run proves that no saved proof supported, by name.
    let mut proven_in_run = Vec::new();
    // Invariant: proven_ids contains the saved proofs and the claim ID and modality of each claim
    // with a reusable id all of whose disjuncts this run proved.
    for (index, claim) in kept.iter().enumerate() {
        let (disjunct, disjuncts) = positions[index];
        if disjunct == 1 {
            disjuncts_proven = 0;
        }
        // An unlabelled claim is named by the position of its first disjunct.
        let label = claim
            .attributes
            .label
            .as_deref()
            .map_or_else(|| format!("#{}", index + 2 - disjunct), str::to_owned);
        let name = if disjuncts > 1 {
            format!("{label} (disjunct {disjunct} of {disjuncts})")
        } else {
            label.clone()
        };
        // A claim whose constraints have no definedness-explicit form is neither proven nor
        // trusted: its meaning cannot be stated, so it is no assumption either.
        if let Some(reason) = &claim.unstated {
            writeln!(output, "claim {name}: refused ({reason})")?;
            settlements.push((name.clone(), ClaimSettlement::Unproved));
            timings.claims.push(ClaimTiming {
                label: name,
                seconds: 0.0,
                status: "refused".into(),
            });
            all_proven = false;
            continue;
        }
        if claim.attributes.trusted {
            writeln!(output, "claim {name}: proven (trusted)")?;
            settlements.push((name.clone(), ClaimSettlement::Unproved));
            timings.claims.push(ClaimTiming {
                label: name,
                seconds: 0.0,
                status: "trusted".into(),
            });
            continue;
        }
        let identity = k_rust::backend::proving::ProvenClaim::from_claim(claim);
        // A claim whose KORE the frontend wrote under readings it lists
        // (`ReachabilityClaim::frontend_readings`) is what its K text states under them only, so
        // a proof of the same claim sentence (a claim marked `[all-path]` beside an unmarked
        // one) proves it under them alone. A run whose scope takes every one of them (default
        // mode, or a strict run whose grants name each, `--reading`) states the same claim as
        // the proof's, and takes and records them below; a strict run that does not grant one
        // takes no reading of it, so it leaves the claim to its own proof, which stops at its
        // start.
        let takes_frontend_readings = matches!(
            options.reading_mode,
            k_rust_backend::open_point::ReadingMode::Default
        ) || claim
            .frontend_readings
            .iter()
            .all(|reading| granted_readings.reading_of(reading.parameter) == Some(reading.reading));
        let supporting = proven_ids
            .iter()
            .filter(|(proven, _)| takes_frontend_readings && proven.supports(&identity))
            .collect::<Vec<_>>();
        if !supporting.is_empty() {
            writeln!(output, "claim {name}: proven (saved)")?;
            // A proof of this run that supports the claim depends on what the run's proofs do,
            // which is known only once they are all made; a saved one, on its recorded set.
            let settlement = if supporting
                .iter()
                .any(|(proven, _)| !saved_ids.contains_key(*proven))
            {
                ClaimSettlement::Proved(ProvidedHooks::new())
            } else {
                ClaimSettlement::Saved(
                    supporting
                        .iter()
                        .flat_map(|(_, dependence)| dependence.hooks.iter().cloned())
                        .collect(),
                )
            };
            // A saved proof holds under the decided readings it lists, as when it was made: the
            // claim is proven under them, and so is every claim of the run that may apply it as a
            // circularity (`run_readings`), so a reuse cannot launder them away.
            let saved_readings = supporting
                .iter()
                .filter(|(proven, _)| saved_ids.contains_key(*proven))
                .flat_map(|(_, dependence)| dependence.readings.iter().copied())
                .collect::<BTreeSet<_>>();
            // A saved proof lists decided readings only (`proving::DECIDED_READINGS_ATTRIBUTE`), so
            // they go to the readings report and warn of nothing.
            for reading in &saved_readings {
                k_rust::backend::readings::take(*reading);
            }
            run_readings.extend(saved_readings);
            // The claim's own frontend readings, which the supporting proof's claim need not
            // list: the claim is proven under them, as its own proof would record.
            for reading in &claim.frontend_readings {
                if k_rust::backend::readings::take(*reading) {
                    eprintln!(
                        "warning: the proof of claim {name} took the reading {} of the open parameter {}, its default; under another reading the status may differ (--strict-readings stops at a step depending on {}, taking no reading of it)",
                        reading.reading, reading.parameter, reading.parameter
                    );
                }
            }
            run_readings.extend(claim.frontend_readings.iter().copied());
            settlements.push((name.clone(), settlement));
            timings.claims.push(ClaimTiming {
                label: name,
                seconds: 0.0,
                status: "saved".into(),
            });
            continue;
        }
        let started = Instant::now();
        let proof_options = ProofOptions {
            max_depth: options.depth,
            min_depth: options.min_depth,
            breadth_limit: options.breadth_limit,
            max_counterexamples: options.max_counterexamples,
            max_simplification_iterations: options.max_simplification_iterations,
            allow_vacuous: options.allow_vacuous,
            search_order: options.graph_search,
            step_timeout: options.step_timeout,
            moving_average_timeout: options.moving_average_timeout,
            reading_mode: options.reading_mode,
        };
        let result = backend.with_solver(None, |definition, solver| {
            let result = k_rust::backend::proving::run_claim(
                definition,
                claim,
                &circularities,
                proof_options,
                &granted_readings,
                solver,
            )
            .map_err(|error| {
                KproveSolverError::Backend(match error {
                    ProofError::UnstatedDefinedness(reason) => BackendError::refused_claim(reason),
                    error @ (ProofError::Implication(_) | ProofError::ZeroCounterexampleLimit) => {
                        BackendError::new(format!("could not prove claim: {error}"))
                    }
                })
            })?;
            // The claim's time is its proof's, without the report's reading below.
            let seconds = started.elapsed().as_secs_f64();
            // The open values each listed leaf holds, for its report: the leaves of a claim
            // neither proven nor disproved (a disproof holds in every model). Read after the
            // proof, they change nothing it decided.
            let open_values =
                if matches!(result.status, ProofStatus::Proven | ProofStatus::Disproved) {
                    Vec::new()
                } else {
                    result
                        .leaves
                        .iter()
                        .map(|leaf| {
                            k_rust_backend::builtin::open_applications(definition, &leaf.pattern)
                        })
                        .collect()
                };
            Ok((result, open_values, seconds))
        });
        let (result, open_values, seconds) = match result {
            Ok(result) => result,
            // A refused claim is not proven, and the run goes on with the others.
            Err(KproveSolverError::Backend(error)) if error.claim_refusal().is_some() => {
                let reason = error.claim_refusal().expect("the error refuses the claim");
                writeln!(output, "claim {name}: refused ({reason})")?;
                settlements.push((name.clone(), ClaimSettlement::Unproved));
                timings.claims.push(ClaimTiming {
                    label: name,
                    seconds: started.elapsed().as_secs_f64(),
                    status: "refused".into(),
                });
                all_proven = false;
                continue;
            }
            Err(error) => return Err(kprove_solver_error(error).into()),
        };
        timings.proof_seconds += seconds;
        // A disproof claims a counterexample: an instance of the claim that reaches a state
        // outside its destination in a model of the text. A sentence of the text's own not
        // decided that refuses refuses it (`execution::TextAnswer`; a sentence decided false and
        // the theory's no model resting on a reading have answered before any proof); its leaves
        // are not printed, since they rest on the model. The text is read once, at the first
        // disproof. A proved claim holds in every model, vacuously where there is none, and the
        // other statuses claim nothing, so they stand over the refusal. The text answers in the proofs' reading mode
        // under their granted readings (`TextAnswer::in_mode`): a strict proof stops where the
        // text's answer rests on a reading it does not take.
        if result.status == ProofStatus::Disproved {
            let text = match &text_answer {
                Some(text) => text,
                None => {
                    let definition = backend.select_definition(None)?;
                    text_answer.insert(
                        k_rust::backend::execution::TextAnswer::of(
                            k_rust::whole_text::read_sentences(
                                &syntax,
                                &options.module,
                                &definition,
                            ),
                        )
                        .in_mode(options.reading_mode, &granted_readings),
                    )
                }
            };
            if let Err(withheld) = text.presuming_a_model() {
                let status = if withheld.is::<k_rust::backend::execution::NoModel>() {
                    "no model"
                } else {
                    "undecided text"
                };
                writeln!(output, "claim {name}: {withheld}")?;
                settlements.push((name.clone(), ClaimSettlement::Unproved));
                timings.claims.push(ClaimTiming {
                    label: name,
                    seconds,
                    status: status.into(),
                });
                all_proven = false;
                text_withheld.get_or_insert(withheld);
                continue;
            }
        }
        settlements.push((
            name.clone(),
            ClaimSettlement::Proved(result.provided_hooks.clone()),
        ));
        timings.claims.push(ClaimTiming {
            label: name.clone(),
            seconds,
            status: proof_status(result.status).into(),
        });
        writeln!(
            output,
            "claim {name}: {} ({} states, {} unexplored)",
            proof_status(result.status),
            result.explored_states,
            result.unexplored_states,
        )?;
        // A proof holds where the claim's start is defined; a condition its constraints leave
        // open is reported with the status, never hidden behind it (a8 Q69).
        if result.status == ProofStatus::Proven && !result.start_defined_where.is_empty() {
            writeln!(
                output,
                "  {}",
                k_rust::backend::execution::proven_where_start_defined_message(
                    &result.start_defined_where,
                    &claim.lhs.term.sort(),
                )
            )?;
        }
        // The status holds under the readings the proof's steps took (default reading mode).
        // Every claim of the run is a circularity of every proof of it, so a proven claim rests
        // on the readings of every proof of the run that proves its claim (`run_readings`).
        if result.status == ProofStatus::Proven {
            run_readings.extend(result.readings.iter().copied());
        }
        // Each reading goes to the readings report; one that is not decided is also a warning
        // (`k_rust::backend::readings`).
        for reading in &result.readings {
            if !k_rust::backend::readings::take(*reading) {
                continue;
            }
            eprintln!(
                "warning: the proof of claim {name} took the reading {} of the open parameter {}, its default; under another reading the status may differ (--strict-readings stops at a step depending on {}, taking no reading of it)",
                reading.reading, reading.parameter, reading.parameter
            );
        }
        if result.status == ProofStatus::Proven {
            // A proof that rests only on decided readings proves the claim under the semantics'
            // answers at those points (the saved-proof digest keys the registry), and is saved
            // listing them; one that rests on a reading no registry choice admits (a load
            // reading that only withholds) is no such proof, and its claim is not saved (a8
            // ruling 2026-11-28).
            if result
                .readings
                .iter()
                .all(|reading| k_rust::backend::proving::is_decided(*reading))
            {
                disjuncts_proven += 1;
            }
            if disjuncts_proven == disjuncts && reusable.contains(&claim.attributes.unique_id) {
                proven_ids.insert(identity.clone(), ProofDependence::default());
                proven_in_run_ids.push((identity, settlements.len() - 1));
                proven_in_run.push(label);
            }
        } else {
            all_proven = false;
            for (index, leaf) in result.leaves.iter().enumerate().filter(|(_, leaf)| {
                !matches!(
                    leaf.outcome,
                    ProofLeafOutcome::Proven(_) | ProofLeafOutcome::Trusted
                )
            }) {
                // A certified stuck leaf is the one that makes the claim `disproved`.
                let certified = if leaf.certified { " (certified)" } else { "" };
                let (named, detail) =
                    k_rust::backend::proof_leaf_outcome(&leaf.outcome, &leaf.pattern.term.sort())?;
                writeln!(
                    output,
                    "  {}{certified} at depth {}",
                    named.name(),
                    leaf.depth
                )?;
                // Why a timeout, stack-exhausted or indeterminate leaf ended there, in the
                // words the host wire gives as its detail; a predicate it names spans lines.
                if let Some(detail) = detail {
                    let mut lines = PrefixedLines::new(io::BufWriter::new(&mut output), "  ");
                    writeln!(lines, "{detail}")?;
                    lines
                        .finish()?
                        .into_inner()
                        .map_err(io::IntoInnerError::into_error)?;
                }
                // The two empty leaves the vacuity policy rejects differ in where the emptiness
                // lies. A `Vacuous` leaf is a reached configuration whose constraints are
                // `\bottom`: the branch denotes no configuration at all. A `Trivial` leaf denotes
                // configurations that exist, but a rule applies to them and its result is empty
                // there, and no rule of the same priority gives them a defined one: their step is
                // undefined, so they reach no configuration.
                match leaf.outcome {
                    ProofLeafOutcome::Vacuous => writeln!(
                        output,
                        "  the configuration reached on this branch simplifies to bottom \
                         (--allow-vacuous accepts such branches)"
                    )?,
                    ProofLeafOutcome::Trivial => writeln!(
                        output,
                        "  undefined step: a rule applies to these configurations but its \
                         result is empty for them, so they have no successor \
                         (--allow-vacuous accepts such branches)"
                    )?,
                    ProofLeafOutcome::Proven(_)
                    | ProofLeafOutcome::Trusted
                    | ProofLeafOutcome::Stuck
                    | ProofLeafOutcome::DepthBound
                    | ProofLeafOutcome::BreadthBound
                    | ProofLeafOutcome::Stopped(_)
                    | ProofLeafOutcome::Indeterminate(_) => {}
                }
                // An empty leaf whose emptiness comes from an equation reducing an application
                // of a `total` symbol to bottom: the definition contradicts the attribute there.
                if let Some(contradicted) = &leaf.contradicted_total {
                    writeln!(
                        output,
                        "  {}",
                        k_rust::backend::execution::contradicted_total_message(contradicted)
                    )?;
                }
                // Each hook and class of the applications the leaf holds that a proof leaves
                // unevaluated, as values only an execution chooses, with one of them.
                for open in open_values.get(index).into_iter().flatten() {
                    writeln!(
                        output,
                        "  open value: {} ({}); one occurrence:",
                        open.chosen.hook,
                        open.chosen.class.name()
                    )?;
                    let mut lines = PrefixedLines::new(io::BufWriter::new(&mut output), "      ");
                    KorePrinter::pretty(100)
                        .write_source(External::Term(&open.occurrence), &mut lines)?;
                    lines
                        .finish()?
                        .into_inner()
                        .map_err(io::IntoInnerError::into_error)?;
                }
                let mut lines = PrefixedLines::new(io::BufWriter::new(&mut output), "    ");
                let printable = externalize::Printable::pattern(&leaf.pattern);
                KorePrinter::pretty(100)
                    .write_source(External::Constrained(printable.source()), &mut lines)?;
                lines
                    .finish()?
                    .into_inner()
                    .map_err(io::IntoInnerError::into_error)?;
            }
        }
    }
    drop(proof_phase);
    // The provided hooks each claim depends on, its proof's and those of the claims it may apply
    // as circularities (every claim of the run): a claim that depends on one holds for the
    // function its provider computes. A claim that depends on none is printed nothing more.
    let dependence = k_rust::backend::proving::dependence_through_circularities(
        &settlements
            .iter()
            .map(|(_, settlement)| settlement.clone())
            .collect::<Vec<_>>(),
    );
    let provided = hook_modules.provided_hooks();
    let mut dependent = Vec::new();
    for ((name, settlement), hooks) in settlements.iter().zip(&dependence) {
        if !hooks.is_empty() {
            write_claim_dependence(&mut output, name, settlement, hooks, &provided)?;
            dependent.push(name.as_str());
        }
    }
    // A claim this run proves rests on the readings any proof of the run took, and those of the
    // saved proofs it reused, through the circularities it may apply, all of them in the
    // readings report. When all are decided, each such claim is saved listing them all, and
    // nothing is warned of; when one is not, none is saved, since its proof is no proof under
    // the semantics' answers (a8 ruling 2026-11-28), and each claim is warned of with each
    // reading that is not decided (`k_rust::backend::readings::warns`).
    let undecided = run_readings
        .iter()
        .any(|reading| k_rust::backend::readings::warns(*reading));
    for name in &proven_in_run {
        for reading in run_readings
            .iter()
            .filter(|reading| k_rust::backend::readings::warns(**reading))
        {
            eprintln!(
                "warning: claim {name} is proven through circularities whose proofs took the reading {} of the open parameter {}; it is not saved, since the run rests on a reading no registry choice admits",
                reading.reading, reading.parameter
            );
        }
    }
    if undecided {
        for (identity, _) in &proven_in_run_ids {
            proven_ids.remove(identity);
        }
        proven_in_run_ids.clear();
        proven_in_run.clear();
    }
    // A claim this run proves is saved with what it depends on, to which the claims proven after
    // it may have added, and with every reading the run rests on.
    for (identity, index) in proven_in_run_ids {
        proven_ids.insert(
            identity,
            ProofDependence {
                hooks: dependence[index].clone(),
                readings: run_readings.clone(),
            },
        );
    }
    // Every claim of the run is a circularity of every proof of it, so a proof is sound on its
    // own only when every claim it could assume is proven, saved or trusted: otherwise none of
    // this run's proofs is saved, and the file keeps the proofs it had.
    let saved = if all_proven {
        &proven_ids
    } else {
        if !proven_in_run.is_empty() && options.save_proofs.is_some() {
            eprintln!(
                "warning: the claims proven in this run are not saved ({}): the run's claims are \
                 circularities of each other's proofs, and not all of them are proven",
                proven_in_run.join(", ")
            );
        }
        &saved_ids
    };
    saved_proofs.save(spec_module, saved, &proofs_digest)?;
    timings.write(options.timings.as_deref())?;
    // The claim results and the timings are written; `output` and `_trace` still drop normally.
    release_at_exit(circularities);
    release_at_exit(kept);
    release_at_exit(backend);
    release_at_exit(syntax);
    // A claim that depends on a provided hook is proven for its provider's function only, which
    // `--require-implementation-independent` refuses, whatever its status.
    let refused_dependence = (options.require_implementation_independent && !dependent.is_empty())
        .then(|| {
            format!(
                "{} on a provided hook's value (--require-implementation-independent): {}",
                if dependent.len() == 1 {
                    "a claim depends"
                } else {
                    "claims depend"
                },
                dependent.join(", ")
            )
        });
    if !all_proven {
        if let Some(refused) = &refused_dependence {
            eprintln!("error: {refused}");
        }
        // A disproof the text withheld gives the run its status: "no model" or the refusal.
        if let Some(withheld) = text_withheld {
            return Err(withheld);
        }
        return Err("one or more reachability claims were not proven".into());
    }
    if let Some(refused) = refused_dependence {
        return Err(refused.into());
    }
    Ok(())
}

/// Print the provided hooks the claim `name` depends on (`hooks`, not empty), by provider: one
/// line per provider, naming it by its identity (from `provided`, the run's provided hooks), with
/// each of its hooks and how the claim depends on it: `evaluated` by the claim's own proof (its
/// definition's load included), `through a circularity` the proof may apply, or `saved` for a
/// claim a saved proof proves, whose record does not tell the two apart. The line does not begin
/// `claim `, which begins a claim's status line, so a reader of statuses does not take it for one.
fn write_claim_dependence(
    output: &mut impl Write,
    name: &str,
    settlement: &ClaimSettlement,
    hooks: &ProvidedHooks,
    provided: &[ProvidedHook],
) -> io::Result<()> {
    let mut by_provider = BTreeMap::<Option<&ProviderIdentity>, Vec<String>>::new();
    for hook in hooks {
        let how = match settlement {
            ClaimSettlement::Proved(own) if own.contains(hook) => "evaluated",
            ClaimSettlement::Proved(_) => "through a circularity",
            ClaimSettlement::Saved(_) | ClaimSettlement::Unproved => "saved",
        };
        let provider = provided
            .iter()
            .find(|provided| &provided.hook == hook)
            .map(|provided| &provided.provider);
        by_provider
            .entry(provider)
            .or_default()
            .push(format!("{hook} ({how})"));
    }
    for (provider, hooks) in by_provider {
        let provider = provider.map_or_else(
            || "a provider this run's hook table does not have".to_owned(),
            ToString::to_string,
        );
        writeln!(
            output,
            "provided hooks of claim {name}, relative to {provider}: {}",
            hooks.join(", ")
        )?;
    }
    Ok(())
}

fn load_compiled_definition(path: &Path) -> Result<KoreDefinition, Box<dyn Error>> {
    let path = if path.is_dir() {
        path.join("definition.kore")
    } else {
        path.to_owned()
    };
    let source = fs::read_to_string(&path).map_err(|error| {
        io::Error::new(
            error.kind(),
            format!(
                "could not read compiled KORE definition `{}`: {error}",
                path.display()
            ),
        )
    })?;
    parse_kore_definition(&source).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "could not parse compiled KORE definition `{}`: {error}",
                path.display()
            ),
        )
        .into()
    })
}

/// `krust check-hook-laws`: load the definition as `kprove` does, with the hook table of the
/// default providers and of `--hook-module`, sample every equation of it that mentions a provided
/// hook against the provider serving it (`k_rust_backend::hook_laws::check`), and print the
/// report on standard output.
///
/// A hook a provider serves is a parameter of the semantics, and an equation about it is an
/// obligation on the provider; an instance on which the provider makes the equation false is a
/// counterexample, which makes a proof that used the equation unfounded for that provider. The
/// report prints, for each such equation, the written position of its sentence, the hooks it
/// mentions with their providers, and what its instances gave; for each counterexample, and
/// each instance on which a provider failed, one line beginning with that position.
///
/// Sampling is evidence, never a proof: an equation without a counterexample is reported as "no
/// counterexample in N instances".
///
/// It also samples `ParamsTotal` at each symbol the text declares `total` whose served entry is
/// declared partial (`k_rust::hook_totality::check_params_total`): the text claims there that
/// every application has a value, which the entry does not declare, so the claim is an
/// obligation on the provider beyond its manifest. After the equations' summary the report prints
/// one line per such symbol, beginning with the written position of its declaration, one line
/// per counterexample (the arguments as the provider reads them, its outcome, and why that
/// outcome is no value), and a summary of those symbols. A definition without such a symbol
/// gets none of these lines.
///
/// The command fails (exit status 1), after printing the report, when an instance refutes an
/// equation or a provider fails on one, or when an instance is a counterexample to `ParamsTotal`
/// at such a symbol; it succeeds otherwise, even when no equation mentions a provided hook, which
/// the report states.
#[deny(clippy::wildcard_enum_match_arm)]
fn check_hook_laws(options: CheckHookLawsOptions) -> Result<(), Box<dyn Error>> {
    use k_rust_backend::hook_laws::{self, LawVerdict};

    // The modules are loaded before the definition, so a refused one ends the run first.
    let hook_modules = HookModules::load(&options.hook_modules)?;
    let syntax = match &options.input {
        KproveInput::Source(common) => {
            compile_proof_source(common, &options.definition_module, None, &hook_modules)?
        }
        KproveInput::Compiled(path) => load_compiled_definition(path)?,
        KproveInput::SourceWithCompiled { source, compiled } => compile_proof_source(
            source,
            &options.definition_module,
            Some(compiled),
            &hook_modules,
        )?,
    };
    let definition = Backend::internalize_definition_with_hook_table(
        &syntax,
        &options.module,
        hook_modules.table(),
    )?;
    // The checker evaluates the definition's own equations, instantiated with small generated
    // values, so it runs on the stack that holds the definition's recursive passes.
    let report = definition
        .with_stack_for(&[], || hook_laws::check(&definition, &options.laws))?
        .map_err(|stop| format!("the hook-law check stopped: {}", stop.into_cause()))?;
    let totality = k_rust::hook_totality::check_params_total(&definition, &options.laws)
        .map_err(|stop| format!("the ParamsTotal check stopped: {}", stop.into_cause()))?;

    let mut output = io::stdout().lock();
    // The findings are about the functions these modules compute, so the report names them.
    for module in hook_modules.reports() {
        writeln!(
            output,
            "hook module {}: {} ({}, serving {})",
            module.path,
            module.digest,
            module.provider,
            module.namespaces.join(", ")
        )?;
    }
    let provided = hook_laws::provided_hooks(&definition);
    if provided.is_empty() {
        writeln!(output, "provided hooks: none")?;
    } else {
        writeln!(output, "provided hooks: {}", hook_list(&provided))?;
    }
    let mut sampled = 0;
    let mut refuted = 0;
    let mut failed = 0;
    let mut not_checked = 0;
    for evidence in &report.laws {
        let at = law_position(&evidence.law);
        let name = law_name(&evidence.law);
        let kind = law_kind(evidence.law.kind);
        let hooks = hook_list(&evidence.hooks);
        match &evidence.verdict {
            LawVerdict::NotChecked(reason) => {
                not_checked += 1;
                writeln!(
                    output,
                    "{at}: {kind} {name} on {hooks}: not checked: {}",
                    not_checked_reason(reason)
                )?;
            }
            LawVerdict::Sampled(sampling) => {
                sampled += 1;
                let tried = format!(
                    "{} instances ({})",
                    sampling.tried,
                    if sampling.exhaustive {
                        "every assignment of the generated values"
                    } else {
                        "a sample of the assignments"
                    }
                );
                let skipped = skipped_summary(&sampling.skipped);
                if sampling.refuted > 0 || sampling.failed > 0 {
                    refuted += usize::from(sampling.refuted > 0);
                    failed += usize::from(sampling.failed > 0);
                    writeln!(
                        output,
                        "{at}: {kind} {name} on {hooks}: refuted: {} counterexamples and {} \
                         provider failures in {tried}; {} agreed{skipped}",
                        sampling.refuted, sampling.failed, sampling.agreed
                    )?;
                } else {
                    writeln!(
                        output,
                        "{at}: {kind} {name} on {hooks}: no counterexample: {} of {tried} \
                         agreed{skipped}",
                        sampling.agreed
                    )?;
                }
                for counterexample in &sampling.counterexamples {
                    writeln!(
                        output,
                        "{at}: counterexample to {name}: {}: {}",
                        assignment_text(&counterexample.assignment),
                        refutation_text(counterexample)
                    )?;
                }
                for failure in &sampling.failures {
                    writeln!(
                        output,
                        "{at}: provider failure on {name}: {}: {} ({}) failed: {}",
                        assignment_text(&failure.assignment),
                        failure.hook,
                        failure.provider,
                        failure.message
                    )?;
                }
                let unprinted = sampling
                    .refuted
                    .saturating_sub(sampling.counterexamples.len())
                    + sampling.failed.saturating_sub(sampling.failures.len());
                if unprinted > 0 {
                    writeln!(
                        output,
                        "{at}: {unprinted} more instances of {name} not printed \
                         (--max-counterexamples {})",
                        options.laws.max_counterexamples
                    )?;
                }
            }
        }
    }
    if report.laws.is_empty() {
        writeln!(
            output,
            "no equation of {} mentions a provided hook",
            options.module
        )?;
    }
    writeln!(
        output,
        "hook laws of {}: {} mention a provided hook; {sampled} sampled, {refuted} refuted, \
         {failed} with a provider failure, {not_checked} not checked (seed {}, at most {} \
         assignments per equation)",
        options.module,
        report.laws.len(),
        options.laws.seed,
        options.laws.max_assignments
    )?;
    let without_value = write_params_total(&mut output, &syntax, &options, &totality)?;
    output.flush()?;
    let mut findings = Vec::new();
    if report.refuted() {
        findings.push(format!(
            "the definition's hook providers falsify its equations: {refuted} refuted, {failed} \
             with a provider failure"
        ));
    }
    if without_value > 0 {
        findings.push(format!(
            "the definition's hook providers give no value to {without_value} symbols it \
             declares total, on some argument (ParamsTotal)"
        ));
    }
    if !findings.is_empty() {
        return Err(findings.join("; ").into());
    }
    Ok(())
}

/// The `ParamsTotal` part of `krust check-hook-laws`'s report (see [`check_hook_laws`]): nothing
/// when `totality` holds no symbol. Returns the number of symbols with a counterexample.
#[deny(clippy::wildcard_enum_match_arm)]
fn write_params_total(
    output: &mut impl Write,
    syntax: &KoreDefinition,
    options: &CheckHookLawsOptions,
    totality: &k_rust::hook_totality::ParamsTotalReport,
) -> io::Result<usize> {
    use k_rust::hook_totality::TotalSymbolVerdict;

    if totality.symbols.is_empty() {
        return Ok(0);
    }
    let mut sampled = 0;
    let mut refuted = 0;
    let mut not_sampled = 0;
    for evidence in &totality.symbols {
        let name = evidence.symbol.name.as_ref();
        let at = symbol_position(syntax, name);
        let head = format!(
            "{at}: total symbol {name} on {} ({}), whose entry {} is declared partial",
            evidence.hook, evidence.provider, evidence.entry
        );
        match &evidence.verdict {
            TotalSymbolVerdict::NotSampled(reason) => {
                not_sampled += 1;
                writeln!(
                    output,
                    "{head}: ParamsTotal not sampled: {}",
                    not_sampled_reason(reason)
                )?;
            }
            TotalSymbolVerdict::Sampled(sampling) => {
                sampled += 1;
                let judged = sampling.defined + sampling.refuted;
                let tried = if sampling.exhaustive {
                    "every assignment of the generated arguments"
                } else {
                    "a sample of the assignments"
                };
                let stopped = if sampling.stopped > 0 {
                    format!("; {} stopped without an outcome", sampling.stopped)
                } else {
                    String::new()
                };
                if sampling.refuted > 0 {
                    refuted += 1;
                    writeln!(
                        output,
                        "{head}: ParamsTotal refuted: {} counterexamples in {judged} instances \
                         ({tried}){stopped}",
                        sampling.refuted
                    )?;
                } else {
                    writeln!(
                        output,
                        "{head}: ParamsTotal: no counterexample: {judged} instances \
                         ({tried}){stopped}"
                    )?;
                }
                for counterexample in &sampling.counterexamples {
                    writeln!(
                        output,
                        "{at}: ParamsTotal counterexample at {name}: {counterexample}"
                    )?;
                }
                let unprinted = sampling
                    .refuted
                    .saturating_sub(sampling.counterexamples.len());
                if unprinted > 0 {
                    writeln!(
                        output,
                        "{at}: {unprinted} more ParamsTotal counterexamples at {name} not printed \
                         (--max-counterexamples {})",
                        options.laws.max_counterexamples
                    )?;
                }
            }
        }
    }
    writeln!(
        output,
        "ParamsTotal of {}: {} symbols declared total over a partial entry; {sampled} sampled, \
         {refuted} with a counterexample, {not_sampled} not sampled (seed {}, at most {} \
         assignments per symbol)",
        options.module,
        totality.symbols.len(),
        options.laws.seed,
        options.laws.max_assignments
    )?;
    Ok(refuted)
}

/// The written position, `path:line:column`, of the declaration of the symbol named `name` in
/// `syntax`, from its `Source` and `Location` attributes, or a statement that it carries none.
fn symbol_position(syntax: &KoreDefinition, name: &str) -> String {
    syntax
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            KoreSentence::SymbolDeclaration {
                symbol, attributes, ..
            } if symbol.name.as_str() == name => {
                let read = |key| attributes.string(key).ok().flatten().map(str::to_owned);
                k_rust_backend::rule::RuleOrigin {
                    source: read(KoreAttribute::Source),
                    location: read(KoreAttribute::Location),
                    sentence: None,
                }
                .written_position()
            }
            _ => None,
        })
        .unwrap_or_else(|| "(no source location)".to_owned())
}

#[deny(clippy::wildcard_enum_match_arm)]
fn not_sampled_reason(reason: &k_rust::hook_totality::NotSampled) -> String {
    use k_rust::hook_totality::NotSampled;
    match reason {
        NotSampled::SortParameters => "the symbol has sort parameters".to_owned(),
        NotSampled::Arity {
            arguments,
            parameters,
        } => format!(
            "the symbol takes {arguments} arguments and the entry {parameters}, so every \
             application is a hook failure"
        ),
        NotSampled::UngeneratedSort { argument, sort } => format!(
            "no values are generated for its argument {} of sort {}",
            argument + 1,
            externalize::sort(sort)
        ),
        NotSampled::NeverRead { argument, sort } => format!(
            "no value generated for its argument {} of sort {} is read as a value of the \
             entry's parameter",
            argument + 1,
            externalize::sort(sort)
        ),
    }
}

/// The written positions of `law`'s sentences, `path:line:column`, or a statement that the
/// definition carries none (an equation the compiler generated).
fn law_position(law: &k_rust_backend::hook_laws::LawIdentity) -> String {
    let positions = law.positions();
    if positions.is_empty() {
        "(no source location)".to_owned()
    } else {
        positions.join(", ")
    }
}

/// `law` as the definition names it: its label, else its unique id, with its position among the
/// rules of its axiom when the axiom gave several.
fn law_name(law: &k_rust_backend::hook_laws::LawIdentity) -> String {
    let name = law
        .label
        .as_deref()
        .or(law.unique_id.as_deref())
        .map_or_else(
            || "an unnamed sentence".to_owned(),
            |name| format!("`{name}`"),
        );
    match law.lhs_alternative {
        Some(alternative) => format!("{name} (left-hand side #{alternative})"),
        None => name,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn law_kind(kind: k_rust_backend::hook_laws::LawKind) -> &'static str {
    use k_rust_backend::hook_laws::LawKind;
    match kind {
        LawKind::Function => "function equation",
        LawKind::Simplification => "simplification",
        LawKind::Ceil => "ceil equation",
        LawKind::Predicate => "predicate simplification",
        LawKind::Rewrite => "rewrite rule",
    }
}

/// `hook (provider), ...`.
fn hook_list(hooks: &BTreeMap<String, String>) -> String {
    hooks
        .iter()
        .map(|(hook, provider)| format!("{hook} ({provider})"))
        .collect::<Vec<_>>()
        .join(", ")
}

#[deny(clippy::wildcard_enum_match_arm)]
fn not_checked_reason(reason: &k_rust_backend::hook_laws::NotChecked) -> String {
    use k_rust_backend::hook_laws::NotChecked;
    match reason {
        NotChecked::NotAnEquation => {
            "a rewrite rule states a transition, not an equation a provider could falsify"
                .to_owned()
        }
        NotChecked::UngeneratedSort { variable, sort } => format!(
            "no values are generated for its variable {variable} of sort {}",
            externalize::sort(sort)
        ),
        NotChecked::SetVariable { variable } => {
            format!("its variable {variable} is a set variable")
        }
        NotChecked::RightSideForm => {
            "its right-hand side is of a form the checker does not evaluate".to_owned()
        }
    }
}

/// `; N skipped (R requires false, ...)`, listing the nonzero reasons, or nothing.
fn skipped_summary(skipped: &k_rust_backend::hook_laws::Skipped) -> String {
    if skipped.total() == 0 {
        return String::new();
    }
    let reasons = [
        (skipped.requires_false, "requires false"),
        (skipped.requires_undecided, "requires undecided"),
        (
            skipped.requires_reading,
            "requires decided only by reading its condition encoding as \"P holds\"",
        ),
        (skipped.preempted, "preempted by a higher-priority equation"),
        (skipped.self_applied, "evaluated by the equation itself"),
        (skipped.unevaluated, "left unevaluated"),
    ]
    .into_iter()
    .filter(|(count, _)| *count > 0)
    .map(|(count, reason)| format!("{count} {reason}"))
    .collect::<Vec<_>>()
    .join(", ");
    format!("; {} skipped ({reasons})", skipped.total())
}

/// `X = value, ...`, each variable as the definition writes it and its value in KORE.
fn assignment_text(assignment: &[k_rust_backend::hook_laws::Binding]) -> String {
    if assignment.is_empty() {
        return "no variables".to_owned();
    }
    assignment
        .iter()
        .map(|binding| {
            format!(
                "{} = {}",
                binding.written,
                KorePrinter::compact().print_pattern(&externalize::term(&binding.value))
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

#[deny(clippy::wildcard_enum_match_arm)]
fn side_text(side: &k_rust_backend::hook_laws::Side) -> String {
    use k_rust_backend::hook_laws::Side;
    match side {
        Side::Value(term) => KorePrinter::compact().print_pattern(&externalize::term(term)),
        Side::Bottom => r"\bottom".to_owned(),
        Side::Holds(true) => "holds".to_owned(),
        Side::Holds(false) => "does not hold".to_owned(),
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn refutation_text(counterexample: &k_rust_backend::hook_laws::Counterexample) -> String {
    use k_rust_backend::hook_laws::Refutation;
    let left = side_text(&counterexample.left);
    match counterexample.refutation {
        Refutation::Sides => format!(
            "left-hand side {left}, right-hand side {}",
            side_text(&counterexample.right)
        ),
        Refutation::Ensures => {
            format!("both sides are {left}, and its ensures is false")
        }
    }
}

fn proof_status(status: ProofStatus) -> &'static str {
    match status {
        ProofStatus::Proven => "proven",
        ProofStatus::Disproved => "disproved",
        ProofStatus::Failed => "failed",
        ProofStatus::Indeterminate => "indeterminate",
        ProofStatus::DepthBound => "depth bound",
        ProofStatus::BreadthBound => "breadth bound",
    }
}

/// The program a command reads, with the file name its locations carry: the path as given, and
/// `UNNAMED_PROGRAM` for standard input and `--expression`.
fn read_program_source(
    expression: Option<String>,
    program_file: Option<PathBuf>,
) -> Result<(String, String), Box<dyn Error>> {
    let unnamed = || k_rust::inner::UNNAMED_PROGRAM.to_owned();
    Ok(match (expression, program_file) {
        (Some(source), None) => (unnamed(), source),
        (None, Some(path)) if path == Path::new("-") => (unnamed(), read_stdin()?),
        (None, Some(path)) => (
            k_rust::inner::program_file_name(&path),
            fs::read_to_string(path)?,
        ),
        (None, None) => (unnamed(), read_stdin()?),
        (Some(_), Some(_)) => unreachable!(),
    })
}

fn read_stdin() -> io::Result<String> {
    let mut source = String::new();
    io::stdin().read_to_string(&mut source)?;
    Ok(source)
}

/// Whether a run of `definition` from `initial` can read console input: whether a symbol hooked to
/// a console read (`IO.getc`, `IO.read`) occurs in the initial configuration or anywhere in the
/// definition's sentences, attributes included.
///
/// A step builds its result from the term it rewrites, from instances of the axioms' patterns,
/// from the symbols the definition's attributes name (collection units, elements and
/// concatenations, overloads), and from the values of builtin hooks, none of which is a console
/// read application; so when no console read occurs in the initial configuration or the
/// definition, no step reaches one and the run's result does not depend on standard input. A
/// hook attribute that cannot be read is counted as a console read, so a declaration this check
/// does not understand never skips input the run might take.
fn reads_console_input(definition: &KoreDefinition, initial: &KorePattern) -> bool {
    let reads: BTreeSet<&str> = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            KoreSentence::SymbolDeclaration {
                symbol, attributes, ..
            } => match attributes.string(KoreAttribute::Hook) {
                Ok(Some("IO.getc" | "IO.read")) | Err(_) => Some(symbol.name.as_str()),
                Ok(_) => None,
            },
            _ => None,
        })
        .collect();
    if reads.is_empty() {
        return false;
    }
    let mut patterns = vec![initial];
    patterns.extend(&definition.attributes.0);
    for module in &definition.modules {
        patterns.extend(&module.attributes.0);
        for sentence in &module.sentences {
            match sentence {
                KoreSentence::Import { attributes, .. }
                | KoreSentence::SortDeclaration { attributes, .. }
                | KoreSentence::SymbolDeclaration { attributes, .. } => {
                    patterns.extend(&attributes.0);
                }
                KoreSentence::AliasDeclaration {
                    left,
                    right,
                    attributes,
                    ..
                } => {
                    patterns.extend([&**left, &**right]);
                    patterns.extend(&attributes.0);
                }
                KoreSentence::Axiom {
                    pattern,
                    attributes,
                    ..
                }
                | KoreSentence::Claim {
                    pattern,
                    attributes,
                    ..
                } => {
                    patterns.push(pattern);
                    patterns.extend(&attributes.0);
                }
            }
        }
    }
    patterns.into_iter().any(|pattern| {
        let mut found = false;
        for_each_post_order(pattern, |node| {
            found |= matches!(node, KorePattern::Application { symbol, .. }
                if reads.contains(symbol.name.as_str()));
        });
        found
    })
}

fn read_stdin_for_stream() -> io::Result<Vec<u8>> {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    Ok(input)
}

/// The located load-time findings on the definition a Rust compilation emits, which is
/// internalized as `krun` loads it, with the default table and the providers of `hook_modules`:
/// the ill-formed uses and the `smt-lemma`s the solver's prelude
/// leaves out, of every definition (`k_rust::backend::execution::form_diagnostics`), and with
/// them the findings of the backend's critical-pair check for a definition with an `anywhere`
/// symbol (`k_rust::backend::execution::value_claim_diagnostics`). Without an `anywhere` symbol the
/// definition declares no equation head, and the check reports only precondition rows and the
/// equations the evaluator never applies, which a later load prints. A definition the backend
/// does not internalize gets none (the load reports it).
fn value_claim_diagnostics(
    artifacts: &k_rust::kompile::CompiledKoreArtifacts,
    module: &str,
    hook_modules: &HookModules,
) -> Vec<Diagnostic> {
    let Ok(syntax) = parse_kore_definition(&artifacts.definition_kore) else {
        return Vec::new();
    };
    let Ok(definition) =
        Backend::internalize_definition_with_hook_table(&syntax, module, hook_modules.table())
    else {
        return Vec::new();
    };
    let provenance = &artifacts.sentence_provenance;
    if artifacts.definition_kore.contains("anywhere{}()") {
        k_rust::backend::execution::value_claim_diagnostics(&definition, provenance)
    } else {
        k_rust::backend::execution::form_diagnostics(&definition, provenance)
    }
}

fn emit_diagnostics(diagnostics: &[Diagnostic]) {
    for diagnostic in diagnostics {
        let location = match (&diagnostic.source, diagnostic.location) {
            (Some(source), Some(location)) => format!(
                "{source}:{}:{}: ",
                location.start_line, location.start_column
            ),
            (Some(source), None) => format!("{source}: "),
            _ => String::new(),
        };
        eprintln!(
            "{location}{:?}[{}]: {}",
            diagnostic.severity, diagnostic.code, diagnostic.message
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust::{
        backend::{
            execution::{RunPattern, StatesOutput, default_search_pattern, term_exit_code},
            proving::{
                ProvenClaim, SAVED_PROOFS_MODULE, claim_unique_id, resolve_claim_labels,
                saved_claim_provided_hooks, saved_proof_definition,
            },
        },
        kompile::initial_configuration::kore_sort,
        kore::{
            ast::{Sentence as KoreSentence, Sort as KoreSort, Symbol as KoreSymbol},
            binary as kore_binary,
            parser::parse_pattern as parse_kore_pattern,
        },
    };
    use k_rust_backend::{
        claim::ReachabilityMode,
        definition::{BackendDefinition, PatternOrPredicate},
        implication::ImplicationCondition,
        rewrite::Pattern,
        rule::Predicate,
        search::PatternMatch,
        simplify::{
            SimplificationOptions, simplify_and_decide_predicate_with_solver,
            simplify_pattern_with_solver,
        },
        smt::{Z3Options, Z3Solver},
        substitution::Substitution,
        term::{
            FunctionType, Symbol, SymbolAttributes, SymbolType, Term, TermKind, Variable,
            VariableKind as BackendVariableKind,
        },
    };
    use std::sync::Arc;

    #[cfg(test)]
    fn simplify_kore_pattern(
        definition: &BackendDefinition,
        syntax: &KorePattern,
    ) -> Result<KorePattern, Box<dyn Error>> {
        simplify_kore_pattern_with_options(definition, syntax, Z3Options::DEFAULT)
    }

    #[cfg(test)]
    fn simplify_kore_pattern_with_options(
        definition: &BackendDefinition,
        syntax: &KorePattern,
        options: Z3Options,
    ) -> Result<KorePattern, Box<dyn Error>> {
        let solver = Z3Solver::with_options(definition, options)
            .map_err(|error| io::Error::other(format!("could not initialize Z3: {error:?}")))?;
        match definition
            .admit_unverified(syntax, &[])
            .internalize_pattern_or_predicate()?
        {
            PatternOrPredicate::Term(pattern) => {
                let simplified = simplify_pattern_with_solver(
                    definition,
                    &pattern,
                    SimplificationOptions::unbounded(),
                    &solver,
                )
                .map_err(|stop| {
                    io::Error::other(format!(
                        "could not simplify KORE pattern: {:?}",
                        stop.into_cause()
                    ))
                })?
                .map_err(|error| {
                    io::Error::other(format!("could not simplify KORE pattern: {error:?}"))
                })?;
                Ok(externalize::constrained_pattern(&simplified))
            }
            PatternOrPredicate::Predicate(predicate, result_sort) => {
                let simplified = simplify_and_decide_predicate_with_solver(
                    definition,
                    &predicate,
                    &[],
                    SimplificationOptions::unbounded(),
                    &solver,
                )
                .map_err(|stop| {
                    io::Error::other(format!(
                        "could not simplify KORE pattern: {:?}",
                        stop.into_cause()
                    ))
                })?
                .map_err(|error| {
                    io::Error::other(format!("could not simplify KORE pattern: {error:?}"))
                })?;
                Ok(externalize::predicate_pattern(&simplified, &result_sort))
            }
        }
    }
    #[cfg(test)]
    fn implication_condition_output(
        condition: &ImplicationCondition,
        result_sort: &BackendSort,
        antecedent: &str,
        consequent: &str,
    ) -> Result<serde_json::Value, Box<dyn Error>> {
        let sides = k_rust::backend::implication::ImplicationSides::new(
            &parse_kore_pattern(antecedent)?,
            &parse_kore_pattern(consequent)?,
        );
        k_rust::backend::implication::cli_condition_output(condition, result_sort, &sides)
    }

    #[cfg(test)]
    fn kore_json_value(pattern: &KorePattern) -> Result<serde_json::Value, Box<dyn Error>> {
        Ok(kore_json::to_value(pattern)?)
    }
    #[cfg(test)]
    fn decode_backend_pattern(
        definition: &BackendDefinition,
        path: &Path,
        purpose: &str,
        input: &[u8],
    ) -> Result<Pattern, Box<dyn Error>> {
        let syntax = kore_codec::decode_bytes(input)
            .map_err(|error| invalid_kore_pattern(path, purpose, error.encoding, error.cause))?;
        definition
            .verify_standalone_pattern(&syntax, &[])?
            .internalize_pattern()
            .map_err(Into::into)
    }

    /// An exit status has 8 bits, so an `Int` result is taken modulo 256 (-1 gives 255, 256 gives
    /// 0); a result that is not an integer value has no exit code.
    #[test]
    fn exit_code_is_the_integer_result_modulo_256() {
        let value = |value: &str| Term::raw_domain_value(BackendSort::simple("SortInt"), value);

        assert_eq!(term_exit_code(&value("0")), Some(0));
        assert_eq!(term_exit_code(&value("7")), Some(7));
        assert_eq!(term_exit_code(&value("-1")), Some(255));
        assert_eq!(term_exit_code(&value("256")), Some(0));
        assert_eq!(term_exit_code(&value("not-an-integer")), None);
        assert_eq!(
            term_exit_code(&Term::variable(Variable::new(
                "VarExit",
                BackendSort::simple("SortInt")
            ))),
            None
        );
    }

    #[test]
    fn disjuncts_are_printed_in_structural_order() {
        let sort = BackendSort::simple("SortGeneratedTopCell");
        let state = |value: &str, constraints| Pattern {
            term: Term::raw_domain_value(sort, value),
            constraints,
        };
        let output = |states| {
            RunPattern::States(StatesOutput::new(
                states,
                kore_sort("SortGeneratedTopCell"),
                kore_sort("SortGeneratedTopCell"),
            ))
            .to_pattern()
        };
        // The states' trees, sorted by `Pattern`'s order.
        let sorted = |states: Vec<Pattern>| {
            let mut trees = states
                .iter()
                .map(externalize::constrained_pattern)
                .collect::<Vec<_>>();
            trees.sort();
            KorePattern::Or {
                sort: kore_sort("SortGeneratedTopCell"),
                arguments: trees,
            }
        };

        let letters = || {
            vec![
                state("c", Vec::new()),
                state("a", Vec::new()),
                state("b", Vec::new()),
            ]
        };
        let KorePattern::Or { arguments, .. } = &output(letters()) else {
            panic!("three states print as a disjunction")
        };
        assert_eq!(
            arguments
                .iter()
                .map(|argument| match argument {
                    KorePattern::DomainValue { value, .. } => value.as_utf8().unwrap().to_owned(),
                    other => panic!("unexpected state {other:?}"),
                })
                .collect::<Vec<_>>(),
            ["a", "b", "c"]
        );
        assert_eq!(output(letters()), sorted(letters()));

        // `\bottom`, then `\and`, then a domain value: the variants' rank decides first.
        let mixed = || {
            vec![
                state("z", Vec::new()),
                state(
                    "a",
                    vec![Predicate::Ceil(Term::raw_domain_value(sort, "x"))],
                ),
                state("a", vec![Predicate::False]),
            ]
        };
        let KorePattern::Or { arguments, .. } = &output(mixed()) else {
            panic!("three states print as a disjunction")
        };
        assert!(matches!(
            arguments.as_slice(),
            [
                KorePattern::Bottom { .. },
                KorePattern::And { .. },
                KorePattern::DomainValue { .. }
            ]
        ));
        assert_eq!(output(mixed()), sorted(mixed()));
    }

    #[test]
    fn default_search_target_is_var_result_named_apart_from_request_variables() {
        let initial = Pattern {
            term: Term::variable(Variable::new(
                "Initial",
                BackendSort::simple("SortGeneratedTopCell"),
            )),
            constraints: Vec::new(),
        };
        let target_name = |initial: &[Pattern]| {
            let target = default_search_pattern(initial).expect("an initial pattern");
            let TermKind::Variable(variable) = target.term.kind() else {
                panic!("default search target should be a variable");
            };
            assert_eq!(variable.sort, initial[0].term.sort());
            variable.name.to_string()
        };

        assert_eq!(target_name(std::slice::from_ref(&initial)), "VarResult");
        assert!(default_search_pattern(&[]).is_none());

        // The target is part of the request: it takes no name a request variable has, at any
        // sort and in any initial disjunct.
        let named = |name: &str, sort: &str| Pattern {
            term: Term::variable(Variable::new(name, BackendSort::simple(sort))),
            constraints: Vec::new(),
        };
        assert_eq!(
            target_name(&[
                named("Initial", "SortGeneratedTopCell"),
                named("VarResult", "SortInt"),
                named("VarResult0", "SortGeneratedTopCell"),
            ]),
            "VarResult1"
        );
    }

    fn deeply_nested_kore_pattern(depth: usize) -> KorePattern {
        let sort = KoreSort::Application {
            name: "SortK".into(),
            arguments: Vec::new(),
        };
        (0..depth).fold(KorePattern::Top { sort: sort.clone() }, |argument, _| {
            KorePattern::Not {
                sort: sort.clone(),
                argument: Box::new(argument),
            }
        })
    }

    #[test]
    fn converts_deep_kore_output_to_json_values() {
        assert!(kore_json_value(&deeply_nested_kore_pattern(160)).is_ok());
    }

    #[test]
    fn implication_condition_output_keeps_witnesses_separate() {
        let result_sort = BackendSort::simple("SortS");
        let condition = ImplicationCondition {
            predicates: Vec::new(),
            substitution: Substitution::new(),
            witnesses: Substitution::from([(
                Variable::new("Y!exists0", result_sort),
                Term::variable(Variable::new("X", result_sort)),
            )]),
        };

        let output = implication_condition_output(
            &condition,
            &result_sort,
            "a{}()",
            r"\exists{SortS{}}(Y:SortS{}, Y:SortS{})",
        )
        .unwrap();
        assert_eq!(output["predicate"]["term"]["tag"], "Top", "{output:#}");
        assert_eq!(output["substitution"]["term"]["tag"], "Top", "{output:#}");
        assert_eq!(output["witnesses"]["term"]["tag"], "Equals", "{output:#}");
        assert_eq!(
            output["witnesses"]["term"]["first"]["name"], "Y",
            "{output:#}"
        );
        assert_eq!(
            output["witnesses"]["term"]["second"]["name"], "X",
            "{output:#}"
        );
    }

    /// A local name of the check is printed as the consequent binder it renames only when no
    /// free variable of either side has the binder's name: `Y!exists0 = Y` with the
    /// antecedent's own `Y` would otherwise read as `Y = Y`. (Request validation refuses a
    /// consequent binder named like a free antecedent variable today; the printer does not rely
    /// on it.)
    #[test]
    fn implication_condition_output_keeps_a_local_name_apart_from_a_free_variable() {
        let result_sort = BackendSort::simple("SortS");
        let condition = ImplicationCondition {
            predicates: Vec::new(),
            substitution: Substitution::new(),
            witnesses: Substitution::from([(
                Variable::new("Y!exists0", result_sort),
                Term::variable(Variable::new("Y", result_sort)),
            )]),
        };
        for (antecedent, binder) in [("Y:SortS{}", "Y-bexists0"), ("X:SortS{}", "Y")] {
            let output = implication_condition_output(
                &condition,
                &result_sort,
                antecedent,
                r"\exists{SortS{}}(Y:SortS{}, Y:SortS{})",
            )
            .unwrap();
            let witness = &output["witnesses"]["term"];
            let names = [
                witness["first"]["name"].clone(),
                witness["second"]["name"].clone(),
            ];
            assert!(names.contains(&binder.into()), "{antecedent}: {output:#}");
            assert!(names.contains(&"Y".into()), "{antecedent}: {output:#}");
        }
    }

    #[test]
    fn decodes_deep_backend_kore_json_input() {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| {
                let syntax = parse_kore_definition(
                    r#"[]
                    module MAIN
                      sort SortK{} []
                      symbol value{}() : SortK{} [constructor{}()]
                      symbol wrap{}(SortK{}) : SortK{} [constructor{}()]
                    endmodule []"#,
                )
                .unwrap();
                let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
                let mut pattern = parse_kore_pattern("value{}()").unwrap();
                for _ in 0..160 {
                    pattern = KorePattern::Application {
                        symbol: KoreSymbol {
                            name: "wrap".into(),
                            sort_parameters: Vec::new(),
                        },
                        arguments: vec![pattern],
                    };
                }
                let source = kore_json::to_string(&pattern).unwrap();

                decode_backend_pattern(
                    &definition,
                    Path::new("state.json"),
                    "initial",
                    source.as_bytes(),
                )
                .unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn decodes_text_json_and_binary_backend_patterns() {
        use k_rust::kore::binary::{ConstrainedPattern, encode_pattern};

        let syntax = parse_kore_definition(
            r#"[]
            module MAIN
              sort SortS{} []
              symbol state{}(SortS{}) : SortS{} [constructor{}()]
              symbol value{}() : SortS{} [constructor{}()]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let syntax = parse_kore_pattern("state{}(value{}())").unwrap();
        let expected = definition
            .admit_unverified(&syntax, &[])
            .internalize_pattern()
            .unwrap();
        let path = Path::new("state.kore");

        let text =
            decode_backend_pattern(&definition, path, "initial", b"state{}(value{}())").unwrap();
        let json = decode_backend_pattern(
            &definition,
            path,
            "initial",
            kore_json::to_string(&syntax).unwrap().as_bytes(),
        )
        .unwrap();
        let binary = decode_backend_pattern(
            &definition,
            path,
            "initial",
            &encode_pattern(&ConstrainedPattern::new(syntax, Vec::new())).unwrap(),
        )
        .unwrap();

        assert_eq!(text, expected);
        assert_eq!(json, expected);
        assert_eq!(binary, expected);
    }

    /// A definition with only the sort Bool, over whose terms the predicates below are written.
    fn empty_predicate_definition() -> BackendDefinition {
        let syntax = parse_kore_definition(
            r#"[]
            module MAIN
              hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            endmodule []"#,
        )
        .unwrap();
        BackendDefinition::internalize(&syntax, "MAIN").unwrap()
    }

    fn simplify_predicate(source: &str) -> Result<KorePattern, Box<dyn Error>> {
        let syntax = parse_kore_pattern(source).unwrap();
        simplify_kore_pattern(&empty_predicate_definition(), &syntax)
    }

    /// The predicate `X = Y` over two Boolean variables, which is all of its sort or empty.
    const EQUAL: &str = r"\equals{SortBool{}, SortBool{}}(X:SortBool{}, Y:SortBool{})";

    #[test]
    fn standalone_simplification_deduplicates_conjunctions() {
        assert_eq!(
            simplify_predicate(&format!(
                r"\and{{SortBool{{}}}}(\not{{SortBool{{}}}}({EQUAL}), \not{{SortBool{{}}}}({EQUAL}))"
            ))
            .unwrap(),
            parse_kore_pattern(&format!(r"\not{{SortBool{{}}}}({EQUAL})")).unwrap()
        );
    }

    /// A pattern that states no term and has no term in a predicate position is a predicate, read
    /// as one: `not(X = Y) ∧ not(not(X = Y))` is a contradiction.
    #[test]
    fn standalone_simplification_detects_contradictions() {
        assert_eq!(
            simplify_predicate(&format!(
                r"\and{{SortBool{{}}}}(\not{{SortBool{{}}}}({EQUAL}), \not{{SortBool{{}}}}(\not{{SortBool{{}}}}({EQUAL})))"
            ))
            .unwrap(),
            parse_kore_pattern(r"\bottom{SortBool{}}()").unwrap()
        );
    }

    #[test]
    fn standalone_simplification_eliminates_double_negation() {
        assert_eq!(
            simplify_predicate(&format!(
                r"\not{{SortBool{{}}}}(\not{{SortBool{{}}}}({EQUAL}))"
            ))
            .unwrap(),
            parse_kore_pattern(EQUAL).unwrap()
        );
    }

    /// A pattern that states no term but has a term in a predicate position is a connective over
    /// terms, a set of values, not a predicate: `\not(true)` and `\implies(true, false)` over Bool
    /// are `{false}`, and `\not(X ∧ X = true)` is `{false}` where `X` is `true`. Each is refused,
    /// not read with its terms as `t = true` (which answers `\bottom`, `\bottom` and `\not(X)`).
    #[test]
    fn standalone_simplification_refuses_a_term_below_a_connective_with_no_term() {
        for pattern in [
            r#"\not{SortBool{}}(\dv{SortBool{}}("true"))"#,
            r#"\implies{SortBool{}}(\dv{SortBool{}}("true"), \dv{SortBool{}}("false"))"#,
            r#"\not{SortBool{}}(\and{SortBool{}}(X:SortBool{}, \equals{SortBool{}, SortBool{}}(X:SortBool{}, \dv{SortBool{}}("true"))))"#,
        ] {
            let error = simplify_predicate(pattern).expect_err(pattern);
            assert!(
                error.to_string().contains("states no term"),
                "{pattern}: {error}"
            );
        }
    }

    #[test]
    fn decodes_text_json_and_binary_simplification_patterns() {
        let syntax = parse_kore_pattern(r"\not{SortK{}}(X:SortK{})").unwrap();
        let path = Path::new("predicate.kore");

        let text =
            decode_kore_syntax(path, "simplification", br"\not{SortK{}}(X:SortK{})").unwrap();
        let json = decode_kore_syntax(
            path,
            "simplification",
            kore_json::to_string(&syntax).unwrap().as_bytes(),
        )
        .unwrap();
        let binary = decode_kore_syntax(
            path,
            "simplification",
            &kore_binary::encode_term(&syntax).unwrap(),
        )
        .unwrap();

        assert_eq!(text, syntax);
        assert_eq!(json, syntax);
        assert_eq!(binary, syntax);
    }

    /// A pattern file of KORE text whose literal writes U+00E9 as itself is no KORE text and is
    /// refused, naming the file, the condition's entry and citation, and the literal's pre-order
    /// node; the same code point written as an escape, and the same pattern given as KORE JSON,
    /// which spells no literal, are read.
    #[test]
    fn a_text_pattern_file_with_a_raw_character_is_refused() {
        let path = Path::new("start.kore");
        let raw = "wrap{}(\\dv{SortString{}}(\"caf\u{e9}\"))";
        let error = decode_kore_syntax(path, "initial", raw.as_bytes()).unwrap_err();
        assert_eq!(
            error.to_string(),
            "could not decode initial text KORE pattern start.kore: invalid KORE \
             (kk:t492-raw-non-ascii-literal): pattern node 2: a string literal writes U+00E9 as \
             itself; write it as an escape (kore-syntax.md:17-29, String literals; \
             kore-syntax.md:323, a valid pattern conforms to the grammar of <pattern>)"
        );

        let escaped =
            decode_kore_syntax(path, "initial", br#"wrap{}(\dv{SortString{}}("caf\xe9"))"#)
                .unwrap();
        assert_eq!(escaped, parse_kore_pattern(raw).unwrap());
        let json = kore_json::to_string(&parse_kore_pattern(raw).unwrap()).unwrap();
        assert_eq!(
            decode_kore_syntax(path, "initial", json.as_bytes()).unwrap(),
            escaped
        );
    }

    #[test]
    fn parses_kast_options_in_any_order() {
        let cli = Cli::try_parse_from([
            "krust",
            "kast",
            "--sort",
            "Exp",
            "definition.k",
            "-I",
            "builtins",
            "--module",
            "MAIN",
            "-e",
            "1 + 2",
            "--output",
            "json",
        ])
        .unwrap();
        let Command::Kast(options) = cli.command else {
            panic!("expected kast command");
        };
        let options = KastOptions::from(options);
        assert_eq!(options.common.definition, Path::new("definition.k"));
        assert_eq!(options.common.module, "MAIN");
        assert_eq!(options.common.includes, [PathBuf::from("builtins")]);
        assert_eq!(options.sort.as_deref(), Some("Exp"));
        assert!(options.batch_cases.is_empty());
        assert!(options.batch_reject_cases.is_empty());
        assert_eq!(options.expression.as_deref(), Some("1 + 2"));
        assert_eq!(options.output, OutputFormat::Json);
    }

    #[test]
    fn parses_kast_batch_cases() {
        let cli = Cli::try_parse_from([
            "krust",
            "kast",
            "definition.k",
            "--module",
            "MAIN",
            "--batch-case",
            "one",
            "Exp",
            "1",
            "--batch-case",
            "sum",
            "Exp",
            "1 + 2",
            "--batch-reject-case",
            "bad",
            "Exp",
            "+",
            "--output",
            "json",
        ])
        .unwrap();
        let Command::Kast(options) = cli.command else {
            panic!("expected kast command");
        };
        let options = KastOptions::from(options);
        assert_eq!(options.sort, None);
        assert_eq!(options.batch_cases.len(), 2);
        assert_eq!(options.batch_cases[0].name, "one");
        assert_eq!(options.batch_cases[0].sort, "Exp");
        assert_eq!(options.batch_cases[0].expression, "1");
        assert_eq!(options.batch_cases[1].name, "sum");
        assert_eq!(options.batch_cases[1].expression, "1 + 2");
        assert_eq!(options.batch_reject_cases.len(), 1);
        assert_eq!(options.batch_reject_cases[0].name, "bad");
        assert_eq!(options.batch_reject_cases[0].expression, "+");
    }

    #[test]
    fn kast_defaults_to_the_kcompile_backend() {
        let parse = |extra: &[&str]| {
            let mut arguments = vec![
                "krust",
                "kast",
                "definition.k",
                "--module",
                "MAIN",
                "--sort",
                "Exp",
                "--expression",
                "value",
            ];
            arguments.extend_from_slice(extra);
            let cli = Cli::try_parse_from(arguments).unwrap();
            let Command::Kast(options) = cli.command else {
                panic!("expected kast command");
            };
            KastOptions::from(options).backend
        };

        assert_eq!(parse(&[]), CompilationBackend::Rust);
        assert_eq!(
            parse(&[]),
            CompilationBackend::from(CompilationBackendArg::default())
        );
        assert_eq!(parse(&["--backend", "llvm"]), CompilationBackend::Llvm);
    }

    #[test]
    fn accepts_haskell_as_a_legacy_name_for_the_rust_backend() {
        let cli = Cli::try_parse_from([
            "krust",
            "kcompile",
            "definition.k",
            "--main-module",
            "MAIN",
            "--backend",
            "haskell",
        ])
        .unwrap();
        let Command::Kcompile(options) = cli.command else {
            panic!("expected kcompile command");
        };
        let options = KcompileOptions::from(options);

        assert_eq!(options.backend, CompilationBackend::Rust);
    }

    #[test]
    fn parses_krun_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "krun",
            "definition.k",
            "--main-module",
            "MAIN",
            "--syntax-module",
            "GRAMMAR",
            "--sort",
            "Exp",
            "--expression",
            "1 + 2",
            "-c",
            "ENV=.Map",
            "--config-file",
            "$STATE=dir/a=b.txt",
            "--io",
            "off",
            "--depth",
            "42",
            "--breadth",
            "7",
            "--execute-to-branch",
            "--cut-point-rule",
            "MAIN.loop",
            "--terminal-rule",
            "rule-id",
            "--strategy",
            "any",
            "--step-timeout",
            "250",
            "--moving-average-step-timeout",
        ])
        .unwrap();
        let Command::Krun(options) = cli.command else {
            panic!("expected krun command");
        };
        let options = KrunOptions::from(options);

        let source = options.source.as_ref().unwrap();
        assert_eq!(source.definition, Path::new("definition.k"));
        assert_eq!(source.module, "MAIN");
        assert_eq!(options.syntax_module.as_deref(), Some("GRAMMAR"));
        assert_eq!(options.sort, "Exp");
        assert_eq!(options.expression.as_deref(), Some("1 + 2"));
        assert_eq!(options.config_vars, ["ENV=.Map"]);
        assert_eq!(
            options.config_files,
            [ConfigFile {
                name: "$STATE".to_owned(),
                path: PathBuf::from("dir/a=b.txt"),
            }]
        );
        assert_eq!(options.io, Some(false));
        assert_eq!(options.depth, 42);
        assert_eq!(options.breadth_limit, Some(7));
        assert!(options.execute_to_branch);
        assert_eq!(
            options.cut_point_rules,
            BTreeSet::from(["MAIN.loop".into()])
        );
        assert_eq!(options.terminal_rules, BTreeSet::from(["rule-id".into()]));
        assert_eq!(options.strategy, ExecutionMode::Any);
        assert!(options.surface_pattern.is_none());
        assert!(options.search.is_none());
        assert_eq!(options.step_timeout, Some(Duration::from_millis(250)));
        assert!(options.moving_average_timeout);
        assert_eq!(options.smt, BackendOptions::DEFAULT);
    }

    fn parse_krun_pattern_options(extra: &[&str]) -> Result<KrunOptions, clap::Error> {
        let mut arguments = vec![
            "krust",
            "krun",
            "definition.k",
            "--main-module",
            "MAIN",
            "--sort",
            "Exp",
        ];
        arguments.extend_from_slice(extra);
        let cli = Cli::try_parse_from(arguments)?;
        let Command::Krun(options) = cli.command else {
            unreachable!("the command name is fixed above")
        };
        Ok(options.into())
    }

    #[test]
    fn krun_accepts_surface_pattern_without_search() {
        let options = parse_krun_pattern_options(&["--pattern", "<k> X => Y </k>"]).unwrap();

        assert_eq!(options.surface_pattern.as_deref(), Some("<k> X => Y </k>"));
        assert!(options.search.is_none());
    }

    #[test]
    fn krun_accepts_surface_pattern_with_each_search_mode() {
        for (flag, expected) in [
            ("--search-final", SearchType::Final),
            ("--search-all", SearchType::Star),
            ("--search-one-step", SearchType::One),
            ("--search-one-or-more-steps", SearchType::Plus),
        ] {
            let options = parse_krun_pattern_options(&["--pattern", "<k> X </k>", flag])
                .unwrap_or_else(|error| panic!("{flag}: {error}"));
            assert_eq!(options.surface_pattern.as_deref(), Some("<k> X </k>"));
            assert_eq!(options.search.unwrap().search_type, expected);
        }
    }

    #[test]
    fn krun_rejects_surface_and_kore_file_targets_together() {
        let error = parse_krun_pattern_options(&[
            "--search-final",
            "--pattern",
            "<k> X </k>",
            "--search-pattern",
            "target.kore",
        ])
        .unwrap_err();

        assert_eq!(error.kind(), clap::error::ErrorKind::ArgumentConflict);

        let reverse_error = parse_krun_pattern_options(&[
            "--search-final",
            "--search-pattern",
            "target.kore",
            "--pattern",
            "<k> X </k>",
        ])
        .unwrap_err();

        assert_eq!(
            reverse_error.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );
    }

    #[test]
    fn krun_rejects_repeated_surface_pattern() {
        let error =
            parse_krun_pattern_options(&["--pattern", "<k> X </k>", "--pattern", "<k> Y </k>"])
                .unwrap_err();

        assert_eq!(error.kind(), clap::error::ErrorKind::ArgumentConflict);
    }

    #[test]
    fn krun_accepts_hyphen_leading_surface_text_as_one_value() {
        let options = parse_krun_pattern_options(&["--pattern", "-1 => X"]).unwrap();

        assert_eq!(options.surface_pattern.as_deref(), Some("-1 => X"));
    }

    fn compiled_pattern_for_selection() -> k_rust::kompile::CompiledSearchPattern {
        k_rust::kompile::CompiledSearchPattern {
            pattern: KorePattern::Top {
                sort: kore_sort("SortGeneratedTopCell"),
            },
            generated_anonymous_variables: BTreeSet::new(),
            token_shadowing_variables: Vec::new(),
            readings: Vec::new(),
        }
    }

    #[test]
    fn match_target_selects_all_source_rows() {
        assert!(select_match_target_source(None, None).is_none());
        assert!(matches!(
            select_match_target_source(None, Some(compiled_pattern_for_selection())),
            Some(MatchTargetSource::Surface(_))
        ));

        let default_search = SearchRunOptions {
            search_type: SearchType::Final,
            pattern: None,
            bound: None,
        };
        assert!(select_match_target_source(Some(&default_search), None).is_none());

        let file_search = SearchRunOptions {
            search_type: SearchType::Final,
            pattern: Some("target.kore".into()),
            bound: None,
        };
        assert!(matches!(
            select_match_target_source(Some(&file_search), None),
            Some(MatchTargetSource::KoreFile(path)) if path == Path::new("target.kore")
        ));
        assert!(matches!(
            select_match_target_source(
                Some(&default_search),
                Some(compiled_pattern_for_selection())
            ),
            Some(MatchTargetSource::Surface(_))
        ));
    }

    fn backend_pattern_with_candidates(term: Variable, constraints: Vec<Predicate>) -> Pattern {
        Pattern {
            term: Term::variable(term),
            constraints,
        }
    }

    #[test]
    fn generated_identity_mapping_uses_the_actual_sorted_element_variable() {
        let variable = Variable::new("VarGenerated", BackendSort::simple("SortInt"));
        let target = backend_pattern_with_candidates(variable.clone(), Vec::new());
        let identities = BTreeSet::from([k_rust::kompile::KoreVariableIdentity::element(
            "VarGenerated",
        )]);

        assert_eq!(
            map_generated_anonymous_variables(&target, &identities).unwrap(),
            BTreeSet::from([variable])
        );
    }

    #[test]
    fn generated_identity_mapping_keeps_set_and_element_variables_distinct() {
        let element = Variable::new("@VarGenerated", BackendSort::simple("SortInt"));
        let set = Variable {
            kind: k_rust_backend::term::VariableKind::Set,
            sort: BackendSort::simple("SortInt"),
            name: "@VarGenerated".into(),
        };
        let target = backend_pattern_with_candidates(
            element,
            vec![Predicate::Term(Term::variable(set.clone()))],
        );
        let identities =
            BTreeSet::from([k_rust::kompile::KoreVariableIdentity::set("@VarGenerated")]);

        assert_eq!(
            map_generated_anonymous_variables(&target, &identities).unwrap(),
            BTreeSet::from([set])
        );
    }

    #[test]
    fn generated_identity_mapping_rejects_authored_gen_lookalikes() {
        let authored = Variable::new("Var'Unds'Gen0", BackendSort::simple("SortInt"));
        let generated = Variable::new("Var'Unds'Gen1", BackendSort::simple("SortInt"));
        let target = backend_pattern_with_candidates(
            authored,
            vec![Predicate::Term(Term::variable(generated.clone()))],
        );
        let identities = BTreeSet::from([k_rust::kompile::KoreVariableIdentity::element(
            "Var'Unds'Gen1",
        )]);

        assert_eq!(
            map_generated_anonymous_variables(&target, &identities).unwrap(),
            BTreeSet::from([generated])
        );
    }

    #[test]
    fn generated_identity_mapping_rejects_a_missing_identity() {
        let target = backend_pattern_with_candidates(
            Variable::new("VarPresent", BackendSort::simple("SortInt")),
            Vec::new(),
        );
        let missing = k_rust::kompile::KoreVariableIdentity::element("VarMissing");
        let error = map_generated_anonymous_variables(&target, &BTreeSet::from([missing.clone()]))
            .unwrap_err();

        assert_eq!(
            error,
            GeneratedIdentityMappingError::Missing { identity: missing }
        );
        assert_eq!(
            error.to_string(),
            "generated element variable VarMissing is missing from the internalized match target"
        );
    }

    #[test]
    fn generated_identity_mapping_names_a_missing_set_variable_by_its_kore_spelling() {
        let target = backend_pattern_with_candidates(
            Variable::new("VarPresent", BackendSort::simple("SortInt")),
            Vec::new(),
        );
        let missing = k_rust::kompile::KoreVariableIdentity::set("@VarMissing");
        let error =
            map_generated_anonymous_variables(&target, &BTreeSet::from([missing])).unwrap_err();

        assert_eq!(
            error.to_string(),
            "generated set variable @VarMissing is missing from the internalized match target"
        );
    }

    #[test]
    fn generated_identity_mapping_rejects_ambiguous_sorts() {
        let first = Variable::new("VarGenerated", BackendSort::simple("SortInt"));
        let second = Variable::new("VarGenerated", BackendSort::simple("SortBool"));
        let target = backend_pattern_with_candidates(
            first.clone(),
            vec![Predicate::Term(Term::variable(second.clone()))],
        );
        let identity = k_rust::kompile::KoreVariableIdentity::element("VarGenerated");
        let error = map_generated_anonymous_variables(&target, &BTreeSet::from([identity.clone()]))
            .unwrap_err();

        assert_eq!(
            error,
            GeneratedIdentityMappingError::Ambiguous {
                identity,
                candidates: BTreeSet::from([first, second]),
            }
        );
        assert_eq!(
            error.to_string(),
            "generated element variable VarGenerated has multiple internalized sorts: SortBool{}, SortInt{}"
        );
    }

    #[test]
    fn a_generated_variable_absent_from_the_compiled_target_is_named_by_kind_and_kore_name() {
        let definition = parse_kore_definition(
            r#"[]
            module M
              sort SortS{} []
            endmodule []"#,
        )
        .unwrap();
        let backend = BackendDefinition::internalize(&definition, "M").unwrap();
        let compiled = CompiledSearchPattern {
            pattern: parse_kore_pattern("VarPresent:SortS{}").unwrap(),
            generated_anonymous_variables: BTreeSet::from([
                k_rust::kompile::KoreVariableIdentity::element("VarAbsent"),
            ]),
            token_shadowing_variables: Vec::new(),
            readings: Vec::new(),
        };
        let error = prepare_backend_match_target(&backend, compiled).unwrap_err();

        assert_eq!(
            error.to_string(),
            "generated element variable VarAbsent does not occur in the compiled match target"
        );
    }

    #[test]
    fn generated_identity_mapping_accepts_empty_and_bound_only_sets() {
        let binder = Variable::new("VarBound", BackendSort::simple("SortInt"));
        let target = backend_pattern_with_candidates(
            Variable::new("VarTerm", BackendSort::simple("SortInt")),
            vec![Predicate::Exists(binder.clone(), Arc::new(Predicate::True))],
        );

        assert_eq!(
            map_generated_anonymous_variables(&target, &BTreeSet::new()).unwrap(),
            BTreeSet::new()
        );
        assert_eq!(
            map_generated_anonymous_variables(
                &target,
                &BTreeSet::from([k_rust::kompile::KoreVariableIdentity::element("VarBound")])
            )
            .unwrap(),
            BTreeSet::from([binder])
        );
    }

    #[test]
    fn command_line_match_metadata_covers_exact_multiline_contents() {
        let attributes = command_line_pattern_attributes("a\nbc");

        assert_eq!(attributes.source(), Some("<command line>"));
        assert_eq!(
            attributes.source_id(),
            Some(k_rust::provenance::SourceId(0))
        );
        assert_eq!(
            attributes.location(),
            Some(k_rust::definition::Location {
                start_line: 1,
                start_column: 1,
                end_line: 2,
                end_column: 3,
            })
        );
        assert_eq!(
            attributes.get("contentStartOffset"),
            Some(&serde_json::json!(0))
        );
        assert_eq!(
            attributes.get("contentStartLine"),
            Some(&serde_json::json!(1))
        );
        assert_eq!(
            attributes.get("contentStartColumn"),
            Some(&serde_json::json!(1))
        );
    }

    fn pattern01d_condition_output(
        substitution: Substitution,
        constraints: Vec<Predicate>,
        generated: BTreeSet<Variable>,
    ) -> KorePattern {
        pattern01d_condition_output_with_functions(
            substitution,
            constraints,
            generated,
            BTreeSet::from(["LbltestFunction".to_owned()]),
        )
    }

    fn pattern01d_condition_output_with_functions(
        substitution: Substitution,
        constraints: Vec<Predicate>,
        generated: BTreeSet<Variable>,
        function_symbols: BTreeSet<String>,
    ) -> KorePattern {
        MatchOutput::new(
            vec![MatchCondition {
                substitution,
                constraints,
                predicate_sort: BackendSort::simple("SortGeneratedTopCell"),
            }],
            &kore_sort("SortGeneratedTopCell"),
            &generated,
            &function_symbols,
        )
        .to_pattern()
    }

    fn test_function(arguments: Vec<Term>) -> Term {
        let sort = BackendSort::simple("SortGeneratedTopCell");
        let mut attributes = SymbolAttributes::constructor();
        attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
        Term::application(
            std::sync::Arc::new(Symbol {
                name: "LbltestFunction".into(),
                sort_variables: Vec::new(),
                argument_sorts: vec![sort; arguments.len()],
                result_sort: sort,
                attributes,
            }),
            Vec::new(),
            arguments,
        )
    }

    #[test]
    fn hidden_bindings_drop_a_one_use_generated_equality() {
        let variable = Variable::new("Var'Unds'Gen0", BackendSort::simple("SortInt"));
        let value = Term::raw_domain_value(BackendSort::simple("SortInt"), "1");
        let output = pattern01d_condition_output(
            Substitution::from([(variable.clone(), value)]),
            Vec::new(),
            BTreeSet::from([variable]),
        );

        assert!(matches!(output, KorePattern::Top { .. }));
    }

    #[test]
    fn hidden_bindings_keep_named_and_authored_lookalikes() {
        for variable in [
            Variable::new("VarNamed", BackendSort::simple("SortInt")),
            Variable::new("Var'Unds'Gen0", BackendSort::simple("SortInt")),
        ] {
            let output = pattern01d_condition_output(
                Substitution::from([(
                    variable,
                    Term::raw_domain_value(BackendSort::simple("SortInt"), "1"),
                )]),
                Vec::new(),
                BTreeSet::new(),
            );
            assert!(matches!(output, KorePattern::Equals { .. }), "{output:?}");
        }
    }

    #[test]
    fn hidden_bindings_count_the_whole_conjunction() {
        let variable = Variable::new("Var'Unds'Gen0", BackendSort::simple("SortGeneratedTopCell"));
        let output = pattern01d_condition_output(
            Substitution::from([(
                variable.clone(),
                Term::raw_domain_value(BackendSort::simple("SortGeneratedTopCell"), "value"),
            )]),
            vec![Predicate::Term(Term::variable(variable.clone()))],
            BTreeSet::from([variable]),
        );

        assert!(matches!(output, KorePattern::And { .. }), "{output:?}");
    }

    #[test]
    fn hidden_bindings_drop_only_eligible_function_equalities() {
        let sort = BackendSort::simple("SortGeneratedTopCell");
        let variable = Variable::new("Var'Unds'Gen0", sort);
        let value = Term::raw_domain_value(sort, "value");
        let one_use = Predicate::Equals(
            test_function(vec![Term::variable(variable.clone())]),
            value.clone(),
        );
        assert!(matches!(
            pattern01d_condition_output(
                Substitution::new(),
                vec![one_use],
                BTreeSet::from([variable.clone()])
            ),
            KorePattern::Top { .. }
        ));

        let repeated = Predicate::Equals(
            test_function(vec![
                Term::variable(variable.clone()),
                Term::variable(variable.clone()),
            ]),
            value.clone(),
        );
        assert!(matches!(
            pattern01d_condition_output(
                Substitution::new(),
                vec![repeated],
                BTreeSet::from([variable])
            ),
            KorePattern::Equals { .. }
        ));

        // A ground function equality names no generated variable: it is a condition of the
        // match, and is printed.
        let ground = Predicate::Equals(test_function(Vec::new()), value);
        assert!(matches!(
            pattern01d_condition_output(Substitution::new(), vec![ground], BTreeSet::new()),
            KorePattern::Equals { .. }
        ));

        let functional_only = Predicate::Equals(
            test_function(Vec::new()),
            Term::raw_domain_value(BackendSort::simple("SortGeneratedTopCell"), "value"),
        );
        assert!(matches!(
            pattern01d_condition_output_with_functions(
                Substitution::new(),
                vec![functional_only],
                BTreeSet::new(),
                BTreeSet::new(),
            ),
            KorePattern::Equals { .. }
        ));
    }

    #[test]
    fn hidden_bindings_flatten_only_selected_conjunctions() {
        let variable = Variable::new("Var'Unds'Gen0", BackendSort::simple("SortInt"));
        let equality = Predicate::Equals(
            Term::variable(variable.clone()),
            Term::raw_domain_value(BackendSort::simple("SortInt"), "1"),
        );
        assert!(matches!(
            pattern01d_condition_output(
                Substitution::new(),
                vec![Predicate::And(vec![equality.clone()].into())],
                BTreeSet::from([variable.clone()]),
            ),
            KorePattern::Top { .. }
        ));
        assert!(matches!(
            pattern01d_condition_output(
                Substitution::new(),
                vec![Predicate::Not(Arc::new(equality))],
                BTreeSet::from([variable]),
            ),
            KorePattern::Not { .. }
        ));
    }

    #[test]
    fn hidden_bindings_count_binders_and_bodies() {
        let variable = Variable::new("Var'Unds'Gen0", BackendSort::simple("SortInt"));
        let output = pattern01d_condition_output(
            Substitution::from([(
                variable.clone(),
                Term::raw_domain_value(BackendSort::simple("SortInt"), "1"),
            )]),
            vec![Predicate::Exists(
                variable.clone(),
                Arc::new(Predicate::Term(Term::variable(variable.clone()))),
            )],
            BTreeSet::from([variable]),
        );

        assert!(matches!(output, KorePattern::And { .. }), "{output:?}");
    }

    #[test]
    fn hidden_bindings_filter_after_boolean_orientation() {
        let sort = BackendSort::simple("SortBool");
        let variable = Variable::new("Var'Unds'Gen0", sort);
        let mut attributes = SymbolAttributes::constructor();
        attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
        let function = Term::application(
            std::sync::Arc::new(Symbol {
                name: "LbltestFunction".into(),
                sort_variables: Vec::new(),
                argument_sorts: vec![sort],
                result_sort: sort,
                attributes,
            }),
            Vec::new(),
            vec![Term::variable(variable.clone())],
        );
        let output = pattern01d_condition_output(
            Substitution::new(),
            vec![Predicate::Equals(
                function,
                Term::raw_domain_value(sort, "true"),
            )],
            BTreeSet::from([variable]),
        );

        let KorePattern::Equals { left, .. } = &output else {
            panic!("expected the externally oriented equality to remain")
        };
        assert!(matches!(left.as_ref(), KorePattern::DomainValue { .. }));
    }

    #[test]
    fn hidden_bindings_distinguish_element_and_set_variables() {
        let set = Variable {
            kind: BackendVariableKind::Set,
            sort: BackendSort::simple("SortInt"),
            name: "@Var'Unds'Gen0".into(),
        };
        let output = pattern01d_condition_output(
            Substitution::from([(
                set.clone(),
                Term::raw_domain_value(BackendSort::simple("SortInt"), "1"),
            )]),
            Vec::new(),
            BTreeSet::from([set]),
        );

        assert!(matches!(output, KorePattern::Top { .. }));
    }

    #[test]
    fn hidden_bindings_use_exact_function_markers() {
        let definition = parse_kore_definition(
            r#"[]
            module M
              sort S{} []
              symbol exact{}() : S{} [function{}()]
              symbol functionalOnly{}() : S{} [functional{}()]
              symbol anywhereOnly{}() : S{} [anywhere{}()]
              symbol constructor{}() : S{} [constructor{}()]
            endmodule []"#,
        )
        .unwrap();

        let backend = BackendDefinition::internalize(&definition, "M").unwrap();
        assert_eq!(
            backend.function_symbol_names(),
            BTreeSet::from(["exact".to_owned()])
        );
    }

    #[test]
    fn hidden_bindings_deduplicate_filtered_disjuncts() {
        let sort = BackendSort::simple("SortGeneratedTopCell");
        let unconditional = || PatternMatch {
            substitution: Substitution::new(),
            constraints: Vec::new(),
        };
        let output = pattern_matches_output(
            &[unconditional(), unconditional()],
            &kore_sort("SortGeneratedTopCell"),
            &sort,
            &BTreeSet::new(),
            &BTreeSet::new(),
        )
        .to_pattern();

        assert!(matches!(output, KorePattern::Top { .. }), "{output:?}");
    }

    #[test]
    fn hidden_bindings_deduplicate_after_filtering() {
        let sort = BackendSort::simple("SortGeneratedTopCell");
        let first = Variable::new("Var'Unds'Gen0", sort);
        let second = Variable::new("Var'Unds'Gen1", sort);
        let value = Term::raw_domain_value(sort, "value");
        let matches = [
            PatternMatch {
                substitution: Substitution::from([(first.clone(), value.clone())]),
                constraints: Vec::new(),
            },
            PatternMatch {
                substitution: Substitution::from([(second.clone(), value)]),
                constraints: Vec::new(),
            },
        ];
        let output = pattern_matches_output(
            &matches,
            &kore_sort("SortGeneratedTopCell"),
            &sort,
            &BTreeSet::from([first, second]),
            &BTreeSet::new(),
        )
        .to_pattern();

        assert!(matches!(output, KorePattern::Top { .. }), "{output:?}");
    }

    #[test]
    fn hidden_bindings_flatten_and_deduplicate_disjuncts_across_matches() {
        let sort = BackendSort::simple("SortGeneratedTopCell");
        let variable = Variable::new("VarX", sort);
        let generated = Variable::new("Var'Unds'Gen0", sort);
        let first_value = Term::raw_domain_value(sort, "first");
        let second_value = Term::raw_domain_value(sort, "second");
        let first = Predicate::Equals(Term::variable(variable.clone()), first_value);
        let second = Predicate::Equals(Term::variable(variable), second_value);
        let generated_binding = Predicate::Equals(
            Term::variable(generated.clone()),
            Term::raw_domain_value(sort, "generated"),
        );
        let matches = [
            PatternMatch {
                substitution: Substitution::new(),
                constraints: vec![Predicate::Or(
                    vec![
                        Predicate::And(vec![generated_binding, first.clone()].into()),
                        second,
                    ]
                    .into(),
                )],
            },
            PatternMatch {
                substitution: Substitution::new(),
                constraints: vec![first],
            },
        ];
        let result_sort = kore_sort("SortGeneratedTopCell");
        let output = pattern_matches_output(
            &matches,
            &result_sort,
            &sort,
            &BTreeSet::from([generated]),
            &BTreeSet::new(),
        )
        .to_pattern();

        let disjuncts = output.disjuncts_at(&result_sort);
        assert_eq!(disjuncts.len(), 2, "{disjuncts:?}");
        assert!(
            disjuncts
                .iter()
                .all(|disjunct| !matches!(disjunct, KorePattern::Or { .. })),
            "{disjuncts:?}"
        );
    }

    #[test]
    fn resolves_unambiguous_short_claim_labels() {
        let labels = vec![
            "FIRST.alpha".to_owned(),
            "SECOND.beta".to_owned(),
            "exact".to_owned(),
        ];
        assert_eq!(
            resolve_claim_labels(&labels, &["alpha".into(), "exact".into()]).unwrap(),
            BTreeSet::from(["FIRST.alpha".into(), "exact".into()])
        );
    }

    #[test]
    fn rejects_ambiguous_short_claim_labels() {
        let labels = vec!["FIRST.same".to_owned(), "SECOND.same".to_owned()];
        let error = resolve_claim_labels(&labels, &["same".into()]).unwrap_err();
        assert!(error.to_string().contains("is ambiguous"), "{error}");
    }

    /// A claim with a left-hand disjunction is one claim per disjunct, in order, under the
    /// claim's unique id and label: `disjunct_positions` numbers them within their claim, and
    /// selecting the label keeps every disjunct rather than finding it ambiguous.
    #[test]
    fn the_disjuncts_of_a_claim_are_numbered_in_order_and_selected_together() {
        let syntax = parse_kore_definition(
            r#"[]
            module SPEC
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(a{}())
                ) [label{}("SPEC.single")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(\or{SortS{}}(b{}(), c{}()), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(a{}())
                ) [label{}("SPEC.both")]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "SPEC").unwrap();
        let claims = definition.reachability_claims();
        assert_eq!(
            k_rust::backend::proving::disjunct_positions(claims),
            [(1, 1), (1, 2), (2, 2)]
        );
        let terms = claims[1..]
            .iter()
            .map(|claim| format!("{:?}", claim.lhs.term))
            .collect::<Vec<_>>();
        assert!(
            terms[0].contains("\"b\"") && terms[1].contains("\"c\""),
            "{terms:?}"
        );
        let kept = filter_claims(
            claims,
            &ClaimFilter {
                selected: vec!["both".into()],
                ..ClaimFilter::default()
            },
        )
        .unwrap();
        assert_eq!(kept.len(), 2);
    }

    #[test]
    fn filter_claims_follows_k_filter_semantics() {
        let syntax = parse_kore_definition(
            r#"[]
            module SPEC
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(a{}())
                ) [label{}("SPEC.x")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(a{}())
                ) [label{}("SPEC.y")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(a{}())
                ) [label{}("SPEC.z")]
                claim{} \implies{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    weakAlwaysFinally{SortS{}}(a{}())
                ) [UNIQUE'Unds'ID{}("unlabelled")]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "SPEC").unwrap();

        let kept = filter_claims(
            definition.reachability_claims(),
            &ClaimFilter {
                selected: vec!["x".into()],
                excluded: vec!["y".into()],
                trusted: vec!["x".into(), "z".into()],
            },
        )
        .unwrap();
        assert_eq!(kept.len(), 2);
        assert_eq!(kept[0].attributes.label.as_deref(), Some("SPEC.x"));
        assert!(kept[0].attributes.trusted);
        assert_eq!(kept[1].attributes.label, None);
        assert!(!kept[1].attributes.trusted);

        for filter in [
            ClaimFilter {
                selected: vec!["missing".into()],
                ..ClaimFilter::default()
            },
            ClaimFilter {
                excluded: vec!["missing".into()],
                ..ClaimFilter::default()
            },
            ClaimFilter {
                trusted: vec!["missing".into()],
                ..ClaimFilter::default()
            },
        ] {
            let error = filter_claims(definition.reachability_claims(), &filter).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("no modal reachability claim has label `missing`"),
                "{error}"
            );
        }

        let error = filter_claims(
            definition.reachability_claims(),
            &ClaimFilter {
                selected: vec!["x".into()],
                excluded: vec!["SPEC.x".into()],
                ..ClaimFilter::default()
            },
        )
        .unwrap_err();
        assert!(error.to_string().contains("used for both"), "{error}");
    }

    /// `KRUST_READING_MODE` chooses the mode when `--strict-readings` is not given: `strict`,
    /// `default`, or unset and empty for the default; any other value is an error naming it.
    #[test]
    fn reads_the_reading_mode_from_the_environment() {
        use k_rust_backend::open_point::ReadingMode;
        let read = |value: Option<&str>| reading_mode_from_environment(value.map(Into::into));
        assert_eq!(read(None), Ok(None));
        assert_eq!(read(Some("")), Ok(None));
        assert_eq!(read(Some("strict")), Ok(Some(ReadingMode::Strict)));
        assert_eq!(read(Some("default")), Ok(Some(ReadingMode::Default)));
        let error = read(Some("Strict")).unwrap_err();
        assert!(
            error.contains("KRUST_READING_MODE") && error.contains("Strict"),
            "{error}"
        );
    }

    /// `--strict-readings` asks krun, kore-exec, kprove, the RPC server and kore-simplify for
    /// strict readings;
    /// without it each reads K's open parameters by their defaults.
    #[test]
    fn parses_strict_readings() {
        use k_rust_backend::open_point::ReadingMode;
        let mode = |arguments: &[&str]| -> ReadingMode {
            let cli = Cli::try_parse_from(arguments).unwrap();
            match cli.command {
                Command::Krun(options) => options.readings.mode(),
                Command::KoreExec(options) => options.readings.mode(),
                Command::Kprove(options) => options.readings.mode(),
                Command::KoreRpc(options) => options.readings.mode(),
                Command::KoreSimplify(options) => options.readings.mode(),
                other => panic!("unexpected command {other:?}"),
            }
        };
        for strict in [false, true] {
            let flag: &[&str] = if strict { &["--strict-readings"] } else { &[] };
            let expected = if strict {
                ReadingMode::Strict
            } else {
                ReadingMode::Default
            };
            let with = |base: &[&'static str]| -> Vec<&'static str> { [base, flag].concat() };
            assert_eq!(
                mode(&with(&[
                    "krust", "krun", "--sort", "Pgm", "test.k", "program"
                ])),
                expected
            );
            assert_eq!(
                mode(&with(&[
                    "krust",
                    "kore-exec",
                    "definition.kore",
                    "--module",
                    "MAIN",
                    "--pattern",
                    "pattern.kore",
                ])),
                expected
            );
            assert_eq!(
                mode(&with(&[
                    "krust",
                    "kprove",
                    "--main-module",
                    "SPEC",
                    "spec.k"
                ])),
                expected
            );
            assert_eq!(
                mode(&with(&[
                    "krust",
                    "kore-rpc",
                    "definition.kore",
                    "--module",
                    "MAIN",
                    "--server-port",
                    "0",
                ])),
                expected
            );
            assert_eq!(
                mode(&with(&[
                    "krust",
                    "kore-simplify",
                    "definition.kore",
                    "--module",
                    "MAIN",
                    "--pattern",
                    "pattern.kore",
                ])),
                expected
            );
        }
    }

    #[test]
    fn parses_krun_search_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "krun",
            "definition.k",
            "--main-module",
            "MAIN",
            "--sort",
            "Exp",
            "--expression",
            "1 + 2",
            "--search-all",
            "--search-pattern",
            "target.kore",
            "--search-bound",
            "3",
        ])
        .unwrap();
        let Command::Krun(options) = cli.command else {
            panic!("expected krun command");
        };
        let options = KrunOptions::from(options);
        let search = options.search.expect("search options should be present");

        assert_eq!(search.search_type, SearchType::Star);
        assert_eq!(search.pattern.as_deref(), Some(Path::new("target.kore")));
        assert_eq!(search.bound, Some(3));
    }

    #[test]
    fn parses_kore_exec_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kore-exec",
            "definition.kore",
            "--module",
            "MAIN",
            "--add-module",
            "rules-one.kore",
            "--add-module",
            "rules-two.kore",
            "--pattern",
            "program.kore",
            "--depth",
            "42",
            "--output",
            "result.kore",
            "--cut-point-rule",
            "MAIN.loop",
            "--terminal-rule",
            "rule-id",
            "--search-final",
            "--search-pattern",
            "target.kore",
            "--step-timeout",
            "500",
            "--moving-average-step-timeout",
        ])
        .unwrap();
        let Command::KoreExec(options) = cli.command else {
            panic!("expected kore-exec command");
        };

        assert_eq!(options.definition, Path::new("definition.kore"));
        assert_eq!(options.module, "MAIN");
        assert_eq!(
            options.added_modules,
            [
                PathBuf::from("rules-one.kore"),
                PathBuf::from("rules-two.kore")
            ]
        );
        assert_eq!(options.pattern, Path::new("program.kore"));
        assert_eq!(options.depth, Some(42));
        assert_eq!(options.output.as_deref(), Some(Path::new("result.kore")));
        assert_eq!(options.cut_point_rules, ["MAIN.loop"]);
        assert_eq!(options.terminal_rules, ["rule-id"]);
        assert_eq!(options.timeout.timeout(), Some(Duration::from_millis(500)));
        assert!(options.timeout.moving_average);
        let search = options
            .search
            .into_options()
            .expect("search options should be present");
        assert_eq!(search.search_type, SearchType::Final);
        assert_eq!(search.pattern.as_deref(), Some(Path::new("target.kore")));
    }

    #[test]
    fn parses_kore_simplify_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kore-simplify",
            "definition.kore",
            "--module",
            "MAIN",
            "--pattern",
            "predicate.json",
            "--output",
            "result.kore",
        ])
        .unwrap();
        let Command::KoreSimplify(options) = cli.command else {
            panic!("expected kore-simplify command");
        };

        assert_eq!(options.definition, Path::new("definition.kore"));
        assert_eq!(options.module, "MAIN");
        assert_eq!(options.pattern, Path::new("predicate.json"));
        assert_eq!(options.output.as_deref(), Some(Path::new("result.kore")));
    }

    #[test]
    fn kore_simplify_preserves_boolean_terms() {
        let syntax = parse_kore_definition(
            r#"[]
            module MAIN
              hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let boolean = parse_kore_pattern(r#"\dv{SortBool{}}("true")"#).unwrap();

        assert_eq!(
            simplify_kore_pattern(&definition, &boolean).unwrap(),
            boolean
        );
    }

    #[test]
    fn kore_simplify_discharges_constraints_valid_under_smt_lemmas() {
        let syntax = parse_kore_definition(
            r#"[]
            module MAIN
              hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
              hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
              sort SortKItem{} []
              hooked-sort SortList{}
                [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()),
                 concat{}(Lbl'Unds'List'Unds'{}())]
              hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
              hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
                [function{}(), total{}(), hook{}("LIST.element")]
              hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{}
                [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
              sort SortCell{} []
              symbol holder{}(SortList{}) : SortCell{}
                [constructor{}(), functional{}(), injective{}()]
              hooked-symbol size{}(SortList{}) : SortInt{}
                [function{}(), total{}(), hook{}("LIST.size"), smtlib{}("smt_seq_len")]
              hooked-symbol gte{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
              axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortBool{}, R}(
                  gte{}(size{}(L:SortList{}), \dv{SortInt{}}("0")),
                  \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}())
                )
              ) [label{}("size-non-negative"), simplification{}(), smt-lemma{}()]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let constrained = |bound: &str| {
            parse_kore_pattern(&format!(
                r#"\and{{SortCell{{}}}}(
                    holder{{}}(Var'Ques'L:SortList{{}}),
                    \equals{{SortBool{{}}, SortCell{{}}}}(
                        \dv{{SortBool{{}}}}("true"),
                        gte{{}}(size{{}}(Var'Ques'L:SortList{{}}), \dv{{SortInt{{}}}}("{bound}"))
                    )
                )"#
            ))
            .unwrap()
        };

        // The lemma `size(L) >=Int 0` makes `size(?L) >=Int -1` valid: the constraint disappears.
        assert_eq!(
            simplify_kore_pattern(&definition, &constrained("-1")).unwrap(),
            parse_kore_pattern("holder{}(Var'Ques'L:SortList{})").unwrap()
        );
        // Negative control: `size(?L) >=Int 1` is open and stays.
        assert_eq!(
            simplify_kore_pattern(&definition, &constrained("1")).unwrap(),
            constrained("1")
        );
    }

    #[test]
    fn parses_kore_get_model_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kore-get-model",
            "definition.kore",
            "--module",
            "MAIN",
            "--pattern",
            "state.json",
            "--output",
            "model.json",
        ])
        .unwrap();
        let Command::KoreGetModel(options) = cli.command else {
            panic!("expected kore-get-model command");
        };

        assert_eq!(options.definition, Path::new("definition.kore"));
        assert_eq!(options.module, "MAIN");
        assert_eq!(options.pattern, Path::new("state.json"));
        assert_eq!(options.output.as_deref(), Some(Path::new("model.json")));
    }

    #[test]
    fn parses_kore_implies_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kore-implies",
            "definition.kore",
            "--module",
            "MAIN",
            "--antecedent",
            "left.json",
            "--consequent",
            "right.json",
            "--output",
            "result.json",
        ])
        .unwrap();
        let Command::KoreImplies(options) = cli.command else {
            panic!("expected kore-implies command");
        };

        assert_eq!(options.definition, Path::new("definition.kore"));
        assert_eq!(options.module, "MAIN");
        assert_eq!(options.antecedent, Path::new("left.json"));
        assert_eq!(options.consequent, Path::new("right.json"));
        assert_eq!(options.output.as_deref(), Some(Path::new("result.json")));
    }

    #[test]
    fn parses_kore_rpc_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kore-rpc",
            "definition.kore",
            "--module",
            "MAIN",
            "--server-port",
            "31337",
            "--host",
            "0.0.0.0",
            "--smt-timeout",
            "1",
            "--smt-retry-limit",
            "5",
        ])
        .unwrap();
        let Command::KoreRpc(options) = cli.command else {
            panic!("expected kore-rpc command");
        };

        assert_eq!(options.definition, Path::new("definition.kore"));
        assert_eq!(options.module, "MAIN");
        assert_eq!(options.port, 31_337);
        assert_eq!(options.host, "0.0.0.0");
        #[expect(
            clippy::disallowed_methods,
            reason = "`--smt-timeout 1` asks for the clock"
        )]
        let clocked = BackendOptions {
            smt_budget: SmtBudget::clock(1),
            smt_retry_limit: 5,
        };
        assert_eq!(options.smt.options(), clocked);
    }

    /// Every command that builds a backend reads its budget from `SmtArgs`: units by default,
    /// `--smt-resource-limit` units, a clock only for `--smt-timeout`, and never both.
    #[test]
    #[expect(
        clippy::disallowed_methods,
        reason = "`--smt-timeout 40` asks for the clock"
    )]
    fn smt_flags_give_units_unless_a_clock_is_asked_for() {
        let commands: [&[&str]; 8] = [
            &["krun", "--definition", "d", "--sort", "S", "p"],
            &[
                "kore-exec",
                "d.kore",
                "--module",
                "M",
                "--pattern",
                "p.kore",
            ],
            &[
                "kore-simplify",
                "d.kore",
                "--module",
                "M",
                "--pattern",
                "p.kore",
            ],
            &[
                "kore-get-model",
                "d.kore",
                "--module",
                "M",
                "--pattern",
                "p.kore",
            ],
            &[
                "kore-implies",
                "d.kore",
                "--module",
                "M",
                "--antecedent",
                "a.kore",
                "--consequent",
                "c.kore",
            ],
            &["kore-rpc", "d.kore", "--module", "M", "--server-port", "0"],
            &[
                "kore-match-disjunction",
                "d.kore",
                "--module",
                "M",
                "--disjunction",
                "d.kore",
                "--match",
                "p.kore",
            ],
            &[
                "kprove",
                "spec.k",
                "--compiled-definition",
                "c",
                "--main-module",
                "M",
            ],
        ];
        let smt = |command: &[&str], flags: &[&str]| -> Result<BackendOptions, clap::Error> {
            let arguments = ["krust"].iter().chain(command).chain(flags).copied();
            Ok(match Cli::try_parse_from(arguments)?.command {
                Command::Krun(options) => options.smt.options(),
                Command::KoreExec(options) => options.smt.options(),
                Command::KoreSimplify(options) => options.smt.options(),
                Command::KoreGetModel(options) => options.smt.options(),
                Command::KoreImplies(options) => options.smt.options(),
                Command::KoreRpc(options) => options.smt.options(),
                Command::KoreMatchDisjunction(options) => options.smt.options(),
                Command::Kprove(options) => options.smt.options(),
                other => panic!("not a solver command: {other:?}"),
            })
        };
        let units = |units: u32| BackendOptions {
            smt_budget: SmtBudget::Units(NonZeroU32::new(units).unwrap()),
            smt_retry_limit: 3,
        };
        for command in commands {
            assert_eq!(
                smt(command, &[]).unwrap(),
                BackendOptions::DEFAULT,
                "{command:?}"
            );
            assert_eq!(
                smt(command, &["--smt-resource-limit", "9"]).unwrap(),
                units(9),
                "{command:?}"
            );
            assert_eq!(
                smt(command, &["--smt-timeout", "40"]).unwrap(),
                BackendOptions {
                    smt_budget: SmtBudget::clock(40),
                    smt_retry_limit: 3,
                },
                "{command:?}"
            );
            let both = smt(
                command,
                &["--smt-timeout", "40", "--smt-resource-limit", "9"],
            )
            .unwrap_err();
            assert_eq!(
                both.kind(),
                clap::error::ErrorKind::ArgumentConflict,
                "{command:?}"
            );
            assert!(
                smt(command, &["--smt-resource-limit", "0"]).is_err(),
                "{command:?}"
            );
        }
    }

    #[test]
    fn model_output_distinguishes_sat_unsat_and_unknown() {
        let variable = Variable::new("X", BackendSort::simple("SortInt"));
        let substitution = Substitution::from([(
            variable,
            Term::raw_domain_value(BackendSort::simple("SortInt"), "42"),
        )]);

        let solver = SolverReport::of(BackendOptions::DEFAULT);
        let sat = model_output(
            ModelResult::Sat(substitution),
            Some(&BackendSort::simple("SortBool")),
            &solver,
        )
        .unwrap();
        let unsat = model_output(ModelResult::Unsat, None, &solver).unwrap();
        let unknown = model_output(ModelResult::Unknown("timeout".into()), None, &solver).unwrap();

        let sat: serde_json::Value = serde_json::from_str(&sat).unwrap();
        assert_eq!(sat["satisfiable"], "Sat");
        assert_eq!(sat["substitution"]["format"], "KORE");
        let unconstrained: serde_json::Value = serde_json::from_str(
            &model_output(
                ModelResult::Sat(Substitution::new()),
                Some(&BackendSort::simple("SortBool")),
                &solver,
            )
            .unwrap(),
        )
        .unwrap();
        assert_eq!(
            unconstrained,
            serde_json::json!({ "satisfiable": "Sat", "solver": solver })
        );
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&unsat).unwrap()["satisfiable"],
            "Unsat"
        );
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&unknown).unwrap()["satisfiable"],
            "Unknown"
        );
    }

    #[test]
    fn model_substitution_flattens_multiple_bindings() {
        let value_sort = BackendSort::simple("SortInt");
        let result_sort = BackendSort::simple("SortBool");
        let substitution = Substitution::from([
            (
                Variable::new("X", value_sort),
                Term::raw_domain_value(value_sort, "1"),
            ),
            (
                Variable::new("Y", value_sort),
                Term::raw_domain_value(value_sort, "2"),
            ),
            (
                Variable::new("Z", value_sort),
                Term::raw_domain_value(value_sort, "3"),
            ),
        ]);

        let pattern = model_substitution(&substitution, &result_sort).unwrap();
        let KorePattern::And { arguments, .. } = &pattern else {
            panic!("multiple model bindings should form a conjunction");
        };
        assert_eq!(arguments.len(), 3);
        assert!(
            arguments
                .iter()
                .all(|argument| matches!(argument, KorePattern::Equals { .. }))
        );
    }

    #[test]
    fn generated_variable_names_use_natural_numeric_order() {
        assert_eq!(
            externalize::natural_name_order("RuleVar_Gen2", "RuleVar_Gen10"),
            std::cmp::Ordering::Less
        );
        assert_eq!(
            externalize::natural_name_order("RuleVar_Gen02", "RuleVar_Gen2"),
            std::cmp::Ordering::Greater
        );
        assert_eq!(
            externalize::natural_name_order("RuleVar_A", "RuleVar_B"),
            std::cmp::Ordering::Less
        );
    }

    #[test]
    fn execution_depth_is_unlimited_by_default() {
        let krun = Cli::try_parse_from([
            "krust",
            "krun",
            "definition.k",
            "--main-module",
            "MAIN",
            "--sort",
            "Exp",
            "--expression",
            "0",
            "--max-simplification-iterations",
            "17",
        ])
        .unwrap();
        let Command::Krun(krun) = krun.command else {
            panic!("expected krun command");
        };
        let krun = KrunOptions::from(krun);
        assert_eq!(krun.syntax_module, None);
        assert_eq!(krun.io, None);
        assert_eq!(krun.depth, u64::MAX);
        assert_eq!(krun.max_simplification_iterations, 17);

        let kore_exec = Cli::try_parse_from([
            "krust",
            "kore-exec",
            "definition.kore",
            "--module",
            "MAIN",
            "--pattern",
            "program.kore",
            "--max-simplification-iterations",
            "19",
        ])
        .unwrap();
        let Command::KoreExec(kore_exec) = kore_exec.command else {
            panic!("expected kore-exec command");
        };
        assert_eq!(kore_exec.depth, None);
        assert_eq!(kore_exec.max_simplification_iterations, Some(19));
    }

    #[test]
    fn parses_kore_match_disjunction_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kore-match-disjunction",
            "definition.kore",
            "--module",
            "MAIN",
            "--disjunction",
            "states.kore",
            "--match",
            "target.kore",
            "--output",
            "result.kore",
        ])
        .unwrap();
        let Command::KoreMatchDisjunction(options) = cli.command else {
            panic!("expected kore-match-disjunction command");
        };

        assert_eq!(options.definition, Path::new("definition.kore"));
        assert_eq!(options.module, "MAIN");
        assert_eq!(options.disjunction, Path::new("states.kore"));
        assert_eq!(options.pattern, Path::new("target.kore"));
        assert_eq!(options.output.as_deref(), Some(Path::new("result.kore")));
    }

    #[test]
    fn parses_kprove_claim_selection_and_bounds() {
        let cli = Cli::try_parse_from([
            "krust",
            "kprove",
            "spec.k",
            "--main-module",
            "SPEC",
            "--definition-module",
            "SEMANTICS",
            "--claim",
            "first",
            "--claim",
            "second",
            "--exclude",
            "excluded",
            "--trusted",
            "trusted",
            "--depth",
            "42",
            "--max-simplification-iterations",
            "23",
            "--breadth",
            "7",
            "--max-counterexamples",
            "3",
            "--save-proofs",
            "proofs.kore",
            "--smt-prelude",
            "prelude.smt2",
            "--min-depth",
            "2",
            "--allow-vacuous",
            "--graph-search",
            "depth-first",
            "--set-step-timeout",
            "9",
            "--moving-average",
        ])
        .unwrap();
        let Command::Kprove(options) = cli.command else {
            panic!("expected kprove command");
        };
        let options = KproveOptions::from(options);

        let KproveInput::Source(common) = &options.input else {
            panic!("expected source input");
        };
        assert_eq!(common.definition, Path::new("spec.k"));
        assert_eq!(options.module, "SPEC");
        assert_eq!(options.definition_module, "SEMANTICS");
        assert_eq!(options.claims, ["first", "second"]);
        assert_eq!(options.excluded_claims, ["excluded"]);
        assert_eq!(options.trusted_claims, ["trusted"]);
        assert_eq!(options.depth, 42);
        assert_eq!(options.max_simplification_iterations, 23);
        assert_eq!(options.breadth_limit, Some(7));
        assert_eq!(options.max_counterexamples, 3);
        assert_eq!(
            options.save_proofs.as_deref(),
            Some(Path::new("proofs.kore"))
        );
        assert_eq!(
            options.smt_prelude.as_deref(),
            Some(Path::new("prelude.smt2"))
        );
        assert_eq!(options.min_depth, 2);
        assert!(options.allow_vacuous);
        assert_eq!(options.graph_search, ProofSearchOrder::DepthFirst);
        assert_eq!(options.step_timeout, Some(Duration::from_secs(9)));
        assert!(options.moving_average_timeout);
        assert_eq!(options.smt, BackendOptions::DEFAULT);
    }

    #[test]
    fn parses_kprove_prepared_definition_and_specification_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "kprove",
            "--compiled-definition",
            "spec-kompiled",
            "--main-module",
            "SPEC",
            "--load-only",
        ])
        .unwrap();
        let Command::Kprove(options) = cli.command else {
            panic!("expected kprove command");
        };
        let options = KproveOptions::from(options);
        let KproveInput::Compiled(path) = options.input else {
            panic!("expected compiled input");
        };
        assert_eq!(path, Path::new("spec-kompiled"));
        assert_eq!(options.module, "SPEC");
        assert!(options.load_only);

        let cli = Cli::try_parse_from([
            "krust",
            "kprove",
            "spec.k",
            "--compiled-definition",
            "semantics-kompiled",
            "--main-module",
            "SPEC",
        ])
        .unwrap();
        let Command::Kprove(options) = cli.command else {
            panic!("expected kprove command");
        };
        let options = KproveOptions::from(options);
        let KproveInput::SourceWithCompiled { source, compiled } = options.input else {
            panic!("expected source plus compiled input");
        };
        assert_eq!(source.definition, Path::new("spec.k"));
        assert_eq!(compiled, Path::new("semantics-kompiled"));
        assert!(
            Cli::try_parse_from([
                "krust",
                "kprove",
                "spec.k",
                "--main-module",
                "SPEC",
                "--load-only",
            ])
            .is_err()
        );
    }

    #[test]
    fn parses_check_hook_laws_options() {
        let cli = Cli::try_parse_from([
            "krust",
            "check-hook-laws",
            "spec.k",
            "-m",
            "SPEC",
            "--definition-module",
            "SEMANTICS",
            "--hook-module",
            "a.wasm",
            "--hook-module",
            "b.wasm",
            "--max-assignments",
            "30",
            "--max-counterexamples",
            "2",
            "--seed",
            "7",
        ])
        .unwrap();
        let Command::CheckHookLaws(options) = cli.command else {
            panic!("expected check-hook-laws command");
        };
        let options = CheckHookLawsOptions::from(options);
        let KproveInput::Source(source) = &options.input else {
            panic!("expected source input");
        };
        assert_eq!(source.definition, Path::new("spec.k"));
        assert_eq!(options.module, "SPEC");
        assert_eq!(options.definition_module, "SEMANTICS");
        assert_eq!(
            options.hook_modules,
            [PathBuf::from("a.wasm"), PathBuf::from("b.wasm")]
        );
        assert_eq!(
            options.laws,
            k_rust_backend::hook_laws::LawCheckOptions {
                max_assignments: 30,
                max_counterexamples: 2,
                seed: 7,
            }
        );

        let cli = Cli::try_parse_from([
            "krust",
            "check-hook-laws",
            "--compiled-definition",
            "kompiled",
            "--main-module",
            "MAIN",
        ])
        .unwrap();
        let Command::CheckHookLaws(options) = cli.command else {
            panic!("expected check-hook-laws command");
        };
        let options = CheckHookLawsOptions::from(options);
        let KproveInput::Compiled(path) = &options.input else {
            panic!("expected compiled input");
        };
        assert_eq!(path, Path::new("kompiled"));
        assert_eq!(options.definition_module, "MAIN");
        assert_eq!(
            options.laws,
            k_rust_backend::hook_laws::LawCheckOptions::default()
        );

        // An input and the main module are required; no assignment budget is no check.
        assert!(Cli::try_parse_from(["krust", "check-hook-laws", "-m", "MAIN"]).is_err());
        assert!(Cli::try_parse_from(["krust", "check-hook-laws", "d.k"]).is_err());
        assert!(
            Cli::try_parse_from([
                "krust",
                "check-hook-laws",
                "d.k",
                "-m",
                "MAIN",
                "--max-assignments",
                "0",
            ])
            .is_err()
        );
    }

    #[test]
    fn saved_proofs_keep_declarations_and_only_proven_claims() {
        let definition = parse_kore_definition(
            r#"[]
            module SPEC
              sort SortS{} []
              symbol a{}() : SortS{} []
              axiom{} \top{SortS{}}() [UNIQUE'Unds'ID{}("axiom")]
              claim{} \implies{SortS{}}(\top{SortS{}}(), weakAlwaysFinally{SortS{}}(\top{SortS{}}())) [UNIQUE'Unds'ID{}("first")]
              claim{} \implies{SortS{}}(\top{SortS{}}(), weakAlwaysFinally{SortS{}}(\bottom{SortS{}}())) [UNIQUE'Unds'ID{}("second")]
            endmodule []"#,
        )
        .unwrap();
        let saved = saved_proof_definition(
            &definition.modules[0],
            &BTreeMap::from([(
                ProvenClaim {
                    id: "second".into(),
                    mode: ReachabilityMode::AllPath,
                },
                ProofDependence {
                    hooks: ProvidedHooks::from(["KRYPTO.keccak256".to_owned()]),
                    readings: Default::default(),
                },
            )]),
            "digest",
        );
        let module = &saved.modules[0];

        assert_eq!(module.name, SAVED_PROOFS_MODULE);
        assert_eq!(module.sentences.len(), 3);
        assert!(matches!(
            module.sentences.as_slice(),
            [
                KoreSentence::SortDeclaration { .. },
                KoreSentence::SymbolDeclaration { .. },
                KoreSentence::Claim { .. }
            ]
        ));
        assert_eq!(
            claim_unique_id(&module.sentences[2]).as_deref(),
            Some("second")
        );
        // The saved claim carries the provided hooks its proof depends on, which a later run
        // reads back with it.
        assert_eq!(
            saved_claim_provided_hooks(&module.sentences[2]),
            Some(ProvidedHooks::from(["KRYPTO.keccak256".to_owned()]))
        );

        let rendered = KorePrinter::compact().print_definition(&saved);
        let reparsed = parse_kore_definition(&rendered).unwrap();
        assert_eq!(reparsed, saved);
    }

    #[test]
    fn accepts_program_expressions_that_begin_with_a_hyphen() {
        let cli = Cli::try_parse_from([
            "krust",
            "kast",
            "definition.k",
            "--module",
            "MAIN",
            "--sort",
            "Int",
            "--expression",
            "-1",
        ])
        .unwrap();
        let Command::Kast(options) = cli.command else {
            panic!("expected kast command");
        };

        assert_eq!(options.expression.as_deref(), Some("-1"));
    }
}
