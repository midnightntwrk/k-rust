use crate::{
    CollectorPlan, DefinitionRequest, DiagnosticEnvelope, DiagnosticStage, FacetSelector,
    GenerationError, KrsCfg, PlanningError, PlanningErrorKind, RegistrationMode,
    diagnostic_envelope, metadata::cargo_metadata,
};
use krs_collector::{CollectionError, FacadeAliases};
use krs_compiler::{
    DEFINITION_ARTIFACT, DEFINITION_IR_ARTIFACT, DESCRIPTOR_ARTIFACT, DescriptorLoweringError,
    EmitError, EmittedK, LoweringError, ReferenceExpansionError, SEMANTIC_ARTIFACT,
    SOURCES_ARTIFACT, SPEC_ARTIFACT, SYMBOLS_ARTIFACT, declared_cell_types, emit_k,
    expand_package_reference_source, lower_descriptor_bundle, lower_semantic_theory,
};
use krs_diagnostic::{Diagnostic, ToDiagnostic};
use krs_ir::measure::Timings;
use krs_ir::measure::{Counters, Measurement};
use krs_ir::{DescriptorBundle, PackageId};
use krs_k_rust::{
    Backend, CompiledArtifacts, ConfigurationContext, DefinitionCompileError,
    FRONTEND_CAPABILITIES, Route,
};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::error::Error;
use std::ffi::OsStr;
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

mod agreement;
mod bundle;
mod cases;
mod collected;
mod collector;
mod compare;
mod counters;
mod definition_cache;
mod exec;
mod failed_items;
mod gc;
mod hooks_build;
mod output;
mod result_cache;
mod session;
mod skipped_operand;
mod stage_cache;
mod supervisor;
use collector::{
    build_collector_measured, discover_runtime, generate_collector, run_collector,
    rustc_host_target,
};
use counters::{count_bundle, count_definition};
use definition_cache::{DefinitionCache, RunDefinition};
pub use gc::{DEFAULT_GC_KEEP, GcReport, GcRequest, execute_gc, execute_gc_at};
use output::{prepare_output, remove_other_emitted, write_output};
use result_cache::ResultCache;
use stage_cache::StageCache;

/// Category of a production KRS command.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CommandKind {
    /// Check Rust and the complete selected KRS theory.
    Check,
    /// Print the deterministic layer-2 Rust reference surface.
    Expand,
    /// Emit the complete canonical source projection and shared sidecars.
    EmitK,
    /// Compile the same Definition IR through the native frontend.
    Build,
    /// Parse program text with the definition's program grammar.
    Parse,
    /// Run a program on one path, as krun does.
    Run,
    /// Return the set of reachable states, as `krun --search` does.
    Search,
    /// Prove the definition's claims, as kprove does.
    Prove,
    /// Run a batch of named cases and report each one's verdict.
    Cases,
    /// Compare two sides (ends, observations), or an end against a case's expectation.
    Compare,
    /// Persistent JSONL stdio session loading the definition once for sequential typed runs.
    Session,
    /// Write the browser bundle: k-rust-wasm, the compiled definition, its hook modules, their
    /// manifest and a loader.
    Bundle,
}

impl CommandKind {
    /// The command-line spelling, as recorded in measurement documents.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Expand => "expand",
            Self::EmitK => "emit-k",
            Self::Build => "build",
            Self::Parse => "parse",
            Self::Run => "run",
            Self::Search => "search",
            Self::Prove => "prove",
            Self::Cases => "cases",
            Self::Compare => "compare",
            Self::Session => "session",
            Self::Bundle => "bundle",
        }
    }

    /// Whether a successful result is stored and restored by the result cache.
    /// Runs and their relatives are never cached (they reuse the prepared definition and the
    /// compiled stage).
    #[must_use]
    pub const fn reuses_results(self) -> bool {
        matches!(self, Self::Check | Self::EmitK | Self::Build)
    }

    /// Whether the command executes the definition (`run`, `search`, `prove`, `cases`,
    /// `compare`), so that its exit status is one of [`exit_status`]'s.
    #[must_use]
    pub const fn executes(self) -> bool {
        matches!(
            self,
            Self::Run | Self::Search | Self::Prove | Self::Cases | Self::Compare | Self::Session
        )
    }

    /// The exit status of this command when it fails. An executing command: with `error`,
    /// [`exit_status::UNANSWERED`] for a run with no one path, else [`exit_status::UNASKED`];
    /// with `None` (output or measurement not written), [`exit_status::UNASKED`]. Any other
    /// command: the error's own status ([`CommandError::exit_code`]), 1 for `None`.
    #[must_use]
    pub fn failure_status(self, error: Option<&CommandError>) -> i32 {
        match error {
            Some(error) if self.executes() => error.execution_status(),
            None if self.executes() => exit_status::UNASKED,
            Some(error) => error.exit_code(),
            None => 1,
        }
    }
}

/// The exit statuses of the commands that execute the definition ([`CommandKind::executes`]).
///
/// Each status names the action the caller takes next, and there are four actions:
/// - [`YES`]: rely on the answer;
/// - [`NO`]: act on a finding;
/// - [`UNASKED`]: fix the input or the command, since the question could not be asked;
/// - [`UNANSWERED`]: ask again with more budget or by another approach, since the question was
///   asked and has no answer.
///
/// A refusal of an input is the question being ill-posed, not an answer, so it is [`UNASKED`],
/// beside a usage error and every other error.
/// A batch ([`join`]) is [`UNASKED`] when a member is, since its answer is then incomplete;
/// else [`NO`] when a member is a finding; else [`UNANSWERED`] when one has no answer; else
/// [`YES`].
pub mod exit_status {
    /// The run completed, the expectation is met, the sides are equal, every claim is proven or
    /// trusted.
    pub const YES: i32 = 0;
    /// A finding: the expectation is unmet, the sides differ, a claim is disproved or failed.
    pub const NO: i32 = 1;
    /// The question could not be asked: a usage error, a refused input, case, expectation, view
    /// or definition, or any other error.
    pub const UNASKED: i32 = 2;
    /// No answer: an inconclusive halt, search, verdict or proof.
    pub const UNANSWERED: i32 = 3;

    /// The status of a batch of two parts whose statuses are `left` and `right`: the one that
    /// comes first of [`UNASKED`], [`NO`], [`UNANSWERED`] and [`YES`]. A status that is none of
    /// the four counts as [`UNASKED`].
    #[must_use]
    pub const fn join(left: i32, right: i32) -> i32 {
        const fn rank(status: i32) -> u8 {
            match status {
                YES => 0,
                UNANSWERED => 1,
                NO => 2,
                _ => 3,
            }
        }
        let (left, right) = (normal(left), normal(right));
        if rank(left) >= rank(right) {
            left
        } else {
            right
        }
    }

    /// `status`, or [`UNASKED`] when it is none of the four.
    const fn normal(status: i32) -> i32 {
        match status {
            YES | NO | UNASKED | UNANSWERED => status,
            _ => UNASKED,
        }
    }
}

/// The exit status of a comparison's verdict ([`exit_status`]), an expectation's or two sides':
/// equal (met) is yes, differs (unmet) a finding, inconclusive no answer.
pub(crate) const fn compared_status(verdict: &krs_exec::Compared) -> i32 {
    match verdict {
        krs_exec::Compared::Equal => exit_status::YES,
        krs_exec::Compared::Differs(_) => exit_status::NO,
        krs_exec::Compared::Inconclusive(_) => exit_status::UNANSWERED,
    }
}

/// A production command with its command-specific inputs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Command {
    /// Check Rust and the selected KRS theory as every command that compiles it would.
    Check {
        /// The one native backend dialect to judge (`--backend`); every native route when absent.
        backend: Option<Backend>,
        /// Print each package's program-syntax partition instead of the summary.
        partition: bool,
        /// Fail with exit 1 when the definition has any reachable `assumed` totality
        /// (`--deny-assumed`); ignores `underspecified` functions.
        deny_assumed: bool,
    },
    /// Print the deterministic layer-2 Rust reference surface: the one module file expansion
    /// changes on stdout, or every changed file under `output`.
    Expand {
        /// Directory to write each changed module file into, at its package-relative path.
        output: Option<PathBuf>,
    },
    /// Emit the canonical K with the symbol and source maps that carry it back to the authored
    /// source, and with `ir` also KRS's three internal levels.
    EmitK {
        /// Artifact directory to populate.
        output: PathBuf,
        /// Also write the descriptor bundle, the Semantic IR and the Definition IR (`--ir`,
        /// [`krs_compiler::IR_ARTIFACTS`]).
        ir: bool,
    },
    /// Compile Definition IR with a native backend dialect into an artifact directory.
    Build {
        /// Native backend dialect to compile.
        backend: Backend,
        /// Artifact directory to populate.
        output: PathBuf,
    },
    /// Parse program text (`krs parse`).
    Parse(ParseRequest),
    /// Run a program (`krs run`).
    Run(RunRequest),
    /// Search a program's reachable states (`krs search`).
    Search(SearchRequest),
    /// Prove claims (`krs prove`).
    Prove(ProveRequest),
    /// Run a batch of cases (`krs cases`).
    Cases(CasesRequest),
    /// Compare two sides (`krs compare`).
    Compare(CompareRequest),
    /// Run a persistent JSONL stdio session (`krs session`).
    Session(SessionRequest),
    /// Write the browser bundle of the definition (`krs bundle`).
    Bundle {
        /// The directory wasm-pack wrote k-rust-wasm to (`bindings_bg.wasm`, `bindings.js`).
        k_rust_wasm: PathBuf,
        /// Artifact directory to populate.
        output: PathBuf,
    },
}

pub use cases::{CASES_SCHEMA, CasesOutput, CasesRequest};
pub use collected::{
    CollectedDefinition, EmittedDefinition, EmittedRule, RetainedEmission, collect_descriptors,
};
#[cfg(feature = "kink")]
pub(crate) use collected::{BuiltCollector, PlannedCollection, RetainMode, plan_collection};
pub use compare::{COMPARE_SCHEMA, CompareOutput, CompareRequest, CompareSides, SideFile};
pub use session::{SESSION_SCHEMA, SessionRequest};
pub use exec::{
    ColorChoice, DEFAULT_VIEW_BUDGET, ParseRequest, ProgramSource, ProveRequest, RunRequest,
    SearchRequest, TermOutput,
};
/// A package's hook module as `krs run`, `search` and `prove` build it: `krs kink` builds the
/// modules of the package it judges by the same function (`hooks_build::build_hook_modules`).
#[cfg(feature = "kink")]
pub(crate) use hooks_build::HookModule as BuiltHookModule;
pub use supervisor::{supervise_prove, watch_supervisor};

impl Command {
    /// Return the command category recorded in measurements and cache file names.
    #[must_use]
    pub const fn kind(&self) -> CommandKind {
        match self {
            Self::Check { .. } => CommandKind::Check,
            Self::Expand { .. } => CommandKind::Expand,
            Self::EmitK { .. } => CommandKind::EmitK,
            Self::Build { .. } => CommandKind::Build,
            Self::Parse(_) => CommandKind::Parse,
            Self::Run(_) => CommandKind::Run,
            Self::Search(_) => CommandKind::Search,
            Self::Prove(_) => CommandKind::Prove,
            Self::Cases(_) => CommandKind::Cases,
            Self::Compare(_) => CommandKind::Compare,
            Self::Session(_) => CommandKind::Session,
            Self::Bundle { .. } => CommandKind::Bundle,
        }
    }

    /// The solver options of the backends the command builds: what `run`, `search` and `prove`
    /// were given (`--smt-resource-limit`, `--smt-clock-ms`, `--smt-retries`), and krs's default,
    /// [`krs_exec::BackendOptions::DEFAULT`], for every other command.
    #[must_use]
    pub const fn solver(&self) -> krs_exec::BackendOptions {
        match self {
            Self::Run(request) => request.solver,
            Self::Search(request) => request.solver,
            Self::Prove(request) => request.solver,
            Self::Cases(request) => request.solver,
            Self::Compare(request) => request.solver,
            Self::Session(request) => request.solver,
            _ => krs_exec::BackendOptions::DEFAULT,
        }
    }

    /// The native backend dialect, for the commands that check or compile one.
    #[must_use]
    pub const fn backend(&self) -> Option<Backend> {
        match self {
            Self::Check { backend, .. } => *backend,
            Self::Build { backend, .. } => Some(*backend),
            Self::Expand { .. }
            | Self::EmitK { .. }
            | Self::Parse(_)
            | Self::Run(_)
            | Self::Search(_)
            | Self::Prove(_)
            | Self::Cases(_)
            | Self::Compare(_)
            | Self::Session(_)
            | Self::Bundle { .. } => None,
        }
    }

    /// Whether a `check` prints the program-syntax partition (`--partition`).
    #[must_use]
    pub const fn partition(&self) -> bool {
        matches!(
            self,
            Self::Check {
                partition: true,
                ..
            }
        )
    }

    /// The KRS-owned artifact directory, for the commands that write one; `expand`'s output is
    /// a source overlay, not such a directory.
    #[must_use]
    pub fn output(&self) -> Option<&Path> {
        match self {
            Self::EmitK { output, .. }
            | Self::Build { output, .. }
            | Self::Bundle { output, .. } => Some(output),
            Self::Check { .. }
            | Self::Expand { .. }
            | Self::Parse(_)
            | Self::Run(_)
            | Self::Search(_)
            | Self::Prove(_)
            | Self::Cases(_)
            | Self::Compare(_)
            | Self::Session(_) => None,
        }
    }
}

/// Diagnostic presentation selected by the command-line caller.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum MessageFormat {
    /// Render annotated source snippets for people.
    #[default]
    Human,
    /// One schema-2 envelope line per diagnostic, located or not.
    Json,
}

/// Explicit input to one production command execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommandRequest {
    /// Command to execute.
    pub command: Command,
    /// Cargo manifest used for metadata and collector planning.
    pub manifest_path: PathBuf,
    /// Selected root definition facet.
    pub root: FacetSelector,
    /// Explicitly composed dependency facets.
    pub dependencies: Vec<FacetSelector>,
    /// KRS-owned rustc cfg values.
    pub cfg: Vec<KrsCfg>,
    /// Descriptor registration mechanism of the generated collector.
    ///
    /// [`RegistrationMode::Explicit`] is build and parity tooling; authored
    /// packages use the default.
    pub registration: RegistrationMode,
    /// Force the full pipeline even when an unchanged result is available.
    pub no_reuse: bool,
    /// Presentation of diagnostics; execution and artifact caching are independent of it.
    pub message_format: MessageFormat,
    /// `krs --profile`: overrides every package's raw K `profile` metadata.
    pub profile: Option<krs_ir::RawKProfile>,
}

/// Stable command stdout and success diagnostics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommandOutcome {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    exit_code: i32,
    warnings: crate::DiagnosticReports,
}

impl CommandOutcome {
    /// Native warnings reported after successful execution, including cache restoration.
    #[must_use]
    pub const fn warnings(&self) -> &crate::DiagnosticReports {
        &self.warnings
    }

    /// Bytes to write to stdout after successful execution.
    #[must_use]
    pub fn stdout(&self) -> &[u8] {
        &self.stdout
    }

    /// Status and trace lines to write to stderr after the diagnostics.
    #[must_use]
    pub fn stderr(&self) -> &[u8] {
        &self.stderr
    }

    /// The process exit status: one of [`exit_status`]'s for a command that executes the
    /// definition (or the exit cell's value for a completed `krs run`), 0 for any other.
    #[must_use]
    pub const fn exit_code(&self) -> i32 {
        self.exit_code
    }
}

struct PreparedDefinition {
    /// The warnings the collector reported for the bundle's sentences (an admitted `cells!`
    /// entry with no effect, `krs::analysis::no-effect-entry`), reported by every command that
    /// lowers the definition ([`definition_warnings`]).
    collection_warnings: Vec<crate::DiagnosticEnvelope>,
    /// Allowed quoted hooks and `raw_k!` sentences, and functions only Z3
    /// can evaluate (`smt_hook` without equations), reported by every
    /// command that lowers the definition ([`definition_warnings`]).
    raw_k_warnings: Vec<krs_diagnostic::Diagnostic>,
    /// `k::is!` and `k::project!` terms that test nothing, total functions
    /// with arguments no equation defines, tests of a partial construct
    /// that do not protect it (`krs::analysis::dead-guard`), and contexts and
    /// strict positions whose hole can never be a result
    /// (`krs::analysis::never-cools`), reported by every command that lowers
    /// the definition ([`definition_warnings`]).
    sort_test_warnings: Vec<krs_diagnostic::Diagnostic>,
    bundle: DescriptorBundle,
    semantic: krs_ir_levels::SemanticTheory,
    lowered: krs_compiler::LoweredDefinition,
    /// k-rust's compiles of `lowered`, kept only for the agreement test.
    compiles: agreement::CompileMemo,
    /// The lowering `semantic` comes from, kept for `krs expand`, which prints each readable
    /// rule's elaborated rule ([`krs_compiler::RetainedLowering::printed_rules`]).
    retained: Option<krs_compiler::RetainedLowering>,
}

type OutputArtifact = (String, Vec<u8>);

struct CommandExecution {
    outcome: CommandOutcome,
    artifacts: Vec<OutputArtifact>,
}

impl CommandExecution {
    fn without_artifacts(outcome: CommandOutcome) -> Self {
        Self {
            outcome,
            artifacts: Vec::new(),
        }
    }
}

/// Execute one complete Cargo/collector/compiler command pipeline.
///
/// Every command collects the same canonical [`DescriptorBundle`], lowers it
/// through the same semantic theory and Definition IR, and then dispatches
/// only at the final command-specific stage. `build` calls only the permanent
/// structured native seam; it never invokes the provisional oracle or parses
/// emitted K source.
///
/// # Errors
///
/// Returns a typed stage error.
/// A native compilation or adapter failure without diagnostics is [`CommandError::Native`].
/// Native failures carrying diagnostics are [`CommandError::NativeDiagnostics`];
/// each diagnostic is translated independently, into an envelope with or without an authored range.
pub fn execute_command(request: &CommandRequest) -> Result<CommandOutcome, CommandError> {
    execute_command_measured(request, &mut Measurement::disabled())
}

/// [`execute_command`] that records opt-in phase timings and work counters
/// (`krs-timings/1` and `krs-counters/1`, documented in [`krs_ir::measure`]).
///
/// Measurement never changes stdout or any artifact. On failure, `measurement`
/// holds every completed span and names the failing one.
///
/// # Errors
///
/// Fails exactly when [`execute_command`] fails.
pub fn execute_command_measured(
    request: &CommandRequest,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    execute_command_reported(request, measurement).0
}

/// Executes a command and retains selected package paths for diagnostic rendering.
/// Source context remains available on failure and on cache restoration.
pub fn execute_command_reported(
    request: &CommandRequest,
    measurement: &mut Measurement,
) -> (
    Result<CommandOutcome, CommandError>,
    crate::DiagnosticSources,
) {
    let mut sources = crate::DiagnosticSources::default();
    let result = execute_with_sources(request, measurement, &mut sources);
    (result, sources)
}

fn execute_with_sources(
    request: &CommandRequest,
    measurement: &mut Measurement,
    sources: &mut crate::DiagnosticSources,
) -> Result<CommandOutcome, CommandError> {
    measurement.counters.set("result.reused", 0u64);
    validate_request(request)?;
    let metadata = measurement.timings.try_span("cargo.metadata.input", |_| {
        cargo_metadata(&request.manifest_path)
    })?;
    let request = &composed_request(request, &metadata)?;
    execute_composed(request, &metadata, measurement, sources)
}

/// [`execute_with_sources`] of `request`, whose composition is complete ([`composed_request`]),
/// in the package graph `metadata`.
fn execute_composed(
    request: &CommandRequest,
    metadata: &crate::CargoMetadata,
    measurement: &mut Measurement,
    sources: &mut crate::DiagnosticSources,
) -> Result<CommandOutcome, CommandError> {
    let (dependencies, observer_dependencies) = composed_dependencies(request, metadata)?;
    let plan = plan_collector(request, &dependencies, metadata, &mut measurement.timings)?;
    *sources = crate::DiagnosticSources::from_plan(&plan);
    let collector_directory = generate_collector(metadata, &plan, measurement)?;
    let executable = build_collector_measured(&collector_directory, &plan, None, measurement)?;
    if let Command::Bundle {
        k_rust_wasm,
        output,
    } = &request.command
    {
        return bundle::execute(
            request,
            k_rust_wasm,
            output,
            &plan,
            &collector_directory,
            &executable,
            metadata,
            measurement,
        );
    }
    if matches!(
        request.command,
        Command::Parse(_)
            | Command::Run(_)
            | Command::Search(_)
            | Command::Prove(_)
            | Command::Cases(_)
            | Command::Compare(_)
            | Command::Session(_)
    ) {
        let (definition, unstored) = run_definition(
            request,
            &plan,
            &collector_directory,
            &executable,
            metadata,
            Some(&plan),
            measurement,
        )?;
        // Every executing command loads the definition's backend, which serves its project hooks
        // by the modules that compute them: `krs parse` loads it to read the program, `krs
        // cases` and `krs compare` to run their sides. So each builds them; a plan without a
        // hooks crate builds none.
        let hook_modules =
            hooks_build::build_hook_modules(&plan, definition.definition(), metadata, measurement)?;
        return execute_on(
            definition,
            unstored,
            &hook_modules,
            request,
            &observer_dependencies,
            sources,
            metadata.workspace_root.as_deref().map(Path::new),
            measurement,
        );
    }
    lower_and_execute(
        request,
        metadata,
        &plan,
        &collector_directory,
        &executable,
        sources,
        measurement,
    )
}

/// A command of `request` that reads the whole lowering (`check`, `expand`, `emit-k`, `build`),
/// whose collector `executable` Cargo has just brought up to date in `collector_directory`:
/// its stored result restored, or the package collected, lowered and judged.
fn lower_and_execute(
    request: &CommandRequest,
    metadata: &crate::CargoMetadata,
    plan: &CollectorPlan,
    collector_directory: &Path,
    executable: &Path,
    sources: &crate::DiagnosticSources,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    let cache = ResultCache::new(collector_directory, executable, request);
    if request.command.kind().reuses_results() && reuses(request) {
        let started = std::time::Instant::now();
        if let Some(outcome) = cache.restore(request, &mut measurement.counters)? {
            measurement
                .timings
                .record("result.reuse", started.elapsed().as_secs_f64(), 0);
            measurement.counters.set("result.reused", 1u64);
            return Ok(outcome);
        }
    }
    let collected = run_collector(
        collector_directory,
        executable,
        metadata,
        Some(plan),
        measurement,
    )?;
    let read_set = collected.read_set;
    // `krs expand` prints each readable rule's elaborated rule, which lowering keeps when asked.
    let retain = match &request.command {
        Command::Expand { .. } => true,
        Command::Check { .. } => check_expands(),
        _ => false,
    };
    let prepared = prepare(
        collected.stdout,
        collected.warnings,
        plan,
        request.profile,
        retain,
        measurement,
    )?;
    let warnings = definition_warnings(&prepared);
    let hook_modules = checked_hook_modules(request, plan, &prepared, metadata, measurement)
        .map_err(|error| error.warned(warnings.clone()))?;

    let mut outcome = match &request.command {
        Command::Check {
            backend,
            partition,
            deny_assumed,
        } => check(
            &prepared,
            *backend,
            *partition,
            *deny_assumed,
            &hook_modules,
            sources,
            measurement,
        )
        .map(CommandExecution::without_artifacts),
        Command::Expand { output } => measurement
            .timings
            .try_span("expand.render", |_| {
                expand(&prepared, plan, output.as_deref())
            })
            .map(CommandExecution::without_artifacts),
        Command::EmitK { output, ir } => emit(&prepared, output, *ir, measurement),
        Command::Build { backend, output } => build(&prepared, *backend, output, measurement),
        Command::Parse(_)
        | Command::Run(_)
        | Command::Search(_)
        | Command::Prove(_)
        | Command::Cases(_)
        | Command::Compare(_)
        | Command::Session(_)
        | Command::Bundle { .. } => unreachable!("an executing command returned above"),
    };
    verify_check_sidecars(&request.command, &prepared, plan, &hook_modules, &mut outcome);
    measurement.timings.span("release", |_| drop(prepared));
    if let Ok(ref value) = outcome
        && request.command.kind().reuses_results()
    {
        cache.store(
            request,
            &value.outcome,
            &value.artifacts,
            &read_set,
            &measurement.counters,
        );
    }
    // A failure after lowering reports the definition's warnings too, as a
    // success does; the agreement check above compares the bare verdicts.
    outcome
        .map(|value| value.outcome)
        .map_err(|error| error.warned(warnings))
}

fn verify_check_sidecars(
    command: &Command,
    prepared: &PreparedDefinition,
    plan: &CollectorPlan,
    hook_modules: &[krs_exec::HookModule],
    outcome: &mut Result<CommandExecution, CommandError>,
) {
    let Command::Check { backend, .. } = command else {
        return;
    };
    // `KRS_CHECK_EXPANDS=1`: a package `krs check` accepts has a printed form (S6 defines a
    // readable rule as the rule `krs expand` prints).
    if outcome.is_ok()
        && check_expands()
        && let Err(error) = expansion(prepared, plan)
    {
        *outcome = Err(CommandError::CheckDisagreement(format!(
            "KRS_CHECK_EXPANDS: krs check passed, but krs expand refuses the package: {error}"
        )));
    }
    if agreement::enabled() {
        // `--deny-assumed` is a policy gate enforced only after `check_verdict` succeeds;
        // downstream commands do not reject assumed totalities, so agreement checks the
        // underlying `check_verdict` while preserving `AssumedTotalsDenied` when they agree.
        let checked = match outcome {
            Ok(_) => Ok(()),
            Err(error) if is_assumed_totals_denied(error) => Ok(()),
            Err(error) => Err(error.to_string()),
        };
        if let Err(disagreement) = agreement::verify(prepared, *backend, hook_modules, checked) {
            *outcome = Err(disagreement);
        }
    }
}

fn is_assumed_totals_denied(error: &CommandError) -> bool {
    match error {
        CommandError::AssumedTotalsDenied(_) => true,
        CommandError::Warned { source, .. } | CommandError::Attributed { source, .. } => {
            is_assumed_totals_denied(source)
        }
        _ => false,
    }
}

/// The modules that compute the project hooks of `prepared`, which `request`'s check loads:
/// `krs check` judges the definition load of `krs run`, `search` and `prove` on the
/// `native-rust` route ([`exec::judge`]), whose backend serves those hooks by the package's hook
/// modules, so they are built as those commands build them, when that route is judged. Another
/// route's capability table refuses a project hook before any load, and the other commands of
/// [`lower_and_execute`] load no backend: none is built for them.
///
/// A check outcome [`lower_and_execute`] restores was judged with the modules of the same hooks
/// crate: the package's library depends on its hooks crate, so an edit to that crate rebuilds the
/// collector, whose identity the stored outcome is keyed by.
fn checked_hook_modules(
    request: &CommandRequest,
    plan: &CollectorPlan,
    prepared: &PreparedDefinition,
    metadata: &crate::CargoMetadata,
    measurement: &mut Measurement,
) -> Result<Vec<krs_exec::HookModule>, CommandError> {
    match &request.command {
        Command::Check { backend, .. }
            if backend.is_none_or(|backend| Route::native(backend) == Route::NativeRust) =>
        {
            let modules = hooks_build::build_hook_modules(
                plan,
                prepared.lowered.definition(),
                metadata,
                measurement,
            )?;
            Ok(exec_hook_modules(&modules))
        }
        _ => Ok(Vec::new()),
    }
}

/// `request` with the composition of its definition: for each of the dependency facets and the
/// cfg values, what the command line gives when it gives any, and otherwise what the root facet
/// declares in its package's Cargo metadata ([`crate::DeclaredComposition`]).
///
/// Which facets and cfg values a definition is composed with is part of what the definition is,
/// so every command that selects a definition reads them from one place, and two commands
/// without `--dependency` or `--cfg` select one definition. Everything after this reads the
/// composition from the request, so a composition given by declaration and the same one given by
/// flags are one request: the same plan, the same caches and the same recorded digests.
///
/// # Errors
///
/// Returns the planning error of a malformed declaration ([`crate::DeclaredComposition::of`]).
pub(crate) fn composed_request<'request>(
    request: &'request CommandRequest,
    metadata: &crate::CargoMetadata,
) -> Result<Cow<'request, CommandRequest>, CommandError> {
    let declared = crate::DeclaredComposition::of(metadata, &request.root)?;
    let composition = declared.or_given(&request.dependencies, &request.cfg);
    if composition.dependencies == request.dependencies && composition.cfg == request.cfg {
        return Ok(Cow::Borrowed(request));
    }
    Ok(Cow::Owned(CommandRequest {
        dependencies: composition.dependencies,
        cfg: composition.cfg,
        ..request.clone()
    }))
}

/// The dependency facets of `request` its definition composes, and those it leaves to the
/// observers its views are evaluated in.
///
/// A composition is its root package's dependency closure: it can hold only the facets whose
/// package is in that closure. An observer is a package that depends on the compared
/// definition's, so its closure holds the definition's and may hold more (a package of
/// observations no semantics depends on). A command that can evaluate views in an observer
/// (`compare`, `cases`, and `run` or `search` of a case) therefore composes into the definition
/// the facets in its closure and leaves the others to the observers: each composes the facets
/// its own closure holds ([`prepare_observer`]), and one that neither the definition's nor any
/// prepared observer's closure holds is refused ([`refuse_unused_observer_dependencies`]). Any
/// other command composes every facet given, and planning refuses one outside the closure.
///
/// # Errors
///
/// Returns a planning error for a selector that names no package of `metadata`, or several.
fn composed_dependencies(
    request: &CommandRequest,
    metadata: &crate::CargoMetadata,
) -> Result<(Vec<FacetSelector>, Vec<FacetSelector>), CommandError> {
    let observes = match &request.command {
        Command::Compare(_) | Command::Cases(_) | Command::Session(_) => true,
        Command::Run(run) => run.case.is_some() || run.observe.is_some(),
        Command::Search(search) => search.case.is_some(),
        _ => false,
    };
    if !observes {
        return Ok((request.dependencies.clone(), Vec::new()));
    }
    Ok(crate::plan::split_by_closure(
        metadata,
        &request.root.package,
        &request.dependencies,
    )?)
}

/// Refuses a dependency facet that the definition's closure does not hold
/// ([`composed_dependencies`]) and that no observer the command prepared composed (`composed`).
fn refuse_unused_observer_dependencies(
    request: &CommandRequest,
    observer_dependencies: &[FacetSelector],
    composed: &[FacetSelector],
) -> Result<(), CommandError> {
    let Some(dependency) = observer_dependencies
        .iter()
        .find(|dependency| !composed.contains(dependency))
    else {
        return Ok(());
    };
    Err(CommandError::Planning(PlanningError::new(
        PlanningErrorKind::UnreachableSelection,
        unused_facet_message(request, dependency),
    )))
}

/// Why `dependency`, outside the definition's closure, was composed by no observer.
fn unused_facet_message(request: &CommandRequest, dependency: &FacetSelector) -> String {
    format!(
        "the dependency facet `{}` is not in root package `{}`'s resolved dependency closure, nor in that of an observer the command prepared: a dependency facet outside the definition's closure is composed by each observer whose closure holds it",
        facet_name(dependency),
        package_name(&request.root.package)
    )
}

/// `package` as a selector names it: its name, or its exact Cargo package ID.
const fn package_name(package: &crate::PackageSelector) -> &String {
    let (crate::PackageSelector::Name(name) | crate::PackageSelector::Id(name)) = package;
    name
}

/// `facet` as `--dependency` names it.
fn facet_name(facet: &FacetSelector) -> String {
    format!("{}:{}", package_name(&facet.package), facet.definition)
}

/// The collector plan of `request`'s root facet and `dependencies` in the package graph
/// `metadata`.
fn plan_collector(
    request: &CommandRequest,
    dependencies: &[FacetSelector],
    metadata: &crate::CargoMetadata,
    timings: &mut Timings,
) -> Result<CollectorPlan, CommandError> {
    let host_target = timings.try_span("host.discover", |_| rustc_host_target())?;
    let runtime = timings.try_span("cargo.metadata.runtime", |_| discover_runtime())?;
    timings.try_span("collector.plan", |_| {
        let plan = CollectorPlan::resolve_definition(
            metadata,
            &DefinitionRequest {
                root: request.root.clone(),
                dependencies: dependencies.to_vec(),
                host_target,
                cfg: request.cfg.clone(),
            },
            runtime,
        )?;
        Ok::<_, CommandError>(match request.registration {
            RegistrationMode::Inventory => plan,
            RegistrationMode::Explicit => plan.with_explicit_registration()?,
        })
    })
}

/// An executing command of `request` on `definition`, which is then released.
/// A definition the frontend just lowered comes with its record `unstored`, which is stored
/// while the command runs: storing checks that the record decodes to the same definition,
/// which the run need not wait for.
///
/// `hook_modules` are the modules that compute the definition's project hooks
/// ([`hooks_build::build_hook_modules`]), one per namespace, empty for a definition without
/// one; the stage carries them and every backend of the command serves them ([`exec_command`]).
#[expect(
    clippy::too_many_arguments,
    reason = "The command takes the definition, its record, its hook modules, the request and the observers' inputs."
)]
fn execute_on(
    definition: RunDefinition,
    unstored: Option<Unstored>,
    hook_modules: &[hooks_build::HookModule],
    request: &CommandRequest,
    observer_dependencies: &[FacetSelector],
    sources: &mut crate::DiagnosticSources,
    workspace_root: Option<&Path>,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    let outcome = std::thread::scope(|scope| {
        if let Some(unstored) = unstored {
            let definition = &definition;
            scope.spawn(move || unstored.store(definition));
        }
        exec_command(
            &definition,
            hook_modules,
            request,
            observer_dependencies,
            sources,
            workspace_root,
            reuses(request),
            measurement,
        )
    });
    measurement.timings.span("release", |_| drop(definition));
    outcome.map(|value| value.outcome)
}

/// The modules [`hooks_build::build_hook_modules`] built, as the stage carries them and the
/// backend loads them ([`krs_exec::HookModule`]).
fn exec_hook_modules(modules: &[hooks_build::HookModule]) -> Vec<krs_exec::HookModule> {
    modules
        .iter()
        .map(|module| {
            let carried = krs_exec::HookModule::new(module.namespace.clone(), module.bytes.clone());
            debug_assert_eq!(carried.sha256(), module.sha256, "the build's identity");
            carried
        })
        .collect()
}

/// `krs parse`, `run`, `search`, or `prove`: compile (or restore) the stage and run the command, then attach the definition's warnings ([`definition_warnings`]), the trusted claims `prove` assumes, and the stage-cache warning to its outcome or its failure.
///
/// `observer_dependencies` are the dependency facets the definition's closure does not hold, which
/// the observers compose ([`composed_dependencies`]); an observer's diagnostics are rendered with
/// its packages' sources, which `sources` gains.
///
/// `hook_modules` are the modules that compute the definition's project hooks: the stage carries
/// them, so the definition's backend and each author spec module's are loaded with a hook table
/// that serves them (`krs_exec::Semantics::from_stage`), and the stage's entry in the cache is
/// keyed by their identities ([`StageCache::with_hook_modules`]). A module the loader refuses
/// fails the command with the loader's diagnostic.
#[expect(
    clippy::too_many_arguments,
    reason = "The command takes the prepared definition, its hook modules, the request and the observers' inputs."
)]
fn exec_command(
    prepared: &RunDefinition,
    hook_modules: &[hooks_build::HookModule],
    request: &CommandRequest,
    observer_dependencies: &[FacetSelector],
    sources: &mut crate::DiagnosticSources,
    workspace_root: Option<&Path>,
    reuse: bool,
    measurement: &mut Measurement,
) -> Result<CommandExecution, CommandError> {
    // The warnings hold whatever the run's verdict: a failure reports them too.
    let mut warnings = prepared.warnings().clone();
    if matches!(request.command, Command::Prove(_)) {
        push_trusted_claim_warnings(prepared.definition(), &mut warnings);
    }
    // krs-exec compiles the definition natively in the symbolic dialect.
    require_route(prepared.definition(), Route::NativeRust)
        .map_err(|error| error.warned(warnings.clone()))?;
    let hook_modules = exec_hook_modules(hook_modules);
    let (stage_cache, refused_store) =
        match StageCache::new(prepared.definition_sha256(), workspace_root) {
            Ok(cache) => (
                cache.and_then(|cache| cache.with_hook_modules(&hook_modules)),
                None,
            ),
            Err(refused) => (None, Some(refused)),
        };
    if let Some(refused) = refused_store {
        let mut diagnostic = Diagnostic::error(
            krs_diagnostic::codes::exec::STAGE_CACHE,
            refused.message(),
            krs_diagnostic::Location::None,
        );
        diagnostic.severity = krs_diagnostic::Severity::Warning;
        warnings.push(diagnostic, DiagnosticStage::Native);
    }
    let stage_reuse = exec::StageReuse {
        cache: stage_cache.as_ref(),
        restore: reuse,
        hook_modules: &hook_modules,
    };
    let result = if let Command::Cases(cases) = &request.command {
        execute_cases(
            prepared,
            request,
            cases,
            observer_dependencies,
            sources,
            workspace_root,
            stage_reuse,
            &mut warnings,
            measurement,
        )
    } else if let Command::Compare(compare) = &request.command {
        execute_compare(
            prepared,
            request,
            compare,
            observer_dependencies,
            sources,
            workspace_root,
            stage_reuse,
            &mut warnings,
            measurement,
        )
    } else if let Command::Session(session) = &request.command {
        execute_session(
            prepared,
            request,
            session,
            observer_dependencies,
            sources,
            workspace_root,
            stage_reuse,
            &mut warnings,
            measurement,
        )
    } else {
        read_case(request, observer_dependencies, workspace_root, sources)
            .map_err(|error| error.warned(warnings.clone()))
            .and_then(|read| {
                exec::execute(
                    prepared,
                    &request.command,
                    sources,
                    stage_reuse,
                    read,
                    measurement,
                )
            })
    };
    match result {
        Ok(mut outcome) => {
            outcome.warnings = warnings;
            Ok(CommandExecution::without_artifacts(outcome))
        }
        Err(error) => Err(error.warned(warnings)),
    }
}

/// `krs compare`: the sides read, and the observer the views are evaluated in prepared, before
/// the comparison; with `--pairs`, each pair's observer prepared on first use
/// ([`with_observers`]).
#[expect(
    clippy::too_many_arguments,
    reason = "The comparison takes exec_command's prepared definition, request and observers' inputs."
)]
fn execute_compare(
    prepared: &RunDefinition,
    request: &CommandRequest,
    compare: &CompareRequest,
    observer_dependencies: &[FacetSelector],
    sources: &mut crate::DiagnosticSources,
    workspace_root: Option<&Path>,
    stage_reuse: exec::StageReuse<'_>,
    warnings: &mut crate::DiagnosticReports,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    if let CompareSides::Pairs { .. } = compare.sides {
        let sources = &*sources;
        return with_observers(
            request,
            observer_dependencies,
            sources,
            workspace_root,
            warnings,
            |observers| {
                compare::execute_pairs(
                    prepared,
                    &request.root.definition,
                    compare,
                    sources,
                    stage_reuse,
                    observers,
                    measurement,
                )
            },
        );
    }
    let read = compare::read(compare, &request.root.definition)
        .map_err(|failure| failure.into_command_error(prepared.source_map()))?;
    let mut observers = Vec::new();
    for name in compare::observer_names(compare, &read) {
        if let Some(observer) = prepare_observer(request, name, workspace_root)
            .map_err(|failure| failure.into_error(sources))?
        {
            observers.push((name.to_owned(), observer));
        }
    }
    let mut composed = observers
        .iter()
        .flat_map(|(_, observer)| observer.composed.iter().cloned())
        .collect::<Vec<_>>();
    // The observers case sides' stop conditions and observations name, prepared before the
    // sides are run, as the views' observer is: a facet only such an observer composes is
    // used. One that cannot be prepared refuses the run that asks it, saying why.
    let conditions = compare::run_observers(&read)
        .into_iter()
        .map(|name| {
            let observer = match prepare_observer(request, &name, workspace_root) {
                Ok(observer) => Ok(observer.map(|observer| {
                    composed.extend(observer.composed);
                    observer.definition
                })),
                Err(failure) => {
                    composed.extend(failure.composed.iter().cloned());
                    Err(failure.render(sources))
                }
            };
            (name, observer)
        })
        .collect();
    refuse_unused_observer_dependencies(request, observer_dependencies, &composed)?;
    compare::execute(
        prepared,
        compare,
        sources,
        stage_reuse,
        read,
        observers
            .into_iter()
            .map(|(name, observer)| (name, observer.definition))
            .collect(),
        conditions,
        measurement,
    )
}

/// `krs cases`: each case's observer prepared on first use ([`with_observers`]).
#[expect(
    clippy::too_many_arguments,
    reason = "The batch takes exec_command's prepared definition, request and observers' inputs."
)]
fn execute_cases(
    prepared: &RunDefinition,
    request: &CommandRequest,
    cases: &CasesRequest,
    observer_dependencies: &[FacetSelector],
    sources: &crate::DiagnosticSources,
    workspace_root: Option<&Path>,
    stage_reuse: exec::StageReuse<'_>,
    warnings: &mut crate::DiagnosticReports,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    with_observers(
        request,
        observer_dependencies,
        sources,
        workspace_root,
        warnings,
        |observers| {
            cases::execute(
                prepared,
                &request.root.definition,
                cases,
                sources,
                stage_reuse,
                observers,
                measurement,
            )
        },
    )
}

/// `krs session`: loads the definition once and serves sequential JSONL requests over stdio,
/// preparing named observers lazily on first use ([`with_observers`]).
#[expect(
    clippy::too_many_arguments,
    reason = "The session takes exec_command's prepared definition, request and observers' inputs."
)]
fn execute_session(
    prepared: &RunDefinition,
    request: &CommandRequest,
    session: &SessionRequest,
    observer_dependencies: &[FacetSelector],
    sources: &crate::DiagnosticSources,
    workspace_root: Option<&Path>,
    stage_reuse: exec::StageReuse<'_>,
    warnings: &mut crate::DiagnosticReports,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    with_observers(
        request,
        observer_dependencies,
        sources,
        workspace_root,
        warnings,
        |observers| {
            session::execute(
                prepared,
                &request.root.definition,
                session,
                sources,
                stage_reuse,
                observers,
                measurement,
            )
        },
    )
}

/// A batch (`krs cases`, `krs compare --pairs`) run by `batch`, which prepares each observer on
/// first use, composing the dependency facets its closure holds; a facet of
/// `observer_dependencies` that no prepared observer composed is a warning in `warnings`, since
/// the verdicts are printed as the batch runs.
fn with_observers(
    request: &CommandRequest,
    observer_dependencies: &[FacetSelector],
    sources: &crate::DiagnosticSources,
    workspace_root: Option<&Path>,
    warnings: &mut crate::DiagnosticReports,
    batch: impl FnOnce(&cases::PrepareObserver<'_>) -> Result<CommandOutcome, CommandError>,
) -> Result<CommandOutcome, CommandError> {
    let composed = std::sync::Mutex::new(Vec::new());
    let failed = std::sync::Mutex::new(Vec::new());
    let observers = |name: &str| {
        let observer = prepare_observer(request, name, workspace_root).map_err(|failure| {
            failed
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push((name.to_owned(), failure.composed.clone()));
            failure.render(sources)
        })?;
        Ok(observer.map(|observer| {
            composed
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .extend(observer.composed);
            observer.definition
        }))
    };
    let result = batch(&observers);
    // The verdicts are printed as the batch runs, so a facet that no observer of the batch
    // composed is reported once they are, as a warning: no verdict rests on it. A facet that an
    // observer which could not be prepared would have composed is that observer's: the cases or
    // pairs that name it are refused, saying why.
    let composed = composed
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let failed = failed
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    for dependency in observer_dependencies
        .iter()
        .filter(|dependency| !composed.contains(dependency))
    {
        let message = match failed.iter().find(|(_, would)| would.contains(dependency)) {
            Some((observer, _)) => format!(
                "the dependency facet `{}` was not composed: the observer `{observer}`, whose closure holds it, could not be prepared",
                facet_name(dependency)
            ),
            None => unused_facet_message(request, dependency),
        };
        let mut diagnostic =
            PlanningError::new(PlanningErrorKind::UnreachableSelection, message).to_diagnostic();
        diagnostic.severity = krs_diagnostic::Severity::Warning;
        warnings.push(diagnostic, DiagnosticStage::Analysis);
    }
    result
}

/// The case of a `run` or `search`, read once, and the observer definitions its views, its
/// stop condition and its observations are evaluated in, prepared, when each names one other
/// than the definition it runs on; a facet of `observer_dependencies` that no observer composes
/// is refused.
fn read_case(
    request: &CommandRequest,
    observer_dependencies: &[FacetSelector],
    workspace_root: Option<&Path>,
    sources: &mut crate::DiagnosticSources,
) -> Result<exec::ReadCase, CommandError> {
    let (path, name) = match &request.command {
        Command::Run(run) => (run.case.as_deref(), run.case_name.as_deref()),
        Command::Search(search) => (search.case.as_deref(), search.case_name.as_deref()),
        _ => (None, None),
    };
    // A case that cannot be read is read again by the run, which reports what is wrong with it
    // before anything else is judged.
    let facet = &request.root.definition;
    let case = path.and_then(|path| exec::readable_case(path, name, facet));
    // The stop condition of a run, from its flags or its case, and the observer it names.
    let condition = match &request.command {
        Command::Run(run) => exec::run_condition(&run.stop, case.as_ref().map(|case| &case.case))
            .map(|when| when.observer.clone()),
        _ => None,
    };
    let condition_observer = match condition.as_ref().and_then(Option::as_deref) {
        Some(name) => prepare_observer(request, name, workspace_root)
            .map_err(|failure| failure.into_error(sources))?,
        None => None,
    };
    // The observers the case's expectations name beside their views, each prepared once; one
    // that names the definition itself is none.
    let mut observers = Vec::new();
    for name in case.as_ref().map(exec::named_observers).unwrap_or_default() {
        if let Some(observer) = prepare_observer(request, name, workspace_root)
            .map_err(|failure| failure.into_error(sources))?
        {
            observers.push((name.to_owned(), observer));
        }
    }
    // The observations a run declares, from its flag or its case, where they evaluate a
    // function, and the observer they name. A declaration that cannot be read is read again by
    // the run, which refuses it.
    let observations = match &request.command {
        Command::Run(run) => exec::run_observations(run.observe.as_deref(), case.as_ref())
            .ok()
            .flatten()
            .filter(krs_exec::ObservationSpec::declares_function)
            .map(|spec| spec.observer),
        _ => None,
    };
    let observations_observer = match observations.as_ref().and_then(Option::as_deref) {
        Some(name) => prepare_observer(request, name, workspace_root)
            .map_err(|failure| failure.into_error(sources))?,
        None => None,
    };
    let composed = observers
        .iter()
        .map(|(_, observer)| observer)
        .chain(&condition_observer)
        .chain(&observations_observer)
        .flat_map(|observer| observer.composed.iter().cloned())
        .collect::<Vec<_>>();
    refuse_unused_observer_dependencies(request, observer_dependencies, &composed)?;
    Ok(exec::ReadCase {
        facet: facet.clone(),
        observers: observers
            .into_iter()
            .map(|(name, observer)| (name, observer.definition))
            .collect(),
        case,
        condition: condition.map(|_| match condition_observer {
            Some(observer) => exec::ConditionSource::Named(observer.definition),
            None => exec::ConditionSource::Own,
        }),
        observations: observations.map(|_| match observations_observer {
            Some(observer) => exec::ConditionSource::Named(observer.definition),
            None => exec::ConditionSource::Own,
        }),
    })
}

/// Why the observer a command names cannot be prepared: the refusal, whose diagnostics name the
/// observer, and the source roots of the observer's packages, which render them.
struct ObserverFailure {
    error: CommandError,
    sources: crate::DiagnosticSources,
    /// The dependency facets the observer would have composed, once its closure was read.
    composed: Vec<FacetSelector>,
}

impl ObserverFailure {
    /// The refusal, `sources` (the command's) gaining the observer's source roots.
    fn into_error(self, sources: &mut crate::DiagnosticSources) -> CommandError {
        sources.extend(self.sources);
        self.error
    }

    /// The refusal as text, for a record of `krs cases`: each diagnostic rendered with `sources`
    /// (the command's) and the observer's source roots, or the refusal's own text when it has
    /// none.
    fn render(self, sources: &crate::DiagnosticSources) -> String {
        rendered_refusal(&self.error, sources, self.sources)
    }
}

/// The refusal `error` as text: each diagnostic rendered with `sources` (the command's) and
/// `own`, the source roots of the packages the refused composition planned, or the refusal's own
/// text when it has none.
fn rendered_refusal(
    error: &CommandError,
    sources: &crate::DiagnosticSources,
    own: crate::DiagnosticSources,
) -> String {
    let Some(diagnostics) = error.diagnostics() else {
        return error.to_string();
    };
    let mut all = sources.clone();
    all.extend(own);
    diagnostics
        .iter()
        .map(|diagnostic| all.render_envelope(diagnostic, false))
        .collect::<Vec<_>>()
        .join("\n")
}

/// What a view function must be, said where the observer refuses a function that is program
/// syntax without one ([`krs_diagnostic::codes::syntax::MISSING_FUNCTION_SYNTAX`]).
const VIEW_FUNCTION_HELP: &str = "if this function is a view (a function of one parameter that a comparison applies to a cell's value, never written in a program), mark it `internal`, so that it is not program syntax and needs no `syntax`";

/// How the observer composes a package it depends on, said where its collection finds a package
/// of no selected facet ([`krs_diagnostic::codes::collect::PACKAGE_NOT_SELECTED`]).
const OBSERVER_DEPENDENCY_HELP: &str = "the observer composes the definition it observes with that definition's composition, the facets the observer's own `dependencies` key declares, and the facets --dependency names that its closure holds: a facet given either way that is outside the compared definition's closure is composed into the observer only";

/// Where the observer's package must be, said where planning finds no package of its name
/// ([`krs_diagnostic::codes::plan::MISSING_PACKAGE`]), before how it joins that graph
/// ([`outside_the_graph`]).
const OBSERVER_PACKAGE_HELP: &str = "the observer's package is one of the package graph Cargo resolves for --manifest-path, a workspace member or a dependency of one: the observer composes the definition it compares, so both must come from one Cargo resolution, or its views would be built against another copy of that definition";

/// That `package` is not in the package graph Cargo resolves for `manifest_path` (`metadata`, its
/// resolution), and how a package joins that graph: as a member of its workspace, listed in the
/// workspace manifest's `members` and, outside the workspace's directory, naming the workspace in
/// its own `package.workspace`. Said where a command names a package of that graph that it does
/// not hold: an observer's ([`observer_refusal`]) or a KRS patterns package.
fn outside_the_graph(
    package: &str,
    manifest_path: &Path,
    metadata: &crate::CargoMetadata,
) -> String {
    let workspace = metadata.workspace_root.as_deref().map_or_else(
        || manifest_path.to_path_buf(),
        |root| Path::new(root).join("Cargo.toml"),
    );
    format!(
        "the package `{package}` is not in the package graph Cargo resolves for --manifest-path `{}`; a package joins that graph as a workspace member: list its directory in `members = [..]` of the workspace manifest `{}` and, where the package's directory is not inside the workspace's, set `package.workspace` in the package's own Cargo.toml to the workspace's directory",
        manifest_path.display(),
        workspace.display()
    )
}

/// The observer `name`'s refusal `error`: each of its diagnostics noting the observer, one that
/// refuses a function for being program syntax without one saying what a view function must be,
/// one that finds a package of no selected facet saying how to compose it, and one that finds no
/// package of the observer's name saying where it must be and, given `outside` (once the package
/// graph is read, [`outside_the_graph`]), that it is not in that graph and how it joins it; a
/// refusal without diagnostics as text naming the observer.
fn observer_refusal(name: &str, outside: Option<&str>, error: &CommandError) -> CommandError {
    let note = format!(
        "in the observer `{name}`, the definition krs composes to resolve and evaluate the views, the stop condition or the observations"
    );
    match error.diagnostics() {
        Some(diagnostics) => {
            let mut diagnostics = diagnostics.into_owned();
            for diagnostic in &mut diagnostics {
                let code = diagnostic.code.as_str();
                if code == krs_diagnostic::codes::syntax::MISSING_FUNCTION_SYNTAX.as_str() {
                    diagnostic.help.push(VIEW_FUNCTION_HELP.to_owned());
                } else if code == krs_diagnostic::codes::collect::PACKAGE_NOT_SELECTED.as_str() {
                    diagnostic.help.push(OBSERVER_DEPENDENCY_HELP.to_owned());
                } else if code == krs_diagnostic::codes::plan::MISSING_PACKAGE.as_str() {
                    diagnostic.help.push(OBSERVER_PACKAGE_HELP.to_owned());
                    diagnostic.help.extend(outside.map(str::to_owned));
                }
                diagnostic.notes.push(note.clone());
            }
            CommandError::Diagnostics(diagnostics)
        }
        None => CommandError::InvalidRequest(format!(
            "the observer `{name}` cannot be prepared: {error}"
        )),
    }
}

/// The observer definition `name` (`PACKAGE:DEFINITION`, as `--dependency` names a definition)
/// for the definition `request` selects: the facet `name` composed, as every command composes a
/// root facet, with that definition and the dependency facets `request` gives that the observer
/// package's own dependency closure holds (a facet outside it may be another observer's,
/// [`composed_dependencies`]), which it returns beside the definition; `None` when `name` is
/// that definition itself.
///
/// # Errors
///
/// Returns the refusal and the observer's source roots: a name of another form, and any failure
/// to prepare the facet, its diagnostics noting the observer ([`observer_refusal`]).
fn prepare_observer(
    request: &CommandRequest,
    name: &str,
    workspace_root: Option<&Path>,
) -> Result<Option<PreparedObserver>, Box<ObserverFailure>> {
    prepare_observer_for(request, name, workspace_root, true)
}

/// [`prepare_observer`], building the modules that compute the observer's project hooks when
/// `loaded` (the command loads the observer), and none for a command that reads its Definition
/// IR alone.
fn prepare_observer_for(
    request: &CommandRequest,
    name: &str,
    workspace_root: Option<&Path>,
    loaded: bool,
) -> Result<Option<PreparedObserver>, Box<ObserverFailure>> {
    let mut sources = crate::DiagnosticSources::default();
    let mut composed = Vec::new();
    match prepare_observer_with(
        request,
        name,
        workspace_root,
        loaded,
        &mut sources,
        &mut composed,
    ) {
        Ok(definition) => Ok(definition.map(|definition| PreparedObserver {
            definition,
            composed,
        })),
        Err(error) => Err(Box::new(ObserverFailure {
            error,
            sources,
            composed,
        })),
    }
}

/// The Definition IR of the observer `name` for the definition `request` selects, prepared as
/// [`prepare_observer`] prepares it for `krs run --case` (`None` when `name` is that definition),
/// with the hook modules of its composition (the subject's and any its own packages add, built as
/// for `krs cases`), or its refusal as text, each diagnostic rendered with `sources` (the
/// command's) and the observer's source roots: for `krs kink`, which reports a case's refusal in
/// its document and compiles the observer carrying those modules (`kink::render::Observer`).
#[cfg(feature = "kink")]
pub(crate) fn observer_definition(
    request: &CommandRequest,
    name: &str,
    sources: &crate::DiagnosticSources,
) -> Result<Option<(krs_ir_levels::DefinitionIr, Vec<krs_exec::HookModule>)>, String> {
    prepare_observer_for(request, name, None, true)
        .map(|observer| {
            observer.map(|observer| {
                (
                    observer.definition.definition,
                    observer.definition.hook_modules,
                )
            })
        })
        .map_err(|failure| failure.render(sources))
}

/// An observer definition, prepared, and the dependency facets of the request it composes.
struct PreparedObserver {
    definition: exec::ObserverDefinition,
    composed: Vec<FacetSelector>,
}

/// [`prepare_observer_for`], recording in `sources` the observer's source roots and in
/// `composed` the dependency facets it composes, as soon as each is known.
///
/// When `loaded`, the observer comes with the modules that compute its project hooks, which its
/// stage carries and its stage-cache entry is keyed by ([`StageCache::with_hook_modules`]), so
/// its backend serves every project hook its Definition IR names. They are built from the
/// observer's own composition ([`hooks_build::build_hook_modules`]), whose plan resolves the
/// hooks crate of each of its facets: the definition the case runs on, which the observer
/// composes, and any package of the observer's composition that names a hooks crate, the
/// observer's own included. A production may name only its own package's hooks crate's
/// functions, so each entry of the definition's namespace is a function of that one crate,
/// built by the same recipe as the definition's module: a view applies the hook functions the
/// run applied. Where the observer's composition holds the same productions of the definition's
/// package as the definition (the same facet, cfg values and crate features), that namespace's
/// entries are the same and so is its module, byte for byte; nothing here requires it, since the
/// observer's stage is keyed by its own modules.
fn prepare_observer_with(
    request: &CommandRequest,
    name: &str,
    workspace_root: Option<&Path>,
    loaded: bool,
    sources: &mut crate::DiagnosticSources,
    composed: &mut Vec<FacetSelector>,
) -> Result<Option<exec::ObserverDefinition>, CommandError> {
    let (package, definition) = name
        .rsplit_once(':')
        .filter(|(package, definition)| !package.is_empty() && !definition.is_empty())
        .ok_or_else(|| {
            CommandError::InvalidRequest(format!(
                "the observer `{name}` is no definition: an observer is named `PACKAGE:DEFINITION`, as --dependency names one"
            ))
        })?;
    let selector = FacetSelector {
        package: crate::PackageSelector::Name(package.to_owned()),
        definition: definition.to_owned(),
    };
    let subject = matches!(&request.root.package, crate::PackageSelector::Name(root) if root == package)
        && request.root.definition == definition;
    if subject {
        return Ok(None);
    }
    let refuse = |error: CommandError| observer_refusal(name, None, &error);
    let metadata = cargo_metadata(&request.manifest_path).map_err(refuse)?;
    let request = &composed_request(request, &metadata).map_err(refuse)?;
    let outside = outside_the_graph(package, &request.manifest_path, &metadata);
    let (prepared, plan) = composed_facet(request, selector, &metadata, sources, composed)
        .map_err(|error| observer_refusal(name, Some(&outside), &error))?;
    require_route(prepared.definition(), Route::NativeRust).map_err(refuse)?;
    let hook_modules = if loaded {
        let built = hooks_build::build_hook_modules(
            &plan,
            prepared.definition(),
            &metadata,
            &mut Measurement::disabled(),
        )
        .map_err(refuse)?;
        exec_hook_modules(&built)
    } else {
        Vec::new()
    };
    // A store inside the workspace is not used, as for the definition the case runs on, whose
    // command warns about it.
    let cache = StageCache::new(prepared.definition_sha256(), workspace_root)
        .ok()
        .flatten()
        .and_then(|cache| cache.with_hook_modules(&hook_modules));
    let definition = prepared.into_definition();
    Ok(Some(exec::ObserverDefinition {
        definition,
        hook_modules,
        cache,
    }))
}

/// The facet `selector` prepared as every command prepares its root facet, composed with the
/// definition `request` selects, the dependency facets `request` gives that `selector`'s
/// package's own dependency closure holds (a facet outside it may be another composition's,
/// such as another observer's), which `composed` records, with `selector` itself where `request`
/// gives it as a dependency, and the dependency facets `selector` declares in its own table
/// ([`crate::plan::declared_additions`]); `sources` records the composition's source roots once
/// it is planned. Returns the prepared definition and the composition's plan.
///
/// `request` is only read: the definition the command runs is planned from it as it is, so
/// what `selector` adds reaches this composition, its collector, its record
/// ([`definition_cache`], whose key holds this composition's dependency facets) and its digest,
/// and nothing of the definition's.
fn composed_facet(
    request: &CommandRequest,
    selector: FacetSelector,
    metadata: &crate::CargoMetadata,
    sources: &mut crate::DiagnosticSources,
    composed: &mut Vec<FacetSelector>,
) -> Result<(RunDefinition, CollectorPlan), CommandError> {
    let measurement = &mut Measurement::disabled();
    let given = request
        .dependencies
        .iter()
        .filter(|dependency| **dependency != selector)
        .cloned()
        .collect::<Vec<_>>();
    let (held, _) = crate::plan::split_by_closure(metadata, &selector.package, &given)
        .map_err(CommandError::Planning)?;
    let mut dependencies = vec![request.root.clone()];
    dependencies.extend(held.iter().cloned());
    // What the facet declares it needs beside the definition is its own statement: it joins this
    // composition only, never `request`, from which the definition the runs are made on is
    // planned.
    dependencies.extend(crate::plan::declared_additions(
        metadata,
        &selector,
        &request.root,
        &held,
        &request.cfg,
    )?);
    // The facet itself, given as a dependency too, is the composition's root: it is composed.
    composed.extend(held);
    if request.dependencies.contains(&selector) {
        composed.push(selector.clone());
    }
    let composition = CommandRequest {
        command: Command::Check {
            backend: None,
            partition: false,
            deny_assumed: false,
        },
        root: selector,
        dependencies,
        ..request.clone()
    };
    let plan = plan_collector(
        &composition,
        &composition.dependencies,
        metadata,
        &mut measurement.timings,
    )?;
    *sources = crate::DiagnosticSources::from_plan(&plan);
    let directory = generate_collector(metadata, &plan, measurement)?;
    let executable = build_collector_measured(&directory, &plan, None, measurement)?;
    let (prepared, unstored) = run_definition(
        &composition,
        &plan,
        &directory,
        &executable,
        metadata,
        None,
        measurement,
    )
    .map_err(|error| naming_declarations(error, metadata, &composition.root, &request.root))?;
    if let Some(unstored) = unstored {
        unstored.store(&prepared);
    }
    Ok((prepared, plan))
}

/// `error`, of the composition of the facet `asking` with the definition `definition`
/// ([`composed_facet`]), with each of its diagnostics that finds a package of no selected facet
/// ([`krs_diagnostic::codes::collect::PACKAGE_NOT_SELECTED`]) saying which facet's `dependencies`
/// key states the package's facet for every command: the definition's, for a package in the
/// definition's own dependency closure, whose facet is part of what the definition is, and the
/// asking facet's for any other, which that facet adds to its own composition
/// ([`crate::plan::declared_additions`]).
fn naming_declarations(
    error: CommandError,
    metadata: &crate::CargoMetadata,
    asking: &FacetSelector,
    definition: &FacetSelector,
) -> CommandError {
    let CommandError::Diagnostics(mut diagnostics) = error else {
        return error;
    };
    for diagnostic in &mut diagnostics {
        if diagnostic.code != krs_diagnostic::codes::collect::PACKAGE_NOT_SELECTED.as_str() {
            continue;
        }
        let Some(package) = collector::unselected_package(diagnostic, metadata) else {
            continue;
        };
        let facets = package
            .metadata
            .get("krs")
            .and_then(|krs| krs.get("definitions"))
            .and_then(serde_json::Value::as_object)
            .map(|definitions| definitions.keys().collect::<Vec<_>>())
            .unwrap_or_default();
        let facet = match facets.as_slice() {
            [] => continue,
            [facet] => facet.as_str(),
            _ => "FACET",
        };
        let unselected = FacetSelector {
            package: crate::PackageSelector::Id(package.id.clone()),
            definition: facet.to_owned(),
        };
        let Ok((inside, _)) = crate::plan::split_by_closure(
            metadata,
            &definition.package,
            std::slice::from_ref(&unselected),
        ) else {
            continue;
        };
        let entry = format!("{}:{facet}", package.name);
        diagnostic.help.push(if inside.is_empty() {
            format!(
                "to compose it in every command, declare it with the facet that needs it: add `\"{entry}\"` to `package.metadata.krs.definitions.{}.dependencies` in package `{}`'s Cargo.toml; the facets that key lists are added to the composition of the definition `{}` here and in no command that builds that definition",
                asking.definition,
                package_name(&asking.package),
                facet_name(definition)
            )
        } else {
            format!(
                "the package `{}` is in the dependency closure of the definition `{}`, so its facet is part of that definition or absent from it: add `\"{entry}\"` to `package.metadata.krs.definitions.{}.dependencies` in package `{}`'s Cargo.toml",
                package.name,
                facet_name(definition),
                definition.definition,
                package_name(&definition.package)
            )
        });
    }
    CommandError::Diagnostics(diagnostics)
}

/// Whether `request` may restore what an earlier command stored (`--no-reuse` and
/// `KRS_NO_REUSE=1` forbid it).
fn reuses(request: &CommandRequest) -> bool {
    !request.no_reuse && std::env::var_os("KRS_NO_REUSE").as_deref() != Some(OsStr::new("1"))
}

/// What an executing command reads of the definition `request` composes, whose collector
/// `executable` Cargo has just brought up to date in `directory`: restored from the
/// composition's record when everything the frontend's work is a function of is unchanged
/// ([`definition_cache`]), else collected and lowered as every command does, and stored.
/// `request` does not restore under `--no-reuse`. A definition the frontend lowered comes with
/// its record still to store ([`Unstored::store`]), which is stored under `--no-reuse` too.
/// `declares` is [`run_collector`]'s. The counter `definition.reused` says which happened.
fn run_definition(
    request: &CommandRequest,
    plan: &CollectorPlan,
    directory: &Path,
    executable: &Path,
    metadata: &crate::CargoMetadata,
    declares: Option<&CollectorPlan>,
    measurement: &mut Measurement,
) -> Result<(RunDefinition, Option<Unstored>), CommandError> {
    let cache = DefinitionCache::new(directory, executable, request);
    if reuses(request) {
        let started = std::time::Instant::now();
        if let Some(definition) = cache.restore(&mut measurement.counters) {
            measurement
                .timings
                .record("definition.reuse", started.elapsed().as_secs_f64(), 0);
            measurement.counters.set("definition.reused", 1u64);
            return Ok((definition, None));
        }
    }
    measurement.counters.set("definition.reused", 0u64);
    let collected = run_collector(directory, executable, metadata, declares, measurement)?;
    let prepared = prepare(
        collected.stdout,
        collected.warnings,
        plan,
        request.profile,
        false,
        measurement,
    )?;
    let Measurement { timings, counters } = measurement;
    let (definition, lowered) = timings.span("definition.keep", |_| {
        RunDefinition::new(prepared, collected.read_set, counters)
    });
    Ok((
        definition,
        lowered.map(|lowered| Unstored { cache, lowered }),
    ))
}

/// The record of a definition the frontend just lowered, still to store.
struct Unstored {
    cache: DefinitionCache,
    lowered: definition_cache::Lowered,
}

impl Unstored {
    /// Store the record of `definition`, the one it was made with
    /// ([`DefinitionCache::store`]).
    fn store(self, definition: &RunDefinition) {
        self.cache.store(definition, self.lowered);
    }
}

/// A KRS patterns package's Definition IR, prepared for `krs kink` ([`patterns_definition`]),
/// and the source root of each package of its composition, by Cargo package name.
#[cfg(feature = "kink")]
pub(crate) struct PatternsDefinition {
    pub(crate) definition: krs_ir_levels::DefinitionIr,
    pub(crate) roots: BTreeMap<String, PathBuf>,
}

/// The KRS patterns package `package` (a Cargo package name) for the definition `request`
/// selects: the package's one KRS definition facet composed with that definition and the
/// dependency facets its closure holds, as an observer is ([`composed_facet`]), for its
/// Definition IR only (no stage is compiled); or its refusal as text, each diagnostic noting the
/// package and rendered with `sources` (the command's) and the package's source roots. A
/// patterns package is one of the package graph Cargo resolves for `--manifest-path`, other than
/// the definition's own, and declares exactly one definition facet.
#[cfg(feature = "kink")]
pub(crate) fn patterns_definition(
    request: &CommandRequest,
    package: &str,
    sources: &crate::DiagnosticSources,
) -> Result<PatternsDefinition, String> {
    let mut own = crate::DiagnosticSources::default();
    let mut composed = Vec::new();
    let refuse = |error: CommandError| patterns_refusal(package, &error);
    let prepared = cargo_metadata(&request.manifest_path)
        .and_then(|metadata| {
            let request = &composed_request(request, &metadata)?;
            let selector = patterns_facet(request, &metadata, package)?;
            composed_facet(request, selector, &metadata, &mut own, &mut composed)
        })
        .map_err(refuse);
    match prepared {
        Ok((prepared, plan)) => Ok(PatternsDefinition {
            definition: prepared.into_definition(),
            roots: plan
                .facets()
                .iter()
                .filter_map(|facet| {
                    Some((
                        facet.package_name.clone(),
                        facet.manifest_path.parent()?.to_path_buf(),
                    ))
                })
                .collect(),
        }),
        Err(error) => Err(rendered_refusal(&error, sources, own)),
    }
}

/// The facet of the patterns package `package` ([`patterns_definition`]): the one definition
/// facet the package declares in `metadata`.
#[cfg(feature = "kink")]
fn patterns_facet(
    request: &CommandRequest,
    metadata: &crate::CargoMetadata,
    package: &str,
) -> Result<FacetSelector, CommandError> {
    if matches!(&request.root.package, crate::PackageSelector::Name(root) if root == package) {
        return Err(CommandError::InvalidRequest(format!(
            "the KRS patterns package `{package}` is the definition's own package: patterns are written in a package of their own, which depends on the definition's"
        )));
    }
    let mut facets = metadata
        .packages
        .iter()
        .filter(|candidate| candidate.name == package)
        .flat_map(|candidate| {
            candidate
                .metadata
                .get("krs")
                .and_then(|krs| krs.get("definitions"))
                .and_then(serde_json::Value::as_object)
                .into_iter()
                .flat_map(|definitions| definitions.keys().cloned())
        })
        .collect::<Vec<_>>();
    facets.sort();
    facets.dedup();
    match facets.as_slice() {
        [definition] => Ok(FacetSelector {
            package: crate::PackageSelector::Name(package.to_owned()),
            definition: definition.clone(),
        }),
        [] if !metadata
            .packages
            .iter()
            .any(|candidate| candidate.name == package) =>
        {
            Err(CommandError::InvalidRequest(format!(
                "a KRS patterns package is a workspace member or a dependency of one, as the definition it reads is, and {}",
                outside_the_graph(package, &request.manifest_path, metadata)
            )))
        }
        [] => Err(CommandError::InvalidRequest(format!(
            "the package `{package}` declares no KRS definition facet: a KRS patterns package declares one (`[package.metadata.krs.definitions.NAME]`)"
        ))),
        several => Err(CommandError::InvalidRequest(format!(
            "the package `{package}` declares the KRS definition facets {}: a KRS patterns package declares one",
            several
                .iter()
                .map(|facet| format!("`{facet}`"))
                .collect::<Vec<_>>()
                .join(", ")
        ))),
    }
}

/// The patterns package `package`'s refusal `error`: each of its diagnostics noting the
/// package; a refusal without diagnostics as text naming it.
#[cfg(feature = "kink")]
fn patterns_refusal(package: &str, error: &CommandError) -> CommandError {
    let note = format!(
        "in the KRS patterns package `{package}`, which krs kink composes with the definition to compile its patterns"
    );
    match error.diagnostics() {
        Some(diagnostics) => {
            let mut diagnostics = diagnostics.into_owned();
            for diagnostic in &mut diagnostics {
                diagnostic.notes.push(note.clone());
            }
            CommandError::Diagnostics(diagnostics)
        }
        None => CommandError::InvalidRequest(format!(
            "the KRS patterns package `{package}` cannot be prepared: {error}"
        )),
    }
}

fn validate_request(request: &CommandRequest) -> Result<(), CommandError> {
    if request.manifest_path.file_name() != Some(OsStr::new("Cargo.toml")) {
        return Err(CommandError::InvalidRequest(format!(
            "manifest path must end in Cargo.toml: `{}`",
            request.manifest_path.display()
        )));
    }
    Ok(())
}

fn prepare(
    stdout: Vec<u8>,
    collection_warnings: Vec<crate::DiagnosticEnvelope>,
    plan: &CollectorPlan,
    profile: Option<krs_ir::RawKProfile>,
    retain: bool,
    measurement: &mut Measurement,
) -> Result<PreparedDefinition, CommandError> {
    let bundle: DescriptorBundle = measurement
        .timings
        .try_span("protocol.decode", |_| {
            let bundle = DescriptorBundle::from_collector_protocol(&stdout)
                .map_err(CommandError::DescriptorProtocol);
            let bytes = stdout.len();
            drop(stdout);
            bundle.map(|bundle| (bundle, bytes))
        })
        .map(|(bundle, bytes)| {
            count_bundle(&mut measurement.counters, &bundle, bytes);
            bundle
        })?;
    let policy = plan.pruning_policy();
    prepare_bundle(
        bundle,
        collection_warnings,
        plan.root_package().as_ref(),
        &policy,
        profile,
        retain,
        measurement,
    )
}

/// Lower a decoded bundle as every command does: the raw-K policy, the semantic theory, the
/// Definition IR, and the warnings of each, after `collection_warnings`, the collector's for
/// the bundle's sentences. With `retain`, the lowering is kept beside the theory
/// ([`PreparedDefinition::retained`]).
fn prepare_bundle(
    bundle: DescriptorBundle,
    collection_warnings: Vec<crate::DiagnosticEnvelope>,
    root: Option<&PackageId>,
    policy: &krs_compiler::PruningPolicy,
    profile: Option<krs_ir::RawKProfile>,
    retain: bool,
    measurement: &mut Measurement,
) -> Result<PreparedDefinition, CommandError> {
    if retain {
        return prepare_bundle_with(
            bundle,
            collection_warnings,
            profile,
            measurement,
            |bundle| {
                krs_compiler::lower_descriptor_bundle_retained_with_pruning(bundle, root, policy)
                    .map(|retained| (retained.theory().clone(), retained))
                    .map_err(CommandError::DescriptorLowering)
            },
        )
        .map(|(prepared, retained)| PreparedDefinition {
            retained: Some(retained),
            ..prepared
        });
    }
    prepare_bundle_with(
        bundle,
        collection_warnings,
        profile,
        measurement,
        |bundle| lower_semantic(bundle, root, policy).map(|semantic| (semantic, ())),
    )
    .map(|(prepared, ())| prepared)
}

/// [`prepare_bundle`] with the semantic theory lowered by `lower`, which may keep what it
/// computes on the way beside the theory.
fn prepare_bundle_with<Kept>(
    bundle: DescriptorBundle,
    collection_warnings: Vec<crate::DiagnosticEnvelope>,
    profile: Option<krs_ir::RawKProfile>,
    measurement: &mut Measurement,
    lower: impl FnOnce(&DescriptorBundle) -> Result<(krs_ir_levels::SemanticTheory, Kept), CommandError>,
) -> Result<(PreparedDefinition, Kept), CommandError> {
    let collected = crate::DiagnosticReports {
        envelopes: collection_warnings,
    };
    let raw_k = krs_compiler::raw_k_policy(&bundle, profile)
        .map_err(|error| CommandError::DescriptorLowering(error).warned(collected.clone()))?;
    // A failure from here on reports the collector's and the raw-K warnings already established.
    let warned = |error: CommandError| {
        let mut warnings = collected.clone();
        extend_unique(&mut warnings, analysis_warnings(&raw_k.warnings));
        error.warned(warnings)
    };
    if !raw_k.errors.is_empty() {
        return Err(warned(CommandError::Diagnostics(
            raw_k
                .errors
                .into_iter()
                .map(|diagnostic| {
                    crate::diagnostic_envelope(diagnostic, DiagnosticStage::Analysis, None)
                })
                .collect(),
        )));
    }
    let (semantic, kept) = measurement
        .timings
        .try_span("semantic.lower", |_| lower(&bundle))
        .map_err(warned)?;
    measurement
        .counters
        .set("semantic.modules", semantic.modules().len());
    let lowered = measurement
        .timings
        .try_span("definition.lower", |_| lower_definition(&semantic))
        .map_err(warned)?;
    count_definition(&mut measurement.counters, &lowered);
    let coverage = krs_compiler::coverage_warnings(semantic.modules())
        .into_iter()
        .chain(krs_compiler::guard_warnings(semantic.modules()))
        .chain(krs_compiler::assumed_warnings(semantic.modules()))
        .chain(krs_compiler::never_cooling_warnings(semantic.modules()))
        .chain(krs_compiler::end_warnings(semantic.modules()))
        .chain(krs_compiler::holder_preempts_warnings(semantic.modules()));
    Ok((
        PreparedDefinition {
            collection_warnings: collected.envelopes,
            raw_k_warnings: raw_k.warnings,
            sort_test_warnings: krs_compiler::sort_test_warnings(lowered.definition())
                .into_iter()
                .chain(coverage)
                .collect(),
            bundle,
            semantic,
            lowered,
            compiles: agreement::CompileMemo::new(),
            retained: None,
        },
        kept,
    ))
}

/// The semantic theory of `bundle`, composed with the root package `root` when it is known
/// ([`krs_compiler::lower_composed_bundle_with_pruning`]).
fn lower_semantic(
    bundle: &DescriptorBundle,
    root: Option<&PackageId>,
    policy: &krs_compiler::PruningPolicy,
) -> Result<krs_ir_levels::SemanticTheory, CommandError> {
    match root {
        Some(root) => krs_compiler::lower_composed_bundle_with_pruning(bundle, root, policy),
        None => lower_descriptor_bundle(bundle),
    }
    .map_err(CommandError::DescriptorLowering)
}

fn lower_definition(
    semantic: &krs_ir_levels::SemanticTheory,
) -> Result<krs_compiler::LoweredDefinition, CommandError> {
    lower_semantic_theory(semantic).map_err(CommandError::Lowering)
}

/// Format an assumption's source location (` (file:line)` or ` (file)`), caching line indices.
fn format_assumption_location(
    sources: &crate::DiagnosticSources,
    line_indices: &mut BTreeMap<krs_ir::SourceFileId, Option<krs_ir::LineIndex>>,
    origin: Option<&(String, u32, u32)>,
    range: Option<&krs_ir::SourceRange>,
) -> String {
    if let Some(range) = range {
        let line = line_indices
            .entry(range.file.clone())
            .or_insert_with(|| {
                sources
                    .source_text(&range.file)
                    .map(|text| krs_ir::LineIndex::new(&text))
            })
            .as_ref()
            .and_then(|index| {
                index
                    .byte_to_position(range.start_byte as usize)
                    .ok()
                    .map(krs_ir::Position::line)
            });
        let file = range.file.package_relative_path();
        return match line {
            Some(line) => format!(" ({file}:{line})"),
            None => format!(" ({file})"),
        };
    }
    match origin {
        Some((file, _, _)) => format!(" ({file})"),
        None => String::new(),
    }
}

/// `krs check`: the verdict of every command behind it that needs no
/// external K toolchain ([`check_verdict`]), without writing artifacts, and
/// on a pass the summary or the program-syntax partition.
fn check(
    prepared: &PreparedDefinition,
    backend: Option<Backend>,
    partition: bool,
    deny_assumed: bool,
    hook_modules: &[krs_exec::HookModule],
    sources: &crate::DiagnosticSources,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    let warnings = check_verdict(prepared, backend, hook_modules, None, measurement)?;
    let definition = prepared.lowered.definition();
    let assumed = krs_compiler::assumed_totals(definition)
        .into_iter()
        .filter(|entry| entry.reachable)
        .collect::<Vec<_>>();
    let underspecified = krs_compiler::underspecified_functions(definition)
        .into_iter()
        .filter(|entry| entry.reachable)
        .collect::<Vec<_>>();
    let mut line_indices = BTreeMap::new();
    if deny_assumed && !assumed.is_empty() {
        let noun = if assumed.len() == 1 {
            "totality"
        } else {
            "totalities"
        };
        let mut message = format!(
            "--deny-assumed: {} reachable assumed {noun} found:\n",
            assumed.len()
        );
        for entry in &assumed {
            let location = format_assumption_location(
                sources,
                &mut line_indices,
                entry.origin.as_ref(),
                entry.source_range(),
            );
            message.push_str(&format!("  {}{location}: {}\n", entry.item, entry.reason));
        }
        return Err(
            CommandError::AssumedTotalsDenied(message.trim_end_matches('\n').to_owned())
                .warned(warnings),
        );
    }
    let stdout = if partition {
        prepared.lowered.partition().render()
    } else {
        let mut out = format!(
            "KRS check passed: {} descriptors, {} semantic modules\n",
            prepared.bundle.descriptors().len(),
            prepared.semantic.modules().len()
        );
        if !assumed.is_empty() {
            out.push_str(&format!("Assumed totals ({}):\n", assumed.len()));
            for entry in &assumed {
                let location = format_assumption_location(
                    sources,
                    &mut line_indices,
                    entry.origin.as_ref(),
                    entry.source_range(),
                );
                out.push_str(&format!("  {}{location}: {}\n", entry.item, entry.reason));
            }
        }
        if !underspecified.is_empty() {
            out.push_str(&format!(
                "Underspecified functions ({}):\n",
                underspecified.len()
            ));
            for entry in &underspecified {
                let location = format_assumption_location(
                    sources,
                    &mut line_indices,
                    entry.origin.as_ref(),
                    entry.source_range(),
                );
                out.push_str(&format!("  {}{location}: {}\n", entry.item, entry.reason));
            }
        }
        out
    };
    Ok(CommandOutcome {
        stderr: Vec::new(),
        exit_code: 0,
        warnings,
        stdout: stdout.into_bytes(),
    })
}

/// The judgement of `krs check`: the warnings of the routes it judges, or the
/// refusal of the first command that refuses the definition, named.
///
/// A check stands in front of `emit-k`, `build`, and the run commands, so it is
/// useful exactly to the degree that its verdict predicts theirs; it therefore
/// runs their judgements rather than a hand-maintained subset of them: the K
/// emission of `emit-k` ([`emit_definition`], in memory, without rendering the
/// JSON artifacts, which cannot refuse what emission accepts), and, for each judged
/// native route, the route's capability table and `build`'s native compile
/// ([`compile_native`]). The `native-rust` route is the one `run`, `search`,
/// and `prove` share with `build --backend haskell`, so on it the check also
/// loads the compiled definition as they do ([`exec::judge`]).
///
/// Without `--backend` every native route is judged, so a pass means that
/// `emit-k`, `build` on either backend, and the run commands all accept the
/// definition, and a failure names the route and the commands that refuse it;
/// but a feature one route's capability table lacks and another route builds
/// is that route's documented limit, not a fault of the definition, so the
/// routes that build it are judged and the refusal is a warning naming the
/// route ([`route_limited`]). `--backend B` narrows the claim to `emit-k` and
/// `B`'s route.
///
/// `hook_modules` are the modules that compute the definition's project hooks
/// ([`hooks_build::build_hook_modules`]), which the `native-rust` route's load
/// serves, as the run commands' does; empty for a definition without one.
///
/// [`CollectedDefinition::check`] makes the same judgement of a collected
/// bundle, so a caller that judges many definitions (the class tests) asks
/// exactly what `krs check` asks.
fn check_verdict(
    prepared: &PreparedDefinition,
    backend: Option<Backend>,
    hook_modules: &[krs_exec::HookModule],
    visit: Option<LoadVisit<'_>>,
    measurement: &mut Measurement,
) -> Result<crate::DiagnosticReports, CommandError> {
    let backends = judged_backends(backend)?;
    let several = backend.is_none();
    emit_definition(prepared, measurement)
        .map_err(|error| error.attributed("`krs emit-k` refuses this definition".to_owned()))?;
    // Every route's capability table before any compile: a refusal costs nothing to find.
    let (refused, capable): (Vec<_>, Vec<_>) = backends
        .iter()
        .map(|&backend| {
            (
                backend,
                route_refusal(prepared.lowered.definition(), Route::native(backend)),
            )
        })
        .partition(|(_, refusal)| refusal.is_some());
    let capable = capable
        .into_iter()
        .map(|(backend, _)| backend)
        .collect::<Vec<_>>();
    let mut refused = refused
        .into_iter()
        .filter_map(|(backend, refusal)| refusal.map(|refusal| (backend, refusal)));
    // A route that lacks a feature the definition needs refuses it, as `build` on that route
    // does; with `--backend` that is the verdict, and so it is when every route lacks one.
    // Without `--backend`, a route-limited feature that another route builds is the documented
    // limit of one route, not a fault of the definition: the routes that can run it are judged,
    // and the refusal is reported as a warning naming the route and its commands.
    if (capable.is_empty() || !several)
        && let Some((backend, refusal)) = refused.next()
    {
        return Err(if several {
            every_route_refuses(refusal)
        } else {
            route_attributed(refusal, backend, several)
        });
    }
    let limited = crate::DiagnosticReports {
        envelopes: refused
            .flat_map(|(backend, refusal)| route_limited(refusal, backend, &capable))
            .collect(),
    };
    // A capable route's refusal is the verdict; the limited routes' refusals stay reported. Only
    // where two routes are capable does a refusal name the other as one to judge apart: a route
    // that lacks a feature is no route to judge the definition on.
    let several_capable = several && capable.len() > 1;
    let mut warnings = measurement
        .timings
        .try_span("check.routes", |timings| {
            judge_routes(
                prepared,
                &capable,
                several_capable,
                hook_modules,
                visit,
                timings,
            )
        })
        .map_err(|error| error.warned(limited.clone()))?;
    extend_unique(&mut warnings, limited);
    Ok(warnings)
}

/// The capability refusal of `backend`'s route, as the warning `check` reports when the routes
/// of `capable` build the definition: the route and the commands it limits, and the routes
/// that run it.
fn route_limited(
    refusal: CommandError,
    backend: Backend,
    capable: &[Backend],
) -> Vec<crate::DiagnosticEnvelope> {
    let building = capable
        .iter()
        .map(|&other| {
            format!(
                "`{}`, the route of {}",
                Route::native(other).name(),
                route_commands(other)
            )
        })
        .collect::<Vec<_>>()
        .join("; ");
    let note = format!(
        "only `{}` refuses it, the route of {}; {building}, builds it",
        Route::native(backend).name(),
        route_commands(backend),
    );
    refusal
        .attributed(note)
        .diagnostics()
        .map(Cow::into_owned)
        .unwrap_or_default()
        .into_iter()
        .map(|mut envelope| {
            envelope.severity = crate::DiagnosticSeverity::Warning;
            envelope
        })
        .collect()
}

/// A visit of the definition the run commands load, made where the check loads it on the
/// `native-rust` route (`exec::judge`), on its worker, once the load succeeds: the class tests
/// run programs on it (K7), so a program runs on the compile the check judged. `krs check` makes
/// none.
pub type LoadVisit<'a> = &'a (dyn Fn(&mut krs_exec::Semantics) + Sync);

/// Judges each of `backends`' native routes and returns their warnings, or
/// the first refusal in `backends` order with the warnings of the routes that
/// accepted the definition.
///
/// The routes' compiles are independent, so they run concurrently, each on its
/// own thread (`check.<route>` spans, recorded below `check.routes` once every
/// compile has ended, so the children's seconds may sum to more than their
/// parent's): judging both routes costs about the wall time of the slower one.
/// What follows each compile, the error or warnings `build` reports and, on
/// the `native-rust` route, the run commands' definition load
/// ([`exec::judge`], span `check.load`), runs here in `backends` order.
fn judge_routes(
    prepared: &PreparedDefinition,
    backends: &[Backend],
    several: bool,
    hook_modules: &[krs_exec::HookModule],
    visit: Option<LoadVisit<'_>>,
    timings: &mut Timings,
) -> Result<crate::DiagnosticReports, CommandError> {
    let definition = prepared.lowered.definition();
    let memo = &prepared.compiles;
    let enabled = timings.is_enabled();
    let compiled = std::thread::scope(|scope| {
        let workers = backends
            .iter()
            .map(|&backend| {
                std::thread::Builder::new()
                    .name(format!("krs-check-{}", backend.as_str()))
                    .stack_size(exec::WORKER_STACK)
                    .spawn_scoped(scope, move || {
                        let mut timings = if enabled {
                            Timings::enabled()
                        } else {
                            Timings::disabled()
                        };
                        let id = format!("check.{}", Route::native(backend).name());
                        let compiled = timings
                            .try_span(&id, |timings| memo.compile(definition, backend, timings));
                        (compiled, timings)
                    })
            })
            .collect::<Vec<_>>();
        workers
            .into_iter()
            .map(|worker| {
                worker
                    .map_err(|error| {
                        CommandError::InvalidRequest(format!(
                            "could not start a check worker: {error}"
                        ))
                    })?
                    .join()
                    .map_err(|_| CommandError::InvalidRequest("a check worker panicked".into()))
            })
            .collect::<Result<Vec<_>, _>>()
    })?;
    for (_, route_timings) in &compiled {
        timings.import(route_timings.spans().iter().cloned());
    }
    let every = compiled.iter().all(|(compiled, _)| compiled.is_err());
    let mut warnings = crate::DiagnosticReports::default();
    let mut refusal = None;
    // Every route is judged before the verdict, so a refusal reports the
    // warnings of the routes that accepted the definition.
    for (&backend, (compiled, route_timings)) in backends.iter().zip(compiled) {
        if let Some(failed) = route_timings.failed_span() {
            timings.mark_failed(failed);
        }
        match judge_route(prepared, backend, compiled, hook_modules, visit, timings) {
            Ok(route_warnings) => extend_unique(&mut warnings, route_warnings),
            Err(error) if refusal.is_none() => {
                refusal = Some(if several && every {
                    every_route_refuses(error)
                } else {
                    route_attributed(error, backend, several)
                });
            }
            Err(_) => {}
        }
    }
    match refusal {
        None => Ok(warnings),
        Some(refusal) => Err(refusal.warned(warnings)),
    }
}

/// `build`'s verdict on `backend`'s route from its compile; on the
/// `native-rust` route also the definition load of `run`, `search`, and `prove`,
/// which serves the project hooks `hook_modules` compute.
fn judge_route(
    prepared: &PreparedDefinition,
    backend: Backend,
    compiled: Result<(CompiledArtifacts, ConfigurationContext), DefinitionCompileError>,
    hook_modules: &[krs_exec::HookModule],
    visit: Option<LoadVisit<'_>>,
    timings: &mut Timings,
) -> Result<crate::DiagnosticReports, CommandError> {
    let (artifacts, context, mut warnings) = finish_native(prepared, backend, compiled, timings)?;
    if Route::native(backend) == Route::NativeRust {
        let skipped = timings
            .try_span("check.load", |timings| {
                exec::judge(prepared, artifacts, context, hook_modules, visit, timings)
            })
            .map_err(|error| {
                error.attributed(
                    "`krs run`, `krs search`, and `krs prove` refuse this definition when they load it"
                        .to_owned(),
                )
            })?;
        for warning in skipped_operand::warnings(prepared, &skipped) {
            warnings.push(warning, DiagnosticStage::Analysis);
        }
    }
    Ok(warnings)
}

/// The native backends `check` judges: the one `--backend` selects, or every
/// backend `build` takes.
fn judged_backends(backend: Option<Backend>) -> Result<Vec<Backend>, CommandError> {
    let backends = backend.map_or_else(|| Backend::ALL.to_vec(), |backend| vec![backend]);
    for &backend in &backends {
        require_backend(backend)?;
    }
    Ok(backends)
}

/// The commands that compile for `backend`'s native route.
const fn route_commands(backend: Backend) -> &'static str {
    match backend {
        Backend::Llvm => "`krs build --backend llvm`",
        Backend::Haskell => {
            "`krs build --backend haskell`, `krs run`, `krs search`, and `krs prove`"
        }
    }
}

/// When `check` judges several routes, names the route that refused and the
/// commands that use it, and the `--backend` that judges only the other route.
fn route_attributed(error: CommandError, backend: Backend, several: bool) -> CommandError {
    if !several {
        return error;
    }
    let other = match backend {
        Backend::Llvm => Backend::Haskell,
        Backend::Haskell => Backend::Llvm,
    };
    error.attributed(format!(
        "`{}` is the route of {}; `krs check --backend {}` judges only the route of {}",
        Route::native(backend).name(),
        route_commands(backend),
        other.as_str(),
        route_commands(other),
    ))
}

/// When `check` judges every route and each refuses the definition, says so.
fn every_route_refuses(error: CommandError) -> CommandError {
    error.attributed(
        "every native route refuses this definition, so no `krs build`, `krs run`, `krs search`, or `krs prove` accepts it; `krs emit-k` still writes its K"
            .to_owned(),
    )
}

/// Appends the diagnostics of `more` that `reports` does not already hold.
fn extend_unique(reports: &mut crate::DiagnosticReports, more: crate::DiagnosticReports) {
    for envelope in more.envelopes {
        if !reports.envelopes.contains(&envelope) {
            reports.envelopes.push(envelope);
        }
    }
}

/// Appends one `krs::emit::trusted-claim` warning per trusted claim (KF-042): every
/// Haskell build and every prove run names the claims it assumes without proof.
fn push_trusted_claim_warnings(
    definition: &krs_ir_levels::DefinitionIr,
    reports: &mut crate::DiagnosticReports,
) {
    for diagnostic in krs_compiler::trusted_claim_warnings(definition) {
        reports.push(diagnostic, DiagnosticStage::Analysis);
    }
}

/// Returns the warnings about the definition itself, which every command
/// that collects and lowers it reports (all but `fmt`): the collector's
/// `krs::analysis::no-effect-entry` warnings of the entries it admitted, the
/// `krs::expand::raw-hook` and `krs::semantic::raw-k` warnings of the
/// package's allowed raw K, the `krs::analysis::trivial-sort-test`,
/// `krs::analysis::uncovered-total-function`,
/// `krs::analysis::stale-underspecified`, `krs::analysis::dead-guard`,
/// `krs::analysis::stale-assumed`, `krs::analysis::never-cools`,
/// `krs::analysis::end-not-terminal`, `krs::analysis::end-classes-overlap`,
/// `krs::analysis::end-catch-all`, and `krs::analysis::holder-preempts-group`
/// warnings, then
/// `warning[krs::partition::not-program-syntax]` for each `program`
/// production that lowering placed in its package's semantics module.
///
/// The warnings of a backend route (k-rust's native compile, concrete
/// execution, trusted claims, and `krs::analysis::skipped-operand` and
/// `krs::analysis::stale-skipped-operand`, which read the definition the
/// `native-rust` route loads) are not among them: only the commands that
/// judge that route report those.
fn definition_warnings(prepared: &PreparedDefinition) -> crate::DiagnosticReports {
    let mut reports = crate::DiagnosticReports {
        envelopes: prepared.collection_warnings.clone(),
    };
    reports.envelopes.extend(
        analysis_warnings(
            prepared
                .raw_k_warnings
                .iter()
                .chain(&prepared.sort_test_warnings),
        )
        .envelopes,
    );
    for warning in prepared.lowered.partition().warnings() {
        reports.push(warning.to_diagnostic(), DiagnosticStage::Analysis);
    }
    reports
}

/// The reports of analysis warnings, located or not.
fn analysis_warnings<'a>(
    diagnostics: impl IntoIterator<Item = &'a Diagnostic>,
) -> crate::DiagnosticReports {
    let mut reports = crate::DiagnosticReports::default();
    for diagnostic in diagnostics {
        reports.push(diagnostic.clone(), DiagnosticStage::Analysis);
    }
    reports
}

/// `krs expand`: the printed package is the authored one with each module file that holds a
/// readable form replaced by its printed file ([`expand_package_reference_source`]).
///
/// Without `output`, stdout holds the one printed file that differs from the authored one (the
/// crate root when none does); more than one is refused, since stdout cannot say which file is
/// which. With `output`, an absent or empty directory, each changed file is written at its
/// package-relative path there, and stdout lists those paths, one per line: overlaying the
/// directory on a copy of the package gives the printed package.
fn expand(
    prepared: &PreparedDefinition,
    plan: &CollectorPlan,
    output: Option<&Path>,
) -> Result<CommandOutcome, CommandError> {
    let expanded = expansion(prepared, plan)?;
    let stdout = match output {
        Some(output) => write_expansion(output, &expanded.changed)?,
        None => match expanded.changed.as_slice() {
            [] => expanded.root.text.into_bytes(),
            [file] => file.text.clone().into_bytes(),
            files => {
                return Err(CommandError::Usage(format!(
                    "krs expand changes {} module files ({}); stdout holds one, so pass --output DIRECTORY to write each at its path",
                    files.len(),
                    files
                        .iter()
                        .map(|file| file.path.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                )));
            }
        },
    };
    Ok(CommandOutcome {
        stderr: Vec::new(),
        exit_code: 0,
        warnings: definition_warnings(prepared),
        stdout,
    })
}

/// Whether `KRS_CHECK_EXPANDS=1` asks `krs check` to judge that `krs expand` prints what it
/// accepts.
fn check_expands() -> bool {
    std::env::var_os("KRS_CHECK_EXPANDS").as_deref() == Some(OsStr::new("1"))
}

/// The printed package of the root facet ([`expand_package_reference_source`]).
fn expansion(
    prepared: &PreparedDefinition,
    plan: &CollectorPlan,
) -> Result<krs_compiler::PackageExpansion, CommandError> {
    let root = plan
        .facets()
        .iter()
        .find(|facet| facet.is_root)
        .ok_or_else(|| CommandError::InvalidMetadata("collector plan has no root facet".into()))?;
    let package = PackageId::new(
        &root.k_namespace,
        &root.package_name,
        &root.package_version,
        &root.cargo_source,
    )
    .map_err(|error| {
        CommandError::InvalidMetadata(format!("root package identity is invalid: {error}"))
    })?;
    // A dependency's declaration prints by the crate name the root's source gives it.
    let mut crates = BTreeMap::new();
    for facet in plan.facets().iter().filter(|facet| !facet.is_root) {
        let Some(name) = &facet.root_crate_name else {
            continue;
        };
        let id = PackageId::new(
            &facet.k_namespace,
            &facet.package_name,
            &facet.package_version,
            &facet.cargo_source,
        )
        .map_err(|error| {
            CommandError::InvalidMetadata(format!(
                "dependency package identity is invalid: {error}"
            ))
        })?;
        crates.insert(id, name.clone());
    }
    let facade = FacadeAliases::from_manifest(&root.manifest_path).map_err(CommandError::Facade)?;
    // A lowering not kept when the definition was prepared—or one whose `helper-modules` pruned
    // root-package functions—is lowered with `helper_modules` cleared so every root-package
    // source file expands cleanly.
    let policy = plan.pruning_policy();
    let lowered;
    let lowering = if let Some(retained) = prepared
        .retained
        .as_ref()
        .filter(|_| policy.helper_modules.is_empty())
    {
        retained
    } else {
        let expand_policy = krs_compiler::PruningPolicy {
            helper_modules: std::collections::BTreeSet::new(),
            keep: policy.keep,
        };
        lowered = krs_compiler::lower_descriptor_bundle_retained_with_pruning(
            &prepared.bundle,
            plan.root_package().as_ref(),
            &expand_policy,
        )
        .map_err(CommandError::DescriptorLowering)?;
        &lowered
    };
    Ok(expand_package_reference_source(
        &prepared.bundle,
        lowering,
        &package,
        &crates,
        &root.manifest_path,
        &root.crate_root_path,
        &facade.scope(),
    )?)
}

/// Writes each of `files` at its package-relative path under `output`, which must be absent or
/// empty: a file left there by an earlier expansion that no longer changes it would otherwise be
/// overlaid too. Returns the paths written, one per line.
fn write_expansion(
    output: &Path,
    files: &[krs_compiler::ExpandedFile],
) -> Result<Vec<u8>, CommandError> {
    let io = |path: &Path| {
        let path = path.to_path_buf();
        move |source| CommandError::Io { path, source }
    };
    if output.exists() {
        let mut entries = std::fs::read_dir(output).map_err(io(output))?;
        if entries.next().is_some() {
            return Err(CommandError::Usage(format!(
                "krs expand --output `{}` is not empty; give an absent or empty directory, since a file an earlier expansion left there would be overlaid too",
                output.display()
            )));
        }
    }
    std::fs::create_dir_all(output).map_err(io(output))?;
    let mut listed = String::new();
    for file in files {
        let path = output.join(&file.path);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(io(parent))?;
        }
        std::fs::write(&path, &file.text).map_err(io(&path))?;
        listed.push_str(&file.path);
        listed.push('\n');
    }
    Ok(listed.into_bytes())
}

/// The K `emit-k` writes, with the symbol and source maps that carry it back to
/// the authored source, emitted in memory. Every refusal of `emit-k` after
/// lowering is a refusal of this emission (the maps' checks included), so
/// `check` and [`CollectedDefinition::emit_k`] judge it and render nothing.
///
/// [`CollectedDefinition::emit_k`]: crate::CollectedDefinition::emit_k
fn emit_definition(
    prepared: &PreparedDefinition,
    measurement: &mut Measurement,
) -> Result<EmittedK, CommandError> {
    measurement.timings.try_span("emit_k.emit", |_| {
        Ok::<_, CommandError>(emit_k(&prepared.lowered)?)
    })
}

/// The artifacts `emit-k` writes, in `emit-k`'s order: with `ir`, the canonical
/// JSON of the descriptor bundle, the semantic theory and the Definition IR;
/// then `emitted`'s K and the canonical JSON of its maps. An IR that is not
/// asked for is not serialized.
///
/// Rendering cannot refuse a definition whose emission succeeded: `serde_json`
/// fails only on a map key that is not a string or a serializer that fails, and
/// the IR roots and the sidecar maps hold neither (their only maps are keyed by
/// strings, and every custom `Serialize` impl delegates to a derived shape with
/// no error of its own), so a command that discards the JSON need not render it
/// to give `emit-k`'s verdict. krs-ir-levels' schema test renders every IR
/// schema sample, which guards the structural half of that argument on the
/// sampled shapes; the value-independence of the custom impls rests on their
/// code.
fn render_emitted(
    prepared: &PreparedDefinition,
    emitted: &EmittedK,
    ir: bool,
    measurement: &mut Measurement,
) -> Result<Vec<(&'static str, Vec<u8>)>, CommandError> {
    measurement.timings.try_span("emit_k.render", |_| {
        let mut artifacts = Vec::new();
        if ir {
            artifacts.extend([
                (
                    DESCRIPTOR_ARTIFACT,
                    prepared.bundle.to_canonical_json()?.into_bytes(),
                ),
                (
                    SEMANTIC_ARTIFACT,
                    prepared.semantic.to_canonical_json()?.into_bytes(),
                ),
                (
                    DEFINITION_IR_ARTIFACT,
                    prepared
                        .lowered
                        .definition()
                        .to_canonical_json()?
                        .into_bytes(),
                ),
            ]);
        }
        let symbols = emitted.symbol_map().to_canonical_json()?;
        let sources = emitted.source_map().to_canonical_json()?;
        artifacts.push((DEFINITION_ARTIFACT, emitted.source().as_bytes().to_vec()));
        if let Some(spec) = emitted.spec() {
            artifacts.push((SPEC_ARTIFACT, spec.source().as_bytes().to_vec()));
        }
        artifacts.extend([
            (SYMBOLS_ARTIFACT, symbols.into_bytes()),
            (SOURCES_ARTIFACT, sources.into_bytes()),
        ]);
        // The table of the definition's declared ends, written only where it declares one: a
        // definition without an end has the artifacts it had.
        let definition = prepared.lowered.definition();
        let ends = krs_compiler::declared_ends(definition)?;
        if !ends.is_empty() {
            let argument_sort = krs_ir_levels::k_surface::definition_configuration(definition)
                .map_or_else(
                    || krs_ir_levels::k_surface::GENERATED_TOP_CELL_SORT.to_owned(),
                    krs_ir_levels::k_surface::configuration_sort,
                );
            artifacts.push((
                krs_compiler::ENDS_ARTIFACT,
                krs_compiler::ends_json(&ends, &argument_sort, &|label| {
                    krs_k_rust::kore_label(label)
                })
                .into_bytes(),
            ));
        }
        Ok::<_, CommandError>(artifacts)
    })
}

/// `emit-k`: writes the artifacts [`render_emitted`] renders into `output`, and removes from
/// it every other `emit-k` artifact an earlier emission left there (an IR this emission was
/// not asked for, a `spec.k` the definition no longer has), so that the directory holds this
/// emission and nothing older beside it.
fn emit(
    prepared: &PreparedDefinition,
    output: &Path,
    ir: bool,
    measurement: &mut Measurement,
) -> Result<CommandExecution, CommandError> {
    let emitted = emit_definition(prepared, measurement)?;
    let rendered = render_emitted(prepared, &emitted, ir, measurement)?;
    let stdout = emission_stdout(&rendered);
    let mut artifacts = rendered
        .into_iter()
        .map(|(name, bytes)| (name.to_owned(), bytes))
        .collect::<Vec<_>>();
    artifacts.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
    measurement.timings.try_span("emit_k.write", |_| {
        prepare_output(output)?;
        for (name, bytes) in &artifacts {
            write_output(output, name, bytes)?;
        }
        remove_other_emitted(output, artifacts.iter().map(|(name, _)| name.as_str()))
    })?;
    for (name, bytes) in &artifacts {
        measurement
            .counters
            .set(format!("emit_k.bytes.{name}"), bytes.len());
    }
    Ok(CommandExecution {
        outcome: CommandOutcome {
            stderr: Vec::new(),
            exit_code: 0,
            warnings: definition_warnings(prepared),
            stdout,
        },
        artifacts,
    })
}

fn emission_stdout<B>(artifacts: &[(&str, B)]) -> Vec<u8> {
    let names = artifacts.iter().map(|(name, _)| *name).collect::<Vec<_>>();
    format!("emitted {}\n", names.join(", ")).into_bytes()
}

/// Refuses a definition that needs a feature `route` lacks, before any compilation (V8).
fn require_route(
    definition: &krs_ir_levels::DefinitionIr,
    route: krs_k_rust::Route,
) -> Result<(), CommandError> {
    route_refusal(definition, route).map_or(Ok(()), Err)
}

/// The refusal of the first feature, in table order, that `definition` needs
/// and `route` lacks; `None` when the route can run every feature it needs.
fn route_refusal(
    definition: &krs_ir_levels::DefinitionIr,
    route: krs_k_rust::Route,
) -> Option<CommandError> {
    let requirements = krs_compiler::capability::capability_requirements(definition);
    for feature in krs_compiler::capability::CapabilityFeature::ALL {
        if !requirements
            .iter()
            .any(|requirement| requirement.feature() == *feature)
        {
            continue;
        }
        if let krs_k_rust::CapabilityAvailability::Unavailable(reason) =
            krs_k_rust::route_capability(feature.name(), route)
        {
            return Some(CommandError::CapabilityUnavailable {
                route,
                message: krs_compiler::capability::unavailable_message(
                    *feature,
                    reason,
                    &requirements,
                ),
            });
        }
    }
    None
}

/// Refuses a backend dialect this frontend was not built with.
fn require_backend(backend: Backend) -> Result<(), CommandError> {
    if FRONTEND_CAPABILITIES.supports_backend(backend) {
        Ok(())
    } else {
        Err(CommandError::UnsupportedBackend(backend))
    }
}

/// The native judgement `build` makes of a definition once its route accepts
/// it: k-rust's preparation, compilation, and KORE reparse for `backend`, and
/// every warning `build` reports with the result. `check` runs this same
/// function, so the two commands cannot disagree about a definition; the
/// configuration context is what the run commands load with the artifacts.
fn compile_native(
    prepared: &PreparedDefinition,
    backend: Backend,
    timings: &mut Timings,
) -> Result<
    (
        CompiledArtifacts,
        ConfigurationContext,
        crate::DiagnosticReports,
    ),
    CommandError,
> {
    let compiled = prepared
        .compiles
        .compile(prepared.lowered.definition(), backend, timings);
    finish_native(prepared, backend, compiled, timings)
}

/// k-rust's compile of `definition` for `backend`, as every command makes it.
fn compile_for(
    definition: &krs_ir_levels::DefinitionIr,
    backend: Backend,
    timings: &mut Timings,
) -> Result<(CompiledArtifacts, ConfigurationContext), DefinitionCompileError> {
    krs_k_rust::compile_definition_with_context_timed(
        definition,
        krs_k_rust::CompileOptions {
            backend,
            ..krs_k_rust::CompileOptions::default()
        },
        timings,
    )
}

/// [`compile_native`] after k-rust's compile: the compile error as `build`
/// reports it, or the compiled definition with every warning `build` reports.
fn finish_native(
    prepared: &PreparedDefinition,
    backend: Backend,
    compiled: Result<(CompiledArtifacts, ConfigurationContext), DefinitionCompileError>,
    timings: &mut Timings,
) -> Result<
    (
        CompiledArtifacts,
        ConfigurationContext,
        crate::DiagnosticReports,
    ),
    CommandError,
> {
    let (artifacts, context) = compiled.map_err(|error| {
        timings.span("native.diagnostics", |_| {
            native_command_error(prepared.lowered.source_map(), error)
        })
    })?;
    let mut warnings = definition_warnings(prepared);
    if backend == Backend::Haskell {
        push_trusted_claim_warnings(prepared.lowered.definition(), &mut warnings);
    }
    // Only concrete execution needs what these warnings name: `ensures`
    // conditions it does not assume, and equations for `smt_hook` functions.
    if backend == Backend::Llvm {
        let definition = prepared.lowered.definition();
        for diagnostic in krs_compiler::capability::concrete_execution_warnings(definition)
            .into_iter()
            .chain(krs_compiler::smt_only_function_warnings(definition))
        {
            warnings.push(diagnostic, DiagnosticStage::Analysis);
        }
    }
    let native =
        crate::DiagnosticReports::native(prepared.lowered.source_map(), &artifacts.diagnostics);
    warnings.envelopes.extend(native.envelopes);
    Ok((artifacts, context, warnings))
}

fn build(
    prepared: &PreparedDefinition,
    backend: Backend,
    output: &Path,
    measurement: &mut Measurement,
) -> Result<CommandExecution, CommandError> {
    require_backend(backend)?;
    require_route(prepared.lowered.definition(), Route::native(backend))?;
    let (artifacts, _, warnings) = compile_native(prepared, backend, &mut measurement.timings)?;
    let files = vec![
        (
            "definition.kore".to_owned(),
            artifacts.definition_kore.into_bytes(),
        ),
        (
            "syntaxDefinition.kore".to_owned(),
            artifacts.syntax_definition_kore.into_bytes(),
        ),
        ("macros.kore".to_owned(), artifacts.macros_kore.into_bytes()),
        (
            K2LEAN_SIDECAR_ARTIFACT.to_owned(),
            k2lean_sidecar(prepared)?.into_bytes(),
        ),
    ];
    // Do not create the output directory until structured compilation has
    // succeeded. A native rejection therefore leaves no artifacts.
    measurement.timings.try_span("native.write", |_| {
        prepare_output(output)?;
        for (name, bytes) in &files {
            write_output(output, name, bytes)?;
        }
        Ok::<_, CommandError>(())
    })?;
    for (name, bytes) in &files {
        measurement
            .counters
            .set(format!("native.bytes.{name}"), bytes.len());
    }
    measurement
        .counters
        .set("native.omitted_claims", artifacts.omitted_claims);
    // Only a backend that does not prove omits claims.
    let omitted = match artifacts.omitted_claims {
        0 => String::new(),
        1 => "omitted 1 claim: the llvm backend executes but does not prove\n".to_owned(),
        count => format!("omitted {count} claims: the llvm backend executes but does not prove\n"),
    };
    let stdout = format!(
        "built definition.kore, syntaxDefinition.kore, macros.kore, {K2LEAN_SIDECAR_ARTIFACT}\n{omitted}"
    );
    Ok(CommandExecution {
        outcome: CommandOutcome {
            stderr: Vec::new(),
            exit_code: 0,
            warnings,
            stdout: stdout.into_bytes(),
        },
        artifacts: files,
    })
}

/// The native artifact that gives k2lean the declared element sorts of the
/// configuration's collection cells (`env: Map<Id, Value>`), which KORE does
/// not carry (format `k2lean-krs-sidecar`, version 1, `k2lean/docs/design.md`,
/// "The KRS sidecar").
pub const K2LEAN_SIDECAR_ARTIFACT: &str = "k2lean-sidecar.json";

/// The k2lean sidecar of a definition: one entry per declared cell type
/// (`declared_cell_types`), keyed by the KORE names k-rust's compilation gives
/// the cell's label and the element sorts.
fn k2lean_sidecar(prepared: &PreparedDefinition) -> Result<String, CommandError> {
    let cells = declared_cell_types(&prepared.lowered)?
        .into_iter()
        .map(|declared| {
            let mut cell = serde_json::Map::new();
            cell.insert(
                "cell".into(),
                krs_k_rust::kore_label(&format!("<{}>", declared.cell)).into(),
            );
            cell.insert("krs".into(), declared.declaration().into());
            cell.insert("collection".into(), declared.collection.into());
            let names: &[&str] = if declared.collection == "Map" {
                &["key", "value"]
            } else {
                &["element"]
            };
            for (name, sort) in names.iter().zip(&declared.elements) {
                cell.insert((*name).into(), krs_k_rust::kore_sort(sort).into());
            }
            serde_json::Value::Object(cell)
        })
        .collect::<Vec<_>>();
    let sidecar = serde_json::json!({
        "format": "k2lean-krs-sidecar",
        "version": 1,
        "producer": "krs build",
        "cells": cells,
    });
    let mut text = serde_json::to_string_pretty(&sidecar).map_err(|error| {
        CommandError::InvalidRequest(format!("k2lean sidecar serialization failed: {error}"))
    })?;
    text.push('\n');
    Ok(text)
}

fn native_command_error(
    source_map: &krs_compiler::SourceMap,
    error: DefinitionCompileError,
) -> CommandError {
    let diagnostics = error.diagnostics();
    if diagnostics.is_empty() {
        let envelope = diagnostic_envelope(
            error.to_diagnostic(),
            DiagnosticStage::Native,
            Some(source_map),
        );
        if envelope.authored_range.is_none() {
            return CommandError::Native(error);
        }
        return CommandError::NativeDiagnostics {
            reports: crate::DiagnosticReports {
                envelopes: vec![envelope],
            },
            source: error,
        };
    }
    CommandError::NativeDiagnostics {
        reports: crate::DiagnosticReports::native(source_map, diagnostics),
        source: error,
    }
}

/// Failure from a named production-command stage.
#[derive(Debug)]
pub enum CommandError {
    /// The request or its selected source cannot satisfy the command.
    InvalidRequest(String),
    /// Cargo metadata output was malformed.
    Metadata(crate::MetadataError),
    /// Cargo metadata omitted a required execution field or runtime package.
    InvalidMetadata(String),
    /// Definition-facet planning failed.
    Planning(PlanningError),
    /// Collector package generation failed.
    Generation(GenerationError),
    /// A subprocess could not be started.
    ProcessStart {
        /// Stage being executed.
        stage: &'static str,
        /// Operating-system error.
        source: io::Error,
    },
    /// A subprocess returned a nonzero status.
    ProcessFailed {
        /// Stage being executed.
        stage: &'static str,
        /// Numeric exit status, absent when terminated by a signal.
        status: Option<i32>,
        /// Captured diagnostic stream.
        stderr: String,
    },
    /// One or more renderer-independent diagnostics.
    Diagnostics(Vec<DiagnosticEnvelope>),
    /// Native diagnostics translated individually, retaining the typed failure for fallback.
    NativeDiagnostics {
        /// The translated diagnostics.
        reports: crate::DiagnosticReports,
        /// Structured native failure.
        source: DefinitionCompileError,
    },
    /// Collector stdout was not a current canonical descriptor protocol.
    DescriptorProtocol(serde_json::Error),
    /// Collector diagnostics were malformed or used an unsupported schema.
    DiagnosticProtocol(serde_json::Error),
    /// Descriptor-to-semantic lowering failed.
    DescriptorLowering(DescriptorLoweringError),
    /// Semantic-to-Definition lowering failed.
    Lowering(LoweringError),
    /// Canonical K emission failed.
    Emission(EmitError),
    /// The root package's facade aliases could not be read for reference projection.
    Facade(CollectionError),
    /// Readable source could not be projected to deterministic layer-2 Rust.
    ReferenceExpansion(ReferenceExpansionError),
    /// Native structured compilation failed, including typed capabilities.
    Native(DefinitionCompileError),
    /// The selected native backend is unavailable in this build.
    UnsupportedBackend(Backend),
    /// The selected route lacks a feature the definition needs (V8).
    CapabilityUnavailable {
        /// The refusing route.
        route: krs_k_rust::Route,
        /// The refusal, naming the feature, its sentences, and the alternative.
        message: String,
    },
    /// Canonical JSON serialization failed.
    Serialization(serde_json::Error),
    /// A filesystem operation failed.
    Io {
        /// Affected path.
        path: PathBuf,
        /// Operating-system error.
        source: io::Error,
    },
    /// Artifact output appears to belong to the user or another tool.
    UnsafeOutput(PathBuf),
    /// A parse, run, search, or prove operation failed.
    Exec(krs_exec::ExecError),
    /// A run-family invocation that the selected definition rules out (exit status 2).
    Usage(String),
    /// A refusal `krs check` reports for another command, with a note naming that command.
    Attributed {
        /// Names the command, or the route, that refuses the definition.
        note: String,
        /// The refusal.
        source: Box<CommandError>,
    },
    /// `krs check --deny-assumed`: one or more reachable `assumed` totalities are present.
    AssumedTotalsDenied(String),
    /// `KRS_CHECK_AGREEMENT=1`: the verdict of `krs check` differs from the
    /// verdicts of the commands it judges; `KRS_CHECK_EXPANDS=1`: `krs expand`
    /// refuses a package `krs check` accepts.
    CheckDisagreement(String),
    /// `KRS_CHECK_PRINTS=1`: a state `run`, `search` or `prove` printed does not read back as
    /// the state.
    PrintCheck(String),
    /// A failure after stages that completed and reported warnings about the
    /// definition; the warnings are reported before the failure.
    Warned {
        /// The warnings of the completed stages that the failure does not
        /// already report.
        warnings: crate::DiagnosticReports,
        /// The failure.
        source: Box<CommandError>,
    },
}

impl fmt::Display for CommandError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRequest(message)
            | Self::InvalidMetadata(message)
            | Self::Usage(message)
            | Self::AssumedTotalsDenied(message)
            | Self::CheckDisagreement(message)
            | Self::PrintCheck(message) => formatter.write_str(message),
            Self::Metadata(error) => error.fmt(formatter),
            Self::Planning(error) => write!(formatter, "could not plan collector: {error}"),
            Self::Generation(error) => error.fmt(formatter),
            Self::ProcessStart { stage, source } => {
                write!(formatter, "could not start {stage}: {source}")
            }
            Self::ProcessFailed {
                stage,
                status,
                stderr,
            } => write!(
                formatter,
                "{stage} failed with status {}: {}",
                status.map_or_else(|| "signal".to_owned(), |status| status.to_string()),
                stderr.trim_end()
            ),
            Self::Diagnostics(diagnostics) => write!(
                formatter,
                "compilation failed with {} structured diagnostic{}",
                diagnostics.len(),
                if diagnostics.len() == 1 { "" } else { "s" }
            ),
            Self::DiagnosticProtocol(error) => write!(
                formatter,
                "collector returned invalid diagnostic protocol: {error}"
            ),
            Self::DescriptorProtocol(error) => {
                write!(
                    formatter,
                    "collector returned invalid descriptor protocol: {error}"
                )
            }
            Self::DescriptorLowering(error) => error.fmt(formatter),
            Self::Lowering(error) => error.fmt(formatter),
            Self::Emission(error) => error.fmt(formatter),
            Self::Facade(error) => write!(formatter, "cannot resolve KRS facade: {error}"),
            Self::ReferenceExpansion(error) => error.fmt(formatter),
            Self::Native(error) | Self::NativeDiagnostics { source: error, .. } => {
                error.fmt(formatter)
            }
            Self::UnsupportedBackend(backend) => {
                write!(
                    formatter,
                    "native backend `{}` is unavailable",
                    backend.as_str()
                )
            }
            Self::CapabilityUnavailable { route, message } => {
                write!(
                    formatter,
                    "route `{}` refuses this definition: {message}",
                    route.name()
                )
            }
            Self::Serialization(error) => {
                write!(
                    formatter,
                    "could not serialize deterministic output: {error}"
                )
            }
            Self::Io { path, source } => {
                write!(formatter, "could not write `{}`: {source}", path.display())
            }
            Self::UnsafeOutput(path) => write!(
                formatter,
                "refusing to replace non-KRS artifact directory `{}`",
                path.display()
            ),
            Self::Exec(error) => error.fmt(formatter),
            Self::Attributed { note, source } => write!(formatter, "{source} ({note})"),
            Self::Warned { source, .. } => source.fmt(formatter),
        }
    }
}

impl Error for CommandError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Metadata(error) => Some(error),
            Self::Planning(error) => Some(error),
            Self::Generation(error) => Some(error),
            Self::ProcessStart { source, .. } | Self::Io { source, .. } => Some(source),
            Self::DescriptorProtocol(error)
            | Self::DiagnosticProtocol(error)
            | Self::Serialization(error) => Some(error),
            Self::DescriptorLowering(error) => Some(error),
            Self::Lowering(error) => Some(error),
            Self::Emission(error) => Some(error),
            Self::Facade(error) => Some(error),
            Self::ReferenceExpansion(error) => Some(error),
            Self::Native(error) | Self::NativeDiagnostics { source: error, .. } => Some(error),
            Self::Exec(error) => Some(error),
            Self::Attributed { source, .. } | Self::Warned { source, .. } => Some(source.as_ref()),
            Self::Usage(_)
            | Self::AssumedTotalsDenied(_)
            | Self::CheckDisagreement(_)
            | Self::PrintCheck(_)
            | Self::InvalidRequest(_)
            | Self::InvalidMetadata(_)
            | Self::ProcessFailed { .. }
            | Self::Diagnostics(_)
            | Self::UnsupportedBackend(_)
            | Self::CapabilityUnavailable { .. }
            | Self::UnsafeOutput(_) => None,
        }
    }
}

impl CommandError {
    /// The process exit status for this failure of a command that does not execute the
    /// definition: 2 for a usage error, 1 otherwise ([`CommandKind::failure_status`]).
    #[must_use]
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Attributed { source, .. } | Self::Warned { source, .. } => source.exit_code(),
            Self::Usage(_)
            | Self::Exec(
                krs_exec::ExecError::StrayProgram { .. }
                | krs_exec::ExecError::MissingProgram { .. },
            ) => 2,
            _ => 1,
        }
    }

    /// The exit status for this failure of a command that executes the definition: a run that
    /// reaches several states under conditions it cannot decide has no one path, which is no
    /// answer ([`exit_status::UNANSWERED`]); any other failure is the question not asked
    /// ([`exit_status::UNASKED`]).
    fn execution_status(&self) -> i32 {
        match self {
            Self::Attributed { source, .. } | Self::Warned { source, .. } => {
                source.execution_status()
            }
            Self::Exec(krs_exec::ExecError::Undecided(_)) => exit_status::UNANSWERED,
            _ => exit_status::UNASKED,
        }
    }

    fn diagnostic_model(&self) -> Option<(Diagnostic, DiagnosticStage)> {
        let (mut diagnostic, stage) = match self {
            Self::Exec(error) => (
                Diagnostic::error(
                    exec::diagnostic_code(error),
                    String::new(),
                    krs_diagnostic::Location::None,
                ),
                DiagnosticStage::Native,
            ),
            Self::Planning(error) => (error.to_diagnostic(), DiagnosticStage::Analysis),
            Self::Generation(error) => (error.to_diagnostic(), DiagnosticStage::Analysis),
            Self::Lowering(error) => (error.to_diagnostic(), DiagnosticStage::Analysis),
            Self::Emission(error) => (error.to_diagnostic(), DiagnosticStage::Analysis),
            Self::Facade(error) => (error.to_diagnostic(), DiagnosticStage::Analysis),
            Self::ReferenceExpansion(error) => (error.to_diagnostic(), DiagnosticStage::Analysis),
            Self::Native(error) => (error.to_diagnostic(), DiagnosticStage::Native),
            Self::CapabilityUnavailable { .. } => (
                Diagnostic::error(
                    krs_diagnostic::codes::capability::UNAVAILABLE,
                    String::new(),
                    krs_diagnostic::Location::None,
                ),
                DiagnosticStage::Native,
            ),
            _ => return None,
        };
        diagnostic.message = self.to_string();
        if let Self::Exec(_) = self {
            // A listing (declared or missing variables) follows the first line; render it as notes.
            let mut lines = diagnostic.message.lines().map(str::trim).map(str::to_owned);
            let message = lines.next().unwrap_or_default();
            diagnostic.notes.extend(lines);
            message
                .trim_end_matches(':')
                .clone_into(&mut diagnostic.message);
        }
        Some((diagnostic, stage))
    }

    /// Returns the failure's diagnostics, located or not; `None` for a failure that has no code,
    /// which is reported as prose.
    #[must_use]
    pub fn diagnostics(&self) -> Option<Cow<'_, [DiagnosticEnvelope]>> {
        match self {
            Self::Warned { source, .. } => return source.diagnostics(),
            Self::Attributed { note, source } => {
                let mut diagnostics = source.diagnostics()?.into_owned();
                for diagnostic in &mut diagnostics {
                    diagnostic.notes.push(note.clone());
                }
                return Some(Cow::Owned(diagnostics));
            }
            Self::Diagnostics(diagnostics) => return Some(Cow::Borrowed(diagnostics)),
            Self::NativeDiagnostics { reports, .. } => {
                return Some(Cow::Borrowed(&reports.envelopes));
            }
            // A lowering error may be several mistakes, each its own diagnostic.
            Self::DescriptorLowering(error) => {
                return Some(Cow::Owned(
                    error
                        .to_diagnostics()
                        .into_iter()
                        .map(|diagnostic| {
                            diagnostic_envelope(diagnostic, DiagnosticStage::Analysis, None)
                        })
                        .collect(),
                ));
            }
            _ => {}
        }
        let (diagnostic, stage) = self.diagnostic_model()?;
        Some(Cow::Owned(vec![diagnostic_envelope(
            diagnostic, stage, None,
        )]))
    }
}

impl CommandError {
    /// The warnings of the stages that completed before this failure, which
    /// are reported before it; `None` when those stages reported none.
    #[must_use]
    pub const fn warnings(&self) -> Option<&crate::DiagnosticReports> {
        match self {
            Self::Warned { warnings, .. } => Some(warnings),
            _ => None,
        }
    }

    /// This refusal with `note`, which names the command that refuses.
    fn attributed(self, note: String) -> Self {
        match self {
            Self::Warned { warnings, source } => Self::Warned {
                warnings,
                source: Box::new(source.attributed(note)),
            },
            error => Self::Attributed {
                note,
                source: Box::new(error),
            },
        }
    }

    /// This failure after stages that reported `warnings`.
    ///
    /// A warning states a fact about the definition that the stage computing it
    /// established; a later failure of the same command neither refutes it nor
    /// makes it irrelevant, and is often its consequence. `warnings` come from
    /// earlier stages than any already attached, so they come first. A warning
    /// the failure itself already reports, or one already attached, is left
    /// out; with none left, the failure is returned unchanged.
    fn warned(self, warnings: crate::DiagnosticReports) -> Self {
        let (mut all, source) = match self {
            Self::Warned {
                warnings: attached,
                source,
            } => {
                let mut all = warnings;
                extend_unique(&mut all, attached);
                (all, *source)
            }
            error => (warnings, error),
        };
        let reported = source.diagnostics().unwrap_or_default();
        all.envelopes
            .retain(|envelope| !reported.contains(envelope));
        if all.envelopes.is_empty() {
            return source;
        }
        Self::Warned {
            warnings: all,
            source: Box::new(source),
        }
    }
}

impl From<PlanningError> for CommandError {
    fn from(value: PlanningError) -> Self {
        Self::Planning(value)
    }
}

impl From<GenerationError> for CommandError {
    fn from(value: GenerationError) -> Self {
        Self::Generation(value)
    }
}

impl From<DescriptorLoweringError> for CommandError {
    fn from(value: DescriptorLoweringError) -> Self {
        Self::DescriptorLowering(value)
    }
}

impl From<LoweringError> for CommandError {
    fn from(value: LoweringError) -> Self {
        Self::Lowering(value)
    }
}

impl From<EmitError> for CommandError {
    fn from(value: EmitError) -> Self {
        Self::Emission(value)
    }
}

impl From<ReferenceExpansionError> for CommandError {
    fn from(value: ReferenceExpansionError) -> Self {
        Self::ReferenceExpansion(value)
    }
}

impl From<DefinitionCompileError> for CommandError {
    fn from(value: DefinitionCompileError) -> Self {
        Self::Native(value)
    }
}

impl From<serde_json::Error> for CommandError {
    fn from(value: serde_json::Error) -> Self {
        Self::Serialization(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PackageSelector;
    use krs_diagnostic::codes;
    use krs_ir::{Sha256Digest, SourceFileId, SourceRange};

    #[test]
    fn emission_stdout_preserves_artifact_names_and_claims_spelling() {
        assert_eq!(
            emission_stdout::<&[u8]>(&[
                (DEFINITION_ARTIFACT, b""),
                (SYMBOLS_ARTIFACT, b""),
                (SOURCES_ARTIFACT, b""),
            ]),
            b"emitted definition.k, symbols.json, sources.json\n"
        );
        let mut artifacts: Vec<(&str, &[u8])> = vec![
            (DESCRIPTOR_ARTIFACT, b""),
            (SEMANTIC_ARTIFACT, b""),
            (DEFINITION_IR_ARTIFACT, b""),
            (DEFINITION_ARTIFACT, b""),
            (SYMBOLS_ARTIFACT, b""),
            (SOURCES_ARTIFACT, b""),
        ];
        assert_eq!(
            emission_stdout(&artifacts),
            b"emitted descriptor-bundle.json, semantic-ir.json, definition-ir.json, definition.k, symbols.json, sources.json\n"
        );
        artifacts.insert(4, (SPEC_ARTIFACT, b""));
        assert_eq!(
            emission_stdout(&artifacts),
            b"emitted descriptor-bundle.json, semantic-ir.json, definition-ir.json, definition.k, spec.k, symbols.json, sources.json\n"
        );
    }

    #[test]
    fn analysis_failures_expose_envelopes_only_with_an_exact_authored_range() {
        let package = PackageId::new("diag", "diag", "0.1.0", "workspace").unwrap();
        let file = SourceFileId::new(
            package,
            "src/lib.rs",
            Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        let range = SourceRange::new(file, 7, 16).unwrap();
        let error = LoweringError::NameCollision {
            namespace: krs_compiler::CollisionNamespace::EmittedSymbol,
            value: "name".to_owned(),
            first: "first".to_owned(),
            second: "second".to_owned(),
            first_origin: Box::new(krs_ir::OriginStack::authored(range.clone())),
            second_origin: krs_ir::OriginStack::authored(range.clone()),
        };
        let message = error.to_string();
        let failure = CommandError::from(error);
        let envelopes = failure.diagnostics().unwrap();
        assert_eq!(envelopes.len(), 1);
        assert_eq!(envelopes[0].code, "krs::analysis::symbol-name-collision");
        assert_eq!(envelopes[0].message, message);
        assert_eq!(envelopes[0].authored_range, Some(range));
        let unlocated = CommandError::Lowering(LoweringError::InvalidSidecar("detail".to_owned()));
        let reports = unlocated.diagnostics().unwrap();
        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].authored_range, None);
        assert_eq!(reports[0].message, "invalid lowered sidecar: detail");
        assert_eq!(unlocated.to_string(), "invalid lowered sidecar: detail");
    }

    #[test]
    fn compiler_fallbacks_render_with_codes_and_preserve_messages() {
        let planning = crate::plan::manifest_directory(Path::new("/")).unwrap_err();
        let cases = [
            (
                CommandError::Facade(
                    FacadeAliases::from_manifest(Path::new("/nonexistent-krs-facade/Cargo.toml"))
                        .unwrap_err(),
                ),
                codes::collect::HOST_IO,
            ),
            (
                CommandError::Planning(planning),
                codes::plan::INVALID_METADATA,
            ),
            (
                CommandError::Generation(GenerationError::UnsafeOutput(PathBuf::from("output"))),
                codes::generate::UNSAFE_OUTPUT,
            ),
            (
                CommandError::Emission(EmitError::InvalidReference("missing symbol".to_owned())),
                codes::emit::INVALID_REFERENCE,
            ),
            (
                CommandError::ReferenceExpansion(ReferenceExpansionError::DuplicateRule(
                    "step".to_owned(),
                )),
                codes::reference::DUPLICATE_RULE,
            ),
            (
                CommandError::Native(DefinitionCompileError::Provenance(
                    krs_k_rust::ProvenanceError::InvalidIdentity("identity".to_owned()),
                )),
                codes::native::INVALID_IDENTITY,
            ),
        ];
        for (error, code) in cases {
            let diagnostics = error.diagnostics().unwrap();
            assert_eq!(diagnostics.len(), 1);
            let envelope = &diagnostics[0];
            assert_eq!(envelope.code, code.as_str());
            assert_eq!(envelope.message, error.to_string());
            assert_eq!(envelope.authored_range, None);
            let rendered = crate::DiagnosticSources::default().render_envelope(envelope, false);
            if code.kind() == codes::CodeKind::Internal {
                let (headline, help) = rendered.split_once('\n').unwrap();
                assert_eq!(
                    headline,
                    format!("error[{code}]: internal error (a KRS bug): {error}")
                );
                assert!(help.contains("please report it"), "{rendered}");
            } else {
                assert_eq!(rendered, format!("error[{code}]: {error}"));
            }
        }
    }

    #[test]
    fn adapter_fallback_resolves_its_definition_key_through_the_source_map() {
        let package = PackageId::new("diag", "diag", "0.1.0", "workspace").unwrap();
        let file = SourceFileId::new(
            package,
            "src/lib.rs",
            Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        let range = SourceRange::new(file, 7, 16).unwrap();
        let key = krs_ir::SourceMapKey::new("definition.item").unwrap();
        let source_map = krs_ir::provenance_table::with_inline_provenance(|| {
            serde_json::from_value(serde_json::json!({
                "schema_version": 4,
                "entries": [{
                    "key": key.as_str(),
                    "node_kind": "module",
                    "depth": 0,
                    "origin": krs_ir::OriginStack::authored(range.clone()),
                }],
            }))
        })
        .unwrap();
        let error = DefinitionCompileError::Adapter(krs_k_rust::AdapterError::MissingReference {
            key,
            kind: "sort",
            target: "Missing".to_owned(),
        });
        let message = error.to_string();
        let routed = native_command_error(&source_map, error);
        let diagnostics = routed.diagnostics().unwrap();
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].code,
            codes::native::ADAPTER_MISSING_REFERENCE.as_str()
        );
        assert_eq!(diagnostics[0].message, message);
        assert_eq!(diagnostics[0].authored_range, Some(range));
    }

    fn unlocated_warning(message: &str) -> DiagnosticEnvelope {
        let mut warning = DiagnosticEnvelope::unlocated(
            DiagnosticStage::Analysis,
            codes::analysis::RAW_K,
            message,
        );
        warning.severity = crate::DiagnosticSeverity::Warning;
        warning
    }

    #[test]
    fn a_warned_failure_reports_only_warnings_the_failure_does_not() {
        let failure = || CommandError::Lowering(LoweringError::InvalidSidecar("detail".to_owned()));
        let reported = failure().diagnostics().unwrap().into_owned();
        // Nothing left to add: the bare failure.
        let bare = failure().warned(crate::DiagnosticReports {
            envelopes: reported.clone(),
        });
        assert!(matches!(bare, CommandError::Lowering(_)));
        assert!(bare.warnings().is_none());
        let bare = failure().warned(crate::DiagnosticReports::default());
        assert!(bare.warnings().is_none());

        let earlier = unlocated_warning("earlier");
        let later = unlocated_warning("later");
        let warned = failure()
            .warned(crate::DiagnosticReports {
                envelopes: vec![later.clone(), reported[0].clone()],
            })
            .warned(crate::DiagnosticReports {
                envelopes: vec![earlier.clone(), later.clone()],
            });
        // The outer stage's warnings first, each once; the failure's own
        // diagnostic is not among them, and the failure is reported as before.
        assert_eq!(
            warned.warnings().unwrap().envelopes,
            vec![earlier.clone(), later]
        );
        assert_eq!(warned.diagnostics().unwrap().into_owned(), reported);
        assert_eq!(warned.to_string(), failure().to_string());
        assert_eq!(warned.exit_code(), 1);

        let usage =
            CommandError::Usage("do not pass FILE".to_owned()).warned(crate::DiagnosticReports {
                envelopes: vec![earlier.clone()],
            });
        assert_eq!(usage.exit_code(), 2);
        // A note attaches to the failure, below the warnings.
        let attributed = usage.attributed("note".to_owned());
        assert_eq!(attributed.warnings().unwrap().envelopes, vec![earlier]);
        assert!(attributed.to_string().ends_with("(note)"));
    }

    /// A batch's status is its first part's of the question not asked, a finding, no answer and
    /// yes, whatever the order of its parts.
    #[test]
    fn a_batch_status_takes_the_first_action_in_order() {
        use exit_status::{NO, UNANSWERED, UNASKED, YES, join};
        let order = [UNASKED, NO, UNANSWERED, YES];
        for (index, &first) in order.iter().enumerate() {
            for &later in &order[index..] {
                assert_eq!(join(first, later), first);
                assert_eq!(join(later, first), first);
            }
        }
        assert_eq!(join(YES, 7), UNASKED);
        assert_eq!([NO, YES, UNANSWERED].into_iter().fold(YES, join), NO);
    }

    /// An executing command's failure is the question not asked, but a run with no one path,
    /// which has no answer; any other command keeps the error's own status.
    #[test]
    fn an_executing_command_fails_by_what_the_caller_does_next() {
        let refusal = CommandError::Exec(krs_exec::ExecError::Case("refused".to_owned()));
        let undecided = CommandError::Exec(krs_exec::ExecError::Undecided("two".to_owned()))
            .attributed("note".to_owned());
        let usage = CommandError::Usage("do not pass FILE".to_owned());
        for kind in [
            CommandKind::Run,
            CommandKind::Search,
            CommandKind::Prove,
            CommandKind::Cases,
            CommandKind::Compare,
            CommandKind::Session,
        ] {
            assert!(kind.executes());
            assert_eq!(kind.failure_status(Some(&refusal)), exit_status::UNASKED);
            assert_eq!(kind.failure_status(Some(&usage)), exit_status::UNASKED);
            assert_eq!(
                kind.failure_status(Some(&undecided)),
                exit_status::UNANSWERED
            );
            assert_eq!(kind.failure_status(None), exit_status::UNASKED);
        }
        for kind in [
            CommandKind::Check,
            CommandKind::Expand,
            CommandKind::EmitK,
            CommandKind::Build,
            CommandKind::Parse,
        ] {
            assert!(!kind.executes());
            assert_eq!(kind.failure_status(Some(&refusal)), 1);
            assert_eq!(kind.failure_status(Some(&undecided)), 1);
            assert_eq!(kind.failure_status(Some(&usage)), 2);
            assert_eq!(kind.failure_status(None), 1);
        }
    }

    #[test]
    fn attributed_refusals_keep_the_refusal_and_add_the_note() {
        let refusal = CommandError::CapabilityUnavailable {
            route: Route::NativeLlvm,
            message: "lacks a feature".to_owned(),
        };
        let unlocated = refusal.diagnostics().unwrap().into_owned();
        let attributed = refusal.attributed("the note".to_owned());
        assert_eq!(attributed.exit_code(), 1);
        let diagnostics = attributed.diagnostics().unwrap();
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].authored_range, None);
        assert_eq!(diagnostics[0].message, unlocated[0].message);
        assert_eq!(diagnostics[0].notes, ["the note"]);
        assert_eq!(
            attributed.to_string(),
            "route `native-llvm` refuses this definition: lacks a feature (the note)"
        );
    }

    #[test]
    fn manifest_path_must_name_cargo_toml() {
        let base = CommandRequest {
            command: Command::Check {
                backend: None,
                partition: false,
                deny_assumed: false,
            },
            manifest_path: PathBuf::from("Cargo.toml"),
            root: FacetSelector {
                package: PackageSelector::Name("language".to_owned()),
                definition: "main".to_owned(),
            },
            dependencies: Vec::new(),
            cfg: Vec::new(),
            registration: RegistrationMode::Inventory,
            no_reuse: false,
            message_format: MessageFormat::Human,
            profile: None,
        };
        assert!(validate_request(&base).is_ok());
        let mut invalid = base;
        invalid.manifest_path = PathBuf::from("Other.toml");
        assert!(matches!(
            validate_request(&invalid),
            Err(CommandError::InvalidRequest(_))
        ));
    }
}
