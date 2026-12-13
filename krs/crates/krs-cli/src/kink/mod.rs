//! `krs kink <verb>`: the corpus loop over a KRS package, with kink as its engine.
//!
//! The front end builds the selected package once, in process, as `krs emit-k` does
//! ([`crate::CollectedDefinition::emit_k`]), keeps `kink/definition.k` equal to that emission
//! (the `emit` submodule), decodes `kink/FLOW.toml` with kink-flow's own decoder, binds its
//! `[spec] krs = { package = .., definition = .. }` declaration to that file, and runs the verb
//! through
//! kink-flow's command layer ([`kink_flow::FlowCommand::parse`], [`kink_flow::dispatch`]) with
//! the options kink-flow's own command line takes. The engine is kink-flow's: admission,
//! resolution, the kill definition and the caches are those of a K corpus over the same file.
//!
//! The front end adds, on the way in, how a case's typed inputs and its expectation are read
//! (the encoding KRS derives from the definition's declared types, the `inputs` and `render`
//! submodules), the K names of the cells the projections compare by Rust path (the `cells`
//! submodule), the exact K labels of the rules `[stop]` names by KRS item or label as
//! `krs run --stop-before` does (the `stop` submodule, over the native compile the `inputs`
//! submodule makes; a name that selects no rewrite rule refuses the corpus at stage `stop`,
//! reason `stop-unresolved`), the stop condition `[stop] when` names with KRS's spellings,
//! resolved as `krs run --stop-when` resolves one and handed to kink as the condition it asks at
//! each arrival (the `condition` submodule; reason `stop-condition-unresolved`), the observation
//! channels `[observe]` names with KRS's spellings, resolved as `krs run --observe` resolves them,
//! their rules mapped to exact K labels and their cells to K names, and handed to kink with the
//! functions of an observer that give their elements (the `observe` submodule; stage `observe`,
//! reasons `observe-unresolved` and `point-unresolved`), the syntax
//! family's authored sorts and the `k::bits!` binders whose values every baseline run records
//! (the `syntax` submodule), the mutations its own checks refuse (`checks`), and the
//! definition's condition flips, which `coverage` runs as its flips family and `fuzz --kill
//! <flip-id>` names (`flips`, each with the guard nodes it changes, which `guards` places); on
//! the way
//! out, the labels each `[stop]` name selects (`stop.krs.items`), the labels and cells each
//! `[observe]` name reads as (`observe.krs`), the compared cells by Rust path
//! (`result.krs`), each compare summary's views not compared at several ends
//! (`summary.krs.several_ends`, which `--output text` adds as a line where there are some), to
//! every rule a document names, the KRS item and the Rust position the
//! sentence was emitted from (`annotate`), the syntax family's productions by Rust path and its
//! templates' field values with their encodings (`syntax`), and next steps spelled as `krs kink`
//! commands (`spelling`).
//!
//! `compare` runs each `[[implementation]]` of the corpus on every case and compares its end with
//! the definition's under each of its views; the front end gives kink-flow the cell vocabulary in
//! which an implementation reads the definition's start and writes its end (the
//! `implementations` submodule: cells by Rust field path, values as documents of the typed
//! encoding, views resolved as an expectation's are).
//!
//! Every verb but `emit` prints one kink-flow document (or, with `--output verdicts`, its
//! deterministic rendering) with one more key, `definition`: the path of `kink/definition.k`
//! and whether the command that made the document found it `unchanged` or `written` it. A
//! stale file is rewritten, since a mutation is re-resolved against the K on every command and
//! refused when the text it replaces changed, so a rewrite can make a mutation stale but never
//! change what it means;
//! under `--locked` the command is refused instead when `definition.k` is missing or stale
//! (stage `definition`, reason `definition-stale`). For KRS-managed corpora that keep generated
//! `definition.k` out of version control, CI emits it on a clean checkout with `krs kink emit
//! --corpus DIR` (which writes `definition.k` and leaves `kink.lock` untouched) before running
//! the `--locked` checks; projects that explicitly track `definition.k` run `krs kink emit
//! --check` instead (running `emit --check` immediately after `emit` cannot detect drift relative
//! to the committed revision).
//!
//! The corpus keeps one record, `<corpus>/kink.lock` (kink-flow `--lock`), one section per
//! command. `run` keeps its `[run]` section, the killer record (one recorded killer per killed
//! mutation, kept while it still kills), when it reads the corpus's own mutation list: the front
//! end gives kink-flow `--lock <corpus>/kink.lock` unless the command names a lock or another list
//! (`--mutations`), since the section describes the corpus with its own list, and one corpus is
//! also run with other lists. A run of the whole list rewrites the section; under `--locked` the
//! run leaves it unwritten, kink-flow's `--locked` compares the section it would write with the
//! file's, and a difference is a finding (exit 1). So on a clean checkout without a tracked
//! `definition.k`, CI runs `krs kink emit --corpus DIR` followed by `krs kink run --corpus DIR
//! --locked` (and projects that track `definition.k` run `krs kink emit --check` before `run
//! --locked`).
//!
//! `coverage` keeps the `[coverage]` section (one recorded killer per distinguished flip, by the
//! same rule), unless the command names a lock. A run with the manifest's own settings rewrites
//! it; `--tier 1` and `--depth` leave it unwritten, and krs's `--locked` adds kink-flow's only to
//! a run with the manifest's own settings. So a CI also runs `krs kink coverage --locked`.
//!
//! `compare` keeps the `[compare]` section (one verdict per implementation, case and view),
//! unless the command names a lock: a run of every implementation rewrites it, `--only` leaves it
//! unwritten, and under krs's `--locked` kink-flow's `--locked` compares it. So a corpus with
//! `[[implementation]]`s also runs `krs kink compare --locked` in CI.
//!
//! `query` and a `fuzz` pattern job ask the patterns the corpus manifest declares (`[[patterns]]`,
//! kink-flow's `pattern::declared_patterns`), else, for a corpus that declares none, the layout's
//! `PATTERNS.toml`; `--patterns` names another list in place of either. Whether the corpus
//! declares patterns is read from the decoded manifest, which the command reads before it parses
//! the verb's options. A `[[patterns]] krs` entry names a KRS patterns package, which the front
//! end composes with the definition and whose `k::patterns!` clauses it emits as kink patterns
//! when kink-flow first asks for them, and only then (the `patterns` submodule): no other verb,
//! and no command that names a list, builds it. Each clause passes the checks a pattern list's
//! `[[pattern]]` passes, and a package that does not build or emit refuses its entry with the
//! reason. The `query` document names such a pattern's bindings by the binders its clause writes
//! (`annotate`).
//!
//! `query` keeps the `[query]` section (each pattern's obligation and its one recorded witness,
//! kept while it still hits) when it reads the corpus's own patterns, unless the command
//! names a lock or another list (`--patterns`): a query of the whole list rewrites it, `--only`
//! and `--verify` leave it unwritten, and under krs's `--locked` kink-flow's `--locked` compares
//! it. So a corpus with patterns also runs `krs kink query --locked` in CI. Each command keeps
//! the others' sections as they are.
//!
//! `prune` reads the corpus's own lists as `run` and `query` do (a family whose list the layout
//! lacks is skipped; `--mutations` and `--patterns` name others), runs the front end's checks of
//! the mutation list and derives the condition flips as `run` and `coverage` do, and reads
//! `kink.lock` (`--lock FILE` names another) for the rows each removal would move and the order
//! its searches ask in; it writes no section, so krs's `--locked` adds no kink-flow `--locked` to
//! it. The front end tells kink-flow whether each list it reads is the corpus's own
//! ([`kink_flow::FlowCommand::set_corpus_lists`]): a list `--mutations` or `--patterns` names is
//! the corpus's own only when it is the layout's file, and a report of another list holds for
//! that list, not for the corpus, which the document and `--output text` say.
//!
//! `report` builds nothing. The stored run document is a file of the corpus's cache, whose place
//! depends on the corpus directory and `--cache` alone, so `report` reads the corpus manifest and
//! prints that document as the run printed it; its `definition` is the run's, since the run
//! stores the document with it. It judges no `definition.k`, so it takes no `--locked`.
//!
//! A flow names the definition it is for (`[spec] krs`'s `package` and `definition`), since every
//! file of its directory (`definition.k`, the mutations, each section of `kink.lock`) is a
//! function of that one definition. A command that selected another package or facet is refused
//! once the package is planned and before anything is built or written, at stage `definition`,
//! reason `another-definition`, naming both ([`other_definition`]); `emit` refuses it in its
//! `refusal`. So a command given `--corpus DIR` needs no `--package` and no `--definition`: the
//! command line takes them from the flow ([`flow_definition`]).
//!
//! A package krs refuses, from its selection (an unknown package or facet, a manifest Cargo
//! cannot read) to its emission, is answered by krs's diagnostics on stderr and the verb's
//! document with its specification refused at stage `krs-build`, reason `krs-refused`; `emit`'s
//! document has the refusal as its `refusal`.
//!
//! A package whose productions name project hooks (`hook = path`) is run with the hook modules
//! its hooks crate builds to, and a verdict about it is about them too: a module computes the
//! values of its namespace's hooks, so the definition judged without them, or with others, would
//! be another semantics than the one `krs run` and `krs prove` run. Every verb that runs the
//! definition (all but `emit` and `report`) builds them once the package is emitted, by the
//! function those commands build them with (`CollectedDefinition::hook_modules`), so the bytes,
//! and the identity `krs prove` reports, are theirs; a module that does not build refuses the
//! command at stage `krs-build`, reason `krs-refused`. The front end gives kink-flow each module
//! as the file the build wrote and the SHA-256 of the bytes it built
//! ([`kink_flow::FlowManifest::with_hook_modules`]; a KRS corpus's manifest cannot name modules
//! itself): admission loads them, after checking that the file still holds those bytes, every
//! side of the flow is compiled and run with them, and every digest and cache key of the flow
//! names each identity, as each section of `kink.lock` does, so `--locked` finds a section
//! computed with another module stale. The front end's own compiles of the definition (the
//! typed inputs' decoder, `[stop] when`, `[observe]`, and the observers an expectation names)
//! carry the same modules.

mod annotate;
mod cells;
mod checks;
mod condition;
mod emit;
mod flips;
mod grammar_edits;
mod guards;
mod implementations;
mod inputs;
mod invariant;
mod observe;
mod patterns;
mod projections;
mod render;
mod spelling;
mod stop;
mod syntax;
mod traces;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use kink_flow::{
    CommandFiles, FlowCommand, FrontEnd, KrsSpec, ManifestError, ManifestFile, MutationList,
    OutputFormat, SpecDecl, SpecSection, Verb,
    cli::FuzzJobRequest,
    flips::{Derived, DerivedList},
};
use krs_ir::measure::Measurement;
use serde_json::{Value, json};

use crate::command::plan_collection;
use crate::{
    Command, CommandError, CommandRequest, DiagnosticReports, DiagnosticSources, EmittedDefinition,
    FacetSelector, KrsCfg, MessageFormat, RegistrationMode,
};

pub use emit::DefinitionStatus;
pub use flips::{DerivedFlip, DerivedFlips, FlipAtom, FlipNotGenerated, FlipSentence, FlipStatus};

/// The corpus directory's name inside the root package, when `--corpus` names none.
pub const CORPUS_DIRECTORY: &str = "kink";
/// The corpus manifest's name inside the corpus directory.
pub const MANIFEST_FILE: &str = "FLOW.toml";
/// The emitted definition's name inside the corpus directory.
pub const DEFINITION_FILE: &str = "definition.k";
/// The corpus record's name inside the corpus directory (kink-flow `run --lock`, `coverage
/// --lock` and `compare --lock`), one section per command.
pub const LOCK_FILE: &str = kink_flow::lock::LOCK_FILE;

/// The exit statuses of kink-flow's command line, which `krs kink` keeps: the four actions of
/// krs's executing commands (`crate::exit_status`). The command answered its question.
pub const EXIT_YES: u8 = kink_flow::cli::EXIT_YES;
/// The answer is a finding (the document says which).
pub const EXIT_NO: u8 = kink_flow::cli::EXIT_NO;
/// The question could not be asked: a usage error, or a refusal the document names (a package
/// krs refuses, a stale `definition.k` under `--locked` or `emit --check`, a refused corpus).
pub const EXIT_UNASKED: u8 = kink_flow::cli::EXIT_UNASKED;
/// No answer (a timeout, an unknown).
pub const EXIT_UNANSWERED: u8 = kink_flow::cli::EXIT_UNANSWERED;

/// One `krs kink` command line.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KinkRequest {
    /// Cargo manifest used for metadata and collector planning (`--manifest-path`).
    pub manifest_path: PathBuf,
    /// The selected root definition facet (`--package`, `--package-id`, `--definition`).
    pub root: FacetSelector,
    /// Composed dependency facets (`--dependency`).
    pub dependencies: Vec<FacetSelector>,
    /// KRS-owned rustc cfg values (`--cfg`).
    pub cfg: Vec<KrsCfg>,
    /// Descriptor registration mechanism of the generated collector.
    pub registration: RegistrationMode,
    /// `--profile`.
    pub profile: Option<krs_ir::RawKProfile>,
    /// Presentation of krs's diagnostics (`--message-format`).
    pub message_format: MessageFormat,
    /// `--corpus DIR`: the corpus directory; default `<root package directory>/kink`.
    pub corpus: Option<PathBuf>,
    /// `--locked`: refuse a missing or stale `kink/definition.k` instead of rewriting it, and
    /// under `run`, `coverage`, `compare`, and `query` with a lock leave `kink.lock` unwritten,
    /// a run that would change the command's section being a finding.
    pub locked: bool,
    /// `--no-reuse`: bypass `DefinitionCache` (`krs-definition.bin`) and re-run the collector and
    /// compiler even on unchanged Rust sources.
    pub no_reuse: bool,
    /// The verb and its own options.
    pub verb: KinkVerb,
}

/// What `krs kink` does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KinkVerb {
    /// `emit [--check]`: write `kink/definition.k`, or, with `check`, write nothing and fail
    /// when it differs from the emission.
    Emit {
        /// `--check`.
        check: bool,
    },
    /// A kink-flow verb with its options, which kink-flow's parser reads.
    Flow {
        /// The verb.
        verb: Verb,
        /// Every option after the verb that is not one of krs's own.
        options: Vec<String>,
    },
    /// `gc`: prune superseded entries from `.kink-flow/`, preserving the union of active keys
    /// across the primary corpus and any additional `--corpus DIR` directories.
    Gc {
        /// Additional corpus directories given via repeatable `--corpus DIR` after the first.
        extra_corpora: Vec<PathBuf>,
        /// Every option after the verb that is not one of krs's own.
        options: Vec<String>,
    },
}

/// The result of a `krs kink` command: what it prints and how it exits.
#[derive(Debug)]
pub struct KinkOutcome {
    /// The bytes to write to stdout: the document, or its verdicts rendering.
    pub stdout: Vec<u8>,
    /// Lines for stderr after krs's diagnostics: a usage message, a refusal's text under
    /// `--output verdicts`, a panic of the command's thread.
    pub notes: Vec<String>,
    /// The exit status: [`EXIT_YES`], [`EXIT_NO`], [`EXIT_UNASKED`] or [`EXIT_UNANSWERED`].
    pub status: u8,
    /// The command line is not one `krs kink` reads: `status` is [`EXIT_UNASKED`] and the
    /// caller prints the usage after the notes.
    pub usage: bool,
    /// krs's warnings about the definition, reported as other krs commands report them.
    pub warnings: DiagnosticReports,
    /// krs's refusal of the package (planning, collection, lowering or emission), whose
    /// diagnostics the caller renders against `sources`.
    pub error: Option<CommandError>,
    /// The selected packages' source roots, for rendering diagnostics.
    pub sources: DiagnosticSources,
}

impl KinkOutcome {
    fn new(sources: DiagnosticSources) -> Self {
        Self {
            stdout: Vec::new(),
            notes: Vec::new(),
            status: EXIT_YES,
            usage: false,
            warnings: DiagnosticReports::default(),
            error: None,
            sources,
        }
    }

    /// A usage error: `message` on stderr with the `krs kink:` prefix every usage error of the
    /// front end carries, whether its parser or kink-flow's found it, then the usage.
    fn usage(mut self, message: &str) -> Self {
        self.notes.push(format!("krs kink: {message}"));
        self.status = EXIT_UNASKED;
        self.usage = true;
        self
    }

    fn json(mut self, document: &Value, status: u8) -> Self {
        self.stdout = format!("{}\n", kink_flow::report::render(document)).into_bytes();
        self.status = status;
        self
    }

    fn json_owned(mut self, document: Value, status: u8) -> Self {
        self.stdout = format!("{}\n", kink_flow::report::render_owned(document)).into_bytes();
        self.status = status;
        self
    }
}

/// Run one `krs kink` command, recording its stages' timings in `measurement`.
#[must_use]
pub fn execute_kink(request: &KinkRequest, measurement: &mut Measurement) -> KinkOutcome {
    let mut sources = DiagnosticSources::default();
    let selection = selection_request(request);
    let planned = match plan_collection(&selection, None, measurement, &mut sources) {
        Ok(planned) => planned,
        Err(error) => return selection_refused(request, error, KinkOutcome::new(sources)),
    };
    let outcome = KinkOutcome::new(sources);
    let root = planned.root_directory();
    let corpus = match (&request.corpus, &root) {
        (Some(corpus), _) => corpus.clone(),
        (None, Some(root)) => root.join(CORPUS_DIRECTORY),
        (None, None) => {
            return outcome.usage("the root package has no directory; give --corpus DIR");
        }
    };
    let selected = Selected::of(&planned, request);
    match &request.verb {
        KinkVerb::Emit { check } => emit_command(
            planned,
            EmitTarget {
                corpus: &corpus,
                root: root.as_deref(),
                selected: &selected,
            },
            *check,
            &spelling::KrsSpelling::new(request),
            outcome,
            measurement,
        ),
        KinkVerb::Flow {
            verb: Verb::Gc,
            options,
        } => gc_command(
            request,
            planned,
            CorpusPaths {
                corpus: &corpus,
                root: root.as_deref(),
                selected: &selected,
            },
            &[],
            options,
            outcome,
            measurement,
        ),
        KinkVerb::Gc {
            extra_corpora,
            options,
        } => gc_command(
            request,
            planned,
            CorpusPaths {
                corpus: &corpus,
                root: root.as_deref(),
                selected: &selected,
            },
            extra_corpora,
            options,
            outcome,
            measurement,
        ),
        KinkVerb::Flow { verb, options } => {
            let paths = CorpusPaths {
                corpus: &corpus,
                root: root.as_deref(),
                selected: &selected,
            };
            flow_command(
                request,
                planned,
                paths,
                *verb,
                options,
                outcome,
                measurement,
            )
        }
    }
}

/// The condition flips of the definition `request` selects ([`DerivedFlips`]), each spelled as a
/// K patch of the corpus's `definition.k` and judged by the front end's checks through the
/// corpus's judge cache, as `run` judges a list's mutation; `request.verb` plays no part. The
/// corpus manifest is read and `definition.k` kept fresh as every verb does (under
/// `request.locked`, a stale file refuses). `target_directory` is Cargo's target directory for the
/// package and its collector, in place of the environment's.
///
/// # Errors
///
/// The outcome of a command refused before any flip is judged, whose `notes` say why: a package
/// krs refuses, a corpus that is not this package's, a stale or unwritable `definition.k`, a
/// specification kink-flow cannot load.
pub fn condition_flips(
    request: &KinkRequest,
    target_directory: Option<&Path>,
    measurement: &mut Measurement,
) -> Result<DerivedFlips, Box<KinkOutcome>> {
    condition_flips_reading(request, target_directory, measurement, None)
}

/// [`condition_flips`], the judge reading every authored source from the directory `authored`,
/// when given, in place of its package's root: a way to judge against a source that is not the
/// revision the build read, as when a file is edited while a command runs.
///
/// # Errors
///
/// As [`condition_flips`].
#[doc(hidden)]
#[expect(
    clippy::too_many_lines,
    reason = "linear setup pipeline for standalone condition-flip reading"
)]
pub fn condition_flips_reading(
    request: &KinkRequest,
    target_directory: Option<&Path>,
    measurement: &mut Measurement,
    authored: Option<&Path>,
) -> Result<DerivedFlips, Box<KinkOutcome>> {
    let mut sources = DiagnosticSources::default();
    let selection = selection_request(request);
    let planned = match plan_collection(&selection, target_directory, measurement, &mut sources) {
        Ok(planned) => planned,
        Err(error) => {
            let mut outcome = KinkOutcome::new(sources);
            outcome
                .notes
                .push(format!("krs kink: {}", krs_refused_detail(&error)));
            outcome.error = Some(error);
            outcome.status = EXIT_UNASKED;
            return Err(Box::new(outcome));
        }
    };
    let mut outcome = KinkOutcome::new(sources);
    let refuse = |mut outcome: KinkOutcome, detail: String| {
        outcome.notes.push(format!("krs kink: {detail}"));
        outcome.status = EXIT_UNASKED;
        Box::new(outcome)
    };
    let root = planned.root_directory();
    let Some(corpus) = request
        .corpus
        .clone()
        .or_else(|| root.as_ref().map(|root| root.join(CORPUS_DIRECTORY)))
    else {
        return Err(refuse(
            outcome,
            "the root package has no directory; give --corpus DIR".to_owned(),
        ));
    };
    let selected = Selected::of(&planned, request);
    let declared = match corpus_manifest(&corpus.join(MANIFEST_FILE), &selected) {
        Ok(declared) => declared,
        Err(error) => return Err(refuse(outcome, error.to_string())),
    };
    // The flips are judged by the front end's checks, which read the lowering and run nothing:
    // no hook module is built.
    let (emitted, kept) = match build(
        &planned,
        &mut outcome,
        measurement,
        crate::command::RetainMode::Always,
        false,
    ) {
        Ok((emitted, Some(kept), _, _)) => (emitted, kept),
        Ok((_, None, _, _)) => unreachable!("a retained build keeps its lowering"),
        Err(error) => {
            let detail = krs_refused_detail(&error);
            outcome.error = Some(error);
            return Err(refuse(outcome, detail));
        }
    };
    let definition_path = corpus.join(DEFINITION_FILE);
    let shown = emit::shown_path(&definition_path, root.as_deref());
    match emit::freshen(&definition_path, &emitted.definition, !request.locked) {
        Ok(emit::FreshenOutcome::Stale(kind)) => {
            let spelling = spelling::KrsSpelling::new(request);
            return Err(refuse(
                outcome,
                stale_detail(&shown, kind, "--locked", &spelling),
            ));
        }
        Ok(_) => {}
        Err(error) => return Err(refuse(outcome, error.detail(&shown))),
    }
    // The flips skip a family with a claim helper, which they ask of the manifest as every
    // coverage family does.
    let dependency_packages =
        active_dependency_packages(&planned.dependency_package_names(), &emitted, &selected.package);
    let manifest = match declared.bind(Some(bound_spec(&emitted))) {
        Ok(manifest) => {
            let delegated = match validated_delegated_packages(
                &manifest,
                &selected.package,
                &dependency_packages,
            ) {
                Ok(delegated) => delegated,
                Err(error) => return Err(refuse(outcome, error.to_string())),
            };
            manifest
                .with_claim_helpers(claim_helpers(&emitted))
                .with_delegated_rules(delegated_rules(&emitted, &delegated))
        }
        Err(error) => return Err(refuse(outcome, error.to_string())),
    };
    let loaded =
        match kink_corpus::resolver::load_source(&kink_flow::admit::corpus_source(&manifest)) {
            Ok(loaded) => loaded,
            Err(error) => {
                return Err(refuse(
                    outcome,
                    format!("kink cannot load {shown}: {error}"),
                ));
            }
        };
    let sources = authored.map_or_else(
        || outcome.sources.clone(),
        |root| outcome.sources.rooted_at(root),
    );
    let baseline = checks::Baseline {
        emitted: &emitted,
        retained: &kept.retained,
        lowered: &kept.lowered,
        sources: &sources,
    };
    let derived = kink_flow::on_stack(|| {
        let checks = judged_checks(&baseline, &manifest, None);
        flips::derive(&baseline, &checks, &manifest, &loaded)
    });
    derived.ok_or_else(|| refuse(outcome, "the flip thread panicked".to_owned()))
}

/// The detail of a document refused at stage `krs-build`.
fn krs_refused_detail(error: &CommandError) -> String {
    format!(
        "krs refuses the package, so no K is emitted for the corpus (stderr has krs's \
         diagnostics): {error}"
    )
}

/// The answer to a package krs refused while selecting it, before its directory, and so the
/// corpus's, is known: krs's diagnostics, and the verb's document refused at stage `krs-build`.
/// The verb's options are parsed against the corpus the command names, else `kink/` beside
/// `--manifest-path`, which is the package's when the manifest is the package's own; when its
/// layout files are not there, the document is the verb's refused one under kink-flow's default
/// options (`--output json`, a first-kill run).
fn selection_refused(
    request: &KinkRequest,
    error: CommandError,
    mut outcome: KinkOutcome,
) -> KinkOutcome {
    let detail = krs_refused_detail(&error);
    let corpus = request.corpus.clone().unwrap_or_else(|| {
        request
            .manifest_path
            .parent()
            .unwrap_or_else(|| Path::new(""))
            .join(CORPUS_DIRECTORY)
    });
    outcome.error = Some(error);
    match &request.verb {
        KinkVerb::Emit { check } => {
            let shown = request.corpus.as_ref().map_or_else(
                || format!("{CORPUS_DIRECTORY}/{DEFINITION_FILE}"),
                |corpus| emit::shown_path(&corpus.join(DEFINITION_FILE), None),
            );
            let document = emit::emit_document(&shown, None, *check, Some(&detail));
            outcome.json(&document, EXIT_UNASKED)
        }
        KinkVerb::Gc { options, .. } => {
            if let Ok(command) =
                FlowCommand::parse(Verb::Gc.as_str(), CommandFiles::default(), options)
            {
                let document = refused(&command, "krs-build", "krs-refused", &detail);
                finish(outcome, document, EXIT_UNASKED, command.output())
            } else {
                let document = refused_document(
                    Verb::Gc.manifest_refused(&ManifestError::new("", &detail)),
                    "krs-build",
                    "krs-refused",
                    &detail,
                );
                outcome.json(&document, EXIT_UNASKED)
            }
        }
        KinkVerb::Flow { verb, options } => {
            // The command asks no pattern, so no layout pattern list is given to be read.
            if let Ok(command) = flow_arguments(&corpus, *verb, options, request.locked, true)
                .and_then(|(files, options)| FlowCommand::parse(verb.as_str(), files, &options))
            {
                let document = refused(&command, "krs-build", "krs-refused", &detail);
                finish(outcome, document, EXIT_UNASKED, command.output())
            } else {
                let document = refused_document(
                    verb.manifest_refused(&ManifestError::new("", &detail)),
                    "krs-build",
                    "krs-refused",
                    &detail,
                );
                outcome.json(&document, EXIT_UNASKED)
            }
        }
    }
}

/// Where a command's corpus is: its directory, and the root package's directory documents show
/// paths relative to; and the definition the command selected, which the corpus must be for.
#[derive(Clone, Copy)]
struct CorpusPaths<'a> {
    corpus: &'a Path,
    root: Option<&'a Path>,
    selected: &'a Selected,
}

/// The definition a command selected: the planned root package's name (whichever of `--package`
/// and `--package-id` named it) and its facet.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Selected {
    package: String,
    definition: String,
}

impl Selected {
    fn of(planned: &crate::command::PlannedCollection, request: &KinkRequest) -> Self {
        Self {
            // A plan has its root facet; the selector's own spelling stands in for a plan
            // without one, which no flow's package equals unless it is that name.
            package: planned
                .root_package_name()
                .unwrap_or_else(|| match &request.root.package {
                    crate::PackageSelector::Name(name) | crate::PackageSelector::Id(name) => {
                        name.clone()
                    }
                }),
            definition: request.root.definition.clone(),
        }
    }

    /// `PACKAGE:FACET`, as a flow's [`KrsSpec::name`].
    fn name(&self) -> String {
        format!("{}:{}", self.package, self.definition)
    }
}

/// Why a command does not run on the corpus manifest it names.
#[derive(Debug)]
enum CorpusRefusal {
    /// The manifest does not decode, or is not a KRS flow.
    Manifest(ManifestError),
    /// The flow is for another definition than the command selected ([`other_definition`]); the
    /// detail.
    OtherDefinition(String),
}

impl std::fmt::Display for CorpusRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Manifest(error) => error.fmt(formatter),
            Self::OtherDefinition(detail) => formatter.write_str(detail),
        }
    }
}

/// The reason of a document refused at stage `definition` because the flow is for another
/// definition than the command selected.
const ANOTHER_DEFINITION: &str = "another-definition";

/// Why the flow `declared` (the manifest at `path`) is not `selected`'s, when it is another
/// definition's: the refusal's detail, naming both. Every file of a flow's directory is a
/// function of the one definition the flow names (`definition.k` is its emitted K, a mutation a
/// patch of that K, each section of `kink.lock` its verdicts), so a command on another
/// definition would replace them with files that are not that definition's.
fn other_definition(declared: &KrsSpec, selected: &Selected, path: &Path) -> Option<String> {
    let (flow, command) = (declared.name(), selected.name());
    (flow != command).then(|| {
        format!(
            "{} is the flow of the definition `{flow}` (package `{}`, facet `{}`), and this \
             command selected `{command}` (package `{}`, facet `{}`): {DEFINITION_FILE}, the \
             mutations and every section of {LOCK_FILE} beside it are that definition's, so \
             this command would replace them with another's; run it with `--package {} \
             --definition {}`, or without them (`--corpus` names the flow), or give --corpus \
             the flow of `{command}`",
            path.display(),
            declared.package,
            declared.definition,
            selected.package,
            selected.definition,
            declared.package,
            declared.definition,
        )
    })
}

/// The package and the facet the flow in the corpus directory `corpus` names (`[spec] krs` of
/// its `FLOW.toml`), which a command line that gives `--corpus` without `--package` or
/// `--definition` selects.
///
/// # Errors
///
/// Why the directory names none: it has no `FLOW.toml`, the manifest does not decode, or it is a
/// K flow.
pub fn flow_definition(corpus: &Path) -> Result<(String, String), String> {
    let path = corpus.join(MANIFEST_FILE);
    if !path.is_file() {
        return Err(format!("{} is not a file", path.display()));
    }
    match ManifestFile::read(&path).map(|file| file.spec) {
        Ok(SpecDecl::Krs(declared)) => Ok((declared.package, declared.definition)),
        Ok(SpecDecl::K(_)) => Err(format!(
            "{} is a K flow, which names no KRS package",
            path.display()
        )),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}

/// `krs kink gc`: prune `.kink-flow/` against the union of active keys across the primary corpus
/// and any additional `--corpus DIR` directories, including active `krs-judge` identities.
#[expect(
    clippy::too_many_lines,
    reason = "Coordinates multi-corpus planning, emission, binding, and kink-flow gc dispatch."
)]
fn gc_command(
    request: &KinkRequest,
    planned: crate::command::PlannedCollection,
    paths: CorpusPaths<'_>,
    extra_corpora: &[PathBuf],
    options: &[String],
    mut outcome: KinkOutcome,
    measurement: &mut Measurement,
) -> KinkOutcome {
    let command = match FlowCommand::parse(Verb::Gc.as_str(), CommandFiles::default(), options) {
        Ok(command) => command,
        Err(message) => return outcome.usage(&message),
    };
    let output = command.output();
    let FlowCommand::Gc {
        options: gc_options,
        ..
    } = &command
    else {
        unreachable!("Verb::Gc always parses to FlowCommand::Gc");
    };

    let spelling = spelling::KrsSpelling::new(request);
    let mut seen_corpora = Vec::new();
    let mut push_unique = |dir: &Path| {
        let canonical = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        if seen_corpora.contains(&canonical) {
            return false;
        }
        seen_corpora.push(canonical);
        true
    };
    let _ = push_unique(paths.corpus);

    let mut targets: Vec<(
        crate::command::PlannedCollection,
        PathBuf,
        Option<PathBuf>,
        Selected,
        CommandRequest,
        ManifestFile,
    )> = Vec::with_capacity(1 + extra_corpora.len());

    let primary_declared = match corpus_manifest(&paths.corpus.join(MANIFEST_FILE), paths.selected)
    {
        Ok(declared) => declared,
        Err(CorpusRefusal::Manifest(error)) => {
            let document = command.manifest_refused(&error);
            return finish(outcome, document, EXIT_UNASKED, output);
        }
        Err(CorpusRefusal::OtherDefinition(detail)) => {
            let document = refused(&command, "definition", ANOTHER_DEFINITION, &detail);
            return finish(outcome, document, EXIT_UNASKED, output);
        }
    };
    targets.push((
        planned,
        paths.corpus.to_path_buf(),
        paths.root.map(Path::to_path_buf),
        paths.selected.clone(),
        selection_request(request),
        primary_declared,
    ));

    for extra in extra_corpora {
        if !push_unique(extra) {
            continue;
        }
        let (package, definition) = match flow_definition(extra) {
            Ok(pair) => pair,
            Err(detail) => {
                let document = command.manifest_refused(&ManifestError::new("", &detail));
                return finish(outcome, document, EXIT_UNASKED, output);
            }
        };
        let extra_selection = CommandRequest {
            root: FacetSelector {
                package: crate::PackageSelector::Name(package.clone()),
                definition: definition.clone(),
            },
            ..selection_request(request)
        };
        let extra_planned =
            match plan_collection(&extra_selection, None, measurement, &mut outcome.sources) {
                Ok(planned) => planned,
                Err(error) => {
                    let document = refused(
                        &command,
                        "krs-build",
                        "krs-refused",
                        &krs_refused_detail(&error),
                    );
                    outcome.error = Some(error);
                    return finish(outcome, document, EXIT_UNASKED, output);
                }
            };
        let extra_root = extra_planned.root_directory();
        let extra_selected = Selected {
            package: extra_planned.root_package_name().unwrap_or(package),
            definition,
        };
        let extra_declared = match corpus_manifest(&extra.join(MANIFEST_FILE), &extra_selected) {
            Ok(declared) => declared,
            Err(CorpusRefusal::Manifest(error)) => {
                let document = command.manifest_refused(&error);
                return finish(outcome, document, EXIT_UNASKED, output);
            }
            Err(CorpusRefusal::OtherDefinition(detail)) => {
                let document = refused(&command, "definition", ANOTHER_DEFINITION, &detail);
                return finish(outcome, document, EXIT_UNASKED, output);
            }
        };
        targets.push((
            extra_planned,
            extra.clone(),
            extra_root,
            extra_selected,
            extra_selection,
            extra_declared,
        ));
    }

    if gc_options.cache.is_none() && targets.len() > 1 {
        return outcome.usage(
            "multiple --corpus directories have different default cache directories: pass --cache \
             DIR to clean a shared cache, or run `krs kink gc` separately for each corpus",
        );
    }

    if gc_options.all && !request.locked {
        let cache = gc_options
            .cache
            .clone()
            .unwrap_or_else(|| paths.corpus.join(kink_flow::results::CACHE_DIRECTORY));
        let (document, status) = measurement.timings.span("kink.gc", |_| {
            kink_flow::gc::gc_manifests(&[], &cache, gc_options, None)
        });
        return finish(outcome, document, status, output);
    }

    let mut manifests = Vec::with_capacity(targets.len());
    let mut judge_identities = BTreeSet::new();
    let mut all_identities_known = true;

    for (
        target_planned,
        target_corpus,
        target_root,
        target_selected,
        target_selection,
        declared,
    ) in targets
    {
        let target_root_package = target_selected.package.clone();
        let planned_dependencies = target_planned.dependency_package_names();
        let (emitted, _, hook_modules, _) = match build(
            &target_planned,
            &mut outcome,
            measurement,
            crate::command::RetainMode::Never,
            true,
        ) {
            Ok(built) => built,
            Err(error) => {
                let document = refused(
                    &command,
                    "krs-build",
                    "krs-refused",
                    &krs_refused_detail(&error),
                );
                outcome.error = Some(error);
                return finish(outcome, document, EXIT_UNASKED, output);
            }
        };
        let definition_path = target_corpus.join(DEFINITION_FILE);
        let freshened = measurement.timings.span("kink.definition", |_| {
            emit::freshen(
                &definition_path,
                &emitted.definition,
                !request.locked && !gc_options.dry_run,
            )
        });
        let shown = emit::shown_path(&definition_path, target_root.as_deref());
        let freshened = match freshened {
            Ok(freshened) => freshened,
            Err(error) => {
                let document = refused(
                    &command,
                    "definition",
                    error.reason(),
                    &error.detail(&shown),
                );
                return finish(outcome, document, EXIT_UNASKED, output);
            }
        };
        let status = freshened.status();
        if let emit::FreshenOutcome::Stale(kind) = freshened {
            let flag = if request.locked {
                "--locked"
            } else {
                "--dry-run"
            };
            let mut document = refused(
                &command,
                "definition",
                "definition-stale",
                &stale_detail(&shown, kind, flag, &spelling),
            );
            document["definition"] =
                emit::definition_value(&shown, status, &target_selected.name());
            return finish(outcome, document, EXIT_UNASKED, output);
        }
        if let Some(identity) = checks::JudgeCache::active_identity(&emitted) {
            judge_identities.insert(identity);
        } else {
            all_identities_known = false;
        }
        let sources = outcome.sources.clone();
        let (_, syntax) = front_syntax(&emitted, &sources);
        let observers = render::Observers::new(target_selection.clone(), sources.clone());
        let packages = Arc::new(patterns::KrsPackages::new(
            &declared.patterns,
            target_selection,
            sources.clone(),
        ));
        let dependency_packages =
            active_dependency_packages(&planned_dependencies, &emitted, &target_root_package);
        let (manifest, _, _) = match bound_manifest(
            &command,
            declared,
            Bound {
                emitted: &emitted,
                root_package: &target_root_package,
                dependency_packages: &dependency_packages,
                hook_modules,
                observers,
                syntax: &syntax,
                packages: &packages,
                sources: &sources,
            },
        ) {
            Ok(bound) => bound,
            Err(document) => return finish(outcome, document, EXIT_UNASKED, output),
        };
        manifests.push(manifest);
    }

    let cache = gc_options
        .cache
        .clone()
        .unwrap_or_else(|| kink_flow::results::cache_directory(&manifests[0], None));
    let refs: Vec<&kink_flow::FlowManifest> = manifests.iter().collect();
    let judge_ids = all_identities_known.then_some(judge_identities);
    let dispatched = measurement.timings.span("kink.gc", |_| {
        kink_flow::on_stack(|| kink_flow::gc::gc_manifests(&refs, &cache, gc_options, judge_ids))
    });
    let Some((document, status_code)) = dispatched else {
        return flow_refused(outcome, "the gc thread panicked");
    };
    finish(outcome, document, status_code, output)
}

/// A kink-flow verb: parse its options, read the corpus manifest, build the package, keep
/// `definition.k` fresh, and run the verb.
#[expect(
    clippy::too_many_lines,
    reason = "One verb's path from its options to its run, each step a guard the next relies on."
)]
fn flow_command(
    request: &KinkRequest,
    planned: crate::command::PlannedCollection,
    paths: CorpusPaths<'_>,
    verb: Verb,
    options: &[String],
    mut outcome: KinkOutcome,
    measurement: &mut Measurement,
) -> KinkOutcome {
    let corpus = paths.corpus;
    let spelling =
        spelling::KrsSpelling::new(request).with_own_mutations(layout_mutations(corpus, Verb::Run));
    let (command, declared) = match parsed_command(request, paths, verb, options) {
        Ok(parsed) => parsed,
        Err(message) => return outcome.usage(&message),
    };
    let output = command.output();
    let declared = match declared {
        Ok(declared) => declared,
        Err(CorpusRefusal::Manifest(error)) => {
            let document = command.manifest_refused(&error);
            return finish(outcome, document, EXIT_UNASKED, output);
        }
        // Another definition's flow: nothing is built, and no file of the corpus is written.
        Err(CorpusRefusal::OtherDefinition(detail)) => {
            let document = refused(&command, "definition", ANOTHER_DEFINITION, &detail);
            return finish(outcome, document, EXIT_UNASKED, output);
        }
    };
    let name = paths.selected.name();
    let root_package = paths.selected.package.clone();
    let planned_dependencies = planned.dependency_package_names();
    // `report` prints the stored run document, which needs nothing the build makes: no package is
    // built, and nothing is lowered or emitted.
    if let FlowCommand::Report { options, .. } = &command {
        let (document, ok) = measurement.timings.span("kink.report", |_| {
            kink_flow::report::stored_report(&declared.directory, options, &spelling)
        });
        let status = if ok {
            kink_flow::cli::run_status(&document)
        } else {
            EXIT_UNASKED
        };
        return finish(outcome, document, status, output);
    }
    let retain_mode = if derives_flips(&command)
        || matches!(&command, FlowCommand::Admit(options) if options.mutations.is_some())
    {
        crate::command::RetainMode::Always
    } else if needs_lowering_for_mutations(&command) {
        crate::command::RetainMode::OnMiss
    } else {
        crate::command::RetainMode::Never
    };
    tell_progress(&command, "run: building the package and emitting its K");
    // Every verb that reaches here runs the definition, so it runs it with the package's hook
    // modules, built as `krs run` builds them. Verbs that only need `KeptLowering` on a
    // `JudgeCache` miss (`run`, `check --mutations`, `fuzz --kill`) hit `DefinitionCache` up front
    // and lazily retain the lowering only if a mutation misses the judge cache (or retain in one
    // pass if `DefinitionCache` itself missed).
    let (emitted, kept, hook_modules, lazy_collector) =
        match build(&planned, &mut outcome, measurement, retain_mode, true) {
            Ok(built) => built,
            Err(error) => {
                let document = refused(
                    &command,
                    "krs-build",
                    "krs-refused",
                    &krs_refused_detail(&error),
                );
                outcome.error = Some(error);
                return finish(outcome, document, EXIT_UNASKED, output);
            }
        };
    let lowering = match (kept, lazy_collector) {
        (Some(kept), _) => LoweringSource::Ready(kept),
        (None, Some(collector)) => LoweringSource::Lazy { planned, collector },
        (None, None) => LoweringSource::None,
    };
    let definition_path = corpus.join(DEFINITION_FILE);
    let freshened = measurement.timings.span("kink.definition", |_| {
        emit::freshen(&definition_path, &emitted.definition, !request.locked)
    });
    let shown = emit::shown_path(&definition_path, paths.root);
    let freshened = match freshened {
        Ok(freshened) => freshened,
        Err(error) => {
            let document = refused(
                &command,
                "definition",
                error.reason(),
                &error.detail(&shown),
            );
            return finish(outcome, document, EXIT_UNASKED, output);
        }
    };
    let status = freshened.status();
    if let emit::FreshenOutcome::Stale(kind) = freshened {
        let mut document = refused(
            &command,
            "definition",
            "definition-stale",
            &stale_detail(&shown, kind, "--locked", &spelling),
        );
        document["definition"] = emit::definition_value(&shown, status, &name);
        return finish(outcome, document, EXIT_UNASKED, output);
    }
    let definition = emit::definition_value(&shown, status, &name);
    let observers = render::Observers::new(selection_request(request), outcome.sources.clone());
    let packages = Arc::new(patterns::KrsPackages::new(
        &declared.patterns,
        selection_request(request),
        outcome.sources.clone(),
    ));
    // The lock's path as kink-flow reads it, and as documents show it: relative to the root
    // package, as `definition.path` is.
    let lock = corpus.join(LOCK_FILE);
    let lock = (
        lock.display().to_string(),
        emit::shown_path(&lock, paths.root),
    );
    let layout_patterns = layout_files(corpus, Verb::Run, !declared.patterns.is_empty()).patterns;
    let dependency_packages =
        active_dependency_packages(&planned_dependencies, &emitted, &root_package);
    run_flow(
        command,
        declared,
        Built {
            emitted: &emitted,
            root_package: &root_package,
            dependency_packages: &dependency_packages,
            lowering,
            hook_modules,
            observers,
            packages,
            lock,
            layout_patterns,
        },
        &spelling,
        definition,
        outcome,
        measurement,
    )
}

/// The verb's options parsed as kink-flow parses them, with the corpus manifest decoded
/// beside them (or why it does not decode); the error is the usage message.
///
/// The corpus manifest is read before the package is built, so a corpus that cannot run is
/// refused without a build, and before the options are parsed, since whether the layout's
/// pattern list is the command's depends on whether the manifest declares patterns
/// ([`layout_files`]). A manifest that does not decode is refused once the options parse; its
/// layout gives no pattern list, which would only be read to be refused first.
fn parsed_command(
    request: &KinkRequest,
    paths: CorpusPaths<'_>,
    verb: Verb,
    options: &[String],
) -> Result<(FlowCommand, Result<ManifestFile, CorpusRefusal>), String> {
    let corpus = paths.corpus;
    let declared = corpus_manifest(&corpus.join(MANIFEST_FILE), paths.selected);
    let declares_patterns = declared
        .as_ref()
        .map_or(true, |declared| !declared.patterns.is_empty());
    let mut command = flow_arguments(corpus, verb, options, request.locked, declares_patterns)
        .and_then(|(files, options)| FlowCommand::parse(verb.as_str(), files, &options))?;
    if verb == Verb::Prune {
        command.set_corpus_lists(corpus_lists(corpus, options, declares_patterns));
    }
    Ok((command, declared))
}

/// Whether each list `krs kink prune` reads with `options` is the corpus's own: the layout's
/// (its mutation list, and its `PATTERNS.toml` or the patterns its manifest declares), also
/// where `--mutations` or `--patterns` names that same file, and also where the layout has none
/// and none is named.
fn corpus_lists(
    corpus: &Path,
    options: &[String],
    declares_patterns: bool,
) -> kink_flow::prune::CorpusLists {
    let layout = layout_files(corpus, Verb::Prune, declares_patterns);
    let files = command_files(corpus, Verb::Prune, options, declares_patterns)
        .map_or_else(|_| layout.clone(), |(files, _)| files);
    let same = |given: &Option<PathBuf>, own: &Option<PathBuf>| match (given, own) {
        (None, None) => true,
        (Some(given), Some(own)) => {
            given == own
                || given
                    .canonicalize()
                    .is_ok_and(|given| own.canonicalize().ok() == Some(given))
        }
        _ => false,
    };
    kink_flow::prune::CorpusLists {
        mutations: same(&files.mutations, &layout.mutations),
        patterns: same(&files.patterns, &layout.patterns),
    }
}

/// Whether the command needs the lowering to check a mutation list or discover condition flips.
fn needs_lowering_for_mutations(command: &FlowCommand) -> bool {
    match command {
        FlowCommand::Check(options) => options.mutations.is_some(),
        command => checks::run_list(command).is_some() || derives_flips(command),
    }
}

/// Whether `command` reads the definition's condition flips: `coverage`, whose flips family they
/// are (under `--tier 1` it shows how many there are), `prune`, which runs coverage's flips family
/// as one of its obligation families, and a `fuzz` kill job of an id no list holds, which names a
/// flip.
fn derives_flips(command: &FlowCommand) -> bool {
    match command {
        FlowCommand::Coverage { .. } | FlowCommand::Prune { .. } => true,
        FlowCommand::Fuzz { request, .. } => {
            matches!(request.job, FuzzJobRequest::Derived { .. })
        }
        _ => false,
    }
}

struct FlipSource {
    loaded: kink_corpus::LoadedSource,
    plan: flips::FlipPlan,
}

/// Discover the obligations before a command can ask KINK to scope or run them.
fn flip_source(
    command: &FlowCommand,
    baseline: Option<&checks::Baseline<'_>>,
    manifest: &kink_flow::FlowManifest,
    measurement: &mut Measurement,
) -> Option<Result<FlipSource, String>> {
    if !derives_flips(command) {
        return None;
    }
    let baseline = baseline?;
    tell_progress(
        command,
        "run: locating the definition's condition flip obligations",
    );
    let loaded =
        match kink_corpus::resolver::load_source(&kink_flow::admit::corpus_source(manifest)) {
            Ok(loaded) => loaded,
            Err(error) => {
                return Some(Err(format!(
                    "kink cannot load the specification, so no condition flip is judged: {error}"
                )));
            }
        };
    let plan = measurement.timings.span("kink.flips", |_| {
        kink_flow::on_stack(|| flips::FlipPlan::new(baseline, manifest, &loaded))
    });
    Some(
        plan.map(|plan| FlipSource { loaded, plan })
            .ok_or_else(|| "the flip thread panicked".to_owned()),
    )
}

fn judge_flips(
    baseline: &checks::Baseline<'_>,
    manifest: &kink_flow::FlowManifest,
    cache: Option<&Path>,
    source: &FlipSource,
    selected: &kink_flow::flips::DerivedList<()>,
) -> kink_flow::flips::DerivedList {
    if selected.entries.is_empty() {
        return kink_flow::flips::DerivedList {
            entries: Vec::new(),
            not_generated: selected.not_generated.clone(),
            none: selected.none.clone(),
        };
    }
    let checks = judged_checks(baseline, manifest, cache);
    let derived = source
        .plan
        .judge(baseline, &checks, manifest, &source.loaded, selected);
    let read = baseline.sources.clone();
    let names = guards::GuardNames::new(
        &baseline.emitted.definition,
        &baseline.emitted.source_map,
        &baseline.emitted.ir,
        move |file| read.source_text(file),
    );
    flips::derived_list(&derived, &names, selected)
}

/// The mutation list `command` judges (`check --mutations`, `run`, a `fuzz` kill job, `prune`),
/// whose refused edits its document names by their anchors.
fn judged_list(command: &FlowCommand) -> Option<PathBuf> {
    match command {
        FlowCommand::Check(options) => options.mutations.clone(),
        command => checks::run_list(command).map(|run| run.path.to_path_buf()),
    }
}

/// The lowering an emission is emitted from, kept in process for the front end's checks.
struct KeptLowering {
    retained: krs_compiler::RetainedLowering,
    lowered: krs_compiler::LoweredDefinition,
}

impl KeptLowering {
    fn baseline<'a>(
        &'a self,
        emitted: &'a EmittedDefinition,
        sources: &'a DiagnosticSources,
    ) -> checks::Baseline<'a> {
        checks::Baseline {
            emitted,
            retained: &self.retained,
            lowered: &self.lowered,
            sources,
        }
    }
}

type PrepareFlips<'a> =
    dyn Fn(&kink_flow::FlowManifest, &DerivedList<()>) -> DerivedList + Sync + 'a;

enum FlowFlips<'a> {
    Default,
    None(String),
    Judged(DerivedList),
    Unjudged(DerivedList<()>),
    Planned {
        obligations: DerivedList<()>,
        prepare: Box<PrepareFlips<'a>>,
    },
}

impl<'a> FlowFlips<'a> {
    fn new(
        command: &FlowCommand,
        manifest: &kink_flow::FlowManifest,
        kept: Option<KeptLowering>,
        emitted: &'a EmittedDefinition,
        sources: &'a DiagnosticSources,
        measurement: &mut Measurement,
    ) -> Result<Self, &'static str> {
        let Some(kept) = kept else {
            return Ok(Self::Default);
        };
        let baseline = kept.baseline(emitted, sources);
        let mut source = match flip_source(command, Some(&baseline), manifest, measurement) {
            None => return Ok(Self::Default),
            Some(Err(reason)) => return Ok(Self::None(reason)),
            Some(Ok(source)) => source,
        };
        let obligations = std::mem::take(&mut source.plan.obligations);
        if obligations.entries.is_empty() && obligations.not_generated.is_empty() {
            return Ok(Self::None(
                obligations
                    .none
                    .unwrap_or_else(|| "the definition derives no flip".to_owned()),
            ));
        }
        if matches!(command, FlowCommand::Coverage { options, .. } if options.tier == kink_flow::coverage::Tier::One)
        {
            return Ok(Self::Unjudged(obligations));
        }
        let cache = command_cache(command);
        if !obligations.entries.is_empty()
            && matches!(
                command,
                FlowCommand::Coverage { .. } | FlowCommand::Prune { .. }
            )
        {
            let cache = cache.map(Path::to_path_buf);
            // Preparation consumes the source and lowering before baseline and mutant execution.
            let state = Mutex::new(Some((source, kept)));
            let prepare = Box::new(
                move |manifest: &kink_flow::FlowManifest, selected: &DerivedList<()>| {
                    let (source, kept) = state
                        .lock()
                        .expect("flip preparation lock")
                        .take()
                        .expect("coverage prepares flips once");
                    judge_flips(
                        &kept.baseline(emitted, sources),
                        manifest,
                        cache.as_deref(),
                        &source,
                        selected,
                    )
                },
            );
            return Ok(Self::Planned {
                obligations,
                prepare,
            });
        }
        tell_progress(
            command,
            "run: spelling and judging the definition's condition flips",
        );
        measurement
            .timings
            .span("kink.flip-judgements", |_| {
                kink_flow::on_stack(|| {
                    judge_flips(&baseline, manifest, cache, &source, &obligations)
                })
            })
            .map(Self::Judged)
            .ok_or("the flip thread panicked")
    }

    fn derived(&self) -> Derived<'_> {
        match self {
            Self::Default => Derived::default(),
            Self::None(reason) => Derived::None(reason),
            Self::Judged(list) => Derived::Flips(list),
            Self::Unjudged(list) => Derived::Unjudged(list),
            Self::Planned {
                obligations,
                prepare,
            } => Derived::Planned {
                obligations,
                prepare: &**prepare,
            },
        }
    }
}

/// Retained lowering for mutation checks / flip discovery: eager when flip discovery needs it,
/// lazy (computed only on a [`checks::JudgeCache`] miss) for mutation-judging verbs, or absent.
enum LoweringSource {
    None,
    Ready(KeptLowering),
    Lazy {
        planned: crate::command::PlannedCollection,
        collector: crate::command::BuiltCollector,
    },
}

impl LoweringSource {
    fn ready(
        &mut self,
        counters: &mut krs_ir::measure::Counters,
    ) -> Result<Option<&KeptLowering>, CommandError> {
        if let Self::Lazy { planned, collector } = self {
            let mut local = Measurement::new(false, counters.is_enabled());
            let (
                crate::RetainedEmission {
                    retained, lowered, ..
                },
                _,
            ) = planned.emit_k_retained_from_collector(
                &collector.directory,
                &collector.executable,
                &mut local,
                false,
                false,
            )?;
            counters.set("definition.reused", 0u64);
            *self = Self::Ready(KeptLowering { retained, lowered });
        }
        Ok(match self {
            Self::Ready(kept) => Some(kept),
            Self::None | Self::Lazy { .. } => None,
        })
    }

    fn into_ready(self) -> Option<KeptLowering> {
        match self {
            Self::Ready(kept) => Some(kept),
            Self::None | Self::Lazy { .. } => None,
        }
    }
}

/// A command's emission and, when it judges mutations, the lowering kept with it, which
/// [`run_flow`] releases once the front end's checks are made; the observers the corpus's
/// expectations name, prepared when one first names each; and the corpus's KRS patterns
/// packages, each prepared when kink-flow first asks for its patterns ([`patterns`]).
struct Built<'a> {
    emitted: &'a EmittedDefinition,
    root_package: &'a str,
    dependency_packages: &'a BTreeSet<String>,
    lowering: LoweringSource,
    /// The package's hook modules ([`HookModules`]).
    hook_modules: HookModules,
    observers: render::Observers,
    packages: Arc<patterns::KrsPackages>,
    /// The corpus record's path as kink-flow reads it, and as documents show it.
    lock: (String, String),
    /// The layout's `PATTERNS.toml` where the manifest declares no `[[patterns]]` and the file
    /// exists: the list `query` reads by default, which a projection's behavioral domain reads
    /// in every command (`kink_flow::FrontEnd::layout_patterns`).
    layout_patterns: Option<PathBuf>,
}

/// Run the parsed `command` on the corpus `declared`, bound to the fresh `definition.k` of
/// `emitted`; `definition` is the document's `definition` object.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates front-end binding, mutation checks, flip discovery, and kink-flow dispatch"
)]
fn run_flow(
    mut command: FlowCommand,
    declared: ManifestFile,
    built: Built<'_>,
    spelling: &spelling::KrsSpelling,
    definition: Value,
    outcome: KinkOutcome,
    measurement: &mut Measurement,
) -> KinkOutcome {
    let Built {
        emitted,
        root_package,
        dependency_packages,
        mut lowering,
        hook_modules,
        observers,
        packages,
        lock,
        layout_patterns,
    } = built;
    let output = command.output();
    let verb = command.verb();
    tell_progress(&command, "run: binding the corpus to the emitted K");
    let sources = outcome.sources.clone();
    let (guard_names, syntax) = front_syntax(emitted, &sources);
    let bound = bound_manifest(
        &command,
        declared,
        Bound {
            emitted,
            root_package,
            dependency_packages,
            hook_modules,
            observers,
            syntax: &syntax,
            packages: &packages,
            sources: &sources,
        },
    );
    let (manifest, names, resolvers) = match bound {
        Ok(bound) => bound,
        Err(mut document) => {
            document["definition"] = definition;
            return finish(outcome, document, EXIT_UNASKED, output);
        }
    };
    resolve_rule(&mut command, emitted);
    let annotator = naming_guards(
        names
            .annotator(emitted, &manifest, judged_list(&command))
            .naming_syntax(syntax)
            .naming_patterns(Arc::clone(&packages)),
        &command,
        guard_names,
    );
    // `check --mutations`: kink-flow's check, with the front end's findings added to each row.
    if let Some(checked) = checked_mutations(
        &command,
        emitted,
        &sources,
        &mut lowering,
        &manifest,
        spelling,
        &annotator,
        measurement,
    ) {
        return checked_outcome(checked, definition, outcome, output);
    }
    // `run` and a `fuzz` kill job: the mutations the front end refuses run nothing.
    let refused_mutations = match front_refusals(
        &command,
        emitted,
        &sources,
        &mut lowering,
        &manifest,
        measurement,
    ) {
        Ok(refused) => refused,
        Err(note) => return flow_refused(outcome, &note),
    };
    let flips = match FlowFlips::new(
        &command,
        &manifest,
        lowering.into_ready(),
        emitted,
        &sources,
        measurement,
    ) {
        Ok(flips) => flips,
        Err(note) => return flow_refused(outcome, note),
    };
    // The annotation also sets `definition`, so that a run stores its document with it and
    // `report` prints what the run printed; both parts are idempotent.
    let annotate = |document: &mut Value| {
        annotator.annotate(document);
        implementations::count_several_ends(document);
        document["definition"] = definition.clone();
        shown_lock(document, &lock);
        shown_lists(document, &lock);
    };
    let front = FrontEnd {
        spelling,
        refused: refused_mutations,
        annotate: Some(&annotate as &(dyn Fn(&mut Value) + Sync)),
        progress: command.shows_progress().then_some(&print_progress),
        derived: flips.derived(),
        layout_patterns: layout_patterns.as_deref(),
        ..resolvers.front_end()
    };
    let span = format!("kink.{}", verb.as_str());
    let dispatched = measurement
        .timings
        .span(&span, |_| kink_flow::dispatch(manifest, command, front));
    for (name, count) in resolvers.implementations.counters() {
        measurement.counters.set(name, count);
    }
    let (document, status_code) = match dispatched {
        Ok(result) => result,
        Err(panicked) => return flow_refused(outcome, &panicked),
    };
    finish(outcome, document, status_code, output)
}

fn flow_refused(mut outcome: KinkOutcome, note: &str) -> KinkOutcome {
    outcome.notes.push(format!("krs kink: {note}"));
    outcome.status = EXIT_UNASKED;
    outcome
}

/// The outcome of `check --mutations` (`checked_mutations`): its document, with `definition`, and
/// its status, or the note of a check that could not be made.
fn checked_outcome(
    checked: Result<(Value, u8), String>,
    definition: Value,
    mut outcome: KinkOutcome,
    output: OutputFormat,
) -> KinkOutcome {
    match checked {
        Ok((mut document, status_code)) => {
            document["definition"] = definition;
            finish(outcome, document, status_code, output)
        }
        Err(note) => {
            outcome.notes.push(note);
            outcome.status = EXIT_UNASKED;
            outcome
        }
    }
}

/// The document and exit status of `check --mutations` (kink-flow's check, with the front end's
/// findings over `baseline` added to each row, annotated by `annotator`), or the note that the
/// check thread panicked or lowering failed; `None` for another command.
#[expect(
    clippy::too_many_arguments,
    reason = "check --mutations passes build context and cache state"
)]
fn checked_mutations(
    command: &FlowCommand,
    emitted: &EmittedDefinition,
    sources: &DiagnosticSources,
    lowering: &mut LoweringSource,
    manifest: &kink_flow::FlowManifest,
    spelling: &spelling::KrsSpelling,
    annotator: &annotate::Annotator,
    measurement: &mut Measurement,
) -> Option<Result<(Value, u8), String>> {
    let FlowCommand::Check(options) = command else {
        return None;
    };
    let path = options.mutations.as_ref()?;
    let Measurement { timings, counters } = measurement;
    Some(timings.span("kink.check", |_| {
        kink_flow::on_stack(|| -> Result<(Value, u8), String> {
            let mut checked = kink_flow::cli::check_corpus_mutations(
                manifest,
                MutationList::read(path),
                options.cache.as_deref(),
            );
            if let Some(rows) = checked.mutations.as_mut() {
                let cache_dir =
                    kink_flow::results::cache_directory(manifest, options.cache.as_deref());
                let judge_cache = checks::JudgeCache::new(&cache_dir, emitted);
                let mut missed = Vec::new();
                for (index, row) in rows.rows.iter_mut().enumerate() {
                    let cached = match &row.resolution {
                        Ok(resolved) => judge_cache.read_cached(resolved),
                        Err(_) => continue,
                    };
                    if let Some(judged) = cached {
                        checks::apply_judged_to_row(row, &judged);
                    } else {
                        missed.push(index);
                    }
                }
                if !missed.is_empty() {
                    let kept = lowering
                        .ready(counters)
                        .map_err(|error| format!("krs kink: {}", krs_refused_detail(&error)))?
                        .ok_or_else(|| {
                            "krs kink: check --mutations requires a retained lowering".to_owned()
                        })?;
                    let baseline = kept.baseline(emitted, sources);
                    let checks = judged_checks(&baseline, manifest, options.cache.as_deref());
                    for index in missed {
                        let row = &mut rows.rows[index];
                        let judged = match &row.resolution {
                            Ok(resolved) => checks.judge(resolved),
                            Err(_) => continue,
                        };
                        checks::apply_judged_to_row(row, &judged);
                    }
                }
            }
            let (mut document, status) =
                kink_flow::cli::check_mutations_document(&checked, spelling);
            annotator.annotate(&mut document);
            Ok((document, status))
        })
        .unwrap_or_else(|| Err("krs kink: the check thread panicked".to_owned()))
    }))
}

/// `annotator`, naming the guard nodes of the rows by KRS construct by `guard_names` where
/// `command` is `coverage`, the one command whose document has guards ([`guards`]), or `prune`
/// or `admit`, each of which reads a coverage document it annotates as `coverage` does.
fn naming_guards(
    annotator: annotate::Annotator,
    command: &FlowCommand,
    guard_names: guards::GuardNames,
) -> annotate::Annotator {
    if matches!(
        command,
        FlowCommand::Coverage { .. } | FlowCommand::Prune { .. } | FlowCommand::Admit(_)
    ) {
        annotator.naming_guards(guard_names)
    } else {
        annotator
    }
}

/// The guard names of `emitted` ([`guards`]), reading authored files from `sources`, and its
/// syntax family at the KRS level ([`syntax`]). Every verb binds the family's selection: the
/// bindings a baseline run records are part of its result's key, so every verb reads and writes
/// the records of one key.
fn front_syntax(
    emitted: &EmittedDefinition,
    sources: &DiagnosticSources,
) -> (guards::GuardNames, Arc<syntax::KrsSyntax>) {
    let read = sources.clone();
    let guard_names = guards::GuardNames::new(
        &emitted.definition,
        &emitted.source_map,
        &emitted.ir,
        move |file| read.source_text(file),
    );
    let syntax = Arc::new(syntax::KrsSyntax::new(emitted, &guard_names, sources));
    (guard_names, syntax)
}

/// `document`'s lock named by its path as documents show it, `lock.1`, where kink-flow named it
/// `lock.0`: its `path` and every path of the corpus directory in a refused lock's `detail`, so
/// that the document spells each file one way, relative to the root package.
fn shown_lock(document: &mut Value, lock: &(String, String)) {
    if document["lock"]["path"] != lock.0.as_str() {
        return;
    }
    document["lock"]["path"] = json!(lock.1);
    // The corpus directory as kink-flow and as documents spell it, each with its separator.
    let directory = |path: &str| {
        path.rfind(['/', '\\'])
            .map_or_else(String::new, |at| path[..=at].to_owned())
    };
    let (full, shown) = (directory(&lock.0), directory(&lock.1));
    if full.is_empty() {
        return;
    }
    let show = |text: &str| text.replace(&full, &shown);
    if let Some(text) = document["lock"]["detail"].as_str() {
        document["lock"]["detail"] = json!(show(text));
    }
}

/// The lists a prune document's families name (`families[].list.path`) by their paths as
/// documents show them: a path in the corpus directory as kink-flow reads it (`lock.0`'s) is
/// spelled from the corpus directory as documents show it (`lock.1`'s), as [`shown_lock`] spells
/// the record.
fn shown_lists(document: &mut Value, lock: &(String, String)) {
    let directory = |path: &str| {
        path.rfind(['/', '\\'])
            .map_or_else(String::new, |at| path[..=at].to_owned())
    };
    let (full, shown) = (directory(&lock.0), directory(&lock.1));
    if full.is_empty() {
        return;
    }
    let Some(families) = document["families"].as_array_mut() else {
        return;
    };
    for family in families {
        if let Some(path) = family["list"]["path"].as_str()
            && let Some(rest) = path.strip_prefix(&full)
        {
            family["list"]["path"] = json!(format!("{shown}{rest}"));
        }
    }
}

/// The mutations of the list `command` runs (`run`, a `fuzz` kill job, `prune`, `admit
/// --mutations`) that the front end's checks over `baseline` refuse, by id: none for another
/// command or a list that does not decode, which kink-flow refuses; `None` when the check thread
/// panicked.
fn front_refusals(
    command: &FlowCommand,
    emitted: &EmittedDefinition,
    sources: &DiagnosticSources,
    lowering: &mut LoweringSource,
    manifest: &kink_flow::FlowManifest,
    measurement: &mut Measurement,
) -> Result<std::collections::BTreeMap<String, kink_flow::InvalidMutation>, String> {
    let Some(run) = checks::run_list(command) else {
        return Ok(std::collections::BTreeMap::new());
    };
    let Ok(list) = MutationList::read(run.path) else {
        // kink-flow refuses a list that does not decode.
        return Ok(std::collections::BTreeMap::new());
    };
    tell_progress(
        command,
        &format!(
            "run: checking the list's {} mutation{} against the lowering",
            list.mutations.len(),
            if list.mutations.len() == 1 { "" } else { "s" }
        ),
    );
    let Measurement { timings, counters } = measurement;
    timings
        .span("kink.krs-checks", |_| {
            kink_flow::on_stack(|| {
                let source = kink_flow::admit::corpus_source(manifest);
                let Ok(loaded) = kink_corpus::resolver::load_source(&source) else {
                    return Ok(std::collections::BTreeMap::new());
                };
                // `admit` writes nothing, so its checks keep no judge cache.
                let use_cache = !matches!(command, FlowCommand::Admit(_));
                let judge_cache = use_cache.then(|| {
                    let cache_dir =
                        kink_flow::results::cache_directory(manifest, command_cache(command));
                    checks::JudgeCache::new(&cache_dir, emitted)
                });
                let mut refusals = std::collections::BTreeMap::new();
                let mut missed = Vec::new();
                for mutation in &list.mutations {
                    if !run.runs(&mutation.id) {
                        continue;
                    }
                    let Ok(resolved) = kink_flow::resolve(manifest, &loaded, mutation) else {
                        continue;
                    };
                    if let Some(judged) = judge_cache
                        .as_ref()
                        .and_then(|cache| cache.read_cached(&resolved))
                    {
                        if let Some(refusal) = checks::first_refusal(&judged, &resolved) {
                            refusals.insert(mutation.id.clone(), refusal);
                        }
                    } else {
                        missed.push((mutation.id.clone(), resolved));
                    }
                }
                if !missed.is_empty() {
                    let kept = lowering
                        .ready(counters)
                        .map_err(|error| krs_refused_detail(&error))?
                        .ok_or_else(|| {
                            "mutation checks require a retained lowering".to_owned()
                        })?;
                    let baseline = kept.baseline(emitted, sources);
                    let checks = if use_cache {
                        judged_checks(&baseline, manifest, command_cache(command))
                    } else {
                        checks::KrsChecks::new(&baseline)
                    };
                    for (id, resolved) in missed {
                        if let Some(refusal) = checks.refusal(&resolved) {
                            refusals.insert(id, refusal);
                        }
                    }
                }
                Ok(refusals)
            })
        })
        .unwrap_or_else(|| Err("the mutation check thread panicked".to_owned()))
}

/// The front end's checks over `baseline`, reading and writing the judge cache of the corpus
/// `manifest` describes, whose cache directory `cache` names, else its default.
fn judged_checks<'a>(
    baseline: &checks::Baseline<'a>,
    manifest: &kink_flow::FlowManifest,
    cache: Option<&Path>,
) -> checks::KrsChecks<'a> {
    checks::KrsChecks::new(baseline)
        .with_cache(&kink_flow::results::cache_directory(manifest, cache))
}

/// The corpus cache directory `command` names (`--cache`), if any.
fn command_cache(command: &FlowCommand) -> Option<&Path> {
    match command {
        FlowCommand::Check(options) => options.cache.as_deref(),
        FlowCommand::Coverage { options, .. } => options.cache.as_deref(),
        FlowCommand::Run { options, .. } => options.cache.as_deref(),
        FlowCommand::Report { options, .. } => options.cache.as_deref(),
        FlowCommand::Query { options, .. } => options.cache.as_deref(),
        FlowCommand::Fuzz { request, .. } => request.options.cache.as_deref(),
        FlowCommand::Compare { options, .. } => options.cache.as_deref(),
        FlowCommand::Prune { options, .. } => options.cache.as_deref(),
        FlowCommand::Admit(options) => options.cache.as_deref(),
        FlowCommand::Accept { options, .. } => options.cache.as_deref(),
        FlowCommand::Gc { options, .. } => options.cache.as_deref(),
    }
}

/// A run's progress line on stderr as it happens, as `kink-flow run` prints it, under the same
/// condition ([`FlowCommand::shows_progress`]); stdout stays the document.
fn print_progress(line: &str) {
    eprintln!("krs kink: {line}");
}

/// [`print_progress`] of a phase the front end runs before kink-flow's (the build and the
/// emission, the binding of the corpus, the front end's checks of the list), when `command`
/// shows its progress: each line is printed as its phase starts, so a cold run that spends
/// minutes there is seen to be in it.
fn tell_progress(command: &FlowCommand, line: &str) {
    if command.shows_progress() {
        print_progress(line);
    }
}

/// What binding a corpus names at the KRS level ([`bound_manifest`]), which every document of the
/// command gains: the labels each `[stop]` name selects, the labels and cells each `[observe]`
/// name reads as, and the compared cells by Rust path.
struct BoundNames {
    stop: Option<Value>,
    observe: Option<Value>,
    result: cells::ResultNames,
    assumptions: BTreeMap<String, Value>,
}

impl BoundNames {
    /// The annotator of `emitted`'s documents on `manifest` ([`annotate::Annotator::new`],
    /// `mutations` the command's list) naming them.
    fn annotator(
        self,
        emitted: &EmittedDefinition,
        manifest: &kink_flow::FlowManifest,
        mutations: Option<PathBuf>,
    ) -> annotate::Annotator {
        annotate::Annotator::new(emitted, manifest.clone(), mutations)
            .naming_stop(self.stop)
            .naming_observe(self.observe)
            .naming_result(self.result)
            .naming_assumptions(self.assumptions)
    }
}

/// The corpus `declared` bound to the K of `emitted`, with what only the front end knows of it
/// ([`with_front_end_facts`], the expectations' views evaluated in `observers`, and the syntax
/// family's authored sorts and template binders, `syntax`'s selection), the cells the
/// projections compare by Rust path or K name as the K names kink-flow reads ([`cells::bind`]),
/// and the rules `[stop]` names by KRS item or label as the exact K labels kink-flow reads
/// ([`stop::bind`]), and `[observe]` named with KRS's spellings resolved, its rules as exact K
/// labels and its cells as K names, with the functions that give its elements
/// ([`observe::bind`]); the labels each `[stop]` name selects, the labels and cells each
/// `[observe]` name reads as, and the cells by path that the documents' `result` gains; and the
/// resolvers over the decoder's compile ([`Resolvers`]: `[[coverage.invariant]]`'s KRS spellings
/// and `compare`'s cell vocabulary); or `command`'s document refusing the corpus.
fn bound_manifest(
    command: &FlowCommand,
    declared: ManifestFile,
    bound: Bound<'_>,
) -> Result<(kink_flow::FlowManifest, BoundNames, Resolvers), Value> {
    let Bound {
        emitted,
        root_package,
        dependency_packages,
        hook_modules,
        observers,
        syntax,
        packages,
        sources,
    } = bound;
    // The modules are the manifest's before anything reads it: every digest and key of the flow
    // names their identities.
    let manifest = declared
        .bind(Some(bound_spec(emitted)))
        .map_err(|error| command.manifest_refused(&error))?
        .with_hook_modules(hook_modules.flow);
    let delegated_packages =
        validated_delegated_packages(&manifest, root_package, dependency_packages)
            .map_err(|error| command.manifest_refused(&error))?;
    let names = cells::CellNames::of(&emitted.ir);
    let (manifest, readings) = cells::bind(manifest, &names)
        .map_err(|unbound| refused(command, "result", unbound.reason, &unbound.detail))?;
    let result_names = cells::ResultNames::new(names.clone(), readings);
    // The decoder reads typed inputs and binds programs, and fuzz templates' own, to the main
    // parameter; it compiles nothing until one needs it, and the stop's names resolve over the
    // same compile.
    let decoder = Arc::new(inputs::KrsInputs::new(
        emitted.ir.clone(),
        hook_modules.exec,
    ));
    let observers = Arc::new(observers);
    // A selection that names one binder twice is refused as a manifest is: no run records it.
    let (manifest, assumptions) = with_front_end_facts(
        manifest,
        emitted,
        decoder.clone(),
        Arc::clone(&observers),
        sources,
    );
    let manifest = manifest
        .with_delegated_rules(delegated_rules(emitted, &delegated_packages))
        .with_delegated_strict_productions(syntax.delegated_strict_productions(&delegated_packages))
        .with_syntax(syntax.selection(&delegated_packages))
        .map_err(|error| command.manifest_refused(&error))?;
    let (manifest, stop_items) = stop::bind(manifest, &decoder, &observers, &emitted.ir)
        .map_err(|unbound| refused(command, "stop", unbound.reason, &unbound.detail))?;
    let (manifest, observe_items, observations) =
        observe::bind(manifest, &decoder, &observers, &emitted.ir)
            .map_err(|unbound| refused(command, "observe", unbound.reason, &unbound.detail))?;
    // Every end projection resolved once for the command, before anything runs.
    let projections =
        projections::KrsProjections::resolve(&manifest, &decoder, &observers, &names, &emitted.ir)
            .map_err(|unbound| refused(command, "projection", unbound.reason, &unbound.detail))?;
    // Every document names the observation each projection with functions measured under.
    let observed = manifest
        .projections()
        .into_iter()
        .filter_map(|projection| {
            let identity = projections.observation(&projection.name)?;
            Some((projection.name, identity))
        })
        .collect::<Vec<_>>();
    let manifest = observed
        .into_iter()
        .fold(manifest, |manifest, (name, identity)| {
            manifest.with_projection_observation(&name, identity)
        });
    let implementations = implementations::KrsImplementations::new(
        Arc::clone(&decoder),
        Arc::clone(&observers),
        observations,
        Arc::new(projections),
    );
    let invariants = invariant::KrsInvariants::new(decoder);
    Ok((
        manifest,
        BoundNames {
            stop: stop_items,
            observe: observe_items,
            result: result_names,
            assumptions,
        },
        Resolvers {
            invariants,
            implementations,
            krs_patterns: Arc::clone(packages),
        },
    ))
}

/// What [`bound_manifest`] binds a corpus to: the emission, the package's hook modules, the
/// observers its expectations name, the syntax family's selection and the corpus's KRS patterns
/// packages.
struct Bound<'a> {
    emitted: &'a EmittedDefinition,
    root_package: &'a str,
    dependency_packages: &'a BTreeSet<String>,
    hook_modules: HookModules,
    observers: render::Observers,
    syntax: &'a syntax::KrsSyntax,
    packages: &'a Arc<patterns::KrsPackages>,
    sources: &'a DiagnosticSources,
}

/// A package's hook modules as krs built them (`CollectedDefinition::hook_modules`, the function
/// `krs run` and `krs prove` build them with), in the two forms the front end hands them on: to
/// krs-exec, whose compiles of the definition carry them, and to kink-flow, which reads each from
/// the file the build wrote and names it by the SHA-256 of the bytes built. Empty for a package
/// without a project hook.
#[derive(Clone, Debug, Default)]
struct HookModules {
    exec: Vec<krs_exec::HookModule>,
    flow: Vec<kink_flow::HookModule>,
}

impl HookModules {
    /// The modules `built`.
    ///
    /// # Errors
    ///
    /// A module whose file's path is not UTF-8, which kink-flow cannot name.
    fn of(built: &[crate::command::BuiltHookModule]) -> Result<Self, CommandError> {
        let mut modules = Self::default();
        for module in built {
            let path = module.path.to_str().ok_or_else(|| {
                CommandError::InvalidRequest(format!(
                    "the hook module of the namespace `{}` was written to {}, which is not UTF-8: \
                     kink reads a module from a path it can name",
                    module.namespace,
                    module.path.display()
                ))
            })?;
            let flow = kink_flow::HookModule::built(path, &module.bytes);
            debug_assert_eq!(
                flow.sha256.to_string(),
                module.sha256,
                "the build's identity"
            );
            modules.flow.push(flow);
            modules.exec.push(krs_exec::HookModule::new(
                module.namespace.clone(),
                module.bytes.clone(),
            ));
        }
        Ok(modules)
    }
}

/// The resolvers of a corpus's KRS spellings over the decoder's compile: of
/// `[[coverage.invariant]]` ([`invariant`]), and `compare`'s cell vocabulary
/// ([`implementations`]); and the corpus's KRS patterns packages, each prepared when kink-flow
/// first asks for its patterns ([`patterns`]).
struct Resolvers {
    invariants: invariant::KrsInvariants,
    implementations: implementations::KrsImplementations,
    krs_patterns: Arc<patterns::KrsPackages>,
}

impl Resolvers {
    /// kink-flow's own front end with these resolvers.
    fn front_end(&self) -> FrontEnd<'_> {
        FrontEnd {
            invariants: Some(&self.invariants),
            implementations: Some(&self.implementations),
            krs_patterns: Some(&*self.krs_patterns),
            ..FrontEnd::default()
        }
    }
}

/// `manifest` with what only the front end knows of `emitted`: how its programs' typed inputs are
/// read (`decoder`), when one has any, how a kill's evidence is shown and a case's expectation
/// read and checked (by Rust field path and canonical documents, over the decoder's compile, its
/// views evaluated in the definition or in one of `observers`), and which sentences are claim
/// helpers. Only claims apply a claim helper, and the claims are not in the K kink loads, so the
/// emission, which wrote both, names them. Also the functions of the definition's declared ends,
/// which `coverage` tells apart from what a run applies, and its reachable assumed totalities and
/// underspecified functions, which the record states in each section it writes
/// ([`krs_compiler::assumed_totals`], [`krs_compiler::underspecified_functions`]).
fn with_front_end_facts(
    manifest: kink_flow::FlowManifest,
    emitted: &EmittedDefinition,
    decoder: Arc<inputs::KrsInputs>,
    observers: Arc<render::Observers>,
    sources: &DiagnosticSources,
) -> (kink_flow::FlowManifest, BTreeMap<String, Value>) {
    let definition = decoder.definition();
    let ends = krs_exec::end_functions(definition);
    let config_defaults = krs_exec::config_default_functions(definition);
    let all_assumed = krs_compiler::assumed_totals(definition);
    let all_underspecified = krs_compiler::underspecified_functions(definition);
    let mut assumed_map = BTreeMap::new();
    for entry in all_assumed.iter().filter(|entry| entry.reachable) {
        assumed_map
            .entry(entry.label.clone())
            .or_insert_with(|| entry.reason.clone());
    }
    let assumed = assumed_map.into_iter().collect::<Vec<_>>();
    let mut underspecified_map = BTreeMap::new();
    for entry in all_underspecified.iter().filter(|entry| entry.reachable) {
        underspecified_map
            .entry(entry.label.clone())
            .or_insert_with(|| entry.reason.clone());
    }
    let underspecified = underspecified_map.into_iter().collect::<Vec<_>>();
    let assumptions = assumption_names(&all_assumed, &all_underspecified, sources);
    let manifest = manifest
        .with_end_renderer(Arc::new(render::KrsEnds::new(decoder.clone(), observers)))
        .with_input_decoder(decoder)
        .with_claim_helpers(claim_helpers(emitted))
        .with_sentence_names(sentence_names(emitted))
        .with_end_functions(ends)
        .with_config_default_functions(config_defaults)
        .with_assumed_totals(assumed)
        .with_underspecified_functions(underspecified);
    (manifest, assumptions)
}

/// Per-label KRS metadata (`item`, `package`, `file`, `line`) for reachable assumed-total and
/// underspecified functions, attached to `coverage` documents by [`annotate::Annotator`].
fn assumption_names(
    assumed: &[krs_compiler::AssumedTotal],
    underspecified: &[krs_compiler::UnderspecifiedFunction],
    sources: &DiagnosticSources,
) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    let mut line_indices = BTreeMap::<krs_ir::SourceFileId, Option<krs_ir::LineIndex>>::new();
    let mut insert = |label: &str,
                      item: &str,
                      package: &str,
                      origin: Option<&(String, u32, u32)>,
                      range: Option<&krs_ir::SourceRange>| {
        if out.contains_key(label) {
            return;
        }
        let (file, line) = if let Some(range) = range {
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
            (Some(range.file.package_relative_path().to_owned()), line)
        } else {
            (origin.map(|(file, _, _)| file.clone()), None)
        };
        out.insert(
            label.to_owned(),
            json!({
                "item": item,
                "package": package,
                "file": file,
                "line": line,
            }),
        );
    };
    for entry in assumed {
        if entry.reachable {
            insert(
                &entry.label,
                &entry.item,
                &entry.package,
                entry.origin.as_ref(),
                entry.source_range(),
            );
        }
    }
    for entry in underspecified {
        if entry.reachable {
            insert(
                &entry.label,
                &entry.item,
                &entry.package,
                entry.origin.as_ref(),
                entry.source_range(),
            );
        }
    }
    out
}

/// How a finding's name spells each sentence of `emitted` (kink-flow
/// [`kink_flow::FlowManifest::with_sentence_names`]): by the KRS item that wrote it, spelled as a
/// stop reads it (`crate::plus_zero`, `lang::step`), where the item wrote that sentence alone; a
/// sentence with no authored item, or one of several sentences of one item, keeps its K label,
/// which the emission derives from the item's path. A corpus's `[spec] assume_joined` is written
/// in this spelling, and every document prints names in it.
fn sentence_names(emitted: &EmittedDefinition) -> kink_flow::SentenceNames {
    kink_flow::SentenceNames::new(
        emitted
            .rules
            .iter()
            .filter_map(|rule| Some((rule.label.clone(), rule.item.clone()?))),
    )
}

/// The claim helpers of `emitted`, each by its K module and label, as a manifest's
/// [`kink_flow::FlowManifest::with_claim_helpers`] takes them ([`with_front_end_facts`]).
fn claim_helpers(emitted: &EmittedDefinition) -> impl Iterator<Item = (String, String)> + '_ {
    emitted
        .rules
        .iter()
        .filter(|rule| rule.claim_helper)
        .map(|rule| (rule.module.clone(), rule.label.clone()))
}

/// Non-root Cargo package names present in the active definition's dependency graph: non-root
/// facets from the collector plan union any non-root, non-framework package that authored a rule
/// or sentence in `emitted`.
fn active_dependency_packages(
    planned: &BTreeSet<String>,
    emitted: &EmittedDefinition,
    root_package: &str,
) -> BTreeSet<String> {
    let mut packages = planned.clone();
    for rule in &emitted.rules {
        if let Some(pkg) = &rule.package {
            packages.insert(pkg.clone());
        }
    }
    for module in emitted.ir.modules() {
        for sentence in module.sentences() {
            let is_framework = sentence
                .item()
                .is_some_and(|item| item.package().k_namespace() == "KRS-FRAMEWORK");
            if !is_framework
                && let Some(pkg) = syntax::sentence_package(sentence.origin())
            {
                packages.insert(pkg);
            }
        }
    }
    packages.remove(root_package);
    packages
}

/// Strictly validate `[coverage] delegate_packages` against the active definition: reject naming
/// the root package itself or any package not present in `dependency_packages`.
fn validated_delegated_packages(
    manifest: &kink_flow::FlowManifest,
    root_package: &str,
    dependency_packages: &BTreeSet<String>,
) -> Result<BTreeSet<String>, ManifestError> {
    let mut delegated = BTreeSet::new();
    for pkg in &manifest.coverage.delegate_packages {
        if pkg == root_package {
            return Err(ManifestError::new(
                "coverage.delegate_packages",
                format!("cannot delegate the root package `{pkg}` itself"),
            ));
        }
        if !dependency_packages.contains(pkg) {
            let detail = if dependency_packages.is_empty() {
                format!(
                    "unknown dependency package `{pkg}`: the active definition has no dependency \
                     packages"
                )
            } else {
                let known = dependency_packages
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "unknown dependency package `{pkg}`: not present in the active definition's \
                     dependency graph (dependencies: {known})"
                )
            };
            return Err(ManifestError::new("coverage.delegate_packages", detail));
        }
        delegated.insert(pkg.clone());
    }
    Ok(delegated)
}

/// Authored rule and context sentences `(K module, label)` of `emitted` whose owning Cargo
/// package is in `delegated_packages`, matching [`claim_helpers`]. Ownership is the sentence's
/// authored package (`rule.package`), never the head function's package, so an own-package
/// extension equation on a delegated package's function stays in scope.
fn delegated_rules<'a>(
    emitted: &'a EmittedDefinition,
    delegated_packages: &'a BTreeSet<String>,
) -> impl Iterator<Item = (String, String)> + 'a {
    emitted
        .rules
        .iter()
        .filter(|rule| {
            rule.package
                .as_deref()
                .is_some_and(|pkg| delegated_packages.contains(pkg))
        })
        .map(|rule| (rule.module.clone(), rule.label.clone()))
}

/// The command request every stage before kink runs on: `request`'s selection, reusing
/// `DefinitionCache` (`krs-definition.bin`) unless `--no-reuse` or `KRS_NO_REUSE=1` is set.
fn selection_request(request: &KinkRequest) -> CommandRequest {
    CommandRequest {
        command: Command::Check {
            backend: None,
            partition: false,
            deny_assumed: false,
        },
        manifest_path: request.manifest_path.clone(),
        root: request.root.clone(),
        dependencies: request.dependencies.clone(),
        cfg: request.cfg.clone(),
        registration: request.registration,
        no_reuse: request.no_reuse,
        message_format: request.message_format,
        profile: request.profile,
    }
}

/// Collect, lower and emit the planned package; `outcome` takes the definition's warnings.
/// `mode` (`RetainMode`) controls whether `DefinitionCache` (`krs-definition.bin`) is reused or
/// a retained lowering is kept beside the emission. With `modules`, the package's hook modules
/// are built for the emitted definition, as `krs run` builds them ([`HookModules`]); without,
/// none.
fn build(
    planned: &crate::command::PlannedCollection,
    outcome: &mut KinkOutcome,
    measurement: &mut Measurement,
    mode: crate::command::RetainMode,
    modules: bool,
) -> Result<
    (
        EmittedDefinition,
        Option<KeptLowering>,
        HookModules,
        Option<crate::command::BuiltCollector>,
    ),
    CommandError,
> {
    let (emitted, kept, built_hooks, lazy) = planned.emit_k_for_kink(measurement, modules, mode)?;
    let kept = kept.map(|(retained, lowered)| KeptLowering { retained, lowered });
    outcome.warnings = emitted.warnings.clone();
    let hook_modules = if modules {
        HookModules::of(&built_hooks)?
    } else {
        HookModules::default()
    };
    Ok((emitted, kept, hook_modules, lazy))
}

/// Why a missing or stale `definition.k` at `shown` stops a command run with `flag` (`--locked`,
/// `emit --check`), and the command that writes it.
fn stale_detail(
    shown: &str,
    kind: emit::StaleKind,
    flag: &str,
    spelling: &spelling::KrsSpelling,
) -> String {
    let emit = spelling.emit();
    match kind {
        emit::StaleKind::Missing => format!(
            "{shown} does not exist yet ({flag}); run `{emit}`, which writes that file and \
             leaves kink.lock untouched, before running locked checks (commit {shown} only where \
             it is tracked)"
        ),
        emit::StaleKind::Differs => format!(
            "{shown} differs from the K this krs emits for the package's current sources \
             ({flag}); run `{emit}`, which rewrites that file and nothing else, and commit it \
             only where it is tracked"
        ),
    }
}

/// Where `krs kink emit` writes: the corpus directory, the root package's directory, and the
/// definition the command selected.
#[derive(Clone, Copy)]
struct EmitTarget<'a> {
    corpus: &'a Path,
    root: Option<&'a Path>,
    selected: &'a Selected,
}

/// `krs kink emit [--check]`. A corpus directory whose `FLOW.toml` is the flow of another
/// definition is refused before the package is built ([`other_definition`]); a directory with no
/// manifest yet, or one that does not decode, is written to as the selection says, the manifest
/// being every other verb's to refuse.
fn emit_command(
    planned: crate::command::PlannedCollection,
    target: EmitTarget<'_>,
    check: bool,
    spelling: &spelling::KrsSpelling,
    outcome: KinkOutcome,
    measurement: &mut Measurement,
) -> KinkOutcome {
    let EmitTarget {
        corpus,
        root,
        selected,
    } = target;
    let definition_path = corpus.join(DEFINITION_FILE);
    let shown = emit::shown_path(&definition_path, root);
    let mut outcome = outcome;
    let manifest_path = corpus.join(MANIFEST_FILE);
    if let Ok(SpecDecl::Krs(declared)) = ManifestFile::read(&manifest_path).map(|file| file.spec)
        && let Some(detail) = other_definition(&declared, selected, &manifest_path)
    {
        let document = emit::emit_document(&shown, None, check, Some(&detail));
        return outcome.json(&document, EXIT_UNASKED);
    }
    // `emit` writes the K, which no hook module changes: none is built.
    let emitted = match build(
        &planned,
        &mut outcome,
        measurement,
        crate::command::RetainMode::Never,
        false,
    ) {
        Ok((emitted, _, _, _)) => emitted,
        Err(error) => {
            let document =
                emit::emit_document(&shown, None, check, Some(&krs_refused_detail(&error)));
            outcome.error = Some(error);
            return outcome.json(&document, EXIT_UNASKED);
        }
    };
    let freshened = measurement.timings.span("kink.definition", |_| {
        emit::freshen(&definition_path, &emitted.definition, !check)
    });
    match freshened {
        Ok(freshened) => {
            let status = freshened.status();
            // A missing or stale file is an input to regenerate, as `--locked` refuses it: no
            // answer about the package or its corpus, and the refusal names the command that
            // writes it.
            if let emit::FreshenOutcome::Stale(kind) = freshened {
                let detail = stale_detail(&shown, kind, "emit --check", spelling);
                let document = emit::emit_document(&shown, Some(status), check, Some(&detail));
                return outcome.json(&document, EXIT_UNASKED);
            }
            let document = emit::emit_document(&shown, Some(status), check, None);
            outcome.json(&document, EXIT_YES)
        }
        Err(error) => {
            let document = emit::emit_document(&shown, None, check, Some(&error.detail(&shown)));
            outcome.json(&document, EXIT_UNASKED)
        }
    }
}

/// The flags by which `krs kink <verb>` names the lists that kink-flow's verb takes as operands:
/// `run --mutations`, `query --patterns`, `fuzz --templates`, `prune --mutations` and
/// `--patterns`. kink-flow's own parser takes the other list flags (`check --mutations`, `fuzz
/// --mutations` and `--patterns`).
const fn operand_flags(verb: Verb) -> &'static [&'static str] {
    match verb {
        Verb::Run => &["--mutations"],
        Verb::Query => &["--patterns"],
        Verb::Fuzz => &["--templates"],
        Verb::Prune => &["--mutations", "--patterns"],
        Verb::Check
        | Verb::Coverage
        | Verb::Report
        | Verb::Compare
        | Verb::Admit
        | Verb::Accept
        | Verb::Gc => &[],
    }
}

/// The files `verb` reads ([`layout_files`], on a corpus whose manifest declares its patterns
/// where `declares_patterns`), each list one of its [`operand_flags`] names replacing the
/// layout's, and the options left for kink-flow's parser; the error is the usage message.
fn command_files(
    corpus: &Path,
    verb: Verb,
    options: &[String],
    declares_patterns: bool,
) -> Result<(CommandFiles, Vec<String>), String> {
    let mut files = layout_files(corpus, verb, declares_patterns);
    let flags = operand_flags(verb);
    let mut rest = Vec::with_capacity(options.len());
    let mut given = Vec::new();
    let mut args = options.iter();
    while let Some(arg) = args.next() {
        let Some(flag) = flags.iter().find(|flag| **flag == arg) else {
            rest.push(arg.clone());
            continue;
        };
        if given.iter().any(|(named, _)| named == flag) {
            return Err(format!("{flag} is given twice"));
        }
        let path = args.next().ok_or_else(|| format!("{flag} needs a path"))?;
        given.push((*flag, PathBuf::from(path)));
    }
    for (flag, path) in given {
        match flag {
            "--mutations" => files.mutations = Some(path),
            "--patterns" => files.patterns = Some(path),
            _ => files.templates = Some(path),
        }
    }
    Ok((files, rest))
}

/// [`command_files`], with the corpus record. A `run` of the corpus's own mutation list, a `query`
/// of its own pattern list, a `coverage` and a `compare` command get `--lock <corpus>/kink.lock`,
/// unless the command names a lock, or, for a run or a query, another list (`--mutations`,
/// `--patterns`): `run` reads and rewrites its `[run]` section, `query` its `[query]` section,
/// each pattern's recorded witness, and `coverage` its `[coverage]` section, each flip's recorded
/// killer, only after a run with the manifest's own settings. kink-flow's
/// `--locked` is added when krs's `--locked` is given and a lock is in use, so that the command
/// leaves the lock unwritten and one that would change it is a finding; for `coverage`, only
/// when the command runs the manifest's own settings (neither `--tier 1` nor `--depth`), since
/// another run leaves the lock unwritten and cannot say whether the manifest's run would change
/// it.
fn flow_arguments(
    corpus: &Path,
    verb: Verb,
    options: &[String],
    locked: bool,
    declares_patterns: bool,
) -> Result<(CommandFiles, Vec<String>), String> {
    let (files, mut rest) = command_files(corpus, verb, options, declares_patterns)?;
    let named = |flag: &str| options.iter().any(|arg| arg == flag);
    // The lock a verb keeps by default: none for a run of another list. `prune` reads the
    // corpus record, whatever lists it reads, for the rows a removal would move in it.
    let default = match verb {
        Verb::Run if named("--mutations") => None,
        Verb::Query if named("--patterns") => None,
        Verb::Run | Verb::Coverage | Verb::Compare | Verb::Query | Verb::Prune => Some(LOCK_FILE),
        _ => return Ok((files, rest)),
    };
    if let Some(lock) = default.filter(|_| !named("--lock")) {
        rest.push("--lock".to_owned());
        rest.push(corpus.join(lock).display().to_string());
    }
    let manifest_settings = verb != Verb::Coverage
        || (!named("--depth")
            && !named("--parser-productions")
            && !options
                .windows(2)
                .any(|pair| pair[0] == "--tier" && pair[1] == "1"));
    // `prune` writes no lock, so it compares none: krs's `--locked` only refuses a stale
    // definition.k there.
    if locked && verb != Verb::Prune && manifest_settings && rest.iter().any(|arg| arg == "--lock")
    {
        rest.push("--locked".to_owned());
    }
    Ok((files, rest))
}

/// The files a verb reads from the corpus layout: the mutations directory `mutations/`, else
/// `MUTATIONS.toml` ([`layout_mutations`]); `PATTERNS.toml`; `TEMPLATES.toml`. A verb that needs
/// a list gets its layout path even when it is missing, so that kink-flow's refusal names the
/// file the layout expects; a verb that only may read one gets it only when it exists. A verb's
/// own flag (`--mutations`, `--patterns`, `--templates`) takes precedence ([`command_files`]).
///
/// A corpus whose manifest declares its patterns (`[[patterns]]`, `declares_patterns`) has no
/// layout pattern list: kink-flow then asks the declared patterns, and `PATTERNS.toml` is read
/// only where `--patterns` names it. The layout's `PATTERNS.toml` is the default of a corpus that
/// declares none.
fn layout_files(corpus: &Path, verb: Verb, declares_patterns: bool) -> CommandFiles {
    let optional = |path: PathBuf| path.is_file().then_some(path);
    CommandFiles {
        mutations: layout_mutations(corpus, verb),
        patterns: match verb {
            _ if declares_patterns => None,
            Verb::Query => Some(corpus.join("PATTERNS.toml")),
            _ => optional(corpus.join("PATTERNS.toml")),
        },
        templates: Some(corpus.join("TEMPLATES.toml")),
    }
}

/// The mutation list of the corpus layout: the mutations directory `mutations/`, else
/// `MUTATIONS.toml`; for `run`, which needs one, `mutations/` when neither exists, so that the
/// refusal names it.
fn layout_mutations(corpus: &Path, verb: Verb) -> Option<PathBuf> {
    let directory = corpus.join("mutations");
    let single = corpus.join("MUTATIONS.toml");
    if directory.is_dir() {
        Some(directory)
    } else if single.is_file() {
        Some(single)
    } else if verb == Verb::Run {
        Some(directory)
    } else {
        None
    }
}

/// The corpus manifest at `path`, decoded by kink-flow, when it declares a KRS corpus for the
/// definition `selected`: a K corpus is refused naming kink-flow, and a KRS corpus of another
/// package or facet naming both ([`other_definition`]).
fn corpus_manifest(path: &Path, selected: &Selected) -> Result<ManifestFile, CorpusRefusal> {
    let Selected {
        package,
        definition,
    } = selected;
    if !path.is_file() {
        return Err(CorpusRefusal::Manifest(ManifestError::new(
            "",
            format!(
                "{} is not a file: a KRS corpus is described by kink/FLOW.toml in the package \
                 (or FLOW.toml in the directory --corpus names), with `[spec] krs = {{ \
                 package = \"{package}\", definition = \"{definition}\" }}`",
                path.display()
            ),
        )));
    }
    let file = ManifestFile::read(path).map_err(CorpusRefusal::Manifest)?;
    match &file.spec {
        SpecDecl::K(_) => Err(CorpusRefusal::Manifest(ManifestError::new(
            "spec.entry",
            format!(
                "a K corpus: its [spec] declares the K specification, so the krs front end \
                 binds none; run `kink-flow <command>` on FLOW.toml, or declare `[spec] krs = \
                 {{ package = \"{package}\", definition = \"{definition}\" }}` for this package"
            ),
        ))),
        SpecDecl::Krs(declared) => match other_definition(declared, selected, path) {
            Some(detail) => Err(CorpusRefusal::OtherDefinition(detail)),
            // Every verb reads the layout's mutation list (`mutations/`, else `MUTATIONS.toml`);
            // a list the manifest also names would be one no `krs kink` verb reads, so the corpus
            // would state two own lists that may disagree.
            None if !file.mutation_lists.is_empty() => {
                Err(CorpusRefusal::Manifest(ManifestError::new(
                    "mutations.lists",
                    "a KRS corpus's mutation list is its layout's (mutations/, else \
                     MUTATIONS.toml, beside FLOW.toml): `krs kink` does not read [mutations] \
                     lists; remove the section and keep the lists in the layout",
                )))
            }
            None => Ok(file),
        },
    }
}

/// The specification a KRS corpus is bound to: `definition.k` in the corpus directory, loaded
/// at the emitted main module with K's default program-syntax module (`<MAIN>-SYNTAX`, which
/// the emission names so) and kink-flow's default includes and Markdown selector. The corpus's
/// `assume_joined` replaces the empty one here ([`ManifestFile::bind`]).
fn bound_spec(emitted: &EmittedDefinition) -> SpecSection {
    SpecSection {
        entry: DEFINITION_FILE.to_owned(),
        main_module: emitted.ir.main_module().as_str().to_owned(),
        syntax_module: None,
        include_dirs: kink_flow::manifest::DEFAULT_INCLUDE_DIRS
            .iter()
            .map(|dir| (*dir).to_owned())
            .collect(),
        md_selector: kink_flow::manifest::DEFAULT_MD_SELECTOR.to_owned(),
        assume_joined: Vec::new(),
    }
}

/// `fuzz --matched RULE`, `fuzz --fired RULE` and `fuzz --refuted RULE` take a label or a suffix
/// of whole components of one, as a mutation's `rule` anchor does: a `RULE` that names exactly one emitted rule this way
/// is given to kink-flow as that rule's module-qualified label; anything else (`FILE:LINE`, a
/// compiled id, a name that matches no rule or several) is given unchanged, and kink-flow resolves
/// or refuses it with its own listing.
fn resolve_rule(command: &mut FlowCommand, emitted: &EmittedDefinition) {
    let FlowCommand::Fuzz { request, .. } = command else {
        return;
    };
    let (FuzzJobRequest::Rule { rule, .. } | FuzzJobRequest::Refuted { rule }) = &mut request.job
    else {
        return;
    };
    let matches = emitted
        .rules
        .iter()
        .filter(|candidate| {
            kink_flow::label_match(&candidate.label, &candidate.module, rule).is_some()
        })
        .collect::<Vec<_>>();
    if let [one] = matches.as_slice() {
        *rule = annotate::qualified(&one.label, &one.module);
    }
}

/// `command`'s document for a corpus refused before kink-flow ran: the verb's document of a
/// refused manifest, with the stage, reason and detail of the refusal.
fn refused(command: &FlowCommand, stage: &str, reason: &str, detail: &str) -> Value {
    refused_document(
        command.manifest_refused(&ManifestError::new("", detail)),
        stage,
        reason,
        detail,
    )
}

/// `document`, a verb's document of a refused manifest, with the stage, reason and detail of
/// the refusal.
fn refused_document(mut document: Value, stage: &str, reason: &str, detail: &str) -> Value {
    if let Some(spec) = document.get_mut("spec").and_then(Value::as_object_mut) {
        spec.insert("stage".into(), json!(stage));
        spec.insert("reason".into(), json!(reason));
        spec.insert("detail".into(), json!(detail));
    }
    if document.get("action").is_some() {
        document["action"] = json!(detail);
    }
    document
}

/// Print `document` as `output` asks, with kink-flow's exit status `status`.
fn finish(
    mut outcome: KinkOutcome,
    mut document: Value,
    status: u8,
    output: OutputFormat,
) -> KinkOutcome {
    // A lock `--locked` found stale: what would change, one line each, whatever the output; then
    // a record of an implementation's answer `--locked` found missing, or that cannot be written.
    outcome.notes.extend(
        kink_flow::lock::stale_lines(&document)
            .into_iter()
            .chain(kink_flow::answer_records::record_lines(&document))
            .map(|line| format!("krs kink: {line}")),
    );
    // What of the lock rests on a run the clock stopped, and each entry it kept unverified.
    outcome.notes.extend(
        kink_flow::clock::clock_lines(&document)
            .into_iter()
            .map(|line| format!("krs kink: {line}")),
    );
    // A mutation's expectation the run does not meet, or cannot confirm: one line each.
    outcome.notes.extend(
        kink_flow::report::expectation_lines(&document)
            .into_iter()
            .map(|line| format!("krs kink: {line}")),
    );
    // A kill whose premise a claim found contradicted past its point denies: one line each.
    outcome.notes.extend(
        kink_flow::report::contradicted_later_lines(&document)
            .into_iter()
            .map(|line| format!("krs kink: {line}")),
    );
    // `coverage --deny-assumed`: reachable assumed totalities rejected by the policy gate.
    outcome.notes.extend(
        kink_flow::coverage::denied_assumed_lines(&document)
            .into_iter()
            .map(|line| format!("krs kink: {line}")),
    );
    match output {
        OutputFormat::Json => outcome.json_owned(document, status),
        OutputFormat::SummaryJson => {
            kink_flow::coverage::compact(&mut document);
            outcome.json_owned(document, status)
        }
        OutputFormat::Text => match kink_flow::cli::text(&document) {
            Ok(mut text) => {
                text.extend(implementations::several_ends_line(&document));
                outcome.stdout = text.into_bytes();
                outcome.status = status;
                outcome
            }
            Err(message) => {
                outcome.notes.push(format!("krs kink: {message}"));
                outcome.status = EXIT_UNASKED;
                outcome
            }
        },
        OutputFormat::Verdicts => match kink_flow::verdicts(&document) {
            Ok(text) => {
                outcome.notes.extend(
                    kink_flow::verdicts::refusal_details(&document)
                        .into_iter()
                        .map(|detail| format!("krs kink: {detail}")),
                );
                outcome.stdout = text.into_bytes();
                outcome.status = status;
                outcome
            }
            Err(message) => {
                outcome.notes.push(format!("krs kink: {message}"));
                outcome.status = EXIT_UNASKED;
                outcome
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{Verb, command_files, layout_files, shown_lock};
    use serde_json::json;
    use std::path::{Path, PathBuf};

    /// A lock kink-flow named by its own path is shown by the root-relative one, in its `path`
    /// and at the head of a refused lock's `detail`; a lock of another path is left alone.
    #[test]
    fn a_lock_is_shown_by_its_root_relative_path() {
        let lock = ("/abs/root/kink.lock".to_owned(), "kink.lock".to_owned());
        let mut document = json!({"lock": {
            "path": "/abs/root/kink.lock",
            "status": "refused",
            "detail": "/abs/root/kink.lock: is not TOML",
        }});
        shown_lock(&mut document, &lock);
        assert_eq!(document["lock"]["path"], "kink.lock");
        assert_eq!(document["lock"]["detail"], "kink.lock: is not TOML");
        let mut other = json!({"lock": {"path": "elsewhere.lock", "detail": "elsewhere.lock: x"}});
        let before = other.clone();
        shown_lock(&mut other, &lock);
        assert_eq!(other, before);
    }

    fn strings(list: &[&str]) -> Vec<String> {
        list.iter().map(|arg| (*arg).to_owned()).collect()
    }

    /// `run --mutations`, `query --patterns` and `fuzz --templates` name the list kink-flow's
    /// verb takes as an operand, in place of the layout's; kink-flow's parser reads the rest.
    #[test]
    fn a_list_flag_names_the_list_kink_flow_takes_as_an_operand() {
        let corpus = Path::new("no-such-corpus");
        let (files, rest) = command_files(
            corpus,
            Verb::Run,
            &strings(&[
                "--full",
                "--mutations",
                "other.toml",
                "--output",
                "verdicts",
            ]),
            false,
        )
        .unwrap();
        assert_eq!(files.mutations, Some(PathBuf::from("other.toml")));
        assert_eq!(rest, strings(&["--full", "--output", "verdicts"]));

        let (files, rest) = command_files(
            corpus,
            Verb::Query,
            &strings(&["--patterns", "p.toml"]),
            false,
        )
        .unwrap();
        assert_eq!(files.patterns, Some(PathBuf::from("p.toml")));
        assert!(rest.is_empty());

        let (files, rest) = command_files(
            corpus,
            Verb::Fuzz,
            &strings(&["--templates", "t.toml", "--template", "a"]),
            false,
        )
        .unwrap();
        assert_eq!(files.templates, Some(PathBuf::from("t.toml")));
        assert_eq!(rest, strings(&["--template", "a"]));

        // check's flag is kink-flow's own, so it stays among the options.
        let (files, rest) = command_files(
            corpus,
            Verb::Check,
            &strings(&["--mutations", "m.toml"]),
            false,
        )
        .unwrap();
        assert_eq!(files.mutations, None);
        assert_eq!(rest, strings(&["--mutations", "m.toml"]));

        // Without the flag the layout's list stands.
        let (files, _) = command_files(corpus, Verb::Run, &[], false).unwrap();
        assert_eq!(files.mutations, Some(corpus.join("mutations")));

        assert!(command_files(corpus, Verb::Run, &strings(&["--mutations"]), false).is_err());
        assert!(
            command_files(
                corpus,
                Verb::Run,
                &strings(&["--mutations", "a", "--mutations", "b"]),
                false,
            )
            .is_err()
        );
    }

    /// A corpus whose manifest declares its patterns (`[[patterns]]`) has no layout pattern
    /// list, so kink-flow asks the declared patterns; one that declares none keeps the layout's
    /// `PATTERNS.toml` (for `query` also when it is missing, so that the refusal names it);
    /// `--patterns` names the list in either case.
    #[test]
    fn declared_patterns_replace_the_layouts_pattern_list() {
        let corpus =
            std::env::temp_dir().join(format!("krs-cli-declared-patterns-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&corpus);
        std::fs::create_dir_all(&corpus).unwrap();
        let layout = corpus.join("PATTERNS.toml");
        assert_eq!(
            layout_files(&corpus, Verb::Query, false).patterns,
            Some(layout.clone())
        );
        assert_eq!(layout_files(&corpus, Verb::Fuzz, false).patterns, None);
        std::fs::write(&layout, "").unwrap();
        assert_eq!(
            layout_files(&corpus, Verb::Fuzz, false).patterns,
            Some(layout.clone())
        );
        for verb in [Verb::Query, Verb::Fuzz] {
            assert_eq!(layout_files(&corpus, verb, true).patterns, None, "{verb:?}");
            let (files, _) = command_files(&corpus, verb, &[], true).unwrap();
            assert_eq!(files.patterns, None, "{verb:?}");
        }
        let (files, rest) = command_files(
            &corpus,
            Verb::Query,
            &strings(&["--patterns", "p.toml"]),
            true,
        )
        .unwrap();
        assert_eq!(files.patterns, Some(PathBuf::from("p.toml")));
        assert!(rest.is_empty());
        let _ = std::fs::remove_dir_all(&corpus);
    }
}
