//! Admission of a flow specification and its programs, through kink-corpus's admission
//! stages (`kink_corpus::admission`), with kink-corpus's stage names and refusal reasons.
//!
//! The order is kink-corpus's, without the stages that only a corpus manifest has (source
//! pins, solver profile, oracles), after the hook modules' load (stage `hook-modules`:
//! [`load_hook_modules`]), whose table every side is compiled for and loaded with: the
//! below-floor case check of the entry (stage
//! `refused-case`), the load (`kink_corpus::load_source`, which records every non-builtin file
//! read), the below-floor case check of every loaded file, the semantic-input canonical check,
//! the compile with its kompile warnings, the representation gate (TB-03), the declaration
//! census (VI-T13), the cells the programs' second slot compares (stage `result`:
//! [`crate::observed`]), the input backend, the rules of `[stop]` on that backend (stage `stop`,
//! reason `stop-unresolved`: each name must be the exact label of a rewrite rule of the
//! specification, or the observation the stop states is not defined on it), and the definition's
//! full critical-pair check on that backend (stage `assume-joined`: every name of `[spec]
//! assume_joined` must be byte-equal to the name of an undecided finding, kind, sentences and
//! digest, else it is refused with its reason; fz26 KINK-BASELINE-FINDINGS, KINK-FINDING-NAMES).
//! Then each program is admitted on
//! its own: its file is read inside the manifest's directory, its typed inputs are decoded by
//! the front end's [`InputDecoder`], its configuration is assembled, the concrete-state check and
//! the input check run, and its initial configuration must have a value on the baseline. A
//! refused program never stops the others.
//!
//! A case is an assignment of a value to each configuration variable: the program text binds
//! `$PGM` (a definition without `$PGM` takes none, and refuses one: `stray-program`), and each
//! other variable is bound by name, from K text (`variables`) or from a typed input (`inputs`).
//! Which variable a program binds is kink's convention, `$PGM`, only while no front end says
//! otherwise: a front end that knows the definition's main input reads the program's bytes
//! itself ([`InputDecoder::program`]) and says which variable they bind, as K text or as a term.
//! kink reads K text only; a typed input is a document of a front end's encoding, which only the
//! front end that knows the inputs' declared types can read, so kink asks that front end's
//! decoder for the term it denotes and binds the term. Without a decoder (a `FLOW.toml` read at
//! the K level) a program with `inputs` is refused (`typed-inputs`), except a case of a case
//! document (below). A case's expectation of a value is a document of the front end's encoding
//! of ends likewise, read by the manifest's renderer of ends, and refused without one
//! (`typed-expectation`; `crate::expect`), but at the K level, where a case states its end as K
//! patterns over the final configuration (`ends`), which kink lowers and matches itself
//! (`crate::expect::ends`).
//!
//! # Case documents at the K level
//!
//! A case is a program and its inputs whatever the front end; how the inputs are injected is the
//! front end's. At the K level (a flow with a K declaration, read without a decoder) they are K
//! texts parsed by the grammar, so a case of a case document binds configuration variables to
//! texts: each key of its `inputs` names a variable without `$` (`$` refused: one variable, one
//! spelling), and its value is the text, a string, or `{ "$file" = path }`, the text of a file
//! named relative to the file the case is written in and read inside the case root (refused at
//! `load`/`load-error` where it cannot be read, escapes the root or is no UTF-8, as a program file
//! is). `PGM` is the program text, read as a `[[program]]`'s `file` or `text` is, at the case's
//! `start_sort`; every other variable's text is read as a `variables` text is. Every value is
//! read before any file: one that is neither form is a typed value, refused as before
//! (`typed-inputs`). The texts enter the program digest and the assembly exactly as the
//! `[[program]]` with that program text and those `variables` ([`CaseInputs::texts`]), so the two
//! statements of one case are one program to every store. A listed or `files` program's `inputs`
//! stay typed, as its texts are `variables`.
//!
//! A `[[program]]` or `files` entry may state that its program must be rejected before it runs,
//! `expect = { rejected = "parse" }` or `{ rejected = "input" }` ([`RejectedStage`]). Admission
//! runs its stages in order (the program's bytes and each typed input read by the decoder, then
//! every K text parsed in assembly, then the checks of the initial configuration), and the program
//! is rejected at a stage where it is refused there for what the stage reads: `input` where the
//! decoder refuses its program's bytes or a typed input's document (not after a file the document
//! names failed to be read, and not for kink's own refusals of a binding), `parse` where a K text
//! it binds does not parse (not where the grammar gives no parser, `InputError::Grammar`, not where
//! k-rust leaves the parse undecided, `InputError::InferenceDisagreement` or
//! `InputError::LexingHalt`, nor where the program text is read at a `start_sort` no module
//! declares, at which no text parses). Such a
//! program is not refused: its statement is met ([`ProgramAdmission::rejected`]). One that
//! admission admits is not refused either: its statement is unmet, a finding about the
//! specification, which accepts what the corpus says it must not. One refused at the other stage
//! or for any other reason is refused as any program is, the refusal naming its statement, since
//! that refusal may be the corpus's own error. Either way it runs nothing: by its statement it has
//! no run, so it is left out of whether every program can be judged
//! ([`FlowAdmission::all_judgeable`]).
//!
//! A test's expected result is what the specification computes from its inputs. When the
//! baseline's initial configuration has no value (an input divides by zero, directly or through
//! a function), the specification computes no start, so the case has no expected result, and a
//! kill by it would be false. Admission runs the baseline to depth 0 and refuses such a case
//! (`initial-undefined`), whichever way its inputs are written.
//!
//! Beside the data facts, admission reads the definition exclusions of the input backend's load
//! ([`AdmittedSpec::exclusions`], kink-native `DefinitionExclusions::of`, as the campaign runner
//! reads them for every run), and for each admitted program whether every run of it on the
//! baseline is excluded before it runs a step ([`ProgramAdmission::exclusion`]): by the
//! definition exclusion, or by the exclusion of its initial configuration, read on its depth-0
//! run for the short-circuit reading. Neither refuses anything: a
//! program so excluded is admitted, `coverage` runs it and reports its class, and `check` fails
//! on it, since it cannot be judged on the baseline (README, `check`). A finding of the full
//! critical-pair check that `[spec] assume_joined` leaves unnamed refuses nothing either, and
//! `check` fails on it too, since no mutation can then have a verdict but `unknown`
//! ([`FlowAdmission::verdicts_possible`]).

use crate::evidence::Renderer;
pub use crate::exclusion::ExclusionScope;
use crate::manifest::{
    CaseRoot, Decoder, FlowManifest, Program, ProjectionKind, RecordCell, RejectedStage,
};
use crate::observed::{ResultProjection, result_projection};
use k_rust::{
    backend::Backend, k_rust_backend::definition::BackendDefinition, kast::Term, kore::ast::Pattern,
};
use kink_campaign::TestCase;
use kink_corpus::{
    CorpusSource, InputAssembler, InputError, InputGrammar, LoadedSource, ProgramSource,
    SourceFile, VariableInput,
    admission::{
        AdmissionRecord, AdmissionRefusal, below_floor_cases, check_initial_state,
        check_loaded_refused_cases, check_loaded_semantic_input, check_refused_cases,
        compile_definition_with, input_refusal, path_names_case, plain_one_value_refusal,
    },
    load_source,
    manifest::RefusedCase,
};
use kink_native::{
    CensusError, DeclarationCensus, NativeValidator, ValidatedDefinition,
    data::DataFacts,
    declaration_census,
    exclusion::{
        CeilMemo, DefinitionExclusions, Exclusion, state_references_implementation_chosen,
    },
    execution::{
        AdaptedExecution, ExecutionAdapter, ExecutionAdapterFailure, ExecutionBudget, HaltClass,
        READING_MODE, ReadingModeArg, RunStart, SolverProfile,
    },
};
use kink_patch::SemanticInput;
use serde_json::{Value, json};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    sync::{
        Arc, OnceLock,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

/// A front end's reading of typed inputs (the krs front end: the encoding derived from the
/// specification's declared types). kink never reads a typed input itself.
pub trait InputDecoder {
    /// The configuration variable (its K name, without `$`) and the term that `document`,
    /// written for the input `name`, denotes; `files` reads the files the document names, inside
    /// the manifest's directory. The term is bound as a value built without the parser: kink
    /// types it in the definition's grammar and refuses it when its sort is not at most the
    /// variable's, so a decoder that disagrees with the definition fails closed. The error is
    /// the reader's message, which admission reports as the refusal's detail (`input-value`).
    fn decode(
        &self,
        name: &str,
        document: &toml::Value,
        files: &mut dyn InputFiles,
    ) -> Result<(String, Term), String>;

    /// How a program's bytes bind, when the front end knows the definition's main input: the
    /// variable they bind and its value, read from `bytes`, the program's file (`name`, its path
    /// relative to the manifest's directory) or its inline text (`name` is `None`). `None` keeps
    /// kink's rule, under which the bytes are UTF-8 text bound to `$PGM`, and is the default, so a
    /// front end that does not implement this method binds every program as kink does. The
    /// error is the reader's message, which admission reports as the refusal's detail
    /// (`input-value`).
    fn program(&self, name: Option<&str>, bytes: &[u8]) -> Option<Result<ProgramBinding, String>> {
        let _ = (name, bytes);
        None
    }

    /// The declared default of each input with one that a case binding exactly `bound` (K names
    /// without `$`) gives no value: the configuration variable's K name (without `$`) and the
    /// KORE value the front end lowered with the definition at the variable's declared sort, which
    /// kink binds as that value, so the case is the one that binds the default by hand. A case
    /// that binds an input replaces its default whole. The default method knows none, as a K
    /// definition declares none. The error is the reader's message, which admission reports as
    /// the refusal's detail (`input-value`).
    fn defaults(&self, bound: &BTreeSet<String>) -> Result<Vec<(String, Pattern)>, String> {
        let _ = bound;
        Ok(Vec::new())
    }
}

/// What a program binds, as a front end reads its bytes ([`InputDecoder::program`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProgramBinding {
    /// K text, read at the variable's sort: as a program where the variable is `$PGM` (at the
    /// program's `start_sort`, or the start position of `$PGM`'s sort), and as `variables` text
    /// of the variable otherwise.
    Text {
        /// The configuration variable's K name, with or without `$`.
        variable: String,
        text: String,
    },
    /// A term built without the parser, which kink binds as it binds a decoded typed input.
    Term {
        /// The configuration variable's K name, with or without `$`.
        variable: String,
        term: Term,
    },
}

/// Where a decoder reads the files a typed input names. "The manifest's directory" below is the
/// flow's case root: the root `[corpus]` names where the manifest has one
/// ([`crate::manifest::CaseRoot`]), which messages then name instead.
pub trait InputFiles {
    /// The bytes of `path`, relative to the directory of the file `from` (a name this method
    /// returned before), or to the manifest's directory when `from` is `None`, with the file's
    /// name: its path relative to the manifest's directory once links are resolved, the name
    /// messages, parse locations and a decoder's cycle detection use (one file has one name,
    /// however it is reached). The path names the file the operating system resolves it to, as
    /// a program file's does; an absolute path, or one whose file lies outside the manifest's
    /// directory, is refused.
    fn read(&mut self, from: Option<&str>, path: &str) -> Result<(String, Vec<u8>), String>;
}

/// The files of a flow's case root, read by the rule a program file is read by
/// ([`read_program`]): the path is resolved by the operating system, links and `..` included,
/// and the file it resolves to must lie inside the canonical case root `root` (the root
/// `[corpus]` names, else the manifest's directory, which the rest of this module's
/// documentation calls it).
pub(crate) struct ManifestFiles<'a> {
    pub(crate) root: &'a CaseRoot,
    /// The case document the inputs were written in (`Program::case`, its path as matched),
    /// whose directory as written a path named by no other file is relative to, as `krs run
    /// --case` reads it, or the file a named case is written in where the document includes it
    /// (`Program::case_file`, a name this reader gave); `None`: the manifest's directory. A path
    /// named from another file is relative to that file's name, links resolved.
    pub(crate) document: Option<&'a str>,
}

impl CaseRoot {
    /// The reader of the files a case names, whose paths named by no other file are relative to
    /// the directory of `document` as written ([`ManifestFiles::document`]); the tree is
    /// canonical ([`Self::canonical`]).
    pub(crate) fn files<'a>(&'a self, document: Option<&'a str>) -> ManifestFiles<'a> {
        ManifestFiles {
            root: self,
            document,
        }
    }

    /// The reader of the files `program`'s case names: relative to the file it is written in.
    pub(crate) fn case_files<'a>(&'a self, program: &'a Program) -> ManifestFiles<'a> {
        self.files(program.case_file.as_deref().or(program.case.as_deref()))
    }
}

impl InputFiles for ManifestFiles<'_> {
    fn read(&mut self, from: Option<&str>, path: &str) -> Result<(String, Vec<u8>), String> {
        if Path::new(path).has_root() || Path::new(path).is_absolute() {
            return Err(format!(
                "{path} is absolute: name a file by its path relative to {}",
                self.root.name
            ));
        }
        let base = from
            .or(self.document)
            .and_then(|from| Path::new(from).parent())
            .unwrap_or_else(|| Path::new(""));
        let written = base.join(path);
        let shown = written.to_string_lossy().replace('\\', "/");
        let resolved = fs::canonicalize(self.root.directory.join(&written))
            .map_err(|e| format!("cannot read {shown}: {e}"))?;
        let Ok(name) = resolved.strip_prefix(&self.root.directory) else {
            return Err(format!("{shown} escapes {}", self.root.name));
        };
        let name = name.to_string_lossy().replace('\\', "/");
        let bytes = fs::read(&resolved).map_err(|e| format!("cannot read {name}: {e}"))?;
        Ok((name, bytes))
    }
}

/// A program's inputs as admission reads them: its program text and its typed inputs decoded.
/// Its program digest is computed from it (`digest::program_digest`), and its test case is
/// assembled from it ([`InputSession::test_case`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseInputs {
    /// The text bound to `$PGM`: its file's text, or its inline text; `None` for a program-less
    /// case and for a program the front end binds otherwise ([`Self::bound`]).
    pub text: Option<String>,
    /// Each typed input as the front end's decoder read it: the configuration variable's K name
    /// (without `$`) and the term it is bound to, sorted by name.
    pub typed: Vec<(String, Term)>,
    /// The program, where the front end's decoder binds it otherwise than as `$PGM` text
    /// ([`InputDecoder::program`]): to another variable, or as a term.
    pub bound: Option<BoundProgram>,
    /// Each declared default the case takes, as the front end's decoder gives it
    /// ([`InputDecoder::defaults`]): the configuration variable's K name (without `$`) of an
    /// input the case binds no value for, and its default's KORE value, sorted by name.
    pub defaults: Vec<(String, Pattern)>,
    /// Each configuration variable a case document binds by K text at the K level (module
    /// documentation, "Case documents at the K level"), `PGM` aside, which is [`Self::text`]: its
    /// K name (without `$`) and its text, sorted by name. They are read as a program's
    /// `variables` are, beside them ([`text_variables`]). Empty for every other program.
    pub texts: Vec<(String, String)>,
}

/// A program the front end bound otherwise than as `$PGM` text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundProgram {
    /// The configuration variable's K name, without `$`.
    pub variable: String,
    /// Its value: K text read at the variable's sort, or a term.
    pub value: VariableInput,
    /// The SHA-256 of the program's bytes (its file's, or its inline text's), which the program
    /// digest holds as a program text's ([`crate::digest::program_payload`]).
    pub sha256: kink_patch::Sha256Digest,
}

impl CaseInputs {
    /// The inputs of a program with the text `text` and no typed inputs.
    #[must_use]
    pub fn text(text: impl Into<String>) -> Self {
        Self {
            text: Some(text.into()),
            typed: Vec::new(),
            bound: None,
            defaults: Vec::new(),
            texts: Vec::new(),
        }
    }
}

impl From<&str> for CaseInputs {
    fn from(text: &str) -> Self {
        Self::text(text)
    }
}

/// The record name of a flow specification in its [`AdmissionRecord`].
pub const SPEC_RECORD_NAME: &str = "spec";

/// An admitted specification.
#[derive(Clone, Debug)]
pub struct AdmittedSpec {
    pub loaded: LoadedSource,
    pub semantic_input: SemanticInput,
    pub compiled: ValidatedDefinition,
    /// The validator the specification was compiled with; its baseline compile is memoised.
    pub validator: NativeValidator,
    /// The baseline's full critical-pair check under `[spec] assume_joined`, computed once, on
    /// the input backend (`Backend::from_definition` of the compile, the route kink runs it on;
    /// fz26 KINK-BASELINE-FINDINGS). While a finding is left no end is data, so no mutation can
    /// be killed (`baseline-findings`), no comparable program can kill, no query `no` is given,
    /// and `check` fails ([`FlowAdmission::verdicts_possible`]).
    pub data: DataFacts,
    /// The definition exclusions of the input backend's load (kink-native
    /// `DefinitionExclusions::of` of the compiled KORE and the definition the backend selected
    /// for the main module), the facts the campaign runner reads for every baseline run: while
    /// [`DefinitionExclusions::definition_exclusion`] holds, every run on the specification is
    /// excluded, so no program can be judged on it, and `check` fails. Read once, beside `data`,
    /// from what admission already loaded.
    pub exclusions: DefinitionExclusions,
    /// What every program's second slot compares: the cells the specification does not declare
    /// unobservable, narrowed to the cells the projections compare (`FlowManifest::record_cells`;
    /// stage `result`; [`crate::observed`]).
    pub result: ResultProjection,
    /// What each declared `end` projection of a K flow compares, by name: the second slot over
    /// its own `compare` (every observable cell without one), computed as [`Self::result`] is,
    /// which `run` judges a kill under that projection with ([`crate::projected`]); `Err` holds
    /// why the projection's cells name no comparison of the configuration. Empty for a flow a
    /// front end bound (its projections name cells in the front end's spelling, which the front
    /// end compares itself, `crate::compare::Vocabulary::compare_ends`) and for a flow that
    /// declares no projection.
    pub projections: BTreeMap<String, Result<ResultProjection, String>>,
    /// The skeleton of the condition of every authored sentence behind a guarded rewrite rule or
    /// function equation (kink-native `coverage::guard_skeletons`), read once from the input
    /// backend's load: a guard's nodes, whether or not a program entered it, so that the
    /// requirements a guard states are a function of the definition ([`crate::coverage`]).
    /// `Err` holds why the backend's definition could not be selected to read them; a sentence
    /// whose skeleton cannot be read is listed with its reason (`unreadable`).
    pub guard_skeletons: Result<kink_native::coverage::GuardSkeletons, String>,
    /// What the definition says of its syntax (kink-native `coverage::syntax_facts`): its
    /// constructors, and the symbols each authored sentence's axioms inspect and build, read once
    /// from the input backend's load, so that the syntax family's universe and the static part of
    /// what a fired sentence touched are functions of the definition ([`crate::coverage`]).
    /// `Err` holds why the backend's definition could not be selected to read them.
    pub syntax: Result<kink_native::coverage::SyntaxFacts, String>,
    /// The definition the input backend selected for the main module, the one every program runs
    /// on, kept for what a command reads of it only when asked: the may-follow graph of the rule
    /// windows family (kink-native `coverage::may_follow`), which a coverage document of depth
    /// above 1 reads ([`crate::coverage`]). `Err` holds why it could not be selected.
    pub definition: Result<Arc<BackendDefinition>, String>,
    /// Under `[observe]`, the cells the runs compare their states up to where they look for a
    /// return, and why each other candidate cell is kept (kink-campaign `CycleCells`; Foldiboy
    /// round 4, R4-2), the baseline's; `Err` holds why it could not be read. `None` without
    /// `[observe]`, where no run keeps states.
    pub cycle_cells: Option<Result<kink_campaign::CycleCells, String>>,
    /// A K flow's declared ends (`[[end]]`), resolved against [`Self::definition`], which give
    /// the class of each end where no rule applies ([`crate::declared_ends`]); `None` where the
    /// flow declares none (a flow a front end binds is refused one, stage `ends`).
    pub ends: Option<Arc<crate::declared_ends::KEnds>>,
    /// Which admission produced this specification; the [`ProgramInputs`] admitted beside it
    /// carry the same value, and only this specification opens a session on them.
    admission: AdmissionId,
}

/// The identity of one admission (`admit_spec_with` call): unique within the process, shared
/// by its [`AdmittedSpec`] (and the specification's clones) and its [`ProgramInputs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AdmissionId(u64);

impl AdmissionId {
    fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// The admission of one program.
#[derive(Clone, Debug)]
pub struct ProgramAdmission {
    pub id: String,
    /// The program's concrete initial configuration as a test case with no oracles (the
    /// caller chooses the oracles), or the refusal.
    pub outcome: Result<TestCase, AdmissionRefusal>,
    /// For an admitted program, why every run of it on the baseline is excluded, when that is
    /// known before it runs any step ([`InputSession::exclusion`], and its depth-0 run for the
    /// short-circuit reading); `None` for a refused program.
    pub exclusion: Option<ProgramExclusion>,
    /// The program's `expectation` member in the check document, when it has an expectation its
    /// flow checks (`expect`, or one scoped to its definition) and the command checked it
    /// (`crate::expect`: `check` checks it against the program's current result record); `None`
    /// otherwise.
    pub expectation: Option<serde_json::Value>,
    /// The case's `provenance` ([`crate::manifest::Provenance`]), which the check document shows
    /// beside the row; `None` for a program without one.
    pub provenance: Option<crate::manifest::Provenance>,
    /// The check document's warnings about the case (`unread-scope`,
    /// [`crate::check::unread_scopes`]); empty for a program `check` warns nothing about.
    pub warnings: Vec<crate::check::CaseWarning>,
    /// The stage of a program whose entry states that it must be rejected before it runs
    /// (`Program::rejected`), when admission decided the statement (module documentation): met,
    /// where `outcome` is the refusal that rejected it at that stage, or unmet, where `outcome` is
    /// its test case; `expectation` says which. `None` for every other program, one with a
    /// statement that admission refused otherwise included. Such a program is not refused, and
    /// runs nothing.
    pub rejected: Option<RejectedStage>,
}

impl ProgramAdmission {
    /// Whether the program can be judged on the baseline as far as admission shows without
    /// running a step of it: it is admitted, no exclusion holds for every run of it, and it states
    /// no rejection before its run (which gives it none).
    pub fn judgeable(&self) -> bool {
        self.outcome.is_ok() && self.exclusion.is_none() && self.rejected.is_none()
    }

    /// Whether admission refused the program: it is not admitted, and it is not a program
    /// rejected at the stage its entry states.
    pub fn refused(&self) -> bool {
        self.outcome.is_err() && self.rejected.is_none()
    }
}

/// Why every run of an admitted program on the baseline is excluded (kink-native `exclusion`: a
/// run that is no evidence), read without running a step of it: the specification's definition
/// exclusion, else the exclusion of the program's initial configuration (a hook whose value the
/// definition leaves open, or a function whose value depends on the short-circuit reading where
/// the normalization of that configuration, the depth-0 run every run starts with, lists a
/// reading that counts against it). The campaign runner excludes the program's baseline run for
/// this reason, unless a reason only the run shows comes first (a timeout, a stack stop, a
/// contradicted claim, a value the definition leaves open).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgramExclusion {
    pub exclusion: Exclusion,
    pub scope: ExclusionScope,
}

impl ProgramExclusion {
    /// Why the program cannot be judged, in the reader's words (`crate::exclusion`).
    #[must_use]
    pub fn detail(&self) -> String {
        crate::exclusion::program_detail(self.exclusion, self.scope)
    }
}

/// The admission of a whole manifest. A refused specification has no programs.
#[derive(Clone, Debug)]
pub struct FlowAdmission {
    pub record: AdmissionRecord,
    pub spec: Option<AdmittedSpec>,
    pub programs: Vec<ProgramAdmission>,
    /// The manifest's stop as documents name it (`FlowManifest::stop_value`), whether or not the
    /// specification is admitted; `None` without `[stop]`.
    pub stop: Option<serde_json::Value>,
    /// The manifest's observation declaration as documents name it
    /// (`FlowManifest::observe_value`), whether or not the specification is admitted; `None`
    /// without `[observe]`.
    pub observe: Option<serde_json::Value>,
    /// The manifest's projections as documents name them (`FlowManifest::projections_value`),
    /// whether or not the specification is admitted; `None` when it declares none.
    pub projections: Option<serde_json::Value>,
    /// The other flows a `check` names (`check FLOW.toml FLOW.toml...`), each read or refused ([`crate::check::FlowsGiven`]);
    /// `None` when the command names none.
    pub with: Option<crate::check::FlowsGiven>,
    /// Each definition-sourced metric projection's cases judged against their accepted
    /// baselines, as the check document names them (`crate::check::definition_metrics`); `None`
    /// where the flow declares none, or where the command reads none (every command but
    /// `check`).
    pub definition_metrics: Option<serde_json::Value>,
}

impl FlowAdmission {
    /// The specification is admitted and no program is refused ([`ProgramAdmission::refused`]):
    /// a program rejected before it runs, whether or not at the stage it states, counts as
    /// admitted when admission decided its statement.
    pub fn all_admitted(&self) -> bool {
        self.spec.is_some() && !self.programs.iter().any(ProgramAdmission::refused)
    }

    /// The specification is admitted and every program can be judged on the baseline as far as
    /// admission shows ([`ProgramAdmission::judgeable`]): no program is refused, and no exclusion
    /// holds for every run of one, the definition exclusion included. A program whose statement
    /// that it is rejected before it runs admission decided is left out: by its statement it has
    /// no run to judge.
    pub fn all_judgeable(&self) -> bool {
        self.spec.is_some()
            && self
                .programs
                .iter()
                .filter(|program| program.rejected.is_none())
                .all(ProgramAdmission::judgeable)
    }

    /// No fact known before any mutant runs makes a verdict impossible: every program can be
    /// judged on the baseline ([`Self::all_judgeable`]), and the baseline has data under
    /// `[spec] assume_joined` (kink-native `DataFacts::has_data` of [`AdmittedSpec::data`]: no
    /// finding is left unnamed and the check read the whole definition), without which `run`
    /// makes every mutation with a program to run `unknown` (`baseline-findings`) and `query`
    /// gives no `no`. `check` exits 0 exactly when this holds (and, with `--mutations`, the list
    /// is not refused).
    pub fn verdicts_possible(&self) -> bool {
        self.all_judgeable() && self.spec.as_ref().is_some_and(|spec| spec.data.has_data())
    }
}

/// Admit the manifest's specification and then each of its programs.
pub fn admit(manifest: &FlowManifest) -> FlowAdmission {
    let (record, admitted) = admit_spec(manifest);
    let Some((spec, mut inputs)) = admitted else {
        return FlowAdmission {
            record,
            spec: None,
            programs: Vec::new(),
            stop: manifest.stop_value(),
            observe: manifest.observe_value(),
            projections: manifest.projections_value(),
            with: None,
            definition_metrics: None,
        };
    };
    let mut session = inputs.session(&spec);
    let programs = manifest
        .programs
        .iter()
        .map(|program| session.admit(program))
        .collect();
    FlowAdmission {
        record,
        spec: Some(spec),
        programs,
        stop: manifest.stop_value(),
        observe: manifest.observe_value(),
        projections: manifest.projections_value(),
        with: None,
        definition_metrics: None,
    }
}

/// Admit the manifest's specification alone: its record (refused or not) and, when it is
/// admitted, the specification with the means to admit its programs one at a time.
pub fn admit_spec(
    manifest: &FlowManifest,
) -> (AdmissionRecord, Option<(AdmittedSpec, ProgramInputs)>) {
    admit_spec_with(manifest, &mut |_, side| declaration_census(side))
}

/// Persistent memo context for baseline admission ([`admit_spec_cached`]): reuses and persists
/// `.kink-flow/memo/baseline/<spec>.bin` (compiled baseline KORE + execution definition) and
/// `.kink-flow/memo/census/<spec>.json` (declaration census).
#[derive(Clone, Copy, Debug)]
pub struct AdmissionCache<'a> {
    pub cache: &'a Path,
    /// When `true`, existing memos may be read, but nothing is written to `cache` (`check`,
    /// `admit`).
    pub read_only: bool,
    /// When `true`, memos are never used for decisions and never written; live results are
    /// compared against any stored memos and differences are pushed to `mismatches`.
    pub verify: bool,
}

/// Admit `manifest`'s specification using persistent baseline compile and declaration census
/// memos in `cache` (when enabled by `memo`, tier-1 eligibility, and a known evaluation identity).
pub fn admit_spec_cached(
    manifest: &FlowManifest,
    cache: Option<AdmissionCache<'_>>,
    memo_use: crate::memo::MemoUse,
    mismatches: &mut Vec<Value>,
) -> (AdmissionRecord, Option<(AdmittedSpec, ProgramInputs)>) {
    let memo_build = match (
        cache,
        memo_use,
        crate::search::tier1_refusal(
            kink_native::execution::SolverProfile::BUILD,
            manifest.budget.backend_options(),
        ),
        crate::evaluation::evaluation_identity(),
    ) {
        (Some(cache), crate::memo::MemoUse::On, None, Ok(build)) => Some((cache, build)),
        _ => None,
    };
    let mut record = AdmissionRecord::new(SPEC_RECORD_NAME);
    let mut census_mismatch = None;
    let mut baseline_mismatch = None;
    let admitted = admit_definition(
        manifest,
        &mut record,
        memo_build,
        &mut baseline_mismatch,
        &mut |loaded, side| {
            let Some((cache, build)) = memo_build else {
                return declaration_census(side);
            };
            let spec = crate::digest::spec_digest(manifest, &loaded.files);
            let (key, path) = (
                crate::memo::census_key(spec, build, manifest.budget),
                crate::memo::census_path(cache.cache, spec),
            );
            let stored = crate::memo::read_census(&path, &key);
            if !cache.verify
                && let Some(census) = stored
            {
                return Ok(census);
            }
            let live = declaration_census(side);
            match (&live, stored) {
                (Ok(census), None) if !cache.verify && !cache.read_only => {
                    let store = kink_corpus::Store::new(cache.cache);
                    crate::memo::write_census(&store, &path, &key, census);
                }
                (live, Some(stored)) if live.as_ref().ok() != Some(&stored) => {
                    census_mismatch = Some(json!({
                        "mutation": null,
                        "program": null,
                        "cached": {"census": stored.value()},
                        "live": {"census": live.as_ref().map_or_else(
                            |e| json!({"error": e.to_string()}),
                            DeclarationCensus::value,
                        )},
                    }));
                }
                _ => {}
            }
            live
        },
    );
    if let Some(mismatch) = baseline_mismatch {
        mismatches.push(mismatch);
    }
    if let Some(mismatch) = census_mismatch {
        mismatches.push(mismatch);
    }
    finish_admission(manifest, record, admitted)
}

/// [`admit_spec`] whose declaration census of the compiled baseline is `census` (given the
/// admitted load and the compile): kink-native `declaration_census`, or `run`'s census memo of it
/// (re-pin L1-4, `memo`), which gives the same census.
pub fn admit_spec_with(
    manifest: &FlowManifest,
    census: &mut dyn FnMut(
        &LoadedSource,
        &ValidatedDefinition,
    ) -> Result<DeclarationCensus, CensusError>,
) -> (AdmissionRecord, Option<(AdmittedSpec, ProgramInputs)>) {
    let mut record = AdmissionRecord::new(SPEC_RECORD_NAME);
    let mut ignored = None;
    let admitted = admit_definition(manifest, &mut record, None, &mut ignored, census);
    finish_admission(manifest, record, admitted)
}

fn finish_admission(
    manifest: &FlowManifest,
    mut record: AdmissionRecord,
    admitted: Result<(AdmittedSpec, Backend), AdmissionRefusal>,
) -> (AdmissionRecord, Option<(AdmittedSpec, ProgramInputs)>) {
    match admitted {
        Ok((spec, backend)) => {
            let inputs = ProgramInputs {
                admission: spec.admission,
                root: case_root(manifest),
                backend,
                grammar: OnceLock::new(),
                decoder: manifest.input_decoder.clone(),
                renderer: manifest.end_renderer.clone(),
                case_texts: manifest.definition.is_none(),
                ends: manifest.definition.is_none().then(|| {
                    crate::expect::ends::EndsReader::new(
                        manifest.spec.main_module.clone(),
                        manifest.budget,
                    )
                }),
                time: Duration::from_millis(manifest.budget.time_ms),
            };
            (record, Some((spec, inputs)))
        }
        Err(refusal) => {
            record.refusal = Some(refusal);
            (record, None)
        }
    }
}

/// Admits the programs of an admitted specification, one at a time and in any order, through
/// an [`InputSession`]: the manifest's canonical directory, the input check's backend, and the
/// specification's input grammar, built on the first program assembled.
pub struct ProgramInputs {
    /// The admission these inputs came from; only its [`AdmittedSpec`] opens a session.
    admission: AdmissionId,
    /// The canonical case root, which programs, case documents and their files are read
    /// inside.
    root: Result<CaseRoot, AdmissionRefusal>,
    backend: Backend,
    /// The input grammar of the specification of `admission`, the only one sessions accept,
    /// so it outlives every session. Stored in `OnceLock` so parallel baseline workers share it
    /// read-only without rebuilding it per thread.
    grammar: OnceLock<Result<InputGrammar, InputError>>,
    /// The manifest's front-end decoder of typed inputs.
    decoder: Decoder,
    /// The manifest's front-end renderer of ends, which reads expectations.
    renderer: Renderer,
    /// Whether the flow has a K declaration, whose case documents bind K texts where no decoder
    /// reads their inputs (module documentation, "Case documents at the K level").
    case_texts: bool,
    /// A K flow's reader of expectations, which reads them as K patterns over the end where the
    /// manifest has no renderer of ends (`crate::expect::ends`); `None` for a flow without a K
    /// declaration.
    ends: Option<crate::expect::ends::EndsReader>,
    /// The time bound of one program run (`[budget] time_ms`), which bounds the depth-0 run
    /// that decides whether a program's initial configuration has a value.
    time: Duration,
}

impl ProgramInputs {
    /// How these inputs read a K flow's expectations without a specification: their form only
    /// (`crate::expect::Level`).
    fn level(&self) -> crate::expect::Level<'_> {
        match self.ends {
            Some(_) => crate::expect::Level::Ends(None),
            None => crate::expect::Level::Front,
        }
    }

    /// The program's inputs ([`read_inputs`]). Holding no specification, it reads a K flow's
    /// expectation for its form only, and lowers none of its patterns: a session's
    /// ([`InputSession::read`], [`InputSession::admit`]) admits a program.
    pub fn read(&self, program: &Program) -> Result<CaseInputs, AdmissionRefusal> {
        read_inputs(
            &self.root,
            (&self.decoder, self.case_texts),
            (&self.renderer, self.level()),
            program,
        )
    }

    /// The declared defaults a case that binds exactly `bound` (K names without `$`) takes, by
    /// the manifest's decoder ([`InputDecoder::defaults`]), sorted by name; none without a
    /// decoder. The error is the decoder's message.
    pub fn defaults(&self, bound: &BTreeSet<String>) -> Result<Vec<(String, Pattern)>, String> {
        decoder_defaults(&self.decoder, bound)
    }

    /// k-rust's whole-text answer about the definition the input backend loaded (the compiled
    /// KORE text, `Backend::from_definition`, for the main module): a report only, which reads
    /// the whole theory once, so a command asks it once per loaded definition, before any
    /// program runs ([`crate::whole_text`]).
    pub fn whole_text(&self) -> crate::whole_text::WholeText {
        crate::whole_text::WholeText::of(&self.backend)
    }

    /// A session that admits programs of `spec`, which must be the specification these inputs
    /// were admitted with (the other half of the pair `admit_spec` returned, or a clone of
    /// it): the input grammar is a function of the specification, and these inputs keep the
    /// one they built for it.
    ///
    /// # Panics
    ///
    /// If `spec` comes from another admission: initial states assembled with another
    /// specification's grammar would be wrong inputs, not a refusal.
    pub fn session<'a>(&'a mut self, spec: &'a AdmittedSpec) -> InputSession<'a> {
        assert_eq!(
            spec.admission, self.admission,
            "ProgramInputs::session: the specification is not the one these inputs were \
             admitted with (pass the AdmittedSpec that admit_spec returned beside them)"
        );
        InputSession {
            spec,
            root: &self.root,
            backend: &mut self.backend,
            grammar: &self.grammar,
            decoder: &self.decoder,
            renderer: &self.renderer,
            case_texts: self.case_texts,
            ends: self.ends.as_ref(),
            time: self.time,
            assembler: None,
            ceil_memo: CeilMemo::default(),
            reading_mode: READING_MODE,
        }
    }
}

/// A program's inputs: its text, its file read inside the manifest's directory (stage `load`,
/// reason `load-error`) or its inline text, and each of its typed inputs decoded by the
/// manifest's decoder (stage `inputs`: reason `typed-inputs` without a decoder, `input-value`
/// for a document the decoder refuses or a variable bound twice: by an input and `variables`, by
/// two inputs, or the program's variable by an input or `variables`). A decoder that binds the
/// program ([`InputDecoder::program`]) reads its bytes; one that refuses them, or binds them
/// otherwise than as `$PGM` text on a program with a `start_sort` (which reads `$PGM` text
/// only), refuses the program (`inputs`/`input-value`). Without a decoder, or where it keeps
/// kink's rule, the bytes are UTF-8 text bound to `$PGM`. A program with an expectation its flow
/// checks (`expect`, or the one its `expect_for` scopes to the flow's definition) is refused
/// where the renderer of ends refuses one (`inputs`/`expectation-value`), and without one where
/// it is no K flow's expectation of K patterns (`inputs`/`typed-expectation` for an expectation
/// of a value, `inputs`/`expectation-value` for a list of patterns not written or not lowered as
/// one; `crate::expect`).
fn read_inputs(
    root: &Result<CaseRoot, AdmissionRefusal>,
    decoder: (&Decoder, bool),
    renderer: (&Renderer, crate::expect::Level<'_>),
    program: &Program,
) -> Result<CaseInputs, AdmissionRefusal> {
    read_inputs_staged(root, decoder, renderer, program).map_err(|refused| refused.refusal)
}

/// [`read_inputs`], its refusal saying whether it rejects the program at the stage `input`.
fn read_inputs_staged(
    root: &Result<CaseRoot, AdmissionRefusal>,
    decoder: (&Decoder, bool),
    (renderer, level): (&Renderer, crate::expect::Level<'_>),
    program: &Program,
) -> Result<CaseInputs, Refused> {
    let inputs = read_typed_inputs(root, decoder, program)?;
    if !crate::expect::expectations(program).is_empty() {
        crate::expect::admit_expectation(renderer, level, &root.clone()?, program)?;
    }
    Ok(inputs)
}

/// A refusal of a program's admission, with the stage it rejects the program at where it is one
/// a `[[program]]` entry may state (module documentation): `input` for the decoder's refusal of
/// the program's bytes or of a typed input's document, `parse` for a K text that does not parse;
/// `None` for every other refusal.
#[derive(Debug)]
struct Refused {
    refusal: AdmissionRefusal,
    stage: Option<RejectedStage>,
}

impl From<AdmissionRefusal> for Refused {
    fn from(refusal: AdmissionRefusal) -> Self {
        Self {
            refusal,
            stage: None,
        }
    }
}

/// The file reader a decoder is handed, recording whether a read failed: a decoder's refusal
/// after one is about a file the document names (missing, or outside the case root), not about
/// the input's value, so it rejects nothing at the stage `input`.
struct WatchedFiles<'a> {
    files: ManifestFiles<'a>,
    failed: bool,
}

impl InputFiles for WatchedFiles<'_> {
    fn read(&mut self, from: Option<&str>, path: &str) -> Result<(String, Vec<u8>), String> {
        let read = self.files.read(from, path);
        self.failed |= read.is_err();
        read
    }
}

/// [`read_inputs`] without the expectation; `case_texts` beside the decoder says whether the flow
/// has a K declaration, whose case documents bind K texts without a decoder ([`case_texts`]).
fn read_typed_inputs(
    root: &Result<CaseRoot, AdmissionRefusal>,
    (decoder, case_texts): (&Decoder, bool),
    program: &Program,
) -> Result<CaseInputs, Refused> {
    let root = root.clone()?;
    let refusal = |detail: String, stage: Option<RejectedStage>| Refused {
        refusal: AdmissionRefusal {
            stage: "inputs".into(),
            reason: "input-value".into(),
            detail,
        },
        stage,
    };
    let value_refusal = |detail: String| refusal(detail, None);
    let (text, bound) = match &program.source {
        None => (None, None),
        Some(source) => {
            let (name, bytes) = match source {
                ProgramSource::Text(text) => (None, Cow::Borrowed(text.as_bytes())),
                ProgramSource::File(name) => {
                    (Some(name.as_str()), Cow::Owned(read_program(&root, name)?))
                }
            };
            let described = || {
                name.map_or_else(
                    || "the program text".to_owned(),
                    |name| format!("the program file {name}"),
                )
            };
            match decoder
                .get()
                .and_then(|decoder| decoder.program(name, &bytes))
            {
                None => (Some(program_text(source, bytes)?), None),
                Some(Err(message)) => {
                    // The decoder refuses the program's bytes at its main input's type.
                    return Err(refusal(
                        format!("{}: {message}", described()),
                        Some(RejectedStage::Input),
                    ));
                }
                Some(Ok(binding)) => {
                    let (variable, value) = match binding {
                        ProgramBinding::Text { variable, text } => {
                            (variable, VariableInput::Text(text))
                        }
                        ProgramBinding::Term { variable, term } => {
                            (variable, VariableInput::Term(term))
                        }
                    };
                    let variable = variable.strip_prefix('$').unwrap_or(&variable).to_owned();
                    match value {
                        VariableInput::Text(text) if variable == "PGM" => (Some(text), None),
                        value => {
                            if program.start_sort.is_some() {
                                return Err(value_refusal(format!(
                                    "{} binds ${variable}, and a start_sort reads $PGM text \
                                     only; give no start_sort",
                                    described(),
                                )));
                            }
                            if program.variables.iter().any(|(written, _)| {
                                written.strip_prefix('$').unwrap_or(written) == variable
                            }) {
                                return Err(value_refusal(format!(
                                    "{} binds ${variable}, which `variables` binds too; bind it once",
                                    described()
                                )));
                            }
                            let sha256 = kink_patch::sha256(&bytes);
                            (
                                None,
                                Some(BoundProgram {
                                    variable,
                                    value,
                                    sha256,
                                }),
                            )
                        }
                    }
                }
            }
        }
    };
    // The variable the program binds, with how a refusal names the program.
    let program_variable = match (&text, &bound) {
        (Some(_), _) => Some(("PGM", "the program text")),
        (None, Some(bound)) => Some((bound.variable.as_str(), "the program")),
        (None, None) => None,
    };
    if program.inputs.is_empty() {
        let defaults = case_defaults(
            decoder,
            program,
            program_variable,
            &BTreeMap::<String, ()>::new(),
        )?;
        return Ok(CaseInputs {
            text,
            typed: Vec::new(),
            bound,
            defaults,
            texts: Vec::new(),
        });
    }
    let Some(decoder_ref) = decoder.get() else {
        if case_texts && program.case.is_some() {
            return self::case_texts(&root, program);
        }
        return Err(AdmissionRefusal {
            stage: "inputs".into(),
            reason: "typed-inputs".into(),
            detail: "typed inputs are read by the front end that knows the inputs' declared types \
                     (the krs front end, `krs kink`); at the K level bind K text under `variables`"
                .into(),
        }
        .into());
    };
    if program.case.is_some() && program.start_sort.is_some() {
        return Err(value_refusal(
            "the case's start_sort reads its program text, `PGM` in `inputs`, at the K level; \
             the front end reads its inputs as typed values, so give no start_sort"
                .to_owned(),
        ));
    }
    let mut files = WatchedFiles {
        files: root.case_files(program),
        failed: false,
    };
    // By K name, with the input name each came from.
    let mut typed = BTreeMap::<String, (String, Term)>::new();
    for (name, document) in &program.inputs {
        files.failed = false;
        let (variable, term) =
            decoder_ref
                .decode(name, document, &mut files)
                .map_err(|message| {
                    // The decoder refuses the document, at its input's declared type unless a file
                    // it names could not be read.
                    refusal(
                        format!("input `{name}`: {message}"),
                        (!files.failed).then_some(RejectedStage::Input),
                    )
                })?;
        let variable = variable.strip_prefix('$').unwrap_or(&variable).to_owned();
        if let Some((bound, by)) = program_variable
            && bound == variable
        {
            return Err(value_refusal(format!(
                "input `{name}` binds ${variable}, which {by} binds too; bind it once"
            )));
        }
        if program
            .variables
            .iter()
            .any(|(bound, _)| bound.strip_prefix('$').unwrap_or(bound) == variable)
        {
            return Err(value_refusal(format!(
                "input `{name}` binds ${variable}, which `variables` binds too; bind it once"
            )));
        }
        if let Some((other, _)) = typed.get(&variable) {
            return Err(value_refusal(format!(
                "inputs `{other}` and `{name}` both bind ${variable}; bind it once"
            )));
        }
        typed.insert(variable, (name.clone(), term));
    }
    let defaults = case_defaults(decoder, program, program_variable, &typed)?;
    Ok(CaseInputs {
        text,
        typed: typed
            .into_iter()
            .map(|(variable, (_, term))| (variable, term))
            .collect(),
        bound,
        defaults,
        texts: Vec::new(),
    })
}

/// How a case document at the K level gives a variable's text (module documentation, "Case
/// documents at the K level").
enum CaseText<'a> {
    Inline(&'a str),
    File(&'a str),
}

/// The inputs of `program`, a case of a case document of a flow with a K declaration read without
/// a decoder (module documentation, "Case documents at the K level"): `PGM`'s text as the program
/// text, every other variable's text in [`CaseInputs::texts`]. Each value is read before any file
/// is: one that is neither a string nor `{ "$file" = path }` is a typed value
/// (`inputs`/`typed-inputs`), and a name written with `$` is refused (`inputs`/`input-value`).
/// A file is read by the case's file reader ([`CaseRoot::case_files`]), its failure or a text
/// that is no UTF-8 refused at `load`/`load-error`, as a program file's.
fn case_texts(root: &CaseRoot, program: &Program) -> Result<CaseInputs, Refused> {
    let mut written = Vec::new();
    for (name, value) in &program.inputs {
        let text = match value {
            toml::Value::String(text) => Some(CaseText::Inline(text)),
            toml::Value::Table(table) if table.len() == 1 => match table.get("$file") {
                Some(toml::Value::String(path)) => Some(CaseText::File(path)),
                _ => None,
            },
            _ => None,
        };
        let Some(text) = text else {
            return Err(AdmissionRefusal {
                stage: "inputs".into(),
                reason: "typed-inputs".into(),
                detail: format!(
                    "input `{name}` is no K text: at the K level a case binds each configuration \
                     variable to K text, a string or `{{ \"$file\" = path }}`; a typed value is \
                     read by the front end that knows the inputs' declared types (the krs front \
                     end, `krs kink`)"
                ),
            }
            .into());
        };
        written.push((name, text));
    }
    if let Some((name, _)) = written.iter().find(|(name, _)| name.starts_with('$')) {
        return Err(AdmissionRefusal {
            stage: "inputs".into(),
            reason: "input-value".into(),
            detail: format!(
                "input `{name}`: a case's input names its configuration variable without `$` \
                 (`{}`)",
                name.trim_start_matches('$')
            ),
        }
        .into());
    }
    let mut files = root.case_files(program);
    let mut text = None;
    let mut texts = Vec::new();
    for (name, value) in written {
        let value = match value {
            CaseText::Inline(text) => text.to_owned(),
            CaseText::File(path) => {
                let (file, bytes) = files
                    .read(None, path)
                    .map_err(|message| load_refusal(format!("input `{name}`: {message}")))?;
                String::from_utf8(bytes).map_err(|e| {
                    load_refusal(format!("input `{name}`: {file} is not UTF-8: {e}"))
                })?
            }
        };
        if name == "PGM" {
            text = Some(value);
        } else {
            texts.push((name.clone(), value));
        }
    }
    texts.sort();
    Ok(CaseInputs {
        text,
        typed: Vec::new(),
        bound: None,
        defaults: Vec::new(),
        texts,
    })
}

/// The defaults `program` takes ([`CaseInputs::defaults`]): the front end's decoder's
/// ([`InputDecoder::defaults`]) for every input the case binds no value for, by the program
/// (`program_variable`), `variables` or a typed input (`typed`, by K name); none without a
/// decoder. A decoder's refusal refuses the program (`inputs`/`input-value`).
fn case_defaults<T>(
    decoder: &Decoder,
    program: &Program,
    program_variable: Option<(&str, &str)>,
    typed: &BTreeMap<String, T>,
) -> Result<Vec<(String, Pattern)>, AdmissionRefusal> {
    let bound = program_variable
        .map(|(variable, _)| variable.to_owned())
        .into_iter()
        .chain(
            program
                .variables
                .iter()
                .map(|(name, _)| name.strip_prefix('$').unwrap_or(name).to_owned()),
        )
        .chain(typed.keys().cloned())
        .collect::<BTreeSet<_>>();
    decoder_defaults(decoder, &bound).map_err(|message| AdmissionRefusal {
        stage: "inputs".into(),
        reason: "input-value".into(),
        detail: format!("the inputs' defaults: {message}"),
    })
}

/// The defaults the decoder gives a case that binds exactly `bound` ([`InputDecoder::defaults`]),
/// without any of `bound` and sorted by name; none without a decoder.
fn decoder_defaults(
    decoder: &Decoder,
    bound: &BTreeSet<String>,
) -> Result<Vec<(String, Pattern)>, String> {
    let Some(decoder) = decoder.get() else {
        return Ok(Vec::new());
    };
    let mut defaults = decoder.defaults(bound)?;
    defaults.retain(|(variable, _)| !bound.contains(variable));
    defaults.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(defaults)
}

/// Admits the programs of one admitted specification. The program grammar and the
/// configuration assembler are built once, on the first program, and serve every later one:
/// each is a function of the specification alone, and the assembler is cleared before each
/// program, so a program's initial configuration and refusal are those a fresh assembly gives
/// (k-rust `ConfigurationAssembler`).
pub struct InputSession<'a> {
    spec: &'a AdmittedSpec,
    root: &'a Result<CaseRoot, AdmissionRefusal>,
    backend: &'a mut Backend,
    grammar: &'a OnceLock<Result<InputGrammar, InputError>>,
    decoder: &'a Decoder,
    renderer: &'a Renderer,
    /// [`ProgramInputs::case_texts`].
    case_texts: bool,
    /// [`ProgramInputs::ends`].
    ends: Option<&'a crate::expect::ends::EndsReader>,
    time: Duration,
    assembler: Option<InputAssembler<'a>>,
    /// The ceil-theory judgements of the initial-state exclusions read so far, on the input
    /// backend's definition ([`Self::exclusion`]).
    ceil_memo: CeilMemo,
    /// The reading mode of the session's depth-0 runs ([`Self::initial_run`], [`Self::start`]):
    /// kink-native `READING_MODE`, the mode of every run kink judges, unless a check asks for
    /// another ([`Self::with_reading_mode`]).
    reading_mode: ReadingModeArg,
}

impl<'a> InputSession<'a> {
    /// This session with its depth-0 runs read in `mode`. Every admission kink records is made in
    /// kink-native `READING_MODE`, the mode of the program's own runs, so that the value check
    /// of a start ([`Self::check_initial_value`]) reads the start as those runs do; another mode
    /// is for a check that compares the two on one case, whose admission no store keeps.
    #[must_use]
    pub fn with_reading_mode(mut self, mode: ReadingModeArg) -> Self {
        self.reading_mode = mode;
        self
    }

    /// The run of `initial` to depth 0 in the session's reading mode: the normalization of the
    /// start, which the value check of a start reads ([`Self::check_initial_value`]).
    ///
    /// # Errors
    ///
    /// The adapter's failure of the run.
    pub fn initial_run<'s>(
        &mut self,
        initial: impl Into<RunStart<'s>>,
    ) -> Result<AdaptedExecution, ExecutionAdapterFailure> {
        let budget = ExecutionBudget {
            time: self.time,
            max_simplification_iterations: crate::results::SIMPLIFICATION_ITERATIONS,
            max_depth: Some(0),
            max_breadth: None,
        };
        ExecutionAdapter::new(SolverProfile::of(self.backend))
            .with_reading_mode(self.reading_mode)
            .execute(self.backend, initial, budget)
    }

    /// The admission of one program: its inputs ([`Self::read`]), its test case
    /// ([`Self::test_case`]) and, when it is admitted, its exclusion ([`Self::exclusion`]),
    /// which the test case's value check has already read.
    ///
    /// A program whose entry states that it is rejected before it runs (`Program::rejected`) is
    /// decided here (module documentation): rejected at the stage it states, its `outcome` is the
    /// refusal and its statement met; admitted, its statement is unmet; refused otherwise, it is
    /// refused, the refusal's detail naming its statement. Its `expectation` says which.
    pub fn admit(&mut self, program: &Program) -> ProgramAdmission {
        let admitted = match read_inputs_staged(
            self.root,
            (self.decoder, self.case_texts),
            (self.renderer, self.level()),
            program,
        ) {
            Ok(inputs) => self.case(program, &inputs),
            Err(refused) => Err(refused),
        };
        let (outcome, exclusion, rejected) = match (program.rejected, admitted) {
            (stated, Ok((test, _, _))) if stated.is_some() => (Ok(test), None, stated),
            (_, Ok((test, exclusion, _))) => (Ok(test), exclusion, None),
            (Some(stated), Err(refused)) if refused.stage == Some(stated) => {
                (Err(refused.refusal), None, Some(stated))
            }
            (Some(stated), Err(Refused { mut refusal, .. })) => {
                refusal.detail = format!(
                    "the program states `expect = {{ rejected = \"{}\" }}`, and is refused \
                     otherwise: {}",
                    stated.as_str(),
                    refusal.detail
                );
                (Err(refusal), None, None)
            }
            (None, Err(refused)) => (Err(refused.refusal), None, None),
        };
        let expectation = rejected
            .map(|stage| crate::expect::rejection_check(stage, outcome.as_ref().err()).value());
        ProgramAdmission {
            id: program.id.clone(),
            outcome,
            exclusion,
            expectation,
            provenance: program.provenance.clone(),
            warnings: Vec::new(),
            rejected,
        }
    }

    /// Why every run on the baseline from `initial` (an admitted program's initial
    /// configuration) is excluded, known before the program runs any step: the specification's
    /// definition exclusion first, then an implementation-chosen hook `initial` applies on the
    /// input backend's definition (kink-native `DefinitionExclusions::definition_exclusion` and
    /// `state_references_implementation_chosen`), as the campaign runner reads both for a
    /// baseline run, on the same compiled definition. Whether `initial`'s value depends on the
    /// short-circuit reading is judged by a run's list of readings, as the runner judges it, and
    /// so on the depth-0 run ([`Self::check_initial_value`]); a definition whose short-circuit
    /// analysis flags a rule has no exclusion for it either, since the runner judges each of its
    /// runs by that run's list.
    pub fn exclusion(&mut self, initial: &k_rust::kore::ast::Pattern) -> Option<ProgramExclusion> {
        exclusion_of(self.backend, self.spec, initial)
    }

    /// A `Send + Sync` reader of program files and typed inputs (everything in [`Self::read`]
    /// except expectation admission, which stays on the calling thread).
    pub(crate) fn parallel_reader(&self) -> ParallelInputReader<'_> {
        ParallelInputReader {
            root: self.root,
            decoder: self.decoder,
            case_texts: self.case_texts,
        }
    }

    /// Admit `program`'s expectations on the calling thread (the second half of [`Self::read`]).
    pub(crate) fn admit_expectation(&self, program: &Program) -> Result<(), AdmissionRefusal> {
        if !crate::expect::expectations(program).is_empty() {
            let root = self.root.clone()?;
            crate::expect::admit_expectation(self.renderer, self.level(), &root, program)?;
        }
        Ok(())
    }

    /// The specification's shared input grammar, built once and safe to share across worker
    /// threads.
    pub(crate) fn shared_grammar(&self) -> Result<&'a InputGrammar, AdmissionRefusal> {
        self.grammar()
    }

    /// The read-only configuration needed by a parallel worker ([`WorkerPrep`]) to assemble and
    /// run depth-0 initial-value admission for a cache-missed program.
    pub(crate) fn worker_config(&self) -> WorkerPrepConfig<'a> {
        WorkerPrepConfig {
            spec: self.spec,
            time: self.time,
            reading_mode: self.reading_mode,
        }
    }

    /// How this session reads a K flow's expectations: as K patterns lowered and matched on its
    /// specification (`crate::expect::Level`).
    fn level(&self) -> crate::expect::Level<'a> {
        match self.ends {
            Some(reader) => crate::expect::Level::Ends(Some((reader, self.spec))),
            None => crate::expect::Level::Front,
        }
    }

    /// The program's inputs, as [`ProgramInputs::read`], a K flow's expectation lowered on the
    /// session's specification, so a pattern that does not lower refuses the program as
    /// [`Self::admit`] does.
    pub fn read(&self, program: &Program) -> Result<CaseInputs, AdmissionRefusal> {
        read_inputs(
            self.root,
            (self.decoder, self.case_texts),
            (self.renderer, self.level()),
            program,
        )
    }

    /// The inputs of a program this session admitted ([`Self::admit`]), without its expectation:
    /// admission read the expectation, and it is in no digest or key that the inputs give.
    pub(crate) fn admitted_inputs(
        &self,
        program: &Program,
    ) -> Result<CaseInputs, AdmissionRefusal> {
        read_typed_inputs(self.root, (self.decoder, self.case_texts), program)
            .map_err(|refused| refused.refusal)
    }

    /// The verdict of `program`'s ruling alone against `ends`, a mutant's ends in the form a
    /// baseline's are checked in, with no waiver read (`crate::expect::ruling_verdict`); `None`
    /// where the flow checks no expectation of it.
    pub fn ruling(
        &self,
        program: &Program,
        ends: crate::expect::Baseline<'_>,
        stop: Option<&crate::manifest::StopSection>,
    ) -> Option<crate::expect::ExpectationVerdict> {
        crate::expect::ruling_verdict(
            self.renderer,
            self.level(),
            self.root
                .as_ref()
                .map_err(|refusal| refusal.detail.as_str()),
            program,
            ends,
            &self.spec.result.not_compared,
            &self.spec.result.observable_left_out,
            stop,
        )
    }

    /// The `expectation` member of `program`'s row, when it has `expect` (`crate::expect`):
    /// checked against `baseline`, its baseline result, or why it has none; `stop` is the
    /// manifest's `[stop]`.
    pub fn expectation(
        &self,
        program: &Program,
        baseline: Result<crate::expect::Baseline<'_>, &str>,
        stop: Option<&crate::manifest::StopSection>,
    ) -> Option<serde_json::Value> {
        crate::expect::expectation_value(
            self.renderer,
            self.level(),
            self.root
                .as_ref()
                .map_err(|refusal| refusal.detail.as_str()),
            program,
            baseline,
            &self.spec.result.not_compared,
            &self.spec.result.observable_left_out,
            stop,
        )
    }

    /// Whether some of `ends`, a mutant run's observable ends (`projected::project_observable`),
    /// each where no rule applies, is of an end the flow declares incomplete: the mutant answers
    /// that program with a ticket there, which is never a kill (`search::waived`). The classes are
    /// read as a baseline's are (`crate::expect::incomplete_end`), by the baseline definition's own
    /// declared-end functions, one observer for both sides, so an edit of a declared end's
    /// function changes no class. False where the flow declares no incomplete end.
    pub fn ends_at_ticket(&self, ends: &[k_rust::kore::ast::Pattern]) -> bool {
        self.spec.ticket(self.renderer, ends).is_some()
    }

    /// `row`, `program`'s row whose `ends` summarize `baseline`'s ends, with their declared
    /// classes and the finding they make, where the front end reads declared ends
    /// (`crate::expect::with_declared`); `stop` is whether the manifest has a `[stop]`.
    pub fn declared(
        &self,
        program: &Program,
        mut row: serde_json::Value,
        baseline: &crate::expect::Baseline<'_>,
        stop: bool,
    ) -> serde_json::Value {
        let observable_left_out = &self.spec.result.observable_left_out;
        crate::expect::with_declared(
            self.renderer,
            &|ends| {
                self.spec
                    .reported_ends(self.renderer, ends, observable_left_out)
            },
            self.spec.ends.as_deref(),
            program,
            &mut row,
            baseline,
            stop,
        );
        row
    }

    /// The program's concrete initial configuration (`inputs` is [`Self::read`]'s result):
    /// assembled with the session's specification's own baseline compile (re-pin L1-4: no
    /// compile per program), the program text bound to `$PGM`, the text variables and then the
    /// typed inputs bound by name; then the concrete-state check, the input check, and the
    /// baseline's depth-0 run, which refuses a configuration with no value
    /// ([`Self::check_initial_value`]). A failure to build the specification's grammar refuses
    /// every program with the same refusal.
    pub fn test_case(
        &mut self,
        program: &Program,
        inputs: &CaseInputs,
    ) -> Result<TestCase, AdmissionRefusal> {
        self.case(program, inputs)
            .map(|(test, _, _)| test)
            .map_err(|refused| refused.refusal)
    }

    /// [`Self::test_case`], together with the pre-expansion [`k_rust::kast::ProductionIdentity`]
    /// hex digests observed while parsing the program and text-bound configuration variables.
    pub fn test_case_with_parsed_productions(
        &mut self,
        program: &Program,
        inputs: &CaseInputs,
    ) -> Result<(TestCase, Vec<String>), AdmissionRefusal> {
        self.case(program, inputs)
            .map(|(test, _, parsed)| (test, parsed))
            .map_err(|refused| refused.refusal)
    }

    /// [`Self::test_case`] with the initial configuration's exclusion ([`Self::exclusion`]),
    /// read once for both the value check and the program's admission; a refusal of a K text
    /// that does not parse rejects the program at the stage `parse` ([`Refused`]), and one of a
    /// grammar that gives no parser does not (`InputError::Grammar`), nor one of a parse k-rust
    /// leaves undecided (`InputError::InferenceDisagreement`, `InputError::LexingHalt`).
    fn case(
        &mut self,
        program: &Program,
        inputs: &CaseInputs,
    ) -> Result<(TestCase, Option<ProgramExclusion>, Vec<String>), Refused> {
        let grammar = self.grammar()?;
        // A program text read at a start sort no module declares fails to parse whatever the
        // text, so its failure says nothing of the text and rejects nothing at `parse`.
        let start_declared = program
            .start_sort
            .as_deref()
            .is_none_or(|sort| declares_sort(self.spec.loaded.baseline.definition(), sort));
        let assembler = self
            .assembler
            .get_or_insert_with(|| InputAssembler::new(grammar));
        let (start, parsed_productions) = assembler
            .assemble_start_with_parsed_productions(
                inputs
                    .text
                    .as_deref()
                    .map(|text| (text, program.start_sort.as_deref())),
                &bindings(program, inputs),
            )
            .map_err(|error| Refused {
                stage: (start_declared && matches!(error, InputError::Parse(_)))
                    .then_some(RejectedStage::Parse),
                refusal: input_refusal(error),
            })?;
        let parsed_productions = parsed_productions
            .into_iter()
            .map(k_rust::kast::ProductionIdentity::to_hex)
            .collect::<Vec<_>>();
        let test = TestCase {
            id: program.id.clone(),
            initial_state: start.pattern,
            start_readings: start.content_readings,
            oracles: Vec::new(),
        };
        check_initial_state(self.backend, &test.initial_state)?;
        let exclusion = match self.exclusion(&test.initial_state) {
            Some(exclusion) => Some(exclusion),
            None => self.check_initial_value(program, inputs, test.start())?,
        };
        Ok((test, exclusion, parsed_productions))
    }

    /// The definition's start for an admitted program (`compare`'s `given = "start"`): the one
    /// state of the depth-0 run of `test`'s initial configuration, which admission's value check
    /// runs too ([`Self::check_initial_value`]), so its functions are evaluated and it is the
    /// configuration the first step applies to; `None` when the clock stopped the run, which
    /// then has no answer on this host. `Err` says why there is none: the run failed, or it has
    /// another number of states than one.
    pub fn start(&mut self, test: &TestCase) -> Result<Option<k_rust::kore::ast::Pattern>, String> {
        let run = self
            .initial_run(test.start())
            .map_err(|error| format!("the depth-0 run failed: {error:?}"))?;
        if run.timed_out() {
            return Ok(None);
        }
        match run.leaves() {
            // A marked state's KORE is not the state, so it is no start to run from.
            [
                kink_native::execution::AdaptedLeaf {
                    unwritable: Some(mark),
                    ..
                },
            ] => Err(format!(
                "the depth-0 run's state has no writing: {}",
                kink_native::execution::unwritable_reason(mark)
            )),
            // A state whose halt carries an open point is not shown to be the configuration the
            // run reached (kink-native `AdaptedLeaf::open_point`).
            [leaf] if leaf.open_point().is_some() => Err(format!(
                "the depth-0 run's state is open at {}",
                leaf.open_point()
                    .map(kink_native::execution::open_point_cause)
                    .unwrap_or_default()
            )),
            [leaf] if matches!(leaf.halt, HaltClass::DepthBound | HaltClass::Stuck) => {
                Ok(Some(leaf.branch.state.clone()))
            }
            [leaf] => Err(format!(
                "the depth-0 run halts {:?}, at no configuration the definition starts from",
                leaf.halt
            )),
            leaves => Err(format!(
                "the depth-0 run has {} states, not one",
                leaves.len()
            )),
        }
    }

    /// The input grammar of a mutant of this session's specification whose edits change only
    /// grammar sentences, `definition` its definition (PJ-34): the specification's input grammar
    /// with the mutant's program grammar ([`InputGrammar::with_program_grammar_of`]). Built apart
    /// from the specification's, which no mutant replaces.
    pub(crate) fn mutant_grammar(
        &self,
        definition: &k_rust::definition::Definition,
    ) -> Result<InputGrammar, AdmissionRefusal> {
        self.grammar()?
            .with_program_grammar_of(definition)
            .map_err(input_refusal)
    }

    /// The specification's input grammar, built on first use.
    fn grammar(&self) -> Result<&'a InputGrammar, AdmissionRefusal> {
        let spec = self.spec;
        self.grammar
            .get_or_init(|| InputGrammar::prepare(&spec.loaded, Some(&spec.compiled)))
            .as_ref()
            .map_err(|e| input_refusal(e.clone()))
    }
}

/// What assembling a program's inputs again under another grammar gives ([`reassemble`]).
#[derive(Clone, Debug)]
pub(crate) enum Reassembly {
    /// The initial configuration.
    Assembled(Pattern),
    /// A K text does not parse (an ambiguous text among them), with the refusal's detail.
    ParseRejected(String),
    /// Any other refusal, as `stage/reason: detail`: the grammar gives no parser for a
    /// variable's module, a variable is missing, a stream mode is refused.
    Refused(String),
}

/// The initial configuration of `program`, its inputs `inputs` as admission read them, assembled
/// by `assembler` (cleared first) over a grammar of `definition`, as [`InputSession::test_case`]
/// assembles it before its checks: a parse refusal is one only where the program's `start_sort`
/// is declared by a module of `definition` (a start sort no module declares fails whatever the
/// text). No check after assembly runs: they read the specification's backend.
///
/// A mutant's start is a pattern alone (kink-campaign `MutantStarts`, the reparse's `Case::start`),
/// which carries no list of readings, so a configuration that rests on a reading (one its parse
/// or a macro rule's took, k-rust `KompiledStart::content_readings`) is refused here
/// (kink-corpus `InputAssembler::assemble`), as [`Reassembly::Refused`]: the case is unknown,
/// never run under the reading unrecorded nor compared with the baseline's start as if it rested
/// on none.
pub(crate) fn reassemble(
    assembler: &mut InputAssembler<'_>,
    definition: &k_rust::definition::Definition,
    program: &Program,
    inputs: &CaseInputs,
) -> Reassembly {
    let start_declared = program
        .start_sort
        .as_deref()
        .is_none_or(|sort| declares_sort(definition, sort));
    match assembler.assemble(
        inputs
            .text
            .as_deref()
            .map(|text| (text, program.start_sort.as_deref())),
        &bindings(program, inputs),
    ) {
        Ok(initial) => Reassembly::Assembled(initial),
        Err(error @ InputError::Parse(_)) if start_declared => {
            Reassembly::ParseRejected(input_refusal(error).detail)
        }
        Err(error) => {
            let refusal = input_refusal(error);
            Reassembly::Refused(format!(
                "{}/{}: {}",
                refusal.stage, refusal.reason, refusal.detail
            ))
        }
    }
}

/// Whether a module of `definition` declares the sort named `name`: a `syntax` declaration of it,
/// a production of it, or a synonym naming it.
fn declares_sort(definition: &k_rust::definition::Definition, name: &str) -> bool {
    use k_rust::definition::Sentence;
    definition.modules.iter().any(|module| {
        module
            .local_sentences
            .iter()
            .any(|sentence| match &**sentence {
                Sentence::SyntaxSort { sort, .. } | Sentence::Production { sort, .. } => {
                    sort.name == name
                }
                Sentence::SortSynonym { new_sort, .. } => new_sort.name == name,
                _ => false,
            })
    })
}

/// A program's text variables: its `variables`, then the texts its case document binds at the K
/// level ([`CaseInputs::texts`]); a program has at most one of the two.
pub(crate) fn text_variables<'a>(
    program: &'a Program,
    inputs: &'a CaseInputs,
) -> impl Iterator<Item = &'a (String, String)> {
    program.variables.iter().chain(&inputs.texts)
}

/// A program's bindings by name, in binding order: the program where the front end binds it
/// by name ([`CaseInputs::bound`]), its text variables ([`text_variables`]), its typed inputs,
/// then the defaults it takes ([`CaseInputs::defaults`]).
fn bindings(program: &Program, inputs: &CaseInputs) -> Vec<(String, VariableInput)> {
    inputs
        .bound
        .iter()
        .map(|bound| (bound.variable.clone(), bound.value.clone()))
        .chain(
            text_variables(program, inputs)
                .map(|(name, text)| (name.clone(), VariableInput::Text(text.clone()))),
        )
        .chain(
            inputs
                .typed
                .iter()
                .map(|(name, term)| (name.clone(), VariableInput::Term(term.clone()))),
        )
        .chain(
            inputs
                .defaults
                .iter()
                .map(|(name, pattern)| (name.clone(), VariableInput::Pattern(pattern.clone()))),
        )
        .collect()
}

/// The longest K text an `initial-undefined` refusal quotes in full.
const QUOTED_TEXT_CHARS: usize = 60;

/// Each input of a case, as an `initial-undefined` refusal names it: the program's variable by
/// its file or text (by its file or as the program text, where the front end binds it), each text
/// variable with its text, each typed input by its variable.
fn named_inputs(program: &Program, inputs: &CaseInputs) -> String {
    let quote = |text: &str| {
        let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
        if text.chars().count() <= QUOTED_TEXT_CHARS {
            format!("`{text}`")
        } else {
            let head = text.chars().take(QUOTED_TEXT_CHARS).collect::<String>();
            format!("`{head}...`")
        }
    };
    let program_text = match (&program.source, &inputs.text, &inputs.bound) {
        (Some(ProgramSource::File(name)), Some(_), _) => Some(format!("$PGM (the file {name})")),
        (_, Some(text), _) => Some(format!("$PGM = {}", quote(text))),
        (Some(ProgramSource::File(name)), None, Some(bound)) => {
            Some(format!("${} (the file {name})", bound.variable))
        }
        (_, None, Some(bound)) => Some(format!("${} (the program text)", bound.variable)),
        (_, None, None) => None,
    };
    program_text
        .into_iter()
        .chain(text_variables(program, inputs).map(|(name, text)| {
            format!(
                "${} = {}",
                name.strip_prefix('$').unwrap_or(name),
                quote(text)
            )
        }))
        .chain(
            inputs
                .typed
                .iter()
                .map(|(name, _)| format!("${name} (a typed input)")),
        )
        .chain(
            inputs
                .defaults
                .iter()
                .map(|(name, _)| format!("${name} (its default)")),
        )
        .collect::<Vec<_>>()
        .join(", ")
}

impl InputSession<'_> {
    /// The input backend: the specification's compiled KORE for its main module, with the
    /// corpus's solver budget, which a question asked of the baseline definition outside any run
    /// is asked on (`coverage`'s connection of a waived item's invariant).
    pub(crate) fn backend(&mut self) -> &mut Backend {
        self.backend
    }

    /// Refuses `initial` (`program`'s assembled, concrete initial configuration from `inputs`)
    /// when it has no value on the baseline (stage `inputs`, reason `initial-undefined`): the
    /// baseline's run of it to depth 0, kink's run request bounded by `[budget] time_ms`, ends in
    /// vacuous leaves only, and that run is evidence. A run's state at depth 0 is the initial
    /// configuration with its function applications evaluated by the definition's equations and
    /// restricted to its defined instances (k-rust E3), so a vacuous leaf at depth 0 is the
    /// initial configuration itself having no instance, and every later run of the program on
    /// the baseline starts from no state. The bound keeps the check to the start: admission
    /// runs no step of the program (one that never ends is admitted at once), and a later step
    /// with no value is the program's behavior, which its own run reports as an undefined step.
    ///
    /// The depth-0 run also judges the initial configuration's short-circuit reading as the
    /// campaign runner judges a run's (kink-native `DefinitionExclusions::state_exclusion`, with
    /// that run's facts): its list holds the entries of the normalization of `initial`, which
    /// every run of the program on the baseline starts with (the run record has no rollback), so
    /// where `initial` applies a reading-dependent function and an entry there counts against it,
    /// every such run is excluded, and the program is admitted and reported as excluded at stage
    /// `initial-state` (returned). Where no entry counts, only the program's own run can show one.
    ///
    /// The vacuity is a fact of the specification only where the run is evidence. Where the
    /// initial configuration is excluded so, or the depth-0 run is (kink-native
    /// `DefinitionExclusions::run_exclusion`: a contradicted `total` claim, a stack stop, ...),
    /// whether the start has a value depends on what the definition leaves open, and the program
    /// is admitted instead: no run of it is judged, so it kills nothing. Where neither is, the
    /// vacuity is a fact of both readings (a run with no counting entry is the same run in both),
    /// and the program is refused. Any other answer admits the program too: a defined start, a
    /// timeout or a failure is what the program's own run then reports.
    ///
    /// The run reads in the session's mode ([`Self::initial_run`]), kink-native `READING_MODE`
    /// for every admission kink records: where the start's value depends on a decided parameter
    /// (`2 ^Int -1` at `int-pow-negative`, whose policy picks `no-value` there), the run takes and
    /// records the decided reading, and a start with no value under it is refused, as the
    /// program's own runs, in the same mode, would find no value there. Its vacuity holds under
    /// the decided readings the leaf recorded (kink `trust.md`, "What every verdict holds
    /// under"); a leaf that took a reading that is not decided is an open-point leaf, so it
    /// admits the program. A strict run stops at the open point before the vacuity, taking no
    /// reading: its leaf is `Indeterminate`, so the program is admitted, and the run is unknown
    /// and names the point.
    fn check_initial_value(
        &mut self,
        program: &Program,
        inputs: &CaseInputs,
        initial: RunStart<'_>,
    ) -> Result<Option<ProgramExclusion>, AdmissionRefusal> {
        let Ok(run) = self.initial_run(initial) else {
            return Ok(None);
        };
        if run.timed_out() {
            return Ok(None);
        }
        let exclusions = &self.spec.exclusions;
        let state = self
            .backend
            .select_definition(None)
            .ok()
            .and_then(|definition| {
                exclusions.state_exclusion_memoized(
                    &definition,
                    initial.state,
                    run.facts(),
                    &mut self.ceil_memo,
                )
            });
        if let Some(exclusion) = state {
            return Ok(Some(ProgramExclusion {
                exclusion,
                scope: ExclusionScope::InitialState,
            }));
        }
        let leaves = run.leaves();
        if leaves.is_empty()
            || leaves.iter().any(|leaf| leaf.halt != HaltClass::Vacuous)
            || exclusions.run_exclusion(&run).is_some()
        {
            return Ok(None);
        }
        Err(initial_undefined_refusal(program, inputs))
    }
}

fn exclusion_of(
    backend: &mut Backend,
    spec: &AdmittedSpec,
    initial: &k_rust::kore::ast::Pattern,
) -> Option<ProgramExclusion> {
    let exclusions = &spec.exclusions;
    if let Some(exclusion) = exclusions.definition_exclusion() {
        return Some(ProgramExclusion {
            exclusion,
            scope: ExclusionScope::Definition,
        });
    }
    // Admission selected this definition (`baseline_data`), so the selection is the one
    // the exclusions were read from.
    let definition = backend.select_definition(None).ok()?;
    state_references_implementation_chosen(&definition, initial).then_some(ProgramExclusion {
        exclusion: Exclusion::ImplementationChosenHook,
        scope: ExclusionScope::InitialState,
    })
}

fn initial_undefined_refusal(program: &Program, inputs: &CaseInputs) -> AdmissionRefusal {
    AdmissionRefusal {
        stage: "inputs".into(),
        reason: "initial-undefined".into(),
        detail: format!(
            "the initial configuration has no value on the baseline: some input's value is \
             undefined (it applies an operator or a function outside its domain), so the \
             specification computes no start from this case and the case has no expected \
             result; its inputs: {}",
            named_inputs(program, inputs)
        ),
    }
}

/// `Send + Sync` input reader for parallel Phase-A preparation in [`crate::results`].
#[derive(Clone, Copy)]
pub(crate) struct ParallelInputReader<'a> {
    root: &'a Result<CaseRoot, AdmissionRefusal>,
    decoder: &'a Decoder,
    case_texts: bool,
}

impl ParallelInputReader<'_> {
    /// Read `program`'s file and typed inputs without expectation admission.
    pub(crate) fn read_typed(&self, program: &Program) -> Result<CaseInputs, AdmissionRefusal> {
        read_typed_inputs(self.root, (self.decoder, self.case_texts), program)
            .map_err(|refused| refused.refusal)
    }
}

/// Read-only configuration for [`WorkerPrep`] instances in parallel baseline workers.
#[derive(Clone, Copy)]
pub(crate) struct WorkerPrepConfig<'a> {
    spec: &'a AdmittedSpec,
    time: Duration,
    reading_mode: ReadingModeArg,
}

/// Outcome of assembling and checking a cache-missed program's initial state on a worker thread.
pub(crate) enum WorkerTestPrep {
    /// Initial configuration assembled and admitted identically to serial [`InputSession::case`].
    Ready(TestCase, Vec<String>),
    /// Deterministic parse, initial-state, or `initial-undefined` refusal.
    Refused(AdmissionRefusal),
    /// The worker's depth-0 check encountered a failure, timeout, or host-dependent stop
    /// (`StackStop` / `LoadStackStop` / `AllowanceRefusal`): retry alone on the calling thread.
    RetryOnMain,
}

/// Per-worker reusable assembler and depth-0 backend for parallel baseline preparation.
pub(crate) struct WorkerPrep<'g, 'a> {
    assembler: InputAssembler<'g>,
    backend: Backend,
    ceil_memo: CeilMemo,
    config: WorkerPrepConfig<'a>,
}

impl<'g, 'a> WorkerPrep<'g, 'a> {
    /// Construct one worker's reusable assembler and depth-0 backend from the shared grammar and
    /// parsed KORE definition.
    pub(crate) fn new(
        grammar: &'g InputGrammar,
        kore: &k_rust::kore::ast::Definition,
        manifest: &FlowManifest,
        config: WorkerPrepConfig<'a>,
    ) -> Result<Self, String> {
        let mut backend = config
            .spec
            .compiled
            .backend(
                kore.clone(),
                k_rust::kast::identifier::encode(&manifest.spec.main_module),
                manifest.budget.backend_options(),
            )
            .map_err(|error| error.to_string())?;
        let definition = backend
            .select_definition(None)
            .map_err(|error| error.to_string())?;
        if definition.discharge_counts().stack_stops
            + definition.value_claims().counts().condition_stack_stops
            > 0
        {
            return Err(
                "worker input backend stopped for lack of native stack while loading".into(),
            );
        }
        Ok(Self {
            assembler: InputAssembler::new(grammar),
            backend,
            ceil_memo: CeilMemo::default(),
            config,
        })
    }

    /// Assemble and run the initial-state and depth-0 initial-value checks for `program`, matching
    /// [`InputSession::test_case_with_parsed_productions`] while deferring host-dependent stops to
    /// the calling thread ([`WorkerTestPrep::RetryOnMain`]).
    pub(crate) fn prepare_test(&mut self, program: &Program, inputs: &CaseInputs) -> WorkerTestPrep {
        let (start, parsed_productions) = match self
            .assembler
            .assemble_start_with_parsed_productions(
                inputs
                    .text
                    .as_deref()
                    .map(|text| (text, program.start_sort.as_deref())),
                &bindings(program, inputs),
            ) {
            Ok(assembled) => assembled,
            Err(error) => return WorkerTestPrep::Refused(input_refusal(error)),
        };
        let parsed_productions = parsed_productions
            .into_iter()
            .map(k_rust::kast::ProductionIdentity::to_hex)
            .collect::<Vec<_>>();
        let test = TestCase {
            id: program.id.clone(),
            initial_state: start.pattern,
            start_readings: start.content_readings,
            oracles: Vec::new(),
        };
        if !test.initial_state.free_variables().is_empty() {
            if let Err(refusal) = check_initial_state(&mut self.backend, &test.initial_state) {
                return WorkerTestPrep::Refused(refusal);
            }
        } else if let Err(error) =
            kink_native::bridge::validate_test_initial_state(&mut self.backend, &test.initial_state)
        {
            return match error {
                kink_native::execution::ExecutionAdapterFailure::InvalidState(_) => {
                    WorkerTestPrep::Refused(AdmissionRefusal {
                        stage: "inputs".into(),
                        reason: "input-refused".into(),
                        detail: format!("{error:?}"),
                    })
                }
                _ => WorkerTestPrep::RetryOnMain,
            };
        }
        if exclusion_of(&mut self.backend, self.config.spec, &test.initial_state).is_some() {
            return WorkerTestPrep::Ready(test, parsed_productions);
        }
        let budget = ExecutionBudget {
            time: self.config.time,
            max_simplification_iterations: crate::results::SIMPLIFICATION_ITERATIONS,
            max_depth: Some(0),
            max_breadth: None,
        };
        let Ok(run) = ExecutionAdapter::new(SolverProfile::of(&self.backend))
            .with_reading_mode(self.config.reading_mode)
            .execute(&mut self.backend, test.start(), budget)
        else {
            return WorkerTestPrep::RetryOnMain;
        };
        if run.timed_out()
            || crate::results::diagnostic_host_exclusion(&mut self.backend, &run).is_some()
        {
            return WorkerTestPrep::RetryOnMain;
        }
        let exclusions = &self.config.spec.exclusions;
        let state = self
            .backend
            .select_definition(None)
            .ok()
            .and_then(|definition| {
                exclusions.state_exclusion_memoized(
                    &definition,
                    &test.initial_state,
                    run.facts(),
                    &mut self.ceil_memo,
                )
            });
        if state.is_some() || exclusions.run_exclusion(&run).is_some() {
            return WorkerTestPrep::Ready(test, parsed_productions);
        }
        let leaves = run.leaves();
        if leaves.is_empty() || leaves.iter().any(|leaf| leaf.halt != HaltClass::Vacuous) {
            return WorkerTestPrep::Ready(test, parsed_productions);
        }
        WorkerTestPrep::Refused(initial_undefined_refusal(program, inputs))
    }
}

fn load_refusal(detail: impl ToString) -> AdmissionRefusal {
    AdmissionRefusal {
        stage: "load".into(),
        reason: "load-error".into(),
        detail: detail.to_string(),
    }
}

fn spec_root(manifest: &FlowManifest) -> Result<PathBuf, AdmissionRefusal> {
    fs::canonicalize(&manifest.directory)
        .map_err(|_| load_refusal("the manifest's directory is unavailable"))
}

/// The manifest's case root with its links resolved, which every read of a case is contained
/// in.
pub(crate) fn case_root(manifest: &FlowManifest) -> Result<CaseRoot, AdmissionRefusal> {
    let root = manifest.case_root();
    root.canonical()
        .map_err(|_| load_refusal(format!("{} is unavailable", root.name)))
}

/// The below-floor case check (stage `refused-case`) for one source path, matched both
/// lexically (as the manifest names it) and after resolving links (kink-corpus
/// `check_refused_cases`).
fn check_below_floor(
    cases: &[RefusedCase],
    lexical: &Path,
    resolved: &Path,
) -> Result<(), AdmissionRefusal> {
    check_refused_cases(cases, resolved, |case| path_names_case(lexical, &case.case))
}

/// How kink-corpus `load_source` loads the manifest's specification (it records every
/// non-builtin file it reads).
pub fn corpus_source(manifest: &FlowManifest) -> CorpusSource {
    let spec = &manifest.spec;
    CorpusSource {
        root: manifest.directory.clone(),
        entry: spec.entry.clone(),
        include_dirs: spec.include_dirs.clone(),
        main_module: spec.main_module.clone(),
        syntax_module: spec.syntax_module.clone(),
        md_selector: Some(spec.md_selector.clone()),
    }
}

/// Stage `hook-modules`: the hook modules the manifest names (`[spec] hook_modules`), loaded
/// before anything else, in the order written, through k-rust's loader
/// ([`k_rust::hook_module_loader::HookModuleLoader`]: the validator's static check and
/// identity, one instantiation, the manifest's check, and a namespace no other provider serves).
/// `None` when the manifest names none: the definition is then compiled and loaded with the
/// default table exactly as before modules existed.
///
/// The modules are loaded once per admission, and the result ([`kink_native::HookModules`]: the
/// default table followed by one provider per module) is bound to the validator every side is
/// compiled by ([`NativeValidator::bind_with_hook_modules`]): the compile admits the modules'
/// namespaces, so their hooks are emitted as hooked symbols, and every backend kink builds for a
/// side of the flow evaluates them with the modules (`ValidatedDefinition::backend`).
///
/// A module is read again here, and its bytes must be those the manifest named when it was
/// decoded (`HookModule::sha256`): every key of the flow names that digest (`crate::digest`,
/// "Hook modules"), so results computed with other bytes would be stored under it. Refused, each
/// naming the module's path: reason `unreadable` (the file cannot be read now), `changed` (its
/// bytes are not those decoded), `refused` (the loader refuses it, with its diagnostic) or
/// `loader` (this build has no loader, or its engine does not start).
fn load_hook_modules(
    manifest: &FlowManifest,
) -> Result<Option<kink_native::HookModules>, AdmissionRefusal> {
    if manifest.hook_modules.is_empty() {
        return Ok(None);
    }
    let refusal = |reason: &str, detail: String| AdmissionRefusal {
        stage: "hook-modules".into(),
        reason: reason.into(),
        detail,
    };
    let mut loader = k_rust::hook_module_loader::HookModuleLoader::new()
        .map_err(|error| refusal("loader", error))?;
    for module in &manifest.hook_modules {
        let path = manifest.directory.join(&module.path);
        let bytes = fs::read(&path).map_err(|error| {
            refusal(
                "unreadable",
                format!("cannot read hook module {:?}: {error}", module.path),
            )
        })?;
        let read = kink_patch::sha256(&bytes);
        if read != module.sha256 {
            return Err(refusal(
                "changed",
                format!(
                    "hook module {:?} changed after the manifest was read: its bytes are now sha256 \
                     {read}, where every key of this flow names sha256 {}; run the command again",
                    module.path, module.sha256
                ),
            ));
        }
        let loaded = loader.load(&bytes).map_err(|error| {
            refusal(
                "refused",
                format!("hook module {:?} is refused: {error}", module.path),
            )
        })?;
        if loaded.identity != module.sha256.to_string() {
            return Err(refusal(
                "changed",
                format!(
                    "hook module {:?}: the loader names it {}, where the manifest named its bytes \
                     sha256 {}",
                    module.path, loaded.identity, module.sha256
                ),
            ));
        }
    }
    Ok(kink_native::HookModules::of(loader))
}

fn admit_definition(
    manifest: &FlowManifest,
    record: &mut AdmissionRecord,
    memo_build: Option<(AdmissionCache<'_>, kink_patch::Sha256Digest)>,
    baseline_mismatch: &mut Option<Value>,
    census: &mut dyn FnMut(
        &LoadedSource,
        &ValidatedDefinition,
    ) -> Result<DeclarationCensus, CensusError>,
) -> Result<(AdmittedSpec, Backend), AdmissionRefusal> {
    record.hook_modules = manifest
        .hook_modules
        .iter()
        .map(|module| SourceFile {
            name: module.path.clone(),
            sha256: module.sha256,
        })
        .collect();
    let hooks = load_hook_modules(manifest)?;
    projections_supported(manifest)?;
    crate::declared_ends::bound_flow_declares_none(manifest)?;
    let spec = &manifest.spec;
    let cases = below_floor_cases();
    let entry = manifest.directory.join(&spec.entry);
    check_below_floor(&cases, &entry, &entry)?;
    let loaded = load_source(&corpus_source(manifest)).map_err(load_refusal)?;
    record.files = loaded.files.clone();
    let root = spec_root(manifest)?;
    // kink-corpus's loaded-file refused-case stage (shared since flow F-16).
    check_loaded_refused_cases(&cases, &manifest.directory, &root, &loaded.files)?;
    let semantic_input = check_loaded_semantic_input(&loaded)?;
    // The modules' namespaces are admitted by the compile, and every side carries the modules.
    let validator =
        NativeValidator::bind_with_hook_modules(loaded.baseline.clone(), Default::default(), hooks)
            .map_err(|error| AdmissionRefusal {
                stage: "hook-modules".into(),
                reason: "refused".into(),
                detail: error,
            })?;
    let baseline_memo = memo_build.map(|(cache, build)| {
        let spec = crate::digest::spec_digest(manifest, &loaded.files);
        let key = crate::memo::baseline_key(spec, build, manifest.budget);
        let path = crate::memo::baseline_path(cache.cache, spec);
        let stored = crate::memo::read_baseline_checked(&path, &key);
        (cache, key, path, stored)
    });
    let mut seeded = false;
    let mut verify_stored = None;
    if let Some((cache, _, _, stored)) = baseline_memo.as_ref() {
        match (cache.verify, stored) {
            (false, crate::memo::BaselineRead::Hit(artifacts)) => {
                validator.seed_compiled_baseline((**artifacts).clone());
                seeded = true;
            }
            (true, crate::memo::BaselineRead::Hit(artifacts)) => {
                verify_stored = Some((**artifacts).clone());
            }
            (true, crate::memo::BaselineRead::Corrupt(detail)) => {
                *baseline_mismatch = Some(json!({
                    "mutation": null,
                    "program": null,
                    "cached": {"baseline": detail},
                    "live": {"baseline": "live compiled baseline"},
                }));
            }
            _ => {}
        }
    }
    let compiled = match compile_definition_with(&validator, record, |side| census(&loaded, side)) {
        Ok(compiled) => compiled,
        Err(refusal) => {
            if verify_stored.is_some() && baseline_mismatch.is_none() {
                *baseline_mismatch = Some(json!({
                    "mutation": null,
                    "program": null,
                    "cached": {"baseline": "stored compiled baseline exists"},
                    "live": {
                        "baseline": format!(
                            "live admission refused ({}: {})",
                            refusal.stage, refusal.reason
                        )
                    },
                }));
            }
            return Err(refusal);
        }
    };
    if !seeded && let Some((cache, key, path, _)) = baseline_memo {
        if !cache.verify && !cache.read_only {
            let store = kink_corpus::Store::new(cache.cache);
            crate::memo::write_baseline(
                &store,
                &path,
                &key,
                compiled.artifacts(),
                loaded.baseline.loaded().source_table(),
            );
        } else if let Some(stored) = verify_stored
            && *compiled.artifacts() != stored
        {
            *baseline_mismatch = Some(json!({
                "mutation": null,
                "program": null,
                "cached": {"baseline": "stored compiled baseline differs from live kompile"},
                "live": {"baseline": "live compiled baseline"},
            }));
        }
    }
    // The compiled KORE, parsed once here via `compiled`'s `OnceLock` (reusing the parse from
    // `validate_representation(&compiled)` rather than parsing `definition_kore` again).
    let kore = (*compiled
        .parsed_definition()
        .map_err(|e| input_gate_refusal(format!("could not parse KORE definition: {e}")))?)
    .clone();
    // Each projection's `compare` is checked where the record does not narrow to it, in a K
    // flow: a front end that binds the definition names cells in its own vocabulary and checks
    // them itself (krs `cells::bind`).
    let own = if manifest.definition.is_none() && manifest.record_cells.is_none() {
        crate::manifest::compare_cells(&manifest.projections)
    } else {
        Vec::new()
    };
    let result = result_projection(&compiled, &kore, manifest.record_cells.as_deref(), &own)
        .map_err(|refusal| AdmissionRefusal {
            stage: "result".into(),
            reason: refusal.reason().into(),
            detail: refusal.to_string(),
        })?;
    let projections = projection_results(manifest, &compiled, &kore);
    // The input backend (kink-corpus `input_backend`: the compiled KORE for the main module,
    // refused as `inputs`/`input-refused`), with the corpus's solver budget.
    let mut backend = compiled
        .backend(
            kore.clone(),
            k_rust::kast::identifier::encode(&spec.main_module),
            manifest.budget.backend_options(),
        )
        .map_err(|e| input_gate_refusal(e.to_string()))?;
    // The plain-symbol withhold, on the definition every run executes on (stage `inputs`, the
    // first that holds it; kink-native `plain`).
    plain_one_value_refusal(&mut backend)?;
    if let Some(stop) = &manifest.stop {
        stop_resolved(stop, &mut backend)?;
        stop_condition_bound(stop, &manifest.stop_when)?;
    }
    if let Some(observe) = &manifest.observe {
        observe_resolved(observe, manifest, &mut backend, &compiled, &kore)?;
    }
    let (data, exclusions) = baseline_data(
        &mut backend,
        &kore,
        &compiled.compile_options().builtin_source_prefixes,
        &manifest.assume_joined_k(),
        &manifest.sentence_names,
    )?;
    // The skeleton of every guarded sentence's condition, read from the definition the input
    // backend selected: what a guard can show, whether or not a program enters it.
    let authors = kink_native::coverage::RuleAuthors::of(&compiled);
    let selected = backend.select_definition(None);
    let guard_skeletons = selected
        .as_ref()
        .map(|definition| kink_native::coverage::guard_skeletons(definition, &authors))
        .map_err(|error| {
            format!("the backend's definition could not be selected to read the skeleton: {error}")
        });
    // A front end's binders name each binder once: one selected under its axiom's `UNIQUE_ID`
    // and under its label would be refused by every baseline run's request.
    if let (Some(selection), Ok(definition)) = (&manifest.syntax, &selected) {
        binders_selected_once(selection, definition)?;
    }
    // The definition's syntax, read from the same load: what a sentence inspects and builds.
    let syntax = selected
        .as_ref()
        .map(|definition| kink_native::coverage::syntax_facts(definition, &authors))
        .map_err(|error| {
            format!("the backend's definition could not be selected to read its syntax: {error}")
        });
    // What the runs compare their states up to where they look for a return, read from the same
    // load; absent without `[observe]` (Foldiboy round 4, R4-2).
    let cycle_cells = manifest.observe.as_ref().map(|_| {
        let definition = selected
            .as_ref()
            .map_err(|error| format!("the backend's definition could not be selected: {error}"))?;
        let layout = kink_campaign::CellLayout::of_parsed(&compiled, &kore)
            .map_err(|refusal| format!("{refusal:?}"))?;
        kink_campaign::CycleCells::of(
            manifest.campaign_observe(),
            manifest.campaign_stop(),
            &layout,
            &kore,
            definition,
        )
    });
    let definition = selected
        .map_err(|error| format!("the backend's definition could not be selected: {error}"));
    // A K flow's declared ends, resolved against the definition every program runs on.
    let ends = crate::declared_ends::resolve(manifest, &definition, || {
        crate::evidence::EndReader::of(&compiled)
    })?;
    Ok((
        AdmittedSpec {
            loaded,
            semantic_input,
            compiled,
            validator,
            data,
            exclusions,
            result,
            projections,
            guard_skeletons,
            syntax,
            cycle_cells,
            definition,
            ends,
            admission: AdmissionId::fresh(),
        },
        backend,
    ))
}

/// [`AdmittedSpec::projections`]: in a K flow, each declared `end` projection's own second slot.
fn projection_results(
    manifest: &FlowManifest,
    compiled: &ValidatedDefinition,
    kore: &k_rust::kore::ast::Definition,
) -> BTreeMap<String, Result<ResultProjection, String>> {
    if manifest.definition.is_some() {
        return BTreeMap::new();
    }
    manifest
        .projections
        .iter()
        .filter(|projection| projection.kind == ProjectionKind::End)
        .map(|projection| {
            let cells = projection.compare.as_ref().map(|compare| {
                compare
                    .iter()
                    .map(|cell| RecordCell {
                        cell: cell.clone(),
                        projection: projection.name.clone(),
                    })
                    .collect::<Vec<_>>()
            });
            let result = result_projection(compiled, kore, cells.as_deref(), &[])
                .map_err(|refusal| refusal.to_string());
            (projection.name.clone(), result)
        })
        .collect()
}

/// Each binder of a front end's syntax selection (`FlowManifest::syntax`) is selected once, or
/// the specification is refused at stage `syntax`, reason `binder-selected-twice`, naming the
/// binder and its two selections: a binder is a variable of one axiom, which a selection may name
/// by its `UNIQUE_ID` or its label, and two selections of it would state two caps for one set of
/// values (k-rust `collectBindings` refuses them). The manifest refuses one name selected twice
/// (`FlowManifest::with_syntax`); the two names of one axiom are told apart only by the loaded
/// definition, so here, before any run.
fn binders_selected_once(
    selection: &crate::manifest::SyntaxSelection,
    definition: &k_rust::k_rust_backend::definition::BackendDefinition,
) -> Result<(), AdmissionRefusal> {
    let collection = selection.binders.iter().fold(
        k_rust::k_rust_backend::coverage::BindingCollection::default(),
        |collection, (axiom, variable, cap)| collection.with_binder(axiom, variable, *cap),
    );
    match collection.selected_twice(definition) {
        None => Ok(()),
        Some((by_id, by_label)) => Err(AdmissionRefusal {
            stage: "syntax".into(),
            reason: "binder-selected-twice".into(),
            detail: format!(
                "the binder {} of {} is selected under its UNIQUE_ID and again under its label {}",
                by_id.variable, by_id.axiom, by_label.axiom
            ),
        }),
    }
}

/// Every name of `[stop]` labels a rewrite rule of the specification `backend` loads (kink-native
/// `StopRules::unresolved`: exactly, by label; a `UNIQUE_ID` or an equation's label selects no
/// step), or the specification is refused at stage `stop`, reason `stop-unresolved`, naming each
/// name that does not: a stop no rule of the specification can take states no observation of it.
/// A backend that cannot list its rules refuses it at stage `stop`, reason `backend-error`.
fn stop_resolved(
    stop: &crate::manifest::StopSection,
    backend: &mut Backend,
) -> Result<(), AdmissionRefusal> {
    // A failure to read the rules is the backend's, not a fault of the names: its own reason.
    let unresolved = stop.rules().unresolved(backend).map_err(|failure| AdmissionRefusal {
        stage: "stop".into(),
        reason: "backend-error".into(),
        detail: format!(
            "the specification's rewrite rules could not be read from its backend, so the stop's \
             names could not be checked: {failure:?}"
        ),
    })?;
    if unresolved.is_empty() {
        return Ok(());
    }
    let side = |name: &String| {
        if stop.before.contains(name) {
            format!("before `{name}`")
        } else {
            format!("after `{name}`")
        }
    };
    Err(AdmissionRefusal {
        stage: "stop".into(),
        reason: "stop-unresolved".into(),
        detail: format!(
            "[stop] {}: no rewrite rule of the specification has this label (a stop names a \
             rewrite rule by its exact K label, `MODULE.label`; an equation's label names no \
             step)",
            unresolved.iter().map(side).collect::<Vec<_>>().join(", ")
        ),
    })
}

/// `[stop] when` has a front end that asks it ([`FlowManifest::with_stop_when`]), or the
/// specification is refused at stage `stop`, reason `unsupported-front-end`. A condition is a
/// function of the values of named cells, evaluated in an observer definition; kink-flow's own
/// front end reads a K definition's terms, not values of a definition that declares them, and
/// has no observer to evaluate a function in, so a run would end at other arrivals than the
/// condition names. A K-level condition (a function symbol of a K observer definition applied to
/// cells by label) would be sound by the same argument, but no front end states one.
fn stop_condition_bound(
    stop: &crate::manifest::StopSection,
    slot: &crate::manifest::StopWhenSlot,
) -> Result<(), AdmissionRefusal> {
    match (&stop.when, &slot.0) {
        (Some(when), None) => Err(AdmissionRefusal {
            stage: "stop".into(),
            reason: "unsupported-front-end".into(),
            detail: format!(
                "[stop] when `{}`: a stop condition is a function of the values of the cells it \
                 reads, evaluated in an observer definition, and kink-flow's K front end reads \
                 terms of a K definition with no observer to evaluate it in; run the corpus \
                 through a front end that states the condition's values (`krs kink`), or remove \
                 `when`",
                when.function
            ),
        }),
        _ => Ok(()),
    }
}

/// The flow's projections are ones its front end resolves, or the specification is refused at
/// stage `projection`, reason `unsupported-front-end`: a projection with `views` or `observer`
/// compares functions of the values of cells, evaluated in an observer definition, and a K corpus
/// (no front end bound its definition, [`FlowManifest::definition`]) runs through kink-flow's K
/// front end only, which reads terms of a K definition and has no observer to evaluate a function
/// in (projections package, README D3). A front end that binds the definition resolves the
/// projection's views itself, as the krs front end resolves a view's.
pub(crate) fn projections_supported(manifest: &FlowManifest) -> Result<(), AdmissionRefusal> {
    if manifest.definition.is_some() {
        return Ok(());
    }
    let Some(projection) = manifest
        .projections
        .iter()
        .find(|projection| projection.has_front_end_keys())
    else {
        return Ok(());
    };
    Err(AdmissionRefusal {
        stage: "projection".into(),
        reason: "unsupported-front-end".into(),
        detail: format!(
            "the projection `{}` compares through {}: a function of an observer is evaluated on \
             the values of the cells it reads, and kink-flow's K front end reads terms of a K \
             definition with no observer to evaluate it in: compare the cells as they are, or \
             run the corpus through a front end that reads values (`krs kink`)",
            projection.name,
            projection
                .front_end
                .keys()
                .map(|key| format!("`{key}`"))
                .collect::<Vec<_>>()
                .join(" and ")
        ),
    })
}

/// `[observe]` states an observation of the specification, or the specification is refused at
/// stage `observe`:
/// - `unsupported-front-end`: a key that names a function of an observer (`observer`, a class's
///   `views`, `components` or `when`, a log's `element`) where no front end set the functions
///   that evaluate it ([`crate::FlowManifest::with_observe_functions`]). kink-flow's K front end
///   reads terms of a K definition and has no observer to evaluate a function in; every channel it
///   compares is a cell's content as the cell holds it, which is sound by the end projection's
///   argument. A front end that set them resolved those keys itself.
/// - `point-unresolved`: a class names a rule no rewrite rule of the specification is labelled
///   with (an equation's label names no step), so the class has no events
///   (`backend-error` when the backend cannot list the rules).
/// - `cell-refused`: a cell the configuration does not have, one declared `unobservable`, one
///   that is not a leaf cell of multiplicity 1 below cells of multiplicity 1, or a log cell that
///   does not hold a `List` (kink-campaign `Observe::cell_refusal`), each as the campaign would
///   refuse it before any run.
fn observe_resolved(
    observe: &crate::manifest::ObserveSection,
    manifest: &FlowManifest,
    backend: &mut Backend,
    compiled: &ValidatedDefinition,
    kore: &k_rust::kore::ast::Definition,
) -> Result<(), AdmissionRefusal> {
    let refused = |reason: &str, detail: String| AdmissionRefusal {
        stage: "observe".into(),
        reason: reason.into(),
        detail,
    };
    let keys = observe.front_end_keys();
    if !keys.is_empty() && manifest.observe_functions.0.is_none() {
        return Err(refused(
            "unsupported-front-end",
            format!(
                "{}: a function of an observer is evaluated on the values of the cells it reads, \
                 and kink-flow's K front end reads terms of a K definition with no observer to \
                 evaluate it in: observe the cells as they are, or run the corpus through a front \
                 end that reads values (`krs kink`)",
                keys.join(", ")
            ),
        ));
    }
    let declared = observe
        .campaign()
        .map_err(|reason| refused("declaration", reason))?;
    let unresolved = declared.rules().unresolved(backend).map_err(|failure| {
        refused(
            "backend-error",
            format!(
                "the specification's rewrite rules could not be read from its backend, so the \
                 observation's rules could not be checked: {failure:?}"
            ),
        )
    })?;
    if !unresolved.is_empty() {
        return Err(refused(
            "point-unresolved",
            format!(
                "[observe] {}: no rewrite rule of the specification has this label (a point \
                 class names a rewrite rule by its exact K label, `MODULE.label`; an equation's \
                 label names no step)",
                unresolved
                    .iter()
                    .map(|name| format!("`{name}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    }
    let layout = kink_campaign::CellLayout::of_parsed(compiled, kore)
        .map_err(|refusal| refused("cell-refused", format!("{refusal:?}")))?;
    match declared.cell_refusal(&layout, kore) {
        Some(reason) => Err(refused("cell-refused", format!("[observe] {reason}"))),
        None => Ok(()),
    }
}

fn input_gate_refusal(detail: String) -> AdmissionRefusal {
    AdmissionRefusal {
        stage: "inputs".into(),
        reason: "input-refused".into(),
        detail,
    }
}

/// The baseline's data facts and definition exclusions on its input backend, whose compiled
/// KORE is `kore`: the definition the backend selected for the main module (selecting it loads
/// it, so its load counts are final, as kink-campaign's `Runtime::prepare` reads them), its
/// definition exclusions (kink-native `DefinitionExclusions::of`, with the compile's builtin
/// source prefixes), its full critical-pair check, and every name of `assume_joined` (in the K
/// spelling; `spelling` is the front end's, which the facts print) checked against it (stage
/// `assume-joined`; kink-native `DataFacts::refused_names`: a name must be byte-equal to the name
/// of an undecided finding). The refusal's reason is the first refused name's code
/// (`malformed`, `position-name`, `unnamed-sentence`, `no-digest`, `changed`, `no-finding`,
/// `decided` or `ambiguous`), and its detail gives each refused name with its code and why. A
/// definition exclusion refuses nothing.
fn baseline_data(
    backend: &mut Backend,
    kore: &k_rust::kore::ast::Definition,
    builtin_source_prefixes: &[String],
    assume_joined: &[String],
    spelling: &kink_native::data::SentenceNames,
) -> Result<(DataFacts, DefinitionExclusions), AdmissionRefusal> {
    let selected = backend
        .select_definition(None)
        .map_err(|e| input_gate_refusal(e.to_string()))?;
    let data = DataFacts::spelled(&selected, assume_joined, spelling.clone());
    let refused = data.refused_names();
    match refused.first() {
        None => {
            let exclusions = DefinitionExclusions::of(kore, &selected, builtin_source_prefixes);
            Ok((data, exclusions))
        }
        Some(first) => Err(AdmissionRefusal {
            stage: "assume-joined".into(),
            reason: first.reason.clone(),
            detail: refused
                .iter()
                .map(|refusal| {
                    format!(
                        "`{}` ({}): {}",
                        refusal.name, refusal.reason, refusal.detail
                    )
                })
                .collect::<Vec<_>>()
                .join("; "),
        }),
    }
}

/// The bytes of a program file inside the canonical case root `root`, read as kink-corpus
/// reads corpus input files (`load` stage, `load-error` reason; the detail names the file as the
/// manifest does and the tree as [`CaseRoot::name`] does, never by an absolute path).
fn read_program(root: &CaseRoot, name: &str) -> Result<Vec<u8>, AdmissionRefusal> {
    let path = fs::canonicalize(root.directory.join(name))
        .map_err(|e| load_refusal(format!("cannot read {name}: {e}")))?;
    if !path.starts_with(&root.directory) {
        return Err(load_refusal(format!("{name} escapes {}", root.name)));
    }
    fs::read(&path).map_err(|e| load_refusal(format!("cannot read {name}: {e}")))
}

/// The program text of `source`, whose bytes are `bytes`, by kink's rule: a file must be UTF-8
/// (`load` stage, `load-error` reason), and inline text is its text.
fn program_text(source: &ProgramSource, bytes: Cow<'_, [u8]>) -> Result<String, AdmissionRefusal> {
    match source {
        ProgramSource::Text(text) => Ok(text.clone()),
        ProgramSource::File(name) => String::from_utf8(bytes.into_owned())
            .map_err(|e| load_refusal(format!("{name} is not UTF-8: {e}"))),
    }
}

#[cfg(test)]
mod tests {
    use super::projections_supported;
    use crate::manifest::{ManifestFile, SpecSection};
    use std::path::Path;

    const VIEWS: &str = "[[projection]]\nname = \"bus\"\nviews = { bus = \"WritesView\" }\nobserver = \"p:views\"\n";

    /// kink-flow's K front end refuses a projection with `views` or `observer` (README D3), and
    /// a manifest a front end bound is not refused here: that front end resolves them.
    #[test]
    fn a_projection_with_views_is_refused_under_the_k_front_end_only() {
        let k = ManifestFile::decode(
            &format!("[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n{VIEWS}"),
            Path::new("."),
        )
        .unwrap()
        .bind(None)
        .unwrap();
        let refusal = projections_supported(&k).unwrap_err();
        assert_eq!(refusal.stage, "projection");
        assert_eq!(refusal.reason, "unsupported-front-end");
        assert!(
            refusal
                .detail
                .starts_with("the projection `bus` compares through `observer` and `views`"),
            "{}",
            refusal.detail
        );
        let observer = ManifestFile::decode(
            "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n[[projection]]\nname = \
             \"o\"\nobserver = \"p:views\"\n",
            Path::new("."),
        )
        .unwrap()
        .bind(None)
        .unwrap();
        assert_eq!(
            projections_supported(&observer).unwrap_err().reason,
            "unsupported-front-end"
        );
        // Cells as they are need no observer.
        let plain = ManifestFile::decode(
            "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n[[projection]]\nname = \
             \"p\"\ncompare = [\"k\"]\n",
            Path::new("."),
        )
        .unwrap()
        .bind(None)
        .unwrap();
        assert_eq!(projections_supported(&plain), Ok(()));
        let krs = ManifestFile::decode(
            &format!("[spec]\nkrs = {{ package = \"p\", definition = \"main\" }}\n\n{VIEWS}"),
            Path::new("."),
        )
        .unwrap()
        .bind(Some(SpecSection {
            entry: "definition.k".into(),
            main_module: "MAIN".into(),
            syntax_module: None,
            include_dirs: vec![".".into()],
            md_selector: "k".into(),
            assume_joined: Vec::new(),
        }))
        .unwrap();
        assert_eq!(projections_supported(&krs), Ok(()));
    }
}
