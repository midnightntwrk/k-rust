//! `FLOW.toml`, the corpus manifest an LLM writes (flow README section 5.2).
//!
//! Decoding is strict: an unknown key, a value of the wrong type, a duplicate program id,
//! a program with both `file` and `text`, a `start_sort` without a program text, or a path that
//! leaves the manifest's directory is an error naming the key or the program id, so that a typo
//! is never silently ignored.
//!
//! A `[[program]]` entry may name a pattern of case files instead of one program: `files` (each
//! match is a program text, as `file`, with the entry's other keys shared) or `cases` (each match
//! is a case document: one case, `[inputs]` by input name and the end it expects, `[expect]`, or
//! named cases under `case`). Each match is a program whose id is its path relative to the
//! manifest's directory, as matched (`programs/sum.imp`), and each named case of a matched
//! document a program whose id is that path, `#` and its name (`cases/boot.toml#reset`), so a
//! case is added or removed by adding or removing its file or its table, and its id is the same
//! on every run and host. A case's `run` is refused: kink runs every program as the corpus says.
//! The entry is replaced in place by its matches, sorted by path, each document's named cases in
//! document order, so the program order is a function of the corpus's files, never of the order
//! the file system lists a directory in. A pattern that matches nothing is an error, not an empty
//! corpus; an id that a listed program or another match also gives is an error (`duplicate
//! program id`). The case documents are read here,
//! inside the manifest's directory by the program-file rule, so the decoded programs are the
//! whole corpus for both front ends. An entry's `exclude` drops each program a pattern of it
//! holds, by the rule a projection's `domain` selects by (`Excludes`): a case document it drops
//! whole is not read; a pattern that removes nothing, and an entry left with no program, are
//! errors.
//!
//! `[corpus] root` names the tree the cases are read from ([`CorpusSection`], [`CaseRoot`]), a
//! path relative to the manifest's directory that may climb above it: a `[[program]]`'s `file`
//! and patterns, the case documents and the files they name are then relative to that root and
//! stay inside it, and a matched program's id is its path relative to the root, so the flows of
//! several definitions that name one root give each case one id. Every other path stays relative
//! to the manifest's directory, which is also the root without `[corpus]`; what the rest of this
//! documentation says of the manifest's directory holds, for the cases, of the root.
//!
//! `[[patterns]]` declares where the corpus's patterns are written, as `[[program]]` declares its
//! programs ([`PatternsEntry`]): kink pattern lists a glob matches (`files`), with the matching
//! rules of a `cases` pattern, or a KRS patterns package (`krs`). Only `query` and `fuzz
//! --pattern` read them (`crate::pattern::declared`), and they are in no digest or key.
//!
//! `[stop]` names where every program's run ends besides its own end ([`StopSection`]): rules to
//! stop before or after, and a count, which a program may override (`stop_count`). A K corpus
//! names each rule by its exact K label; a KRS corpus by KRS item or label, which the krs front
//! end maps to the exact labels before kink-flow reads them. `[stop] when` names a stop condition
//! ([`StopWhenSection`]), which only a front end that reads the definition's values states
//! ([`FlowManifest::with_stop_when`]); kink-flow's own K front end refuses it at stage `stop`.
//!
//! `[observe]` declares observation channels every run is compared by besides its end
//! ([`ObserveSection`]): point classes (rules on their before or after side, cells, a stuttering
//! mode with no default) and logs (a `List` cell read at named classes' events and where the
//! path ends). A K corpus names each rule by its exact K label and each cell by its K cell name.
//! Its keys that name functions of an observer (`observer`, a class's `views`, `components` and
//! `when`, a log's `element`) are decoded for a front end that evaluates functions of values,
//! which resolves them and sets the functions on the manifest
//! ([`FlowManifest::with_observe_functions`]); kink-flow's own K front end refuses them at stage
//! `observe` (`crate::admit`).
//!
//! One schema serves both front ends. `[spec]` declares the specification in one of two ways
//! ([`SpecDecl`]): a K specification (`entry`, `main_module`, ...), which kink-flow loads as
//! written, or a KRS package's emitted K (`krs = { package = "story-plus", definition = "main" }`),
//! which the krs front end binds to the K it emitted for that definition.
//! A KRS declaration names its package and its facet: every file of a flow (the emitted K, the
//! mutations, each section of the corpus record) is a function of one definition, so the flow
//! says which, and a command that selects another is refused before it writes
//! ([`KrsSpec::name`]). [`ManifestFile`] is the decoded file
//! before that binding; [`ManifestFile::bind`] gives the [`FlowManifest`] every command runs on,
//! so every other key decodes once, for both front ends.

mod case_document;
mod case_pattern;
mod check;
mod ends;
mod implementation;
mod pattern_sources;
mod projection;
mod waiver;

use crate::admit::InputDecoder;
use crate::evidence::{EndRenderer, Renderer};
use case_pattern::CasePattern;
pub use check::{CheckRelation, CheckSection, CheckWaiver, SPECIFICATION};
pub(crate) use ends::symbol as end_symbol;
pub use ends::{EndClass, EndDeclaration};
pub use implementation::{
    AnswerSpace, CallsSection, DifferenceSection, Given, IdentityFiles, IdentitySection,
    ImplementationSection, ViewSection,
};
use kink_corpus::ProgramSource;
pub use pattern_sources::PatternsEntry;
pub use projection::{
    Count, DEFAULT_PROJECTION, Direction, DomainFloor, MaxRegression, Membership, MetricSection,
    MetricSource,
    ProjectionDomain, ProjectionKind, ProjectionSection, RecordCell, Relation,
    UNRESOLVED_MEMBERSHIP, compare_cells, default_projection,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt, fs,
    num::NonZeroU64,
    path::{Component, Path, PathBuf},
    sync::Arc,
};
use toml::{Table, Value};
pub use waiver::{CitationForm, WaiverOutcome, is_catalogue_id};

/// Default wall-clock budget of one program run, in milliseconds.
pub const DEFAULT_TIME_MS: u64 = 10_000;
/// Default rewrite-depth bound of one program run. Every run is bounded (NEXT-PLAN 2.2
/// forbids unbounded runs), so the bound is never absent.
pub const DEFAULT_MAX_DEPTH: u64 = 100_000;
/// The default of `[budget] work_factor` (FB45-KINK): a mutant's result run of a program whose
/// baseline run counted `P` polls may count `max(5 × P, P_max)` polls, `P_max` the largest `P` of
/// the corpus's comparable programs (kink-campaign `WorkBudget::Calibrated`).
pub const DEFAULT_WORK_FACTOR: u64 = 5;
/// Default include directories: the manifest's directory.
pub const DEFAULT_INCLUDE_DIRS: [&str; 1] = ["."];
/// Default Markdown code-block selector.
pub const DEFAULT_MD_SELECTOR: &str = "k";

/// A decoded corpus manifest. Every path is relative to [`FlowManifest::directory`].
#[derive(Clone, Debug, PartialEq)]
pub struct FlowManifest {
    /// The directory holding the manifest; the root that every path stays inside, but the paths
    /// of the cases where `[corpus]` names their root ([`Self::case_root`]).
    pub directory: PathBuf,
    /// `[corpus]`: the root the flow reads its cases from, when the manifest names one
    /// ([`CorpusSection`]); `None`: the cases are in the manifest's directory.
    pub corpus: Option<CorpusSection>,
    pub spec: SpecSection,
    /// The definition a KRS flow names, `PACKAGE:FACET` ([`KrsSpec::name`]), which the corpus
    /// record's header states ([`crate::lock`]); `None` for a K flow, whose `[spec]` is the
    /// specification itself.
    pub definition: Option<String>,
    /// The name a case's `expect_for` scopes an expectation to this flow's definition by
    /// ([`SpecDecl::expect_scope`]): a K flow's main module as written, a KRS flow's facet.
    pub expect_scope: String,
    pub budget: Budget,
    pub programs: Vec<Program>,
    /// `[[projection]]`: the projections the flow declares, in the order written; empty when it
    /// declares none, and then it has the one [`default_projection`] ([`Self::projections`]).
    pub projections: Vec<ProjectionSection>,
    /// The cells the result record keeps, the programs' second slot: the union of the cells the
    /// declared projections compare, each with the first projection naming it, by the front
    /// end's names (K names once a front end bound them); `None`, every cell the specification
    /// does not declare unobservable, when the flow declares no projection or one that keeps
    /// every cell (`projection::record_cells`). A snapshot projection adds none, since it reads no
    /// side of the definition, and an implementation's views add none: an implementation is no
    /// input of the definition's runs.
    pub record_cells: Option<Vec<RecordCell>>,
    /// The identity of each declared projection's functions of an observer (`views`,
    /// `observer`), by projection name, as the front end that resolved them states it
    /// ([`Self::with_projection_observation`]): what every document names as the projection's
    /// `observation` ([`Self::projections_value`]). Empty for a decoded `FLOW.toml`: kink-flow
    /// evaluates no function of a value, and admission refuses a projection that names one in a
    /// K flow. No run of the definition reads a projection's functions, so it is in no digest or
    /// key.
    pub projection_observations: BTreeMap<String, serde_json::Value>,
    /// `[run] projections`: the names of the projections `run` judges every mutation under, in
    /// the order written, each a projection of [`Self::projections`] that is no snapshot
    /// projection, and none twice; `None`: every projection the flow has but its snapshot
    /// projections ([`Self::run_projections`]).
    pub run_projections: Option<Vec<String>>,
    /// `[run] determinacy`: whether every pair has a determinacy slot after its other slots
    /// (kink-campaign `RunOptions::determinacy`; kink `trust.md`, "What a determinacy kill
    /// trusts"), which kills a mutant whose run reaches a value the definition's decisions leave
    /// open where the baseline's complete run reads none. `false` without the key, under which
    /// every run, slot, key and verdict is the one before the key existed.
    pub run_determinacy: bool,
    /// `[run] prune`: whether `run` proves a program agrees with a mutant without running it,
    /// where the baseline's complete run of the program reads nothing the mutant changes
    /// (agreement pruning, kink-campaign `PrunePlan`), and reads the pruned records it wrote
    /// ([`crate::outcomes::OutcomeRecord::pruned`]); `true` without the key. `run --prune
    /// on|off` overrides it. It changes which programs run, never a verdict: it is in no digest
    /// or key.
    pub run_prune: bool,
    /// `[run] executed_cells_only`: under first-kill, a row's search under the projections stops
    /// once a listed projection kills, and every other listed projection is judged on the cells
    /// already run, `killed` or `not-judged`, never a status that says it is not killed
    /// (README, "Kills under each projection"). `false` without the key, under which every run,
    /// row and lock is the one before the key existed. In no digest, key or lock header: no run
    /// of the definition reads it.
    pub run_executed_cells_only: bool,
    /// `[stop]`: where every program's run ends besides its own end, when the manifest says;
    /// `None`: every run ends where its paths end.
    pub stop: Option<StopSection>,
    /// `[observe]`: the observation channels every run is compared by besides its end, when the
    /// manifest declares some; `None`: every run is compared by its end only.
    pub observe: Option<ObserveSection>,
    /// `[coverage]`: what `coverage` asks of the corpus ([`CoverageSection`]); its defaults
    /// without the section.
    pub coverage: CoverageSection,
    /// `[[implementation]]`: other implementations of the corpus's system, which `compare` runs
    /// on every program and compares with the definition ([`ImplementationSection`]), in the
    /// order written. No run of the definition reads them, so they are in no digest or key.
    pub implementations: Vec<ImplementationSection>,
    /// `[[check]]`: the checks between subjects ([`CheckSection`]), each comparing the values its
    /// subjects (the specification and implementations) give of one projection, in the order
    /// written, each with its waivers. No run of the definition reads them, so they are in no
    /// digest or key.
    pub checks: Vec<CheckSection>,
    /// `[[waiver]] check = "mutation"`: the survivors the flow accounts for, each by the row id
    /// `run` gives its mutation ([`MutationWaiver`]), in the order written. `run` reads them
    /// against its list ([`crate::mutation::MutationList::check_waivers`]); they are in no digest,
    /// key or lock.
    pub mutation_waivers: Vec<MutationWaiver>,
    /// `[[same_theory]]`: the invariance pairs ([`crate::invariance`]), in the order written. No
    /// run of one program reads them, so they are in no digest, key or lock.
    pub same_theory: Vec<crate::invariance::SameTheory>,
    /// `[[end]]`: the ends a K flow's definition declares, each by a K function the definition
    /// defines ([`EndDeclaration`]), in the order written; empty when the manifest declares none.
    /// Admission resolves them against the definition (stage `ends`), and refuses them in a flow
    /// a front end binds, whose front end reads the definition's ends itself. Every command
    /// evaluates them again at the ends it reads, so they are in no digest or key.
    pub ends: Vec<EndDeclaration>,
    /// `[[patterns]]`: where the corpus's patterns are declared ([`PatternsEntry`]), in the
    /// order written; empty when the manifest declares none. Only `query` and `fuzz --pattern`
    /// read them (`crate::pattern::declared_patterns`), so they are in no digest or key.
    pub patterns: Vec<PatternsEntry>,
    /// `[mutations] lists`: the flow's own mutation lists, each a path relative to the
    /// manifest's directory as its glob matched it, in the order the globs are written (each
    /// glob's matches sorted by path); empty when the manifest names none. Only a `prune` that
    /// names the flow by its manifest alone reads them ([`crate::prune`], "Several flows"), so
    /// they are in no digest or key.
    pub mutation_lists: Vec<String>,
    /// `[spec] hook_modules`: the hook modules the definition is run with, in the order written,
    /// each read when the manifest is decoded ([`HookModule`]); empty when the manifest names
    /// none. A module computes the values of the hooks of the namespace it serves
    /// (`docs/hook-module-abi.md`), so every run of the definition, and every verdict kink makes
    /// of one, depends on its bytes: each module's identity is a member of the specification and
    /// execution digests, and so of every key built on them (`crate::digest`, "Hook modules"),
    /// and the admission record names each module by path and identity. Admission loads them
    /// (stage `hook-modules`, `crate::admit`): every side of the definition is compiled admitting
    /// their namespaces and loaded with the default hook table followed by their providers.
    /// A K flow names them in its manifest; a flow a front end binds is given them by the front
    /// end that builds them ([`Self::with_hook_modules`]: the krs front end builds a package's
    /// modules from its hooks crate, as `krs run` and `krs prove` do), and its manifest may not
    /// name any.
    pub hook_modules: Vec<HookModule>,
    /// The front end's stop condition, which asks `[stop] when` at each arrival
    /// ([`Self::with_stop_when`]). A decoded `FLOW.toml` has none: kink-flow reads no values of
    /// the definition, so admission refuses a `when` without it (stage `stop`,
    /// `unsupported-front-end`).
    pub stop_when: StopWhenSlot,
    /// The front end's functions of an observer, which give `[observe]`'s contents, filters and
    /// log elements ([`Self::with_observe_functions`]). A decoded `FLOW.toml` has none: kink-flow
    /// evaluates no function of a value, so admission refuses a key that names one without it
    /// (stage `observe`, `unsupported-front-end`).
    pub observe_functions: ObserveFunctionsSlot,
    /// The front end's reading of typed inputs (a program's `inputs`), which the front end that
    /// knows the inputs' declared types sets ([`Self::with_input_decoder`]). A decoded `FLOW.toml`
    /// has none: kink reads K text only, and admission refuses a program with `inputs` without
    /// a decoder (`typed-inputs`).
    pub input_decoder: Decoder,
    /// The front end's renderer of kill evidence, which the front end that reads the
    /// definition's ends at its own level sets ([`Self::with_end_renderer`]). A decoded
    /// `FLOW.toml` has none: kill evidence is kink's own, cells by K label and values as K text
    /// ([`crate::evidence`], "The format of the evidence").
    pub end_renderer: Renderer,
    /// The claim helpers among the specification's sentences, each by its K module and its
    /// label as the sentence writes it (bare, or `MODULE.x`): equations of a function that, within
    /// the definition, only claims apply. Claims are proof obligations outside the executable
    /// definition, so only a front end that sees the claims beside the definition knows which
    /// sentences these are, and sets them ([`Self::with_claim_helpers`]); a decoded `FLOW.toml`
    /// has none. Such a sentence is no obligation of any coverage family, whatever the programs
    /// did ([`Self::is_claim_helper`]): `coverage` gives it the status `claim-helper` and lists
    /// no condition flip that changes it.
    pub claim_helpers: BTreeSet<(String, String)>,
    /// Authored rule and context sentences belonging to delegated dependency packages, each by
    /// its K module and label (bare, or `MODULE.x`), set by a front end from
    /// `[coverage] delegate_packages` ([`Self::with_delegated_rules`]). Empty for a decoded
    /// `FLOW.toml`.
    pub delegated_rules: BTreeSet<(String, String)>,
    /// Strict/seqstrict productions belonging to delegated dependency packages, each by its K
    /// module and K label, set by a front end from `[coverage] delegate_packages`
    /// ([`Self::with_delegated_strict_productions`]). Empty for a decoded `FLOW.toml`.
    pub delegated_strict_productions: BTreeSet<(String, String)>,
    /// The functions of the definition's declared ends, as KORE symbols: each end's function of
    /// the configuration and its reason's. A front end that reads declared ends sets them
    /// ([`Self::with_end_functions`]); `coverage` gives an equation only they reach the status
    /// `declared-end` (`crate::coverage`). Empty for a decoded `FLOW.toml`.
    pub end_functions: BTreeSet<String>,
    /// KORE symbols applied in configuration-variable default expressions
    /// (`#[k::config_var(default = ...)]`), seeded into `coverage`'s execution reach `R`
    /// ([`Self::with_config_default_functions`]). Empty for a decoded `FLOW.toml`.
    pub config_default_functions: BTreeSet<String>,
    /// The definition's reachable functions whose totality its author states without a check, each
    /// its symbol and the reason as written, sorted and deduplicated by symbol
    /// ([`Self::with_assumed_totals`]). The record (`--lock`) states them in each section it
    /// writes, and `coverage` reports surface them under `assumptions.assumed_totals`, so that a
    /// change of the list is a change of the section, as a change of the definition's verdicts is
    /// ([`crate::lock`]). Empty for a decoded `FLOW.toml`.
    pub assumed_totals: Vec<(String, String)>,
    /// The definition's reachable functions explicitly marked `underspecified = ".."`, each its
    /// symbol and reason, sorted and deduplicated by symbol
    /// ([`Self::with_underspecified_functions`]). The record (`--lock`) states them in each
    /// section it writes (`[<command>.underspecified]`), and `coverage` reports surface them under
    /// `assumptions.underspecified`, kept distinct from [`Self::assumed_totals`]. Empty for a
    /// decoded `FLOW.toml`.
    pub underspecified_functions: Vec<(String, String)>,
    /// The front end's spelling of the sentences finding names name (kink-native
    /// `SentenceNames`): `[spec] assume_joined` is written in it, and every document prints names
    /// in it. A front end that names sentences its own way sets it
    /// ([`Self::with_sentence_names`]: the krs front end spells a sentence by the KRS item that
    /// wrote it); a decoded `FLOW.toml` has none, and names its sentences by their K labels.
    pub sentence_names: kink_native::data::SentenceNames,
    /// The front end's reading of the syntax family ([`SyntaxSelection`]), which a front end
    /// that knows which sorts its author declared and which variables are template binders sets
    /// ([`Self::with_syntax`]). A decoded `FLOW.toml` has none: kink-flow reads the authored sorts
    /// from the specification itself, and selects no binder.
    pub syntax: Option<SyntaxSelection>,
    /// `[owed]`: the programs the flow says owe a value ([`OwedSection`]; a8's ruling Q30), where
    /// the manifest names a list; `None` otherwise, and then no mutant's ticket is ever a kill.
    pub owed: Option<OwedSection>,
    /// `[ruled]`: the programs the flow says are judged by their ruling and not by their
    /// baseline's value ([`RuledSection`]), where the manifest names a list; `None` otherwise,
    /// and then every counting program kills by a difference from its baseline.
    pub ruled: Option<RuledSection>,
}

/// `[owed] programs = "PATH"`: the list of the programs that owe a value (a8's ruling Q30,
/// 2026-12-09: inside the boundary, a program whose argued end is a value owes it, so a mutant
/// that answers a ticket there instead is killed). Which programs owe one is the list's
/// producer's judgement, not kink's: the boundary, which program's run is the one the boundary
/// owes a value of, and which recorded end is a value are facts of the definition and its corpus
/// that kink does not compute, so kink reads them precomputed, never computing them again per run.
/// The list is a TOML file, relative to the manifest's directory, of exactly two keys:
/// `source`, a nonblank string naming what produced it (the boundary checker and its revision),
/// and `programs`, an array of distinct program ids of this flow. Decoding refuses a list that
/// names a program the flow does not have (a stale list, or another flow's), as it refuses any
/// other key. Every command reads the list's bytes once, at decode, and names them
/// ([`Self::sha256`]) beside `source` in its run document.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwedSection {
    /// The list's path as written, relative to the manifest's directory.
    pub path: String,
    /// The list's `source`.
    pub source: String,
    /// The SHA-256 of the list's bytes as read at decode.
    pub sha256: kink_patch::Sha256Digest,
    /// The listed program ids.
    pub programs: BTreeSet<String>,
}

impl OwedSection {
    /// The run document's `owed`: the list's path, source and digest, the number of programs it
    /// lists, the programs of `owing` (those that owe a value in this run, `results::owed_programs`)
    /// and each listed program that does not, with why (`results::owes`).
    #[must_use]
    pub fn value(&self, owing: &BTreeSet<String>, not_owing: &[(String, String)]) -> serde_json::Value {
        serde_json::json!({
            "programs": self.path,
            "source": self.source,
            "sha256": self.sha256.to_string(),
            "listed": self.programs.len(),
            "owing": owing.len(),
            "not_owing": not_owing
                .iter()
                .map(|(id, why)| serde_json::json!({"program": id, "why": why}))
                .collect::<Vec<_>>(),
        })
    }
}

/// `[ruled] programs = "PATH"`: the list of the programs a mutant kills only where its ends do
/// not meet the program's ruling (its case's `[expect]`), never by a difference from the
/// baseline's value alone. The list has the form of `[owed]`'s ([`OwedSection`]: `source` and
/// `programs`, decoded and refused alike, naming `ruled.programs`).
///
/// Why such a program exists. A kill is a proved difference from the baseline: the baseline is
/// the reference because, on a program whose ruling states one end, the baseline meeting it makes
/// every other end wrong. Where a ruling accepts several ends as equally right (a set of
/// acceptable ends, each of which the definition's obligations allow on that program), a
/// mutant's end that differs from the baseline's and still meets the ruling shows nothing the
/// ruling requires: the two definitions give two acceptable answers. Only a mutant end the
/// ruling refutes is a defect the program detects. Which rulings are of that kind (several ends,
/// each as right as the others, rather than a ruling that is merely loose about a value) is the
/// list producer's judgement, a fact of the corpus kink does not compute, so kink reads it
/// precomputed, as it reads `[owed]`. On krs's native kore.k flow these are the P3_BESIDE
/// documents (`why = "p3"`: a `nomodel` end beside its P3 record, where every answer that claims
/// nothing about model existence is vacuously sound on a text with no model, its arguments held
/// to what is claimed apart from the models, and nothing is owed), and the documents outside its
/// boundary whose end is value-bearing (`why = "ticket-value"`: they accept that end and a ticket,
/// no value being owed there, and refute every other value). kink reads neither tag.
///
/// What kink does with it. A listed program whose baseline meets its ruling (it counts, and its
/// expectation `holds`; `results::rules`) is ruled in the run: it is outside O, as a waived program
/// at its `reaches` is, and the waived phase judges it with the same decision
/// (`search::waived`): a difference whose mutant ends the ruling refutes kills, one whose mutant
/// ends meet it is reported (`ruled_beside`) and kills nothing, and one the ruling's check cannot
/// judge is undecided (`ruled_undecided`). It still counts towards `coverage`'s obligations and
/// its flips' kills, and its baseline polls stay in the corpus's floor of polls, so no mutant's
/// bound of polls moves. A listed program that fails the premise is reported (`ruled.not_ruled`)
/// and judged as any program. A program may not be both owed and ruled: an owed value is one
/// value, which a ruled program by its producer's judgement does not have.
pub type RuledSection = OwedSection;

/// A front end's reading of `coverage`'s syntax family ([`FlowManifest::syntax`]): the sorts
/// whose productions are its obligations, and the template binders whose values every baseline
/// run records.
///
/// kink-flow's own reading, for a specification without a front end, takes as authored every
/// sort the specification's own sentences declare that no library sentence declares, and selects
/// no binder: K has no notion of a template's field, so no variable of a K sentence is one
/// (`crate::coverage`, "Syntax").
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SyntaxSelection {
    /// The authored sorts, by K name: each constructor production of one is an obligation.
    pub sorts: BTreeSet<String>,
    /// The template binders, each `(axiom, variable, cap)`: the axiom by its `UNIQUE_ID` or its
    /// label, the variable as the compiled definition writes it, and the most values a run keeps
    /// of it (k-rust `collectBindings`).
    pub binders: BTreeSet<(String, String, usize)>,
    /// Authored productions excluded from the syntax and parser-production universes (e.g. those
    /// declared by delegated dependency packages), by K label (`klabel`). Scoping happens at the
    /// production level rather than the sort level so own-package constructors added to a
    /// delegated package's sort remain obligations.
    pub excluded_productions: BTreeSet<String>,
    /// Authored sorts whose unlabeled `[token]` productions are excluded from
    /// `parser_productions` because the sort itself is declared by a delegated dependency package.
    pub excluded_token_sorts: BTreeSet<String>,
}

impl SyntaxSelection {
    /// The selection as a result key names it: every baseline run records under it, so a record
    /// written under another selection holds other bindings.
    #[must_use]
    pub fn key_value(&self) -> serde_json::Value {
        let mut value = serde_json::json!({
            "sorts": self.sorts,
            "binders": self
                .binders
                .iter()
                .map(|(axiom, variable, cap)| serde_json::json!([axiom, variable, cap]))
                .collect::<Vec<_>>(),
        });
        if !self.excluded_productions.is_empty() {
            value["excluded_productions"] = serde_json::json!(self.excluded_productions);
        }
        if !self.excluded_token_sorts.is_empty() {
            value["excluded_token_sorts"] = serde_json::json!(self.excluded_token_sorts);
        }
        value
    }
}

/// A front end's stop condition ([`kink_campaign::StopWhen`]), or none. Two slots are equal when
/// both are empty or both hold conditions of one identity.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StopWhenSlot(pub Option<kink_campaign::StopWhen>);

/// A front end's functions of an observer for `[observe]` ([`kink_campaign::ObserveFunctions`]),
/// or none. Two slots are equal when both are empty or both hold functions of one identity.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ObserveFunctionsSlot(pub Option<kink_campaign::ObserveFunctions>);

/// A front end's [`InputDecoder`], or none. Two manifests' decoders are equal when both are
/// absent or both are the same decoder value.
#[derive(Clone, Default)]
pub struct Decoder(pub Option<Arc<dyn InputDecoder + Send + Sync>>);

impl Decoder {
    /// The decoder, when a front end set one.
    #[must_use]
    pub fn get(&self) -> Option<&(dyn InputDecoder + Send + Sync)> {
        self.0.as_deref()
    }
}

impl fmt::Debug for Decoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if self.0.is_some() {
            "Decoder(Some(..))"
        } else {
            "Decoder(None)"
        })
    }
}

impl PartialEq for Decoder {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}

impl Eq for Decoder {}

/// `[spec]`: how to load the K specification.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpecSection {
    pub entry: String,
    pub main_module: String,
    pub syntax_module: Option<String>,
    pub include_dirs: Vec<String>,
    pub md_selector: String,
    /// `assume_joined`: the findings of the definition's full critical-pair check the author
    /// names as premises (fz26 KINK-BASELINE-FINDINGS), each by the name k-rust-backend's
    /// `data_term::names` gives it (`kind:SENTENCES#DIGEST`, the name `coverage` prints and
    /// k-rust-fuzz's `definition-findings` and `assume-joined` use, in the front end's spelling
    /// [`FlowManifest::sentence_names`]), sorted and without repeats. A text that is no name of
    /// that grammar is refused at decode. Empty by default: a definition with a finding then has
    /// no data, and every mutation is `unknown` (`baseline-findings`).
    pub assume_joined: Vec<String>,
}

/// `[coverage]`: what `coverage` asks of the corpus ([`crate::coverage`]). Every key is decoded
/// here; whether this build can honour a value is the `coverage` command's to say, which refuses
/// what it cannot, so that the other commands, which do not read the section, run on the corpus
/// as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverageSection {
    /// `depth`: the length of the sequences the deeper families count (rule windows, syntax
    /// paths); 1, the default, counts single items.
    pub depth: NonZeroU64,
    /// `mcdc`: the guarded rules whose requirements gain unique-cause obligations
    /// ([`Mcdc`]); none by default.
    pub mcdc: Mcdc,
    /// `parser_productions`: whether to compute the Tier-1 `parser_productions` coverage family
    /// (grammar productions used in each accepted parse); `false` by default.
    pub parser_productions: bool,
    /// `max_obligations`: the most items a family of depth above 1 lists (its covered items,
    /// those a waiver names, then its frontier up to the bound); 100 000 by default. It bounds
    /// the listing, never the universe, which is counted whatever its size: past it, the frontier
    /// items that come last are counted and not listed, with a warning (`crate::coverage`).
    pub max_obligations: NonZeroU64,
    /// `delegate_packages`: KRS dependency Cargo package names whose coverage obligations are
    /// delegated to those packages' own corpora, in the order written, without repeats; empty by
    /// default. Valid only for `[spec] krs` flows.
    pub delegate_packages: Vec<String>,
    /// `delegate_modules`: K module names whose coverage obligations are delegated, in the order
    /// written, without repeats; empty by default.
    pub delegate_modules: Vec<String>,
    /// `[coverage.rule_windows]`: the rule windows family's own settings ([`DeepFamily`]).
    pub rule_windows: DeepFamily,
    /// `[coverage.syntax_paths]`: the syntax paths family's own settings ([`DeepFamily`]).
    pub syntax_paths: DeepFamily,
    /// `[coverage.equation_windows]`: the equation windows family's own settings
    /// ([`DeepFamily`]). Its depth is at most [`EQUATION_WINDOWS_MAX_DEPTH`]: a `depth` above it
    /// is refused here, and the shorthand or `--depth` above it computes the family at it
    /// ([`CoverageSection::computed_depth_of`]).
    pub equation_windows: DeepFamily,
    /// The flow's `[[waiver]]`s of `check = "obligation"`: the obligations the corpus's author
    /// waives instead of covering, in the order written, each item at most once; empty by default. Whether each names an item a
    /// family lists is the `coverage` command's to say, since the ids are the document's.
    pub argued: Vec<ArguedItem>,
    /// `[[coverage.invariant]]`: the invariants obligation waivers name, in the order written,
    /// each name at most once; empty by default. Whether a waiver uses each, and whether the front end
    /// resolves its function and cells, is the `coverage` command's to say.
    pub invariants: Vec<Invariant>,
    /// `[[coverage.pending]]`: the derived condition flips accounted for as pending on a ticket
    /// while k-rust's consistency check leaves them `consistency-open`, in the order written, each
    /// flip at most once; empty by default. Whether each names a derived flip is the `coverage`
    /// command's to say, since the flip ids are the front end's.
    pub pending: Vec<PendingFlip>,
    /// Whether the manifest has a `[coverage]` section (the document's `settings.source`).
    pub declared: bool,
    /// `[citations] form`: under `kk`, `coverage` checks that each coverage id an obligation
    /// waiver cites is an obligation of the definition.
    pub citations: CitationForm,
}

/// The settings of one family of depth above 1 (`[coverage.rule_windows]`,
/// `[coverage.syntax_paths]`, `[coverage.equation_windows]`). Each key it omits takes the
/// `[coverage]` key of the same name, the shorthand for every deep family; a key it states
/// overrides that shorthand for this family alone. `--depth` overrides every family's depth,
/// stated or not ([`CoverageSection::depth_of`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DeepFamily {
    /// `depth`: the length of the sequences this family counts; `None`: `[coverage] depth`.
    pub depth: Option<NonZeroU64>,
    /// `max_obligations`: the most items this family lists; `None`: `[coverage]
    /// max_obligations`.
    pub max_obligations: Option<NonZeroU64>,
    /// `scope`: the patterns that select the items' roots, in the order written, without
    /// repeats; empty (the default) selects every root ([`ScopePattern`]).
    pub scope: Vec<ScopePattern>,
    /// Whether the manifest has the family's section.
    pub declared: bool,
}

/// What a [`ScopePattern`] reads of an item's root.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ScopeKey {
    /// `module:<glob>`: the module that declares the root's sentence.
    Module,
    /// `sort:<glob>`: the sort of the root production (syntax paths only: a rule has no sort of
    /// its own).
    Sort,
    /// `label:<glob>`: the root's label (a rule's `label` attribute, as written or without the
    /// `<module>.` the compile puts before it; a production's K label).
    Label,
}

impl ScopeKey {
    /// The pattern's prefix, without its colon.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Module => "module",
            Self::Sort => "sort",
            Self::Label => "label",
        }
    }
}

/// One `scope` pattern of a deep family: `module:<glob>`, `sort:<glob>` or `label:<glob>`. The
/// glob matches a whole name, `*` standing for any run of characters (none included) and `?` for
/// any one character; every other character stands for itself.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopePattern {
    pub key: ScopeKey,
    pub glob: String,
}

impl ScopePattern {
    /// The pattern as written: `<key>:<glob>`.
    #[must_use]
    pub fn text(&self) -> String {
        format!("{}:{}", self.key.name(), self.glob)
    }

    /// Whether the glob matches the whole of `name`.
    #[must_use]
    pub fn matches(&self, name: &str) -> bool {
        glob_matches(
            &self.glob.chars().collect::<Vec<_>>(),
            &name.chars().collect::<Vec<_>>(),
        )
    }
}

/// Whether `glob` (`*` any run, `?` any one character) matches the whole of `name`, by the
/// classic two-pointer walk that backtracks to the last `*` only, so in time linear in the product
/// of the lengths at worst.
fn glob_matches(glob: &[char], name: &[char]) -> bool {
    let (mut g, mut n) = (0, 0);
    let mut star = None::<(usize, usize)>;
    while n < name.len() {
        if g < glob.len() && (glob[g] == '?' || (glob[g] != '*' && glob[g] == name[n])) {
            g += 1;
            n += 1;
        } else if g < glob.len() && glob[g] == '*' {
            star = Some((g, n));
            g += 1;
        } else if let Some((at, matched)) = star {
            g = at + 1;
            n = matched + 1;
            star = Some((at, matched + 1));
        } else {
            return false;
        }
    }
    glob[g..].iter().all(|c| *c == '*')
}

impl DeepFamily {
    /// Whether the family's scope selects a root whose module, sort (`None`: the root has none)
    /// and labels (the spellings of its label, none where it has none) are these: some pattern
    /// matches, a label pattern matching any spelling, or there is no pattern.
    #[must_use]
    pub fn selects(&self, module: &str, sort: Option<&str>, labels: &[&str]) -> bool {
        self.scope.is_empty()
            || self.scope.iter().any(|pattern| match pattern.key {
                ScopeKey::Module => pattern.matches(module),
                ScopeKey::Sort => sort.is_some_and(|sort| pattern.matches(sort)),
                ScopeKey::Label => labels.iter().any(|label| pattern.matches(label)),
            })
    }

    /// The document's `settings.families.<family>`: the depth and bound the command computes the
    /// family at, its scope as written, and whether the manifest has its section.
    #[must_use]
    pub fn value(&self, depth: NonZeroU64, max_obligations: NonZeroU64) -> serde_json::Value {
        serde_json::json!({
            "depth": depth.get(),
            "max_obligations": max_obligations.get(),
            "scope": self.scope.iter().map(ScopePattern::text).collect::<Vec<_>>(),
            "declared": self.declared,
        })
    }
}

/// The deep families a manifest can set apart, by their `[coverage.<family>]` names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeepKind {
    RuleWindows,
    SyntaxPaths,
    EquationWindows,
}

/// The longest chain of equations the equation windows family counts. k-rust reports a run's
/// equation edges as pairs of equations, each once per run, without the applications they join:
/// a pair is an observed application of its child under its parent, so a chain of two is exact,
/// while two pairs `(A, B)` and `(B, C)` of one run need not be one application of `B` under `A`
/// with `C` under it, so a longer chain read from them could be covered by no run.
pub const EQUATION_WINDOWS_MAX_DEPTH: u64 = 2;

impl CoverageSection {
    /// The settings of the deep family `kind`.
    #[must_use]
    pub fn family(&self, kind: DeepKind) -> &DeepFamily {
        match kind {
            DeepKind::RuleWindows => &self.rule_windows,
            DeepKind::SyntaxPaths => &self.syntax_paths,
            DeepKind::EquationWindows => &self.equation_windows,
        }
    }

    /// The depth the deep family `kind` is computed at: [`Self::depth_of`], at most
    /// [`EQUATION_WINDOWS_MAX_DEPTH`] for the equation windows.
    #[must_use]
    pub fn computed_depth_of(&self, kind: DeepKind, asked: Option<NonZeroU64>) -> NonZeroU64 {
        let depth = self.depth_of(kind, asked);
        match kind {
            DeepKind::EquationWindows => depth.min(
                NonZeroU64::new(EQUATION_WINDOWS_MAX_DEPTH).expect("the bound is positive"),
            ),
            DeepKind::RuleWindows | DeepKind::SyntaxPaths => depth,
        }
    }

    /// The depth the deep family `kind` is computed at: `asked` (`--depth`) where given, else the
    /// family's own `depth`, else `[coverage] depth`.
    #[must_use]
    pub fn depth_of(&self, kind: DeepKind, asked: Option<NonZeroU64>) -> NonZeroU64 {
        asked.or(self.family(kind).depth).unwrap_or(self.depth)
    }

    /// The most items the deep family `kind` lists: its own `max_obligations`, else `[coverage]
    /// max_obligations`.
    #[must_use]
    pub fn max_obligations_of(&self, kind: DeepKind) -> NonZeroU64 {
        self.family(kind)
            .max_obligations
            .unwrap_or(self.max_obligations)
    }

    /// The depth a baseline run collects at so that its record answers every family: the
    /// greatest of the deep families' depths (`asked` standing for each, as in
    /// [`Self::depth_of`]) and `[coverage] depth`. The equation windows are not among them: a
    /// run reports its equation edges at every depth.
    #[must_use]
    pub fn collection_depth(&self, asked: Option<NonZeroU64>) -> NonZeroU64 {
        [DeepKind::RuleWindows, DeepKind::SyntaxPaths]
            .into_iter()
            .map(|kind| self.depth_of(kind, asked))
            .chain([asked.unwrap_or(self.depth)])
            .max()
            .unwrap_or(self.depth)
    }
}

/// `[coverage] mcdc`: which guarded rules' conditions gain the unique-cause obligations
/// (`crate::coverage`, "Unique-cause MC/DC"), a level of the requirements family an author opts
/// into rule by rule. A condition is one decision, and its unique-cause obligations are one per
/// operand of it, so a rule is the unit an author selects: an obligation for some of a
/// condition's operands and not the others would not say whether each operand decides it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Mcdc {
    /// The rules named, each by its name as the document's ids spell it (`rule:<name>`: a KRS
    /// item through the krs front end, a label in kink-flow, `:<label>` added where two rules
    /// share one), in the order written, without repeats. Empty (the default, or `false`) asks
    /// for none.
    Rules(Vec<String>),
    /// `true`: every rule whose condition states requirements.
    All,
}

impl Default for Mcdc {
    fn default() -> Self {
        Self::Rules(Vec::new())
    }
}

impl Mcdc {
    /// Whether no rule is selected.
    #[must_use]
    pub fn is_off(&self) -> bool {
        matches!(self, Self::Rules(names) if names.is_empty())
    }

    /// Whether the rule named `name` (as the document's ids spell it) is selected.
    #[must_use]
    pub fn selects(&self, name: &str) -> bool {
        match self {
            Self::Rules(names) => names.iter().any(|selected| selected == name),
            Self::All => true,
        }
    }

    /// The document's `settings.mcdc`: the names, or `true`.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        match self {
            Self::Rules(names) => serde_json::json!(names),
            Self::All => serde_json::Value::Bool(true),
        }
    }
}

/// One `[[waiver]]` of `check = "obligation"`: an obligation that no program is written for,
/// with the reason that stands in for the program (`crate::coverage`, "Waived obligations").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArguedItem {
    /// `item`: the obligation's id as the coverage document names it (`rule:..`,
    /// `requirement:..`, `syntax:..`, a flip's id).
    pub item: String,
    /// `reason`: why no program covers it, for the reader of the document; never parsed.
    pub argument: String,
    /// `invariant`: the name of the `[[coverage.invariant]]` the reason rests on, a table the
    /// manifest declares; `None`: the reason is its text alone.
    pub invariant: Option<String>,
    /// `cites`: what the waiver rests on, as written, each nonblank and once (under `[citations]
    /// form = "kk"`, coverage ids of the definition).
    pub cites: Vec<String>,
    /// `ticket`: the work that would make the waiver lapse, one whole name kink never parses,
    /// or `None`.
    pub ticket: Option<String>,
}

/// One `[[coverage.invariant]]` table: a property claimed of every state the baseline definition
/// reaches, which an obligation waiver names (`invariant`) so that its reason rests on more than
/// its text (`crate::coverage`, "Waived obligations"). The names are the front end's: a KRS corpus
/// names the function by KRS path and the cells by Rust field path, kink-flow's K front end by
/// K label and K cell name. kink-flow reads neither; a front end that resolves invariants does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Invariant {
    /// `name`: how obligation waivers name it; nonempty, unique among the tables.
    pub name: String,
    /// `function`: the invariant, a function of the cells of result `Bool`, compiled into the
    /// baseline definition.
    pub function: String,
    /// `cells`: the cells it reads, one per parameter, in order; nonempty, without repeats.
    pub cells: Vec<String>,
}

/// One `[[coverage.pending]]` table: the author's statement that k-rust's consistency check cannot
/// decide a derived condition flip yet (`status = "refused"`, `kink_status = "not-admitted"`,
/// `reason = "consistency-open"`), and the named work (`ticket`) that would let it decide.
/// Analogous to `pending = { ticket, reason }` on an authored mutation (`crate::PendingMarker`),
/// it changes no verdict, digest, cache key or lock row; it stays visible in the coverage
/// document, lapses (exit 1) when the check starts deciding the flip, and fails (exit 1) when the
/// flip is not `consistency-open`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingFlip {
    /// `flip`: the derived flip's stable id (`flip--...`), nonblank, unique among the tables.
    pub flip: String,
    /// `ticket`: the whole name of the work that would let the check decide the flip (a tracker's
    /// ticket), nonblank; kink never parses it.
    pub ticket: String,
    /// `reason`: why the check cannot decide the flip yet, nonblank prose.
    pub reason: String,
}

/// The default of `[coverage] max_obligations`.
pub const DEFAULT_MAX_OBLIGATIONS: u64 = 100_000;

impl Default for CoverageSection {
    fn default() -> Self {
        Self {
            depth: NonZeroU64::MIN,
            mcdc: Mcdc::default(),
            parser_productions: false,
            max_obligations: NonZeroU64::new(DEFAULT_MAX_OBLIGATIONS)
                .expect("the default is positive"),
            delegate_packages: Vec::new(),
            delegate_modules: Vec::new(),
            rule_windows: DeepFamily::default(),
            syntax_paths: DeepFamily::default(),
            equation_windows: DeepFamily::default(),
            argued: Vec::new(),
            invariants: Vec::new(),
            pending: Vec::new(),
            declared: false,
            citations: CitationForm::Free,
        }
    }
}

/// `[stop]`: where every program's run ends besides its own end, for a definition that never
/// terminates (kink-campaign `Stop`). A path ends at its `count`th stop event, a step by a rule
/// of `before` or `after` that is its state's one successor (before the step for a rule of
/// `before`, after it for a rule of `after`), or where the definition's own run ends, whichever
/// comes first. Its ends are what every slot compares, so a kill is relative to the stop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StopSection {
    /// `before`: the rules a path stops before, each named by its exact K label, sorted and
    /// without repeats.
    pub before: Vec<String>,
    /// `after`: the rules a path stops after, likewise.
    pub after: Vec<String>,
    /// `count`: the stop event a path ends at, for every program without its own `stop_count`;
    /// default 1.
    pub count: std::num::NonZeroU64,
    /// `when`: a stop condition, when the manifest states one: a stop event is then an arrival
    /// whose stop state the condition holds of ([`StopWhenSection`]).
    pub when: Option<StopWhenSection>,
}

/// `[observe]`: the observation channels every program's run is compared by besides its end
/// (kink-campaign `Observe`), as written. A program that never ends is then a case, compared over
/// the prefix its budget explores, and a mutant is killed by the first decided difference of a
/// channel (README, "What a run observes").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObserveSection {
    /// `[[observe.point]]`, in the order written.
    pub points: Vec<PointSection>,
    /// `[[observe.log]]`, in the order written.
    pub logs: Vec<LogSection>,
    /// `observer`: the definition every function of the declaration is evaluated in, as a front
    /// end names it; `None`: the baseline. kink-flow's K front end evaluates no function.
    pub observer: Option<String>,
}

/// One `[[observe.point]]`: a point class.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PointSection {
    /// `name`: the channel's name, unique among the declaration's channels.
    pub name: String,
    /// `before`: the rules whose events are observed in the state before their step, each by its
    /// exact K label in a K corpus; sorted, without repeats.
    pub before: Vec<String>,
    /// `after`: the rules whose events are observed in their normalized successor, likewise.
    pub after: Vec<String>,
    /// `stutter`: whether an element equal to the previous one is dropped; required.
    pub stutter: kink_campaign::Stutter,
    /// `cells`: the cells whose contents, in this order, are each event's element, each by its
    /// K cell name in a K corpus; without repeats.
    pub cells: Vec<String>,
    /// The keys a front end that evaluates functions of values reads (`views`, `components`,
    /// `when`), as written; empty in a corpus that names none.
    pub front_end: BTreeMap<String, serde_json::Value>,
}

/// One `[[observe.log]]`: a log.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LogSection {
    /// `name`: the channel's name, unique among the declaration's channels.
    pub name: String,
    /// `cell`: the `List` cell, by its K cell name in a K corpus.
    pub cell: String,
    /// `at`: the point classes at whose events the log is read; it is also read where the path
    /// ends.
    pub at: Vec<String>,
    /// The keys a front end that evaluates functions of values reads (`element`), as written.
    pub front_end: BTreeMap<String, serde_json::Value>,
}

impl ObserveSection {
    /// The channels' names, in channel order: the point classes, then the logs.
    pub fn channel_names(&self) -> impl Iterator<Item = &str> {
        self.points
            .iter()
            .map(|point| point.name.as_str())
            .chain(self.logs.iter().map(|log| log.name.as_str()))
    }

    /// Each key a front end that evaluates functions of values reads, as the manifest spells its
    /// place (`observe.observer`, `observe.point[0].views`), in the order written.
    #[must_use]
    pub fn front_end_keys(&self) -> Vec<String> {
        let mut keys = Vec::new();
        if self.observer.is_some() {
            keys.push("observe.observer".to_owned());
        }
        for (index, point) in self.points.iter().enumerate() {
            keys.extend(
                point
                    .front_end
                    .keys()
                    .map(|key| format!("observe.point[{index}].{key}")),
            );
        }
        for (index, log) in self.logs.iter().enumerate() {
            keys.extend(
                log.front_end
                    .keys()
                    .map(|key| format!("observe.log[{index}].{key}")),
            );
        }
        keys
    }

    /// The declaration as kink-campaign compares runs by it, its names as written.
    ///
    /// # Errors
    ///
    /// kink-campaign's refusal (`Observe::new`), which decoding has already ruled out.
    pub fn campaign(&self) -> Result<kink_campaign::Observe, String> {
        kink_campaign::Observe::new(
            self.points
                .iter()
                .map(|point| kink_campaign::PointClass {
                    name: point.name.clone(),
                    before: point.before.iter().cloned().collect(),
                    after: point.after.iter().cloned().collect(),
                    cells: point.cells.clone(),
                    stutter: point.stutter,
                })
                .collect(),
            self.logs
                .iter()
                .map(|log| kink_campaign::Log {
                    name: log.name.clone(),
                    cell: log.cell.clone(),
                    at: log.at.clone(),
                })
                .collect(),
        )
    }
}

/// `[stop] when = { function, cells, observer? }`: a stop condition, as written. A stop event is
/// an arrival (a step by a stop rule that is its state's one successor) whose stop state (the
/// state before a `before` rule's step, the successor of an `after` rule's) satisfies `function`
/// applied to the values of `cells`, in order, evaluated in `observer`, a definition other than
/// the one run (by default the baseline), for the baseline and every mutant alike (kink-campaign
/// `StopWhen`). The names are the front end's: a KRS corpus names the function by KRS path, the
/// cells by Rust field path and the observer as `PACKAGE:DEFINITION`. kink-flow reads none of
/// them; a front end that reads the definition's values resolves them
/// ([`FlowManifest::with_stop_when`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StopWhenSection {
    /// `function`: the condition, a function of the cells of result `Bool`.
    pub function: String,
    /// `cells`: the cells it reads, one per parameter, in order; nonempty.
    pub cells: Vec<String>,
    /// `observer`: the definition the condition is evaluated in; `None`: the baseline.
    pub observer: Option<String>,
}

impl StopSection {
    /// The rules as kink-native names them.
    #[must_use]
    pub fn rules(&self) -> kink_native::execution::StopRules {
        kink_native::execution::StopRules {
            before: self.before.clone(),
            after: self.after.clone(),
        }
    }

    /// Whether `label` is one of the rules the stop names, before or after.
    #[must_use]
    pub fn names(&self, label: &str) -> bool {
        self.before
            .iter()
            .chain(&self.after)
            .any(|name| name == label)
    }
}

/// `[budget]`: the bounds of every program run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Budget {
    pub time_ms: u64,
    pub max_depth: u64,
    /// `work_factor`, `k` (FB45-KINK; default [`DEFAULT_WORK_FACTOR`]): the work budget of a
    /// mutant's run of a program, in the backend's polls, which count the work inside a step too
    /// (k-rust `max_polls`): `max(k × P, P_max)`, where `P` is the polls of the program's baseline
    /// run and `P_max` the largest `P` of the corpus's comparable programs, so a cheap program is
    /// not cut before it has done the work of the corpus's most expensive baseline, and a mutant
    /// that never ends costs at most `k` program-worths. A run the budget cuts is never complete,
    /// so its program is `unknown` for that mutant (unless the part it ran kills one-sidedly),
    /// never a kill and never a survivor: the budget decides how many outcomes are decided, never
    /// which way one goes. The count is a function of the request and the definition, so a cut is
    /// decided, cached and locked like any outcome, unlike a run `time_ms` stops. The budget never
    /// applies to a baseline run, which [`Budget::baseline_max_work`] and
    /// [`Budget::baseline_max_polls`] bound instead.
    pub work_factor: u64,
    /// `baseline_max_work`: the most states one baseline result run of a program may visit
    /// across all its paths (k-rust `max_work`). A bound only stops a run, deterministically: a
    /// run it does not stop is the run without it, and a run it stops is class `unknown`, which,
    /// unlike a timeout, is a function of the result key and is cached with the bound in the key.
    /// Absent (the default): baselines are bounded by `time_ms` and `max_depth` only, so no class
    /// a corpus has without it changes.
    pub baseline_max_work: Option<u64>,
    /// `baseline_max_polls`: the most polls one baseline result run of a program may count
    /// (k-rust `max_polls`: the backend's interruption points, every stop check inside a step
    /// included, each solver query once), and so `query`'s stopped run of a program, which is
    /// that run matching its states (`crate::pattern`, the stopped route; a chain's run has its
    /// own bound of polls, `work_factor`'s), so it bounds the work inside a step too, which
    /// [`Self::baseline_max_work`], a count of states, does not see: a step whose equations loop
    /// visits no new state. The count is a function of the request and the definition, the same
    /// on every host and on a fresh or a used backend, so the bound stops a run at the same poll
    /// everywhere. A bound only stops a run: a run it does not stop is the run without it, and a
    /// run it stops (its last leaf `poll-bound`) is class `unknown`, which, unlike a timeout, is a
    /// function of the result key and is cached with the bound in the key. Such a run is
    /// incomplete, so its polls are no program's `P` and never the corpus's `P_max`
    /// ([`Self::work_factor`]). Absent (the default): no baseline is bounded by polls, so no class
    /// a corpus has without it changes.
    pub baseline_max_polls: Option<u64>,
    /// `smt_resource_limit`: the Z3 resource units of the first attempt of every solver query
    /// of the corpus's runs, each of the fixed retries at twice the previous units, and no clock
    /// ([`Self::backend_options`]). Whether a query is decided is then a function of the query,
    /// this budget and the Z3 build, never of the host's load, so it enters every key a stored
    /// answer has (`results::budget_value`). Default: [`kink_native::SMT_RESOURCE_LIMIT`].
    pub smt_resource_limit: std::num::NonZeroU32,
    /// `memory_mb`: the declared peak memory, in MiB, of one job `run --jobs` runs beside others
    /// (one program's baseline result run, or one mutation's loads, checks and runs), which
    /// admits the job only when the host's memory holds it beside the jobs in flight and the
    /// reserve (`compare::jobs::admits`), as an implementation's `memory_mb` admits its runs
    /// under `compare --jobs`. A declaration, never measured, and no bound of any run: no key,
    /// digest, record or lock names it (`results::budget_value` does not), so it changes when a
    /// job starts and never what it gives. Absent (the default): `run --jobs` admits every job on
    /// the reserve alone and its document says so (`admitted_on_reserve`).
    pub memory_mb: Option<u64>,
    /// `resolve_memory_mb`: the declared peak memory, in MiB, of one mutation's resolution, the
    /// load of its edited definition that `run --jobs` makes on the command's jobs before any
    /// mutation runs ([`crate::search`], `resolve_live`). A resolution loads and parses the
    /// definition but compiles and runs nothing, so it holds far less than a baseline run or a
    /// mutation's runs, which `memory_mb` states. Measured on krs's native kore.k (2026-11-30,
    /// 1.34 MB of K): the first resolution of a run raised the resident memory by 397 MB, each
    /// later one by at most 90 MB. As `memory_mb`, a declaration, never measured by kink, and no
    /// bound of any run: no key, digest, record or lock names it, so it changes when a
    /// resolution starts, never what it gives. Absent (the default): a resolution is charged
    /// `memory_mb`, as before.
    pub resolve_memory_mb: Option<u64>,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            time_ms: DEFAULT_TIME_MS,
            max_depth: DEFAULT_MAX_DEPTH,
            work_factor: DEFAULT_WORK_FACTOR,
            baseline_max_work: None,
            baseline_max_polls: None,
            smt_resource_limit: kink_native::SMT_RESOURCE_LIMIT,
            memory_mb: None,
            resolve_memory_mb: None,
        }
    }
}

impl Budget {
    /// The solver options of every backend the corpus's runs execute on: kink's
    /// ([`kink_native::BACKEND_OPTIONS`]) with [`Self::smt_resource_limit`].
    #[must_use]
    pub const fn backend_options(self) -> k_rust::backend::BackendOptions {
        kink_native::backend_options(self.smt_resource_limit)
    }

    /// The campaign work budget of the mutants' runs, whose floor `floor` is the largest
    /// baseline polls of the corpus's comparable programs ([`Self::work_factor`]).
    #[must_use]
    pub const fn work(self, floor: u64) -> kink_campaign::WorkBudget {
        kink_campaign::WorkBudget::Calibrated {
            factor: self.work_factor,
            floor,
        }
    }

    /// The bound of polls of every mutant's run of a program whose baseline run counted
    /// `baseline` polls, in a corpus whose largest baseline count is `floor`
    /// ([`Self::work_factor`]).
    #[must_use]
    pub const fn poll_bound(self, baseline: u64, floor: u64) -> u64 {
        match self.work(floor).limit(baseline) {
            Some(bound) => bound,
            None => u64::MAX,
        }
    }
}

/// Which commands a `[[program]]` participates in (`scope` on a `[[program]]` entry):
///
/// - [`Self::All`] (default, when `scope` is absent or `"all"`): participates in every command —
///   specification verification (`run`, `coverage`, `query`, `prune`, `P_max`, `admit` corpus
///   baselines) as well as differential/reference comparison (`compare`, `accept`, `check`).
/// - [`Self::Compare`] (`scope = "compare"`): participates in differential/reference comparison
///   (`compare`, `compare --fill`, `accept`, static `check`), while staying out of `run`,
///   `coverage`, `query`, `P_max`, `prune` verification obligations, and `admit` novelty
///   baselines. Explicit `run --program` / `--programs-from` may still opt it in for debugging or
///   explaining a `compare` difference.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProgramScope {
    #[default]
    All,
    Compare,
}

impl ProgramScope {
    /// Whether the program is scoped to comparison commands alone (`scope = "compare"`).
    #[must_use]
    pub const fn is_compare_only(self) -> bool {
        matches!(self, Self::Compare)
    }

    /// Whether the program participates in specification verification (`run`, `coverage`,
    /// `query`, `prune`, `P_max`).
    #[must_use]
    pub const fn includes_verification(self) -> bool {
        matches!(self, Self::All)
    }

    /// The manifest spelling of this scope.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Compare => "compare",
        }
    }
}

/// One `[[program]]`: a concrete corpus case, an assignment of a value to each configuration
/// variable of the definition.
#[derive(Clone, Debug, PartialEq)]
pub struct Program {
    pub id: String,
    /// The program text bound to `$PGM`: `file` (relative to the manifest's directory) or inline
    /// `text`; `None` for a case of a definition without `$PGM`, which binds every variable by
    /// name.
    pub source: Option<ProgramSource>,
    /// The sort the program text is read at; only with a program text: `file` or `text`, or a
    /// case document's `PGM` input at the K level.
    pub start_sort: Option<String>,
    /// Configuration variables, name (without `$`) to K text, sorted by name.
    pub variables: Vec<(String, String)>,
    /// `inputs`: typed inputs by input name, each a document of the front end's encoding, kept
    /// as written; kink-flow never reads them itself. Only a front end's [`InputDecoder`] reads
    /// them (`FlowManifest::input_decoder`); without one admission refuses the program, except a
    /// case of a case document of a flow with a K declaration, whose inputs admission reads as K
    /// texts by configuration variable (`crate::admit`, "Case documents at the K level").
    pub inputs: Table,
    /// `auxiliary`: external-oracle inputs by nonempty name, kept as written; never passed to
    /// the definition or included in `program_digest`, only resolved for implementations that
    /// opt in via `auxiliary = [...]`.
    pub auxiliary: Table,
    /// The case document a `cases` pattern matched, which gave `inputs`: its path relative to the
    /// manifest's directory as matched (the program's id, or the id up to its `#` for a named
    /// case). The paths its inputs name are relative to the directory of that path as written,
    /// not of the file a link leads to, which is the directory `krs run --case` resolves them
    /// against, so a case document reached through a link is the same case in every tool.
    /// `None` for every other program, whose inputs' paths are relative to the manifest's
    /// directory.
    pub case: Option<String>,
    /// The file a named case is written in where the case document includes it (`$data-file`):
    /// its name as the manifest's file reader gives it, its path relative to the manifest's
    /// directory with links resolved, which the case's paths are relative to. `None` for a case
    /// of the matched document itself and for every other program.
    pub case_file: Option<String>,
    /// `expect`: the end the case document states the case's run ends in, kept as written; only
    /// a front end's end renderer reads it (`EndRenderer::read_expectation`), and no run depends
    /// on it, so it is in no digest. `None` for a case without one and for every program that is
    /// no case of a case document.
    pub expect: Option<Table>,
    /// `expect_for`: the expectations the case document scopes to definitions, of which the flow
    /// checks the one of its own definition beside `expect` ([`ExpectFor`]). Like `expect`, in no
    /// digest. Empty for a case without one and for every program that is no case of a case
    /// document.
    pub expect_for: ExpectFor,
    /// `provenance`: who found the case and why it is in the corpus, as its case document states
    /// it ([`Provenance`]); every report that shows the case's row shows it, and no run, digest
    /// or key reads it. `None` for a case without one and for every program that is no case of a
    /// case document.
    pub provenance: Option<Provenance>,
    /// `expect = { rejected = STAGE }` of a `[[program]]` or `files` entry: the program must be
    /// rejected before it runs, at the stage named ([`RejectedStage`]); admission decides whether
    /// it is (`crate::admit::InputSession::admit`). Like `expect`, in no digest. Also a case
    /// document's `expect = { rejected = STAGE }` in a flow with a K declaration, whose inputs are
    /// K texts. `None` for every other program.
    pub rejected: Option<RejectedStage>,
    /// `stop_count`: the stop event this program's run ends at, in place of `[stop] count`: the
    /// count is a property of the observation of one program (a console ROM that needs more
    /// frames than another), while the rules are the corpus's. Only with `[stop]`.
    pub stop_count: Option<std::num::NonZeroU64>,
    /// `scope`: which commands this program participates in ([`ProgramScope`]); defaults to
    /// [`ProgramScope::All`] when omitted. Not part of any execution or program digest.
    pub scope: ProgramScope,
}

/// The admission stage at which a program must be rejected before it runs (`expect = { rejected
/// = "parse" }` or `{ rejected = "input" }` of a `[[program]]` or `files` entry): `parse`, a K
/// text it binds (its program text, a `variables` text) does not parse; `input`, the front end's
/// decoder refuses its program's bytes or a typed input's document.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RejectedStage {
    Parse,
    Input,
}

impl RejectedStage {
    /// The stage's name, as a manifest writes it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Parse => "parse",
            Self::Input => "input",
        }
    }
}

/// What a `[[program]]` or `files` entry's `expect` may state, the one form it has.
const REJECTED_FORM: &str = "a program entry's `expect` states only that the program is rejected \
     before it runs: `expect = { rejected = \"parse\" }` (a K text it binds does not parse) or \
     `{ rejected = \"input\" }` (the front end's decoder refuses an input); an expected end is a \
     case document's";

/// `expect` of the `[[program]]` or `files` entry `entry` named `key`, when given: the one form
/// [`REJECTED_FORM`] says, a table whose one key is `rejected`, `parse` or `input`.
fn rejected(entry: &Table, key: &str) -> Result<Option<RejectedStage>, ManifestError> {
    rejected_in(entry, key, REJECTED_FORM)
}

/// `expect` of `entry` named `key`, when given, in the one form a rejection is stated in (a table
/// whose one key is `rejected`, `parse` or `input`), refused otherwise with `form`, which says it.
fn rejected_in(
    entry: &Table,
    key: &str,
    form: &str,
) -> Result<Option<RejectedStage>, ManifestError> {
    let Some(expect) = entry.get("expect") else {
        return Ok(None);
    };
    let at = join(key, "expect");
    let Value::Table(table) = expect else {
        return Err(ManifestError::new(at, form));
    };
    if let Some(other) = table.keys().find(|name| *name != "rejected") {
        return Err(ManifestError::new(join(&at, other), form));
    }
    match table.get("rejected") {
        Some(Value::String(stage)) if stage == "parse" => Ok(Some(RejectedStage::Parse)),
        Some(Value::String(stage)) if stage == "input" => Ok(Some(RejectedStage::Input)),
        Some(_) => Err(ManifestError::new(join(&at, "rejected"), form)),
        None => Err(ManifestError::new(at, form)),
    }
}

/// A case's `expect_for` as one flow reads it: a table of expected ends by definition name, of
/// which the flow checks the one scoped to its own definition ([`FlowManifest::expect_scope`]),
/// beside the case's `expect`, and no other.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ExpectFor {
    /// The expectation the case scopes to the flow's definition, with that definition's name, as
    /// written; only a front end's end renderer reads it, as it reads `expect`.
    pub scoped: Option<(String, Table)>,
    /// The name of every definition the case scopes an expectation to, the flow's own included,
    /// as written.
    pub definitions: BTreeSet<String>,
    /// The flow's `[[waiver]]` of the program's expectation, when it declares one ([`SpecGap`]).
    pub gap: Option<SpecGap>,
}

/// A `[[waiver]]` of `check = "expectation"`: the flow waives the program's expectation, which
/// states what the language's text rules and which the specification does not meet yet, and
/// states instead what the specification reaches today, `reaches` (read as an expectation is:
/// `ends` on a K flow, a front end's own keys on a flow it reads). The
/// expectation stays the ruling, true of every flow that reads the case: the waiver is this
/// flow's account of its specification, so it lives in the flow, not in the case.
///
/// Against the baseline, an expectation that does not hold and whose `reaches` holds is `waived`
/// (status 0, outcome `waived`); one whose `reaches` does not hold either stays `does-not-hold`
/// (outcome `not-waived`); an expectation that holds makes the waiver a finding, outcome `lapsed`
/// (status 1), since the specification now does what the ruling says and the waiver should go. A waived program, as an unmet one, counts towards no obligation and no kill
/// (`crate::expect`, module documentation).
#[derive(Clone, Debug, PartialEq)]
pub struct SpecGap {
    /// Why the specification does not meet the ruling yet, as written; reported, never compared.
    pub reason: String,
    /// What the specification reaches today, as an expectation table.
    pub reaches: Table,
    /// `cites`: what the waiver rests on, as written (under `[citations] form = "kk"`, a
    /// catalogue entry's full id).
    pub cites: String,
    /// `ticket`: the work that would make the waiver lapse, one whole name kink never parses,
    /// or `None`.
    pub ticket: Option<String>,
}

/// `[[waiver]] check = "mutation"`: a survivor the corpus should kill and does not yet, accepted
/// with what it rests on and why. `run` judges the mutation's row against it: a `survived` row is
/// waived (status 0); a row whose status is `killed`, `equivalent` or `unkillable` makes the
/// waiver lapse (status 1), since a kill, or a proof that no program can kill the mutant, leaves
/// it nothing to accept; a row with no verdict leaves it not-waived, with the row's own status.
/// It is the opposite claim of a mutation's `expect = "survive"`, a control no corpus should
/// kill, so a mutation that states `expect` takes no waiver.
///
/// A waiver that names programs in `while_waived` rests on their waived expectations: a waived
/// program counts towards no kill (`crate::expect::refutes`), so the case that would kill the
/// mutant cannot until its expectation is restored. Such a waiver accepts a survival only while
/// each of them still has a `[[waiver]] check = "expectation"` in the flow; otherwise a survivor
/// would stay waived after the ground it was waived on is gone, unseen. So a `survived` row whose
/// waiver names a program without one makes the waiver lapse (status 1, `expectation-restored`),
/// and the survivor is unaccounted again ([`crate::report::implied_expectation`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MutationWaiver {
    /// `mutation`: the row id `run` gives the mutation (`<stem>/<id>` for a list directory).
    pub mutation: String,
    /// `cites`: what the waiver rests on, as written (under `[citations] form = "kk"`, a
    /// catalogue entry's full id).
    pub cites: String,
    /// `reason`: why the survivor is accepted, as written; reported, never compared.
    pub reason: String,
    /// `ticket`: the work that would make the waiver lapse, one whole name kink never parses,
    /// or `None`.
    pub ticket: Option<String>,
    /// `while_waived`: the programs whose waived expectations the survival rests on, each as an
    /// expectation waiver writes its `program` (a program id), in the order written; empty when
    /// the key is not written. `run` reads them against the flow's expectation waivers on every
    /// run, so they are no state: a waiver whose program has none lapses, whether the
    /// expectation waiver was removed or the id names no program at all.
    pub while_waived: Vec<String>,
}

impl MutationWaiver {
    /// The programs of `while_waived` that have no `[[waiver]] check = "expectation"` among
    /// `programs` (a flow's, [`FlowManifest::programs`]), in the order written: each matched as
    /// the expectation waiver matches its `program`, by the program's id. Nonempty, the waiver
    /// accepts no survival ([`crate::report::implied_expectation`]).
    #[must_use]
    pub fn restored<'w>(&'w self, programs: &[Program]) -> Vec<&'w str> {
        self.while_waived
            .iter()
            .filter(|named| {
                !programs
                    .iter()
                    .any(|program| program.id == **named && program.expect_for.gap.is_some())
            })
            .map(String::as_str)
            .collect()
    }
}

/// A case's `provenance`, `{ found_by, reason }`: which tool or person found the case, and why it
/// is in the corpus. It is an authored fact about the case, not a fact about its runs, so a case
/// document states it and a report shows it beside the case, and it is in no digest or key: two
/// cases that differ only in their provenance are the same program to every store.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Provenance {
    /// `found_by`: the tool or person that found the case; `None` when not stated.
    pub found_by: Option<String>,
    /// `reason`: why the case is in the corpus; `None` when not stated.
    pub reason: Option<String>,
}

impl Provenance {
    /// The members of a case document's `provenance`.
    pub const KEYS: [&str; 2] = ["found_by", "reason"];

    /// How a report shows it: `{found_by, reason}`, null for a member not stated.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        serde_json::json!({"found_by": self.found_by, "reason": self.reason})
    }

    /// How a case document writes it: a table of the members stated.
    #[must_use]
    pub fn table(&self) -> Table {
        [("found_by", &self.found_by), ("reason", &self.reason)]
            .into_iter()
            .filter_map(|(key, member)| {
                member
                    .as_ref()
                    .map(|text| (key.to_owned(), Value::String(text.clone())))
            })
            .collect()
    }
}

/// How messages name the manifest's directory, the tree a flow without `[corpus]` reads its cases
/// from.
const MANIFEST_DIRECTORY: &str = "the manifest's directory";

/// `[corpus]`: the root the flow reads its cases from.
///
/// A case's inputs are values of a machine's inputs, which several definitions of one interface
/// take alike, while every other file of a flow (the emitted K, the mutations, the pattern lists,
/// the templates, the corpus record, the cache, an implementation's command) is a function of one
/// definition. So the cases may live under a root that belongs to no definition, which each
/// definition's flow names, and a definition's files stay beside its flow. Program ids are paths
/// relative to the root, so two flows that name one root give each case one id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CorpusSection {
    /// `root`: the corpus root as written, a path relative to the manifest's directory, which
    /// may climb above it. No digest or key holds it: where the cases are is not what they are.
    pub root: String,
}

/// The tree a flow's cases are read from: `[[program]]` files and globs, case documents and the
/// files they name are relative to it and stay inside it, links resolved (the containment rule,
/// with this tree as its boundary). It is the root `[corpus]` names, else the manifest's
/// directory.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseRoot {
    /// The tree's directory.
    pub directory: PathBuf,
    /// How a message names the tree: `the manifest's directory`, or ``the corpus root `REL` ``
    /// with the root as `[corpus]` writes it, never an absolute path.
    pub name: String,
}

impl CaseRoot {
    /// The case root of a manifest in `directory` whose `[corpus]` is `corpus`.
    fn of(directory: &Path, corpus: Option<&CorpusSection>) -> Self {
        match corpus {
            None => Self::manifest_directory(directory),
            Some(corpus) => Self {
                directory: directory.join(&corpus.root),
                name: format!("the corpus root `{}`", corpus.root),
            },
        }
    }

    /// The manifest's directory `directory` as a tree, which every file of the flow but its
    /// cases is read from.
    fn manifest_directory(directory: &Path) -> Self {
        Self {
            directory: directory.to_path_buf(),
            name: MANIFEST_DIRECTORY.to_owned(),
        }
    }

    /// The tree with its directory's links resolved, which a read's containment is checked
    /// against.
    pub(crate) fn canonical(&self) -> std::io::Result<Self> {
        Ok(Self {
            directory: fs::canonicalize(&self.directory)?,
            name: self.name.clone(),
        })
    }
}

/// `[corpus]` of a manifest in `directory`: `root`, a relative path of normal, `.` and `..`
/// components that names a directory.
fn corpus(value: &Value, directory: &Path) -> Result<CorpusSection, ManifestError> {
    let section = table(value, "corpus")?;
    known_keys(section, "corpus", &["root"])?;
    let key = "corpus.root";
    let root = required_string(section, "corpus", "root")?;
    if Path::new(&root).components().any(|component| {
        !matches!(
            component,
            Component::Normal(_) | Component::CurDir | Component::ParentDir
        )
    }) {
        return Err(ManifestError::new(
            key,
            format!(
                "the corpus root {root:?} is absolute: name it by its path relative to the \
                 manifest's directory, which may climb above it (`../corpus`), so that the flow \
                 reads the same cases wherever it is checked out"
            ),
        ));
    }
    if !directory.join(&root).is_dir() {
        return Err(ManifestError::new(
            key,
            format!(
                "the corpus root {root:?} is no directory; it is relative to the manifest's \
                 directory"
            ),
        ));
    }
    Ok(CorpusSection { root })
}

/// A manifest that cannot be read or decoded. `key` names the offending key (for example
/// `spec.entry`) or program (`program "add"`); it is empty for a TOML syntax error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ManifestError {
    pub key: String,
    pub message: String,
}

impl ManifestError {
    /// An error naming `key` (empty for an error of the whole file).
    pub fn new(key: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            key: key.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.key.is_empty() {
            f.write_str(&self.message)
        } else {
            write!(f, "{}: {}", self.key, self.message)
        }
    }
}

impl std::error::Error for ManifestError {}

/// A decoded `FLOW.toml` before its specification is bound ([`Self::bind`]). Every path is
/// relative to [`Self::directory`].
#[derive(Clone, Debug, PartialEq)]
pub struct ManifestFile {
    /// The directory holding the manifest; the root that every path stays inside, but the paths
    /// of the cases where `[corpus]` names their root.
    pub directory: PathBuf,
    /// `[corpus]`, as [`FlowManifest::corpus`].
    pub corpus: Option<CorpusSection>,
    pub spec: SpecDecl,
    pub budget: Budget,
    pub programs: Vec<Program>,
    /// `[[projection]]`, as [`FlowManifest::projections`].
    pub projections: Vec<ProjectionSection>,
    /// The cells the result record keeps, as [`FlowManifest::record_cells`].
    pub record_cells: Option<Vec<RecordCell>>,
    /// `[run] projections`, as [`FlowManifest::run_projections`].
    pub run_projections: Option<Vec<String>>,
    /// `[run] determinacy`, as [`FlowManifest::run_determinacy`].
    pub run_determinacy: bool,
    /// `[run] prune`, as [`FlowManifest::run_prune`].
    pub run_prune: bool,
    /// `[run] executed_cells_only`, as [`FlowManifest::run_executed_cells_only`].
    pub run_executed_cells_only: bool,
    /// `[stop]`, as [`FlowManifest::stop`], its rules as written.
    pub stop: Option<StopSection>,
    /// `[observe]`, as [`FlowManifest::observe`], its names as written.
    pub observe: Option<ObserveSection>,
    /// `[coverage]`, as [`FlowManifest::coverage`].
    pub coverage: CoverageSection,
    /// `[[implementation]]`, as [`FlowManifest::implementations`].
    pub implementations: Vec<ImplementationSection>,
    /// `[[check]]`, as [`FlowManifest::checks`].
    pub checks: Vec<CheckSection>,
    /// `[[waiver]] check = "mutation"`, as [`FlowManifest::mutation_waivers`].
    pub mutation_waivers: Vec<MutationWaiver>,
    /// `[[same_theory]]`: the invariance pairs ([`crate::invariance`]), in the order written. No
    /// run of one program reads them, so they are in no digest, key or lock.
    pub same_theory: Vec<crate::invariance::SameTheory>,
    /// `[[end]]`, as [`FlowManifest::ends`].
    pub ends: Vec<EndDeclaration>,
    /// `[[patterns]]`, as [`FlowManifest::patterns`].
    pub patterns: Vec<PatternsEntry>,
    /// `[mutations] lists`, as [`FlowManifest::mutation_lists`].
    pub mutation_lists: Vec<String>,
    /// `[spec] hook_modules`, as [`FlowManifest::hook_modules`].
    pub hook_modules: Vec<HookModule>,
    /// `[owed]`, as [`FlowManifest::owed`].
    pub owed: Option<OwedSection>,
    /// `[ruled]`, as [`FlowManifest::ruled`].
    pub ruled: Option<RuledSection>,
}

/// One hook module of `[spec] hook_modules` ([`FlowManifest::hook_modules`]): the path it is read
/// from and its identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HookModule {
    /// The path as written, relative to the manifest's directory; or, for a module a front end
    /// built ([`FlowManifest::with_hook_modules`]), the absolute path of the file it wrote the
    /// module to. Admission reads the module from it again (`crate::admit`, stage `hook-modules`),
    /// and the admission record names the module by it. No digest or key reads it.
    pub path: String,
    /// The module's identity: the SHA-256 of its bytes as read at decode. This is
    /// `k_rust_hook_validate::Identity::of` of the bytes, the digest `krust --hook-module` reports
    /// and krs's stage key names: the validator admits only a module whose bytes are already
    /// stripped, so the identity of every module a loader accepts is the digest of its file.
    pub sha256: kink_patch::Sha256Digest,
}

impl HookModule {
    /// The module a front end built, whose bytes `bytes` it wrote to `path` (absolute): named by
    /// the SHA-256 of `bytes`, the bytes the front end built and loads itself, so that the
    /// identity every key of the flow names is the one the front end reports. Admission reads
    /// `path` again and refuses the flow when its bytes are not these (reason `changed`).
    #[must_use]
    pub fn built(path: impl Into<String>, bytes: &[u8]) -> Self {
        Self {
            path: path.into(),
            sha256: kink_patch::sha256(bytes),
        }
    }
}

/// How a manifest's `[spec]` declares its specification.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SpecDecl {
    /// `[spec] entry = ...`: a K specification, loaded as declared.
    K(SpecSection),
    /// `[spec] krs = { package = ..., definition = ... }`: the K a KRS package emits, which the
    /// krs front end binds.
    Krs(KrsSpec),
}

/// `[spec] krs = { package = "...", definition = "..." }` with the keys a KRS corpus may give
/// beside it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KrsSpec {
    /// The Cargo package the flow is for (`krs --package`).
    pub package: String,
    /// The definition facet of that package (`krs --definition`).
    pub definition: String,
    /// `assume_joined`, as [`SpecSection::assume_joined`]: sorted, without repeats.
    pub assume_joined: Vec<String>,
}

impl SpecDecl {
    /// The name a case's `expect_for` scopes an expectation to this specification by: a K
    /// specification's main module as written, a KRS declaration's facet (`definition`), as
    /// `krs run --definition` names it; never the module of the K a KRS package emits, which
    /// changes with the emitter.
    #[must_use]
    pub fn expect_scope(&self) -> &str {
        match self {
            Self::K(spec) => &spec.main_module,
            Self::Krs(spec) => &spec.definition,
        }
    }
}

impl KrsSpec {
    /// The definition the flow is for, `PACKAGE:FACET`, as `krs --dependency` spells a facet of a
    /// package.
    #[must_use]
    pub fn name(&self) -> String {
        format!("{}:{}", self.package, self.definition)
    }
}

/// The keys of `[spec]` that say how K is loaded, which a KRS declaration leaves to its front end.
const K_SPEC_KEYS: [&str; 6] = [
    "entry",
    "main_module",
    "syntax_module",
    "include_dirs",
    "md_selector",
    "hook_modules",
];

impl ManifestFile {
    /// The tree the flow's cases are read from, as [`FlowManifest::case_root`].
    #[must_use]
    pub fn case_root(&self) -> CaseRoot {
        CaseRoot::of(&self.directory, self.corpus.as_ref())
    }

    /// Read and decode the manifest at `path`; its directory becomes the root.
    pub fn read(path: &Path) -> Result<Self, ManifestError> {
        let text = fs::read_to_string(path)
            .map_err(|e| ManifestError::new("", format!("cannot read the manifest: {e}")))?;
        let directory = match path.parent() {
            Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
            _ => PathBuf::from("."),
        };
        Self::decode(&text, &directory)
    }

    /// Decode manifest `text` whose paths are relative to `directory`.
    pub fn decode(text: &str, directory: &Path) -> Result<Self, ManifestError> {
        let top: Table = toml::from_str(text)
            .map_err(|e| ManifestError::new("", format!("invalid TOML: {e}")))?;
        if top.contains_key("result") {
            return Err(ManifestError::new(
                "result",
                "[result] is replaced by [[projection]]: `[[projection]] name = \"..\"` with \
                 `compare = [..]` names the cells a projection compares, and the result record \
                 keeps the cells every projection compares",
            ));
        }
        known_keys(
            &top,
            "",
            &[
                "spec",
                "corpus",
                "budget",
                "projection",
                "run",
                "stop",
                "observe",
                "coverage",
                "program",
                "implementation",
                "check",
                "end",
                "patterns",
                "mutations",
                "waiver",
                "citations",
                "owed",
                "ruled",
                "same_theory",
            ],
        )?;
        let spec_value = top.get("spec").ok_or_else(|| missing("spec"))?;
        let spec = spec(spec_value)?;
        // `spec` refused the key beside `spec.krs`, whose front end supplies the definition and
        // the modules it is run with (`FlowManifest::with_hook_modules`).
        let hook_modules = hook_modules(table(spec_value, "spec")?, directory)?;
        let corpus = top
            .get("corpus")
            .map(|value| corpus(value, directory))
            .transpose()?;
        let cases = CaseRoot::of(directory, corpus.as_ref());
        let scope = spec.expect_scope().to_owned();
        let level = match spec {
            SpecDecl::K(_) => case_document::CaseLevel::K,
            SpecDecl::Krs(_) => case_document::CaseLevel::Krs,
        };
        let budget = match top.get("budget") {
            None => Budget::default(),
            Some(value) => budget(value)?,
        };
        let stop = top.get("stop").map(stop).transpose()?;
        let observe = top.get("observe").map(observe).transpose()?;
        let projections = top
            .get("projection")
            .map(|value| projection::projections(value, observe.as_ref()))
            .transpose()?
            .unwrap_or_default();
        let record_cells = projection::record_cells(&projections);
        let (run_projections, run_determinacy, run_executed_cells_only, run_prune) = top
            .get("run")
            .map(|value| {
                run_section(
                    value,
                    &effective_projections(&projections, observe.as_ref()),
                )
            })
            .transpose()?
            .unwrap_or((None, false, false, true));
        let mut coverage = top
            .get("coverage")
            .map(coverage)
            .transpose()?
            .unwrap_or_default();
        if matches!(spec, SpecDecl::K(_)) && !coverage.delegate_packages.is_empty() {
            return Err(ManifestError::new(
                "coverage.delegate_packages",
                "delegate_packages requires a KRS specification ([spec] krs); for a K \
                 specification, use [coverage] delegate_modules",
            ));
        }
        let mut implementations = top
            .get("implementation")
            .map(implementation::implementations)
            .transpose()?
            .unwrap_or_default();
        implementation::resolve_views(
            &mut implementations,
            &effective_projections(&projections, observe.as_ref()),
        )?;
        let ends = top
            .get("end")
            .map(ends::ends)
            .transpose()?
            .unwrap_or_default();
        let patterns = top
            .get("patterns")
            .map(|value| pattern_sources::entries(value, directory))
            .transpose()?
            .unwrap_or_default();
        let mutation_lists = top
            .get("mutations")
            .map(|value| mutation_lists(value, directory))
            .transpose()?
            .unwrap_or_default();
        let no_entries = Vec::new();
        let entries = match top.get("program") {
            None => &no_entries,
            Some(Value::Array(entries)) => entries,
            Some(_) => return Err(ManifestError::new("program", "expected [[program]] tables")),
        };
        let mut programs = Vec::new();
        // The entry each id came from (`program[0]`, `program[2].files`), for a duplicate's error.
        let mut origins = BTreeMap::<String, String>::new();
        for (index, entry) in entries.iter().enumerate() {
            for (program, origin) in program_entry(index, entry, &cases, (&scope, level))? {
                if let Some(first) = origins.get(&program.id) {
                    return Err(ManifestError::new(
                        program_key(&program.id),
                        // Two entries: the matches of one entry are distinct paths.
                        format!("duplicate program id: {first} and {origin} both give it"),
                    ));
                }
                if stop.is_none() && program.stop_count.is_some() {
                    return Err(ManifestError::new(
                        join(&program_key(&program.id), "stop_count"),
                        "a count of stop events needs rules to stop at: declare [stop] before or \
                         after, or remove stop_count",
                    ));
                }
                if program.scope.is_compare_only()
                    && implementations.is_empty()
                    && !projections
                        .iter()
                        .any(ProjectionSection::is_definition_metric)
                {
                    return Err(ManifestError::new(
                        join(&program_key(&program.id), "scope"),
                        "scope = \"compare\" requires an [[implementation]] or a \
                         definition-sourced metric [[projection]]; otherwise no command reads \
                         this program",
                    ));
                }
                origins.insert(program.id.clone(), origin);
                programs.push(program);
            }
        }
        coverage.citations = waiver::citation_form(top.get("citations"))?;
        // Checks before waivers: a waiver's `check` names a check kink-flow answers itself or one
        // of the flow's, and decode refuses a flow check of a built-in's name, so the lookup is
        // never ambiguous.
        let mut checks = top
            .get("check")
            .map(|value| {
                check::checks(
                    value,
                    &effective_projections(&projections, observe.as_ref()),
                    &implementations,
                    &waiver::builtin_checks(),
                )
            })
            .transpose()?
            .unwrap_or_default();
        let mut mutation_waivers = Vec::new();
        if let Some(waivers) = top.get("waiver") {
            waiver::distribute(
                waivers,
                coverage.citations,
                &projections,
                &mut programs,
                &mut implementations,
                &mut checks,
                &mut coverage,
                &mut mutation_waivers,
            )?;
        }
        projection::domains_hold(&projections, &programs)?;
        let same_theory = top
            .get("same_theory")
            .map(|value| crate::invariance::pairs(value, &programs))
            .transpose()?
            .unwrap_or_default();
        projection::run_domains_hold(&projections, run_projections.as_deref(), &programs)?;
        let owed = top
            .get("owed")
            .map(|value| {
                let section = table(value, "owed")?;
                known_keys(section, "owed", &["programs"])?;
                program_list(section, "owed", directory, &programs)
            })
            .transpose()?;
        let ruled = top
            .get("ruled")
            .map(|value| {
                let section = table(value, "ruled")?;
                known_keys(section, "ruled", &["programs"])?;
                program_list(section, "ruled", directory, &programs)
            })
            .transpose()?;
        if let (Some(owed), Some(ruled)) = (&owed, &ruled)
            && let Some(both) = owed.programs.intersection(&ruled.programs).next()
        {
            return Err(ManifestError::new(
                "ruled.programs",
                format!(
                    "the list {:?} names {both:?}, which [owed]'s list names too: a program that \
                     owes one value has no ruling of several acceptable ends ([ruled])",
                    ruled.path
                ),
            ));
        }
        Ok(Self {
            directory: directory.to_path_buf(),
            corpus,
            spec,
            budget,
            programs,
            projections,
            record_cells,
            run_projections,
            run_determinacy,
            run_prune,
            stop,
            observe,
            coverage,
            run_executed_cells_only,
            implementations,
            checks,
            mutation_waivers,
            same_theory,
            ends,
            patterns,
            mutation_lists,
            hook_modules,
            owed,
            ruled,
        })
    }

    /// The manifest with its specification bound. A KRS declaration takes `spec`, the K its front
    /// end emitted for the package (`spec`'s `assume_joined` is replaced by the declaration's: the
    /// front end says how the K is loaded, the corpus's author which findings are premises), and
    /// is refused without one. A K declaration is the specification, so `spec` must be absent.
    /// Every other key is carried over as decoded.
    pub fn bind(self, spec: Option<SpecSection>) -> Result<FlowManifest, ManifestError> {
        let expect_scope = self.spec.expect_scope().to_owned();
        let (spec, definition) = match (self.spec, spec) {
            (SpecDecl::K(declared), None) => (declared, None),
            (SpecDecl::K(_), Some(_)) => {
                return Err(ManifestError::new(
                    "spec.entry",
                    "a K corpus: its [spec] declares the specification, so no front end binds \
                     another; run `kink-flow <command>` on FLOW.toml",
                ));
            }
            (SpecDecl::Krs(_), None) => {
                return Err(ManifestError::new(
                    "spec.krs",
                    "a KRS corpus: run `krs kink <command>` in the package",
                ));
            }
            (SpecDecl::Krs(declared), Some(bound)) => {
                bound_spec(&bound)?;
                let definition = declared.name();
                (
                    SpecSection {
                        assume_joined: declared.assume_joined,
                        ..bound
                    },
                    Some(definition),
                )
            }
        };
        // A K flow's declared ends are functions of its own K, by K label: the KORE symbols an
        // equation only they reach is reached from (`coverage`, status `declared-end`). A front
        // end that binds the definition sets its own (`Self::with_end_functions`).
        let end_functions = if definition.is_none() {
            ends::functions(&self.ends)
        } else {
            BTreeSet::new()
        };
        Ok(FlowManifest {
            directory: self.directory,
            corpus: self.corpus,
            spec,
            definition,
            expect_scope,
            budget: self.budget,
            programs: self.programs,
            projections: self.projections,
            record_cells: self.record_cells,
            projection_observations: BTreeMap::new(),
            run_projections: self.run_projections,
            run_determinacy: self.run_determinacy,
            run_prune: self.run_prune,
            stop: self.stop,
            observe: self.observe,
            coverage: self.coverage,
            run_executed_cells_only: self.run_executed_cells_only,
            implementations: self.implementations,
            checks: self.checks,
            mutation_waivers: self.mutation_waivers,
            same_theory: self.same_theory,
            patterns: self.patterns,
            mutation_lists: self.mutation_lists,
            hook_modules: self.hook_modules,
            stop_when: StopWhenSlot::default(),
            observe_functions: ObserveFunctionsSlot::default(),
            input_decoder: Decoder::default(),
            end_renderer: Renderer::default(),
            claim_helpers: BTreeSet::new(),
            delegated_rules: BTreeSet::new(),
            delegated_strict_productions: BTreeSet::new(),
            end_functions,
            config_default_functions: BTreeSet::new(),
            ends: self.ends,
            assumed_totals: Vec::new(),
            underspecified_functions: Vec::new(),
            sentence_names: kink_native::data::SentenceNames::default(),
            syntax: None,
            owed: self.owed,
            ruled: self.ruled,
        })
    }
}

/// Normalize `(symbol, reason)` assumption entries: deterministically sorted and deduplicated by
/// symbol (keeping the first reason when a symbol appears more than once).
fn normalize_assumption_pairs(
    entries: impl IntoIterator<Item = (String, String)>,
) -> Vec<(String, String)> {
    let mut normalized = BTreeMap::new();
    for (symbol, reason) in entries {
        normalized.entry(symbol).or_insert(reason);
    }
    normalized.into_iter().collect()
}

/// `[owed]` or `[ruled]` (`name`) of a manifest in `directory` whose programs are `programs`
/// ([`OwedSection`], [`RuledSection`]): `programs`, a path relative to the manifest's directory
/// that stays inside it, of a list whose keys are `source` (nonblank) and `programs` (distinct
/// ids, each a program of the flow, written as the id or as `{ program = ID, why = WHY }`, the
/// producer's nonblank reason for listing it, which kink does not read).
fn program_list(
    section: &Table,
    name: &str,
    directory: &Path,
    programs: &[Program],
) -> Result<OwedSection, ManifestError> {
    let key = &format!("{name}.programs");
    let path = relative_path(
        section.get("programs").ok_or_else(|| missing(key))?,
        key,
    )?;
    let bytes = fs::read(directory.join(&path)).map_err(|error| {
        ManifestError::new(key, format!("cannot read the list {path:?}: {error}"))
    })?;
    let refuse = |why: String| ManifestError::new(key, format!("the list {path:?}: {why}"));
    let text = std::str::from_utf8(&bytes).map_err(|_| refuse("not UTF-8".to_owned()))?;
    let list: Table = toml::from_str(text).map_err(|e| refuse(format!("invalid TOML: {e}")))?;
    if let Some(other) = list.keys().find(|k| *k != "source" && *k != "programs") {
        return Err(refuse(format!(
            "unknown key `{other}`: a list states `source` and `programs` alone"
        )));
    }
    let source = match list.get("source") {
        Some(Value::String(source)) if !source.trim().is_empty() => source.clone(),
        _ => {
            return Err(refuse(
                "`source` must be a nonblank string naming what produced the list (its boundary \
                 checker and revision)"
                    .to_owned(),
            ));
        }
    };
    let Some(Value::Array(ids)) = list.get("programs") else {
        return Err(refuse("`programs` must be an array of program ids".to_owned()));
    };
    let known = programs
        .iter()
        .map(|program| (program.id.as_str(), program.scope))
        .collect::<BTreeMap<_, _>>();
    let mut listed = BTreeSet::new();
    for (i, entry) in ids.iter().enumerate() {
        // An entry is the program's id, or a table of its id (`program`) and why the producer
        // lists it (`why`, a nonblank string kink reads nothing from), so that a list's counts
        // can be told apart by why.
        let id = match entry {
            Value::String(id) => id,
            Value::Table(entry) => {
                if let Some(other) = entry.keys().find(|k| *k != "program" && *k != "why") {
                    return Err(refuse(format!(
                        "`programs[{i}]`: unknown key `{other}`: an entry states `program` and \
                         `why` alone"
                    )));
                }
                match entry.get("why") {
                    None => {}
                    Some(Value::String(why)) if !why.trim().is_empty() => {}
                    Some(_) => {
                        return Err(refuse(format!(
                            "`programs[{i}].why` must be a nonblank string"
                        )));
                    }
                }
                let Some(Value::String(id)) = entry.get("program") else {
                    return Err(refuse(format!(
                        "`programs[{i}].program` must be a program id"
                    )));
                };
                id
            }
            _ => {
                return Err(refuse(format!(
                    "`programs[{i}]` is neither a program id nor a table of one"
                )));
            }
        };
        match known.get(id.as_str()) {
            None => {
                return Err(refuse(format!(
                    "`programs[{i}]` names {id:?}, no program of this flow: the list is stale or \
                     another flow's"
                )));
            }
            Some(ProgramScope::Compare) => {
                return Err(refuse(format!(
                    "`programs[{i}]` names {id:?}, whose `scope = \"compare\"` excludes it from \
                     `run`: [{name}] applies only to verification-scoped programs"
                )));
            }
            Some(ProgramScope::All) => {}
        }
        if !listed.insert(id.clone()) {
            return Err(refuse(format!("`programs[{i}]` names {id:?} twice")));
        }
    }
    Ok(OwedSection {
        path,
        source,
        sha256: kink_patch::sha256(&bytes),
        programs: listed,
    })
}

/// `[run]`'s keys as [`run_section`] reads them: its projections, determinacy,
/// executed_cells_only and prune.
type RunKeys = (Option<Vec<String>>, bool, bool, bool);

/// `[run]`: its `projections` (`None` when absent), its `determinacy` (`false` when absent;
/// [`FlowManifest::run_determinacy`]), which leaves the projections as they are without it, and
/// its `executed_cells_only` (`false` when absent; [`FlowManifest::run_executed_cells_only`]),
/// and its `prune` (`true` when absent; [`FlowManifest::run_prune`]).
/// Each projection is a name of `projections` (the flow's
/// projections, the implicit `default` included) that is no snapshot projection and no metric
/// an implementation states, nonempty and without repeats. A snapshot projection relates an
/// implementation's answer to a value a user accepted, and an implementation's metric measures
/// what its answer states (`compare`'s alone); `run` judges mutants of the definition, which give
/// no such answer. A definition-sourced metric counts the definition's run, which a mutant has,
/// so it may be listed.
fn run_section(value: &Value, projections: &[ProjectionSection]) -> Result<RunKeys, ManifestError> {
    let section = table(value, "run")?;
    known_keys(
        section,
        "run",
        &["projections", "determinacy", "executed_cells_only", "prune"],
    )?;
    let prune = match section.get("prune") {
        None => true,
        Some(Value::Boolean(value)) => *value,
        Some(_) => {
            return Err(ManifestError::new(
                "run.prune",
                "expected a boolean: false runs every program a mutant is asked on, as written",
            ));
        }
    };
    let executed_cells_only = match section.get("executed_cells_only") {
        None => false,
        Some(Value::Boolean(value)) => *value,
        Some(_) => {
            return Err(ManifestError::new(
                "run.executed_cells_only",
                "expected a boolean: true stops a first-kill row's search under the projections \
                 at its first kill under one, and judges the others on the cells already run",
            ));
        }
    };
    let determinacy = match section.get("determinacy") {
        None => false,
        Some(Value::Boolean(value)) => *value,
        Some(_) => {
            return Err(ManifestError::new(
                "run.determinacy",
                "expected a boolean: true gives every pair a determinacy slot",
            ));
        }
    };
    if !section.contains_key("projections") {
        return Ok((None, determinacy, executed_cells_only, prune));
    }
    let listed = names(section, "run", "projections", "projection names")?;
    if listed.is_empty() {
        return Err(ManifestError::new(
            "run.projections",
            "names no projection: leave it out to judge under every projection of the flow",
        ));
    }
    for (index, name) in listed.iter().enumerate() {
        if projections.iter().any(|projection| {
            &projection.name == name
                && projection.kind == ProjectionKind::Metric
                && !projection.is_definition_metric()
        }) {
            return Err(ManifestError::new(
                format!("run.projections[{index}]"),
                format!(
                    "`{name}` is a metric projection (`kind = \"metric\"`): it measures a \
                     metric an implementation's answer states, which `compare` judges; `run` \
                     judges mutants of the definition, which state none"
                ),
            ));
        }
        if projections.iter().any(|projection| {
            &projection.name == name
                && projection.is_snapshot()
                && !projection.is_definition_metric()
        }) {
            return Err(ManifestError::new(
                format!("run.projections[{index}]"),
                format!(
                    "`{name}` is a snapshot projection (`relation = \"snapshot\"`): it relates an \
                     implementation's answer to the value a user accepted, which `compare` judges; \
                     `run` judges mutants of the definition under none"
                ),
            ));
        }
        if projections
            .iter()
            .any(|projection| &projection.name == name && projection.is_peers())
        {
            return Err(ManifestError::new(
                format!("run.projections[{index}]"),
                format!(
                    "`{name}` is a peer projection (`relation = \"peers\"`): it compares \
                     implementations with each other (`[[check]]`), with no specification side; \
                     `run` judges mutants of the definition under none"
                ),
            ));
        }
        if projections
            .iter()
            .any(|projection| &projection.name == name && !projection.run)
        {
            return Err(ManifestError::new(
                format!("run.projections[{index}]"),
                format!(
                    "`{name}` has `run = false`, so `run` does not judge mutants under it: \
                     remove `run = false` from `[[projection]]` or drop `{name}` from `[run] \
                     projections`"
                ),
            ));
        }
        if !projections
            .iter()
            .any(|projection| &projection.name == name)
        {
            return Err(ManifestError::new(
                format!("run.projections[{index}]"),
                format!(
                    "`{name}` is no projection of the flow (it has {})",
                    projections
                        .iter()
                        .map(|projection| format!("`{}`", projection.name))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
    }
    Ok((Some(listed), determinacy, executed_cells_only, prune))
}

/// The projections of a flow that declares `declared`: those, or the one [`default_projection`]
/// over `observe` when there are none.
fn effective_projections(
    declared: &[ProjectionSection],
    observe: Option<&ObserveSection>,
) -> Vec<ProjectionSection> {
    if declared.is_empty() {
        vec![default_projection(observe)]
    } else {
        declared.to_vec()
    }
}

/// A front end's specification meets the invariants a decoded one has: a nonempty main module,
/// and an entry and include directories that stay inside the manifest's directory.
fn bound_spec(spec: &SpecSection) -> Result<(), ManifestError> {
    relative_path(&Value::String(spec.entry.clone()), "spec.entry")?;
    for (i, dir) in spec.include_dirs.iter().enumerate() {
        relative_path(
            &Value::String(dir.clone()),
            &format!("spec.include_dirs[{i}]"),
        )?;
    }
    string(&Value::String(spec.main_module.clone()), "spec.main_module")?;
    if let Some(module) = &spec.syntax_module {
        string(&Value::String(module.clone()), "spec.syntax_module")?;
    }
    Ok(())
}

impl FlowManifest {
    /// Read and decode the manifest at `path`; its directory becomes the root. A KRS corpus
    /// (`[spec] krs`) is the error ``spec.krs: a KRS corpus: run `krs kink <command>` in the
    /// package`` ([`ManifestFile::bind`]).
    pub fn read(path: &Path) -> Result<Self, ManifestError> {
        ManifestFile::read(path)?.bind(None)
    }

    /// Decode manifest `text` whose paths are relative to `directory`
    /// ([`ManifestFile::decode`], then [`ManifestFile::bind`] with no specification).
    pub fn decode(text: &str, directory: &Path) -> Result<Self, ManifestError> {
        ManifestFile::decode(text, directory)?.bind(None)
    }

    /// The projections the flow has: those it declares, in the order written, or the one
    /// [`default_projection`] when it declares none.
    #[must_use]
    pub fn projections(&self) -> Vec<ProjectionSection> {
        effective_projections(&self.projections, self.observe.as_ref())
    }

    /// The projections every document names (`projections`): one entry per declared
    /// projection, in the order written, its keys as written ([`ProjectionSection::value`]),
    /// and, for one with `views` or `observer`, `observation`, the identity of those functions
    /// as the front end resolved them ([`Self::with_projection_observation`]), null where no
    /// front end stated one. `None` when the flow declares no projection: its one projection,
    /// `default`, is every observable cell and every `[observe]` channel, which a document names
    /// already (`result`, `observe`), so a document of such a flow has no member.
    #[must_use]
    pub fn projections_value(&self) -> Option<serde_json::Value> {
        if self.projections.is_empty() {
            return None;
        }
        Some(serde_json::Value::Array(
            self.projections
                .iter()
                .map(|projection| {
                    let mut value = projection.value();
                    if projection.has_front_end_keys() {
                        value["observation"] = self
                            .projection_observations
                            .get(&projection.name)
                            .cloned()
                            .unwrap_or(serde_json::Value::Null);
                    }
                    value
                })
                .collect(),
        ))
    }

    /// The projections `run` judges every mutation under (`[run] projections`), in the order
    /// written; when the flow does not say, every projection of [`Self::projections`] but the
    /// snapshot projections and an implementation's metrics, which `compare` alone judges
    /// (`default` alone for a flow that declares none; none for a flow whose every projection is
    /// one of those). A definition-sourced metric is a projection of the definition's run, so
    /// `run` judges it (`crate::projected`).
    #[must_use]
    pub fn run_projections(&self) -> Vec<ProjectionSection> {
        let all = self.projections();
        match &self.run_projections {
            None => all
                .into_iter()
                .filter(ProjectionSection::judged_by_run_by_default)
                .collect(),
            Some(names) => names
                .iter()
                .filter_map(|name| all.iter().find(|p| &p.name == name).cloned())
                .collect(),
        }
    }

    /// Whether the flow's own declaration (`[[end]]`, a K flow's) declares a `finished` end:
    /// without one an end off the stop of no declared `refused` class decides no acceptance
    /// (`crate::compare::ends_acceptance_of`). A flow a front end binds declares its ends in the
    /// front end, which says so itself (`crate::compare::Vocabulary::declares_finished_end`).
    #[must_use]
    pub fn declares_finished_end(&self) -> bool {
        self.definition.is_none() && self.ends.iter().any(|end| end.class == EndClass::Finished)
    }

    /// The ends the flow declares `incomplete` (`[[end]] incomplete = true`), each by the name an
    /// end summary's `declared_by` gives it (its function's K label): a run that ends at one gives
    /// the program no value yet.
    #[must_use]
    pub fn incomplete_ends(&self) -> Vec<&str> {
        self.ends
            .iter()
            .filter(|end| end.incomplete)
            .map(|end| end.function.as_str())
            .collect()
    }

    /// The projection named `name` among [`Self::projections`].
    #[must_use]
    pub fn projection(&self, name: &str) -> Option<ProjectionSection> {
        self.projections()
            .into_iter()
            .find(|projection| projection.name == name)
    }

    /// The names of the cells the result record keeps ([`Self::record_cells`] without the
    /// projections naming them); `None` for every observable cell.
    #[must_use]
    pub fn record_cell_names(&self) -> Option<Vec<String>> {
        self.record_cells
            .as_ref()
            .map(|cells| cells.iter().map(|kept| kept.cell.clone()).collect())
    }

    /// The tree the flow's cases are read from and stay inside: the root `[corpus]` names, else
    /// the manifest's directory.
    #[must_use]
    pub fn case_root(&self) -> CaseRoot {
        CaseRoot::of(&self.directory, self.corpus.as_ref())
    }

    /// The cases of the case document at `path`, a file a command line names (`admit`'s
    /// candidates), read as a `cases` pattern matching it would read them: by the case reader,
    /// inside the case root, each case a program whose id is the document's path relative to the
    /// root (with `#` and the case's name for a named case), with the corpus's stop count, and
    /// beside it the case written as a document of one case ([`case_table`]). A document that
    /// does not resolve, links included, to a file inside the case root is refused, naming the
    /// root as the manifest writes it, since the paths a case document's inputs name are relative
    /// to it and stay inside the root.
    pub fn document_cases(&self, path: &Path) -> Result<Vec<(Program, Table)>, ManifestError> {
        let shown = path.display().to_string();
        let refused = |message: String| ManifestError::new(&shown, message);
        let root = self.case_root();
        let canonical = root
            .canonical()
            .map_err(|e| refused(format!("cannot resolve {}: {e}", root.name)))?;
        let resolved = fs::canonicalize(path)
            .map_err(|e| refused(format!("cannot read the case document: {e}")))?;
        let Ok(relative) = resolved.strip_prefix(&canonical.directory) else {
            return Err(refused(format!(
                "the case document is outside {}: a case is read inside the flow's case root, \
                 where the files its inputs name are too; place it under the root (it need not \
                 match a `cases` pattern)",
                root.name
            )));
        };
        let document = relative.to_string_lossy().replace('\\', "/");
        let level = if self.definition.is_none() {
            case_document::CaseLevel::K
        } else {
            case_document::CaseLevel::Krs
        };
        Ok(case_document::case_document(&canonical, &document, level)?
            .into_iter()
            .map(|case| {
                let table = case_table(&case);
                (
                    document_program(
                        &document,
                        case,
                        &self.expect_scope,
                        None,
                        ProgramScope::All,
                    ),
                    table,
                )
            })
            .collect())
    }

    /// Whether any program of this flow is scoped out of verification (`scope = "compare"`).
    #[must_use]
    pub fn has_compare_only_programs(&self) -> bool {
        self.programs
            .iter()
            .any(|program| program.scope.is_compare_only())
    }

    /// A view of this manifest containing only verification-scoped programs (excluding
    /// `scope = "compare"` entries). Passing this view to verification commands (`run`,
    /// `coverage`, `query`, `prune`, and behavioral domain resolution for them) keeps positional
    /// row indexing, `P_max`, `campaign_stop()`/`outcome_context`, and `kink.lock` sections
    /// isolated from `scope = "compare"` programs.
    #[must_use]
    pub fn verification_manifest(&self) -> Self {
        Self {
            programs: self
                .programs
                .iter()
                .filter(|program| program.scope.includes_verification())
                .cloned()
                .collect(),
            ..self.clone()
        }
    }

    /// For each program index in `self.programs`, its positional index in
    /// [`Self::verification_manifest`], or `None` for a `scope = "compare"` program.
    #[must_use]
    pub fn verification_program_indices(&self) -> Vec<Option<usize>> {
        let mut next = 0usize;
        self.programs
            .iter()
            .map(|program| {
                if program.scope.includes_verification() {
                    let index = next;
                    next += 1;
                    Some(index)
                } else {
                    None
                }
            })
            .collect()
    }

    /// The campaign stop of every program's run (kink-campaign `Stop`): `[stop]`'s rules and
    /// count, with each program's own `stop_count` as its test's count, and the front end's
    /// condition when `[stop] when` states one ([`Self::stop_when`]); [`kink_campaign::Stop::NONE`]
    /// without `[stop]`.
    #[must_use]
    pub fn campaign_stop(&self) -> kink_campaign::Stop {
        let Some(section) = &self.stop else {
            return kink_campaign::Stop::NONE;
        };
        let Some(mut stop) = kink_campaign::Stop::new(section.rules(), section.count) else {
            return kink_campaign::Stop::NONE;
        };
        if let (Some(_), Some(when)) = (&section.when, &self.stop_when.0) {
            stop = stop.with_when(when.clone());
        }
        for program in &self.programs {
            if let Some(count) = program.stop_count {
                stop = stop.with_test_count(&program.id, count);
            }
        }
        stop
    }

    /// The stop every document names (`stop`): `{before, after, count}`, with `counts`, each
    /// program's own count by id, when a program has one, and `when`, the condition's identity,
    /// when it has one ([`kink_campaign::Stop::value`]); `None` without `[stop]`, and then no
    /// document has the key.
    #[must_use]
    pub fn stop_value(&self) -> Option<serde_json::Value> {
        self.campaign_stop().value()
    }

    /// The stop of the run of `program`, as its result key names it: `{before, after, count}`
    /// with the program's own count, and `when`, the condition's identity, when the stop has one
    /// (a key without a condition keeps its bytes); `None` without `[stop]`, and then the key has
    /// no `stop`.
    #[must_use]
    pub fn program_stop(&self, program: &Program) -> Option<serde_json::Value> {
        let section = self.stop.as_ref()?;
        let mut stop = serde_json::json!({
            "before": section.before,
            "after": section.after,
            "count": program.stop_count.unwrap_or(section.count).get(),
        });
        if let Some(when) = self.campaign_stop().when() {
            stop["when"] = when.identity().clone();
        }
        Some(stop)
    }

    /// The observation declaration every program's run is compared by (kink-campaign `Observe`):
    /// `[observe]`'s channels, with the front end's functions of an observer when it set them
    /// ([`Self::with_observe_functions`]); [`kink_campaign::Observe::NONE`] without `[observe]`,
    /// and for a declaration with a front end's key and no front end's functions, which admission
    /// refuses (stage `observe`).
    #[must_use]
    pub fn campaign_observe(&self) -> kink_campaign::Observe {
        let Some(section) = &self.observe else {
            return kink_campaign::Observe::NONE;
        };
        let functions = &self.observe_functions.0;
        if functions.is_none() && !section.front_end_keys().is_empty() {
            return kink_campaign::Observe::NONE;
        }
        let Ok(observe) = section.campaign() else {
            return kink_campaign::Observe::NONE;
        };
        match functions {
            Some(functions) => observe.with_functions(functions.clone()),
            None => observe,
        }
    }

    /// The declaration every document and key names (`observe`): `{points: [{name, before, after,
    /// cells, stutter}], logs: [{name, cell, at}]}`, with `functions`, the identity of the front
    /// end's functions, where it set them (kink-campaign `Observe::value`); `None` without
    /// `[observe]`, and then no document or key has the member.
    #[must_use]
    pub fn observe_value(&self) -> Option<serde_json::Value> {
        self.campaign_observe().value()
    }

    /// This manifest with `when` asking its `[stop] when` at each arrival: a front end that reads
    /// the definition's values (the krs front end) resolves the condition and sets it on the
    /// manifest it decoded.
    #[must_use]
    pub fn with_stop_when(mut self, when: kink_campaign::StopWhen) -> Self {
        self.stop_when = StopWhenSlot(Some(when));
        self
    }

    /// This manifest with `functions` giving its `[observe]`'s contents, filters and log elements:
    /// a front end that reads the definition's values (the krs front end) resolves the
    /// declaration's functions of an observer and sets them on the manifest it decoded. The
    /// declaration's keys that name functions are then the front end's to read, and admission
    /// accepts them.
    #[must_use]
    pub fn with_observe_functions(mut self, functions: kink_campaign::ObserveFunctions) -> Self {
        self.observe_functions = ObserveFunctionsSlot(Some(functions));
        self
    }

    /// This manifest with `identity` naming what decides the functions of an observer of the
    /// projection `projection` (its `views` and `observer`): a front end that reads the
    /// definition's values (the krs front end) resolves a projection's functions and sets their
    /// identity on the manifest it decoded (for krs, the observer's name and Definition IR digest
    /// and the views as written), so that every document names the observation each projection
    /// measured under and a changed observer is a changed projection
    /// ([`Self::projections_value`]).
    #[must_use]
    pub fn with_projection_observation(
        mut self,
        projection: &str,
        identity: serde_json::Value,
    ) -> Self {
        self.projection_observations
            .insert(projection.to_owned(), identity);
        self
    }

    /// This manifest with `decoder` reading its programs' typed inputs: a front end that knows
    /// the inputs' declared types (the krs front end) sets it on the manifest it decoded.
    #[must_use]
    pub fn with_input_decoder(mut self, decoder: Arc<dyn InputDecoder + Send + Sync>) -> Self {
        self.input_decoder = Decoder(Some(decoder));
        self
    }

    /// This manifest with `renderer` writing its kill evidence: a front end that reads the
    /// definition's ends at its own level (the krs front end) sets it on the manifest it decoded.
    #[must_use]
    pub fn with_end_renderer(mut self, renderer: Arc<dyn EndRenderer + Send + Sync>) -> Self {
        self.end_renderer = Renderer(Some(renderer));
        self
    }

    /// This manifest with `helpers` as its claim helpers ([`Self::claim_helpers`]), each a
    /// `(module, label)`: the front end that sees the definition's claims (the krs front end) sets
    /// them on the manifest it decoded.
    #[must_use]
    pub fn with_claim_helpers(
        mut self,
        helpers: impl IntoIterator<Item = (String, String)>,
    ) -> Self {
        self.claim_helpers = helpers.into_iter().collect();
        self
    }

    /// This manifest with `rules` as its delegated dependency rule/context sentences
    /// ([`Self::delegated_rules`]), each a `(module, label)`.
    #[must_use]
    pub fn with_delegated_rules(
        mut self,
        rules: impl IntoIterator<Item = (String, String)>,
    ) -> Self {
        self.delegated_rules = rules.into_iter().collect();
        self
    }

    /// This manifest with `productions` as its delegated dependency strict/seqstrict productions
    /// ([`Self::delegated_strict_productions`]), each a `(module, klabel)`.
    #[must_use]
    pub fn with_delegated_strict_productions(
        mut self,
        productions: impl IntoIterator<Item = (String, String)>,
    ) -> Self {
        self.delegated_strict_productions = productions.into_iter().collect();
        self
    }

    /// This manifest with `functions` (KORE symbols) as the functions of its definition's declared
    /// ends ([`Self::end_functions`]).
    #[must_use]
    pub fn with_end_functions(mut self, functions: impl IntoIterator<Item = String>) -> Self {
        self.end_functions = functions.into_iter().collect();
        self
    }

    /// This manifest with `functions` (KORE symbols) applied in its definition's
    /// configuration-variable defaults ([`Self::config_default_functions`]).
    #[must_use]
    pub fn with_config_default_functions(
        mut self,
        functions: impl IntoIterator<Item = String>,
    ) -> Self {
        self.config_default_functions = functions.into_iter().collect();
        self
    }

    /// This manifest with `modules` as the hook modules its definition is run with
    /// ([`Self::hook_modules`]), in place of any it had: a front end that builds the modules of
    /// the definition it binds (the krs front end, from the package's hooks crate) sets them on
    /// the manifest it decoded, before any command reads it, so that admission loads them, every
    /// side is compiled and run with them, and every digest and key of the flow names each
    /// module's identity (`crate::digest`, "Hook modules"), as the record does (`crate::lock`).
    #[must_use]
    pub fn with_hook_modules(mut self, modules: Vec<HookModule>) -> Self {
        self.hook_modules = modules;
        self
    }

    /// This manifest with `assumed` as its definition's reachable assumed totalities, each a
    /// symbol and its reason, deterministically sorted and deduplicated by symbol
    /// ([`Self::assumed_totals`]).
    #[must_use]
    pub fn with_assumed_totals(
        mut self,
        assumed: impl IntoIterator<Item = (String, String)>,
    ) -> Self {
        self.assumed_totals = normalize_assumption_pairs(assumed);
        self
    }

    /// This manifest with `underspecified` as its definition's reachable underspecified functions,
    /// each a symbol and its reason, deterministically sorted and deduplicated by symbol
    /// ([`Self::underspecified_functions`]).
    #[must_use]
    pub fn with_underspecified_functions(
        mut self,
        underspecified: impl IntoIterator<Item = (String, String)>,
    ) -> Self {
        self.underspecified_functions = normalize_assumption_pairs(underspecified);
        self
    }

    /// This manifest with `names` as its spelling of finding names' sentences
    /// ([`Self::sentence_names`]): the front end that names sentences its own way (the krs front
    /// end) sets it on the manifest it decoded.
    #[must_use]
    pub fn with_sentence_names(mut self, names: kink_native::data::SentenceNames) -> Self {
        self.sentence_names = names;
        self
    }

    /// `[spec] assume_joined` in the K spelling (kink-native `SentenceNames::to_k`): the
    /// premises as the facts and every engine below kink-flow read them.
    #[must_use]
    pub fn assume_joined_k(&self) -> Vec<String> {
        let mut names = self
            .spec
            .assume_joined
            .iter()
            .map(|name| self.sentence_names.to_k(name))
            .collect::<Vec<_>>();
        names.sort();
        names.dedup();
        names
    }

    /// Whether the sentence of K module `module` labelled `label` is a claim helper
    /// ([`Self::claim_helpers`]): a helper names one sentence by its module and the label the
    /// emission writes, and K stores a `rule [x]:` label of module `M` as `M.x`, so a helper and
    /// a sentence are the same exactly where their modules are and their labels are, once each
    /// drops a leading `<module>.` of that one module. A label that names another module
    /// (`N.x` in `M`) is that label, not `N`'s sentence `x`.
    #[must_use]
    pub fn is_claim_helper(&self, module: &str, label: &str) -> bool {
        let own = |label: &'_ str| -> String {
            label
                .strip_prefix(module)
                .and_then(|rest| rest.strip_prefix('.'))
                .unwrap_or(label)
                .to_owned()
        };
        let wanted = own(label);
        self.claim_helpers
            .iter()
            .any(|(helper_module, helper)| helper_module == module && own(helper) == wanted)
    }

    /// Whether K module `module` is delegated via `[coverage] delegate_modules`.
    #[must_use]
    pub fn is_delegated_module(&self, module: &str) -> bool {
        self.coverage
            .delegate_modules
            .iter()
            .any(|delegated| delegated == module)
    }

    /// Whether the rule or context sentence of K module `module` labelled `label` is delegated
    /// via `[coverage] delegate_modules` or `[coverage] delegate_packages`
    /// ([`Self::delegated_rules`]). Uses the same bare/module-qualified matching as
    /// [`Self::is_claim_helper`].
    #[must_use]
    pub fn is_delegated_rule(&self, module: &str, label: &str) -> bool {
        if self.is_delegated_module(module) {
            return true;
        }
        let own = |label: &'_ str| -> String {
            label
                .strip_prefix(module)
                .and_then(|rest| rest.strip_prefix('.'))
                .unwrap_or(label)
                .to_owned()
        };
        let wanted = own(label);
        self.delegated_rules
            .iter()
            .any(|(delegated_module, delegated)| {
                delegated_module == module && own(delegated) == wanted
            })
    }

    /// Whether the strict/seqstrict production of K module `module` with K label `klabel` is
    /// delegated via `[coverage] delegate_modules` or `[coverage] delegate_packages`
    /// ([`Self::delegated_strict_productions`]).
    #[must_use]
    pub fn is_delegated_strict_production(&self, module: &str, klabel: &str) -> bool {
        self.is_delegated_module(module)
            || self
                .delegated_strict_productions
                .iter()
                .any(|(delegated_module, delegated_label)| {
                    delegated_module == module && delegated_label == klabel
                })
    }

    /// The syntax-selection component of the baseline result cache key: [`SyntaxSelection::key_value`]
    /// when a front end set [`Self::syntax`], extended with `delegate_modules` when non-empty so
    /// module-level delegation also invalidates cached binding sets. `None` when neither is set,
    /// keeping existing cache keys byte-identical.
    #[must_use]
    pub fn syntax_key_value(&self) -> Option<serde_json::Value> {
        let has_modules = !self.coverage.delegate_modules.is_empty();
        match (&self.syntax, has_modules) {
            (None, false) => None,
            (Some(selection), false) => Some(selection.key_value()),
            (Some(selection), true) => {
                let mut value = selection.key_value();
                value["delegate_modules"] = serde_json::json!(self.coverage.delegate_modules);
                Some(value)
            }
            (None, true) => Some(serde_json::json!({
                "delegate_modules": self.coverage.delegate_modules,
            })),
        }
    }

    /// This manifest with `syntax` as its reading of the syntax family ([`Self::syntax`]): the
    /// front end that knows its authored sorts and its templates' binders (the krs front end)
    /// sets it on the manifest it decoded.
    ///
    /// # Errors
    /// A binder (one variable of one axiom) selected twice under one axiom name, with two caps
    /// (key `syntax.binders`): a binder is one set of values, so the selection must say once how
    /// many of them a run keeps. Every baseline run would refuse the selection otherwise (k-rust
    /// `collectBindings`). A binder selected under its axiom's `UNIQUE_ID` and under its label
    /// is refused when the definition is loaded (`crate::admit`, stage `syntax`), where the two
    /// names can be told to name one axiom.
    pub fn with_syntax(mut self, syntax: SyntaxSelection) -> Result<Self, ManifestError> {
        if let Some(((axiom, variable, first), (_, _, second))) = syntax
            .binders
            .iter()
            .zip(syntax.binders.iter().skip(1))
            .find(|((a, v, _), (b, w, _))| a == b && v == w)
        {
            return Err(ManifestError::new(
                "syntax.binders",
                format!(
                    "the binder {variable} of {axiom} is selected twice, with caps {first} and \
                     {second}; select each binder once"
                ),
            ));
        }
        self.syntax = Some(syntax);
        Ok(self)
    }
}

fn missing(key: &str) -> ManifestError {
    ManifestError::new(key, "missing required key")
}

fn program_key(id: &str) -> String {
    format!("program {id:?}")
}

fn join(prefix: &str, key: &str) -> String {
    if prefix.is_empty() {
        key.to_owned()
    } else {
        format!("{prefix}.{key}")
    }
}

fn table<'a>(value: &'a Value, key: &str) -> Result<&'a Table, ManifestError> {
    value
        .as_table()
        .ok_or_else(|| ManifestError::new(key, "expected a table"))
}

/// The detail of a key a table does not take: `unknown key`, and the keys the table takes, in
/// the order its reader declares them (kink-flow's `reference/manifests.toml` lists each table's,
/// and a test checks the list against this detail).
/// The rows of kink-flow's `reference/manifests.toml` `[renamed]`: per input file, a key that a
/// table took before and takes no more (its path with no array index, `implementation.protocol`),
/// and what the reader says in its place: the key's new name, or why it is gone.
pub const RENAMED: &str = include_str!("../reference/manifests.toml");

/// What the reader of `file` says of the key at `at` (`implementation[0].protocol`) that its
/// table does not take: its `[renamed]` row where the key was renamed or removed, else
/// [`unknown_key`] of the keys the table takes.
///
/// # Panics
///
/// When `reference/manifests.toml` does not decode, which tests/all/reference.rs rules out.
pub(crate) fn refused_key(file: &str, at: &str, known: &[&str]) -> String {
    static ROWS: std::sync::OnceLock<Table> = std::sync::OnceLock::new();
    let rows = ROWS.get_or_init(|| {
        let reference: Table = toml::from_str(RENAMED).expect("manifests.toml decodes");
        reference
            .get("renamed")
            .and_then(Value::as_table)
            .cloned()
            .unwrap_or_default()
    });
    let mut path = String::new();
    let mut index = false;
    for character in at.chars() {
        match character {
            '[' => index = true,
            ']' => index = false,
            _ if !index => path.push(character),
            _ => {}
        }
    }
    rows.get(file)
        .and_then(|rows| rows.get(&path))
        .and_then(Value::as_str)
        .map_or_else(|| unknown_key(known), str::to_owned)
}

pub(crate) fn unknown_key(known: &[&str]) -> String {
    let known = known
        .iter()
        .map(|key| format!("`{key}`"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("unknown key; the table takes {known}")
}

pub(crate) fn known_keys(
    table: &Table,
    prefix: &str,
    known: &[&str],
) -> Result<(), ManifestError> {
    match table.keys().find(|key| !known.contains(&key.as_str())) {
        Some(key) => Err(ManifestError::new(
            join(prefix, key),
            refused_key("FLOW.toml", &join(prefix, key), known),
        )),
        None => Ok(()),
    }
}

fn string(value: &Value, key: &str) -> Result<String, ManifestError> {
    match value.as_str() {
        Some(text) if !text.is_empty() => Ok(text.to_owned()),
        Some(_) => Err(ManifestError::new(key, "must not be empty")),
        None => Err(ManifestError::new(key, "expected a string")),
    }
}

fn optional_string(
    table: &Table,
    prefix: &str,
    name: &str,
) -> Result<Option<String>, ManifestError> {
    table
        .get(name)
        .map(|value| string(value, &join(prefix, name)))
        .transpose()
}

fn required_string(table: &Table, prefix: &str, name: &str) -> Result<String, ManifestError> {
    let key = join(prefix, name);
    string(table.get(name).ok_or_else(|| missing(&key))?, &key)
}

/// A relative path that stays inside the manifest's directory, by kink-corpus's resolver
/// rule (`resolver::relative_path`): only normal, `.` and `..` components, and no `..`
/// above the root. Links are resolved later, when the file is read, by the same
/// containment check the resolver makes.
fn relative_path(value: &Value, key: &str) -> Result<String, ManifestError> {
    relative_path_in(value, key, MANIFEST_DIRECTORY)
}

/// [`relative_path`] of a path that stays inside the tree messages name `tree`.
fn relative_path_in(value: &Value, key: &str, tree: &str) -> Result<String, ManifestError> {
    let text = string(value, key)?;
    let mut depth = 0usize;
    for component in Path::new(&text).components() {
        match component {
            Component::Normal(_) => depth += 1,
            Component::CurDir => {}
            Component::ParentDir if depth > 0 => depth -= 1,
            _ => {
                return Err(ManifestError::new(
                    key,
                    format!("path {text:?} leaves {tree}"),
                ));
            }
        }
    }
    Ok(text)
}

fn positive(table: &Table, prefix: &str, name: &str, default: u64) -> Result<u64, ManifestError> {
    let key = join(prefix, name);
    match table.get(name) {
        None => Ok(default),
        Some(Value::Integer(value)) if *value > 0 => Ok(u64::try_from(*value).expect("positive")),
        Some(Value::Integer(_)) => Err(ManifestError::new(key, "must be positive")),
        Some(_) => Err(ManifestError::new(key, "expected an integer")),
    }
}

fn spec(value: &Value) -> Result<SpecDecl, ManifestError> {
    let spec = table(value, "spec")?;
    known_keys(
        spec,
        "spec",
        &[
            "entry",
            "main_module",
            "syntax_module",
            "include_dirs",
            "md_selector",
            "assume_joined",
            "hook_modules",
            "krs",
        ],
    )?;
    if let Some(krs) = spec.get("krs") {
        if let Some(key) = K_SPEC_KEYS.iter().find(|key| spec.contains_key(**key)) {
            // A list written here could name other bytes than the package's hooks crate builds
            // to, and so judge another semantics than `krs run` and `krs prove` run.
            let detail = if *key == "hook_modules" {
                "not allowed with spec.krs: the krs front end builds the package's hook modules \
                 from its hooks crate (`[package.metadata.krs] hooks`), as `krs run` and `krs \
                 prove` do, and supplies them"
            } else {
                "not allowed with spec.krs: the krs front end supplies it"
            };
            return Err(ManifestError::new(join("spec", key), detail));
        }
        let krs = table(krs, "spec.krs")?;
        known_keys(krs, "spec.krs", &["package", "definition"])?;
        // A flow that names no package cannot be told from another package's, so a command
        // that selected the wrong one would replace its emitted K and its record.
        let package = match krs.get("package") {
            Some(package) => string(package, "spec.krs.package")?,
            None => {
                return Err(ManifestError::new(
                    "spec.krs.package",
                    "missing: a KRS flow names the package it is for; add `package = \"NAME\"`, \
                     the Cargo package whose definition this corpus judges (`[spec] krs = { \
                     package = \"NAME\", definition = \"FACET\" }`)",
                ));
            }
        };
        return Ok(SpecDecl::Krs(KrsSpec {
            package,
            definition: required_string(krs, "spec.krs", "definition")?,
            assume_joined: assume_joined(spec)?,
        }));
    }
    let entry = relative_path(
        spec.get("entry").ok_or_else(|| missing("spec.entry"))?,
        "spec.entry",
    )?;
    let include_dirs = match spec.get("include_dirs") {
        None => DEFAULT_INCLUDE_DIRS
            .iter()
            .map(|d| (*d).to_owned())
            .collect(),
        Some(Value::Array(dirs)) => dirs
            .iter()
            .enumerate()
            .map(|(i, dir)| relative_path(dir, &format!("spec.include_dirs[{i}]")))
            .collect::<Result<Vec<_>, _>>()?,
        Some(_) => {
            return Err(ManifestError::new(
                "spec.include_dirs",
                "expected an array of strings",
            ));
        }
    };
    let assume_joined = assume_joined(spec)?;
    Ok(SpecDecl::K(SpecSection {
        entry,
        main_module: required_string(spec, "spec", "main_module")?,
        syntax_module: optional_string(spec, "spec", "syntax_module")?,
        include_dirs,
        md_selector: optional_string(spec, "spec", "md_selector")?
            .unwrap_or_else(|| DEFAULT_MD_SELECTOR.to_owned()),
        assume_joined,
    }))
}

/// `[spec] hook_modules`: each a path inside the manifest's directory, read now and named by
/// the SHA-256 of its bytes ([`HookModule`]), in the order written; a path written twice is
/// refused, and so is a file that cannot be read. Absent: no modules.
fn hook_modules(spec: &Table, directory: &Path) -> Result<Vec<HookModule>, ManifestError> {
    let paths = match spec.get("hook_modules") {
        None => return Ok(Vec::new()),
        Some(Value::Array(paths)) => paths,
        Some(_) => {
            return Err(ManifestError::new(
                "spec.hook_modules",
                "expected an array of paths, each a hook module's file",
            ));
        }
    };
    let mut modules = Vec::<HookModule>::with_capacity(paths.len());
    for (i, path) in paths.iter().enumerate() {
        let key = format!("spec.hook_modules[{i}]");
        let path = relative_path(path, &key)?;
        if modules.iter().any(|module| module.path == path) {
            return Err(ManifestError::new(
                key,
                format!("{path:?} is named twice: a module is loaded once"),
            ));
        }
        let bytes = fs::read(directory.join(&path)).map_err(|error| {
            ManifestError::new(&key, format!("cannot read hook module {path:?}: {error}"))
        })?;
        modules.push(HookModule {
            path,
            sha256: kink_patch::sha256(&bytes),
        });
    }
    Ok(modules)
}

/// `[spec] assume_joined`: sorted, without repeats.
fn assume_joined(spec: &Table) -> Result<Vec<String>, ManifestError> {
    let mut assume_joined = match spec.get("assume_joined") {
        None => Vec::new(),
        Some(Value::Array(names)) => names
            .iter()
            .enumerate()
            .map(|(i, name)| match name {
                Value::String(name) if !name.trim().is_empty() => {
                    // A side prefix is k-rust-fuzz's; admission refuses it with what to write.
                    let unprefixed = name
                        .strip_prefix("baseline:")
                        .or_else(|| name.strip_prefix("mutant:"))
                        .unwrap_or(name);
                    match k_rust::k_rust_backend::data_term::names::parse(unprefixed) {
                        Ok(_) => Ok(name.trim().to_owned()),
                        Err(why) => Err(ManifestError::new(
                            format!("spec.assume_joined[{i}]"),
                            format!(
                                "malformed: `{name}` is not a finding's name ({why}); a name is \
                                 `KIND:SENTENCES#DIGEST` as the documents print it"
                            ),
                        )),
                    }
                }
                _ => Err(ManifestError::new(
                    format!("spec.assume_joined[{i}]"),
                    "expected a nonempty string, a finding's name",
                )),
            })
            .collect::<Result<Vec<_>, _>>()?,
        Some(_) => {
            return Err(ManifestError::new(
                "spec.assume_joined",
                "expected an array of strings",
            ));
        }
    };
    assume_joined.sort();
    assume_joined.dedup();
    Ok(assume_joined)
}

fn budget(value: &Value) -> Result<Budget, ManifestError> {
    let budget = table(value, "budget")?;
    known_keys(
        budget,
        "budget",
        &[
            "time_ms",
            "max_depth",
            "work_factor",
            "baseline_max_work",
            "baseline_max_polls",
            "smt_resource_limit",
            "memory_mb",
            "resolve_memory_mb",
        ],
    )?;
    let smt_resource_limit = positive(
        budget,
        "budget",
        "smt_resource_limit",
        u64::from(kink_native::SMT_RESOURCE_LIMIT.get()),
    )?;
    // Each of the fixed retries doubles the previous attempt's units, a 32-bit count the backend
    // saturates: the last attempt's units must fit, or a retry would repeat its bound instead of
    // doubling it.
    let most = u32::MAX >> kink_native::BACKEND_OPTIONS.smt_retry_limit;
    let smt_resource_limit = u32::try_from(smt_resource_limit)
        .ok()
        .filter(|units| *units <= most)
        .and_then(std::num::NonZeroU32::new)
        .ok_or_else(|| {
            ManifestError::new(
                "budget.smt_resource_limit",
                format!(
                    "must be at most {most}, so that each of the {} retries doubles it within {}",
                    kink_native::BACKEND_OPTIONS.smt_retry_limit,
                    u32::MAX
                ),
            )
        })?;
    Ok(Budget {
        time_ms: positive(budget, "budget", "time_ms", DEFAULT_TIME_MS)?,
        max_depth: positive(budget, "budget", "max_depth", DEFAULT_MAX_DEPTH)?,
        work_factor: positive(budget, "budget", "work_factor", DEFAULT_WORK_FACTOR)?,
        baseline_max_work: budget
            .contains_key("baseline_max_work")
            .then(|| positive(budget, "budget", "baseline_max_work", 1))
            .transpose()?,
        baseline_max_polls: budget
            .contains_key("baseline_max_polls")
            .then(|| positive(budget, "budget", "baseline_max_polls", 1))
            .transpose()?,
        smt_resource_limit,
        memory_mb: budget
            .contains_key("memory_mb")
            .then(|| positive(budget, "budget", "memory_mb", 1))
            .transpose()?,
        resolve_memory_mb: budget
            .contains_key("resolve_memory_mb")
            .then(|| positive(budget, "budget", "resolve_memory_mb", 1))
            .transpose()?,
    })
}

/// `[coverage]`: `depth` and `max_obligations` positive integers, `mcdc` a Boolean or an array
/// of nonempty names without repeats, `invariant` an array of tables ([`invariants`]), `pending`
/// an array of tables ([`pending_flips`]). Its obligation waivers are the top-level `[[waiver]]`s'
/// (`waiver::distribute`).
fn coverage(value: &Value) -> Result<CoverageSection, ManifestError> {
    let section = table(value, "coverage")?;
    // The requirements deepen through `mcdc` alone: a table of their own would be a second
    // spelling of the one setting.
    if section.contains_key("requirements") {
        return Err(ManifestError::new(
            "coverage.requirements",
            "the requirements family has no section of its own: its deeper level is unique-cause \
             MC/DC, which [coverage] mcdc selects rule by rule",
        ));
    }
    known_keys(
        section,
        "coverage",
        &[
            "depth",
            "mcdc",
            "parser_productions",
            "max_obligations",
            "delegate_packages",
            "delegate_modules",
            "invariant",
            "pending",
            "rule_windows",
            "syntax_paths",
            "equation_windows",
        ],
    )?;
    let positive = |name: &str, default: NonZeroU64| match section.get(name) {
        None => Ok(default),
        Some(value) => value
            .as_integer()
            .and_then(|n| u64::try_from(n).ok())
            .and_then(NonZeroU64::new)
            .ok_or_else(|| {
                ManifestError::new(join("coverage", name), "expected a positive integer")
            }),
    };
    let defaults = CoverageSection::default();
    let depth = positive("depth", defaults.depth)?;
    let max_obligations = positive("max_obligations", defaults.max_obligations)?;
    let parser_productions = match section.get("parser_productions") {
        None => defaults.parser_productions,
        Some(Value::Boolean(value)) => *value,
        Some(_) => {
            return Err(ManifestError::new(
                "coverage.parser_productions",
                "expected a boolean",
            ));
        }
    };
    let key = "coverage.mcdc";
    let mut mcdc = Vec::new();
    let mut all = false;
    match section.get("mcdc") {
        None => {}
        Some(Value::Boolean(value)) => all = *value,
        Some(Value::Array(entries)) => {
            for (index, entry) in entries.iter().enumerate() {
                let name = match entry {
                    Value::String(name) if !name.is_empty() => name.clone(),
                    _ => {
                        return Err(ManifestError::new(
                            key,
                            format!("entry {index} is not a nonempty string: name a rule"),
                        ));
                    }
                };
                if mcdc.contains(&name) {
                    return Err(ManifestError::new(key, format!("names `{name}` twice")));
                }
                mcdc.push(name);
            }
        }
        Some(_) => {
            return Err(ManifestError::new(
                key,
                "expected an array of rule names, or true for every rule",
            ));
        }
    }
    let mcdc = if all { Mcdc::All } else { Mcdc::Rules(mcdc) };
    let unique_names = |field: &str, what: &str| -> Result<Vec<String>, ManifestError> {
        let key = join("coverage", field);
        let Some(value) = section.get(field) else {
            return Ok(Vec::new());
        };
        let Some(entries) = value.as_array() else {
            return Err(ManifestError::new(
                &key,
                format!("expected an array of {what}s"),
            ));
        };
        let mut names = Vec::with_capacity(entries.len());
        for (index, entry) in entries.iter().enumerate() {
            let name = match entry {
                Value::String(name) if !name.trim().is_empty() => name.clone(),
                _ => {
                    return Err(ManifestError::new(
                        &key,
                        format!("entry {index} is not a nonempty string: name a {what}"),
                    ));
                }
            };
            if names.contains(&name) {
                return Err(ManifestError::new(&key, format!("names `{name}` twice")));
            }
            names.push(name);
        }
        Ok(names)
    };
    let delegate_packages = unique_names("delegate_packages", "package name")?;
    let delegate_modules = unique_names("delegate_modules", "K module name")?;
    let invariants = section
        .get("invariant")
        .map(invariants)
        .transpose()?
        .unwrap_or_default();
    let pending = section
        .get("pending")
        .map(pending_flips)
        .transpose()?
        .unwrap_or_default();
    // Each family's keys are listed where its section is read, one list per table
    // (`reference/manifests.toml`).
    let rule_windows = match section.get("rule_windows") {
        None => DeepFamily::default(),
        Some(value) => {
            let key = "coverage.rule_windows";
            known_keys(
                table(value, key)?,
                key,
                &["depth", "max_obligations", "scope"],
            )?;
            deep_family(value, "rule_windows", false, depth)?
        }
    };
    let syntax_paths = match section.get("syntax_paths") {
        None => DeepFamily::default(),
        Some(value) => {
            let key = "coverage.syntax_paths";
            known_keys(
                table(value, key)?,
                key,
                &["depth", "max_obligations", "scope"],
            )?;
            deep_family(value, "syntax_paths", true, depth)?
        }
    };
    let equation_windows = match section.get("equation_windows") {
        None => DeepFamily::default(),
        Some(value) => {
            let key = "coverage.equation_windows";
            known_keys(
                table(value, key)?,
                key,
                &["depth", "max_obligations", "scope"],
            )?;
            let family = deep_family(value, "equation_windows", false, depth)?;
            if family
                .depth
                .is_some_and(|depth| depth.get() > EQUATION_WINDOWS_MAX_DEPTH)
            {
                return Err(ManifestError::new(
                    join(key, "depth"),
                    format!(
                        "must be at most {EQUATION_WINDOWS_MAX_DEPTH}: k-rust reports equation \
                         edges as pairs, each once per run, without the applications they join, \
                         so no longer chain of equations can be shown covered"
                    ),
                ));
            }
            family
        }
    };
    Ok(CoverageSection {
        depth,
        mcdc,
        parser_productions,
        max_obligations,
        delegate_packages,
        delegate_modules,
        rule_windows,
        syntax_paths,
        equation_windows,
        argued: Vec::new(),
        invariants,
        pending,
        declared: true,
        citations: CitationForm::Free,
    })
}

/// `[coverage.<name>]`, a deep family's settings, whose keys its caller checked: `depth` and `max_obligations` positive
/// integers, and `scope` an array of patterns without repeats, each `module:`, `label:`, or, where
/// the family's roots are productions (`sorted`), `sort:`, followed by a nonempty glob. A family
/// computed at depth 1 (its own `depth`, else `shorthand`, `[coverage] depth`) lists nothing, so a
/// `scope` or `max_obligations` for it would state nothing: both are refused there.
fn deep_family(
    value: &Value,
    name: &str,
    sorted: bool,
    shorthand: NonZeroU64,
) -> Result<DeepFamily, ManifestError> {
    let prefix = format!("coverage.{name}");
    let section = table(value, &prefix)?;
    let positive = |key: &str| {
        section
            .get(key)
            .map(|value| {
                value
                    .as_integer()
                    .and_then(|n| u64::try_from(n).ok())
                    .and_then(NonZeroU64::new)
                    .ok_or_else(|| {
                        ManifestError::new(join(&prefix, key), "expected a positive integer")
                    })
            })
            .transpose()
    };
    let depth = positive("depth")?;
    let max_obligations = positive("max_obligations")?;
    let key = join(&prefix, "scope");
    let mut scope = Vec::<ScopePattern>::new();
    match section.get("scope") {
        None => {}
        Some(Value::Array(entries)) => {
            for (index, entry) in entries.iter().enumerate() {
                let Some(text) = entry.as_str() else {
                    return Err(ManifestError::new(
                        &key,
                        format!(
                            "entry {index} is not a string: write `module:`, `sort:` or `label:` and a glob"
                        ),
                    ));
                };
                let parsed = text.split_once(':').and_then(|(head, glob)| {
                    let key = match head {
                        "module" => ScopeKey::Module,
                        "sort" => ScopeKey::Sort,
                        "label" => ScopeKey::Label,
                        _ => return None,
                    };
                    (!glob.is_empty()).then(|| ScopePattern {
                        key,
                        glob: glob.to_owned(),
                    })
                });
                let Some(pattern) = parsed else {
                    return Err(ManifestError::new(
                        &key,
                        format!(
                            "entry {index} (`{text}`) is no pattern: write `module:<glob>`, \
                             `sort:<glob>` or `label:<glob>`, the glob nonempty"
                        ),
                    ));
                };
                if pattern.key == ScopeKey::Sort && !sorted {
                    return Err(ManifestError::new(
                        &key,
                        format!(
                            "entry {index} (`{text}`) selects by sort, and a rule has no sort of \
                             its own: select the windows' first rules by `module:` or `label:`"
                        ),
                    ));
                }
                if scope.contains(&pattern) {
                    return Err(ManifestError::new(&key, format!("names `{text}` twice")));
                }
                scope.push(pattern);
            }
        }
        Some(_) => {
            return Err(ManifestError::new(
                &key,
                "expected an array of patterns (`module:<glob>`, `sort:<glob>`, `label:<glob>`)",
            ));
        }
    }
    if depth.unwrap_or(shorthand) == NonZeroU64::MIN
        && let Some(stated) = ["scope", "max_obligations"]
            .into_iter()
            .find(|k| section.contains_key(*k))
    {
        return Err(ManifestError::new(
            join(&prefix, stated),
            format!(
                "the family is computed at depth 1 ({}), where it lists nothing, so its \
                 `{stated}` states nothing: give the family a depth above 1, or remove the key",
                if depth.is_some() {
                    format!("[coverage.{name}] depth")
                } else {
                    "[coverage] depth, which it does not override".to_owned()
                }
            ),
        ));
    }
    Ok(DeepFamily {
        depth,
        max_obligations,
        scope,
        declared: true,
    })
}

/// `[[coverage.invariant]]`: tables of exactly `name`, a name that is not blank and that no other
/// table has, `function`, a name that is not blank, and `cells`, a nonempty array of names that
/// are not blank, without repeats.
/// An entry names an invariant by its name, so two tables of one name would leave the entry's
/// argument resting on either; a function reads its cells one per parameter, so a function of no
/// cell is no property of a state, and a cell named twice is one parameter written twice.
fn invariants(value: &Value) -> Result<Vec<Invariant>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new(
            "coverage.invariant",
            "expected [[coverage.invariant]] tables",
        ));
    };
    let mut invariants = Vec::<Invariant>::new();
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("coverage.invariant[{index}]");
        let entry = table(entry, &prefix)?;
        known_keys(entry, &prefix, &["name", "function", "cells"])?;
        // A name or a function of blanks names nothing, as a blank cell does ([`names`]).
        let nonblank = |key: &str| {
            let value = required_string(entry, &prefix, key)?;
            if value.trim().is_empty() {
                return Err(ManifestError::new(join(&prefix, key), "is blank"));
            }
            Ok(value)
        };
        let name = nonblank("name")?;
        if let Some(first) = invariants.iter().position(|i| i.name == name) {
            return Err(ManifestError::new(
                join(&prefix, "name"),
                format!(
                    "`{name}` is declared twice (coverage.invariant[{first}] declares it first)"
                ),
            ));
        }
        let function = nonblank("function")?;
        let key = join(&prefix, "cells");
        if !entry.contains_key("cells") {
            return Err(missing(&key));
        }
        let cells = names(entry, &prefix, "cells", "cell names")?;
        if cells.is_empty() {
            return Err(ManifestError::new(
                key,
                "names no cell: an invariant reads the cells its function takes, one per \
                 parameter",
            ));
        }
        invariants.push(Invariant {
            name,
            function,
            cells,
        });
    }
    Ok(invariants)
}

/// `[[coverage.pending]]`: tables of exactly `flip`, `ticket` and `reason`, each a nonblank
/// string, with each `flip` named at most once.
fn pending_flips(value: &Value) -> Result<Vec<PendingFlip>, ManifestError> {
    let Value::Array(entries) = value else {
        return Err(ManifestError::new(
            "coverage.pending",
            "expected [[coverage.pending]] tables",
        ));
    };
    let mut pending = Vec::<PendingFlip>::new();
    for (index, entry) in entries.iter().enumerate() {
        let prefix = format!("coverage.pending[{index}]");
        let entry = table(entry, &prefix)?;
        known_keys(entry, &prefix, &["flip", "ticket", "reason"])?;
        let nonblank = |key: &str| {
            let value = required_string(entry, &prefix, key)?;
            if value.trim().is_empty() {
                return Err(ManifestError::new(join(&prefix, key), "is blank"));
            }
            Ok(value)
        };
        let flip = nonblank("flip")?;
        if let Some(first) = pending.iter().position(|p| p.flip == flip) {
            return Err(ManifestError::new(
                join(&prefix, "flip"),
                format!(
                    "`{flip}` is declared twice (coverage.pending[{first}] declares it first)"
                ),
            ));
        }
        let ticket = nonblank("ticket")?;
        let reason = nonblank("reason")?;
        pending.push(PendingFlip {
            flip,
            ticket,
            reason,
        });
    }
    Ok(pending)
}

/// `[stop]`: `before` and `after`, each an array of nonempty rule names without repeats, sorted,
/// at least one name in all and none in both; `count`, a positive integer, default 1.
fn stop(value: &Value) -> Result<StopSection, ManifestError> {
    let section = table(value, "stop")?;
    // A case document names its condition `run.stop_when`; in the corpus's own `[stop]` it is
    // `when`, beside the rules it filters.
    if section.contains_key("stop_when") {
        return Err(ManifestError::new(
            "stop.stop_when",
            "unknown key: [stop] names its condition `when` (`when = { function = .., cells = \
             [..] }`), as a case document's `run.stop_when`",
        ));
    }
    known_keys(section, "stop", &["before", "after", "count", "when"])?;
    let names = |name: &str| -> Result<Vec<String>, ManifestError> {
        let key = join("stop", name);
        let entries = match section.get(name) {
            None => return Ok(Vec::new()),
            Some(Value::Array(entries)) => entries,
            Some(_) => {
                return Err(ManifestError::new(
                    key,
                    "expected an array of rule names (exact K labels in a K corpus)",
                ));
            }
        };
        let mut names = Vec::with_capacity(entries.len());
        for (index, entry) in entries.iter().enumerate() {
            let name = match entry {
                Value::String(name) if !name.trim().is_empty() => name.clone(),
                _ => {
                    return Err(ManifestError::new(
                        format!("{key}[{index}]"),
                        "expected a nonempty string, a rule's name",
                    ));
                }
            };
            if names.contains(&name) {
                return Err(ManifestError::new(key, format!("names `{name}` twice")));
            }
            names.push(name);
        }
        names.sort();
        Ok(names)
    };
    let before = names("before")?;
    let after = names("after")?;
    if before.is_empty() && after.is_empty() {
        return Err(ManifestError::new(
            "stop",
            "names no rule: give `before` or `after` the rules every run stops at; without \
             [stop] every run ends where its paths end",
        ));
    }
    if let Some(name) = before.iter().find(|name| after.contains(name)) {
        return Err(ManifestError::new(
            "stop",
            format!(
                "names `{name}` in both before and after: a path stops before its step, so it \
                 never stops after it; name it once"
            ),
        ));
    }
    let count = positive(section, "stop", "count", 1)?;
    let when = section.get("when").map(stop_when).transpose()?;
    Ok(StopSection {
        before,
        after,
        count: std::num::NonZeroU64::new(count).expect("positive"),
        when,
    })
}

/// `[stop] when`: a table of `function`, a nonempty string, `cells`, a nonempty array of nonempty
/// strings, and `observer`, a nonempty string when given.
fn stop_when(value: &Value) -> Result<StopWhenSection, ManifestError> {
    const KEY: &str = "stop.when";
    let section = table(value, KEY)?;
    known_keys(section, KEY, &["function", "cells", "observer"])?;
    let function = string(
        section
            .get("function")
            .ok_or_else(|| missing(&join(KEY, "function")))?,
        &join(KEY, "function"),
    )?;
    let key = join(KEY, "cells");
    let cells = match section.get("cells") {
        None => return Err(missing(&key)),
        Some(Value::Array(entries)) if !entries.is_empty() => entries
            .iter()
            .enumerate()
            .map(|(index, entry)| string(entry, &format!("{key}[{index}]")))
            .collect::<Result<Vec<_>, _>>()?,
        Some(Value::Array(_)) => {
            return Err(ManifestError::new(
                key,
                "names no cell: a condition reads the cells its function takes, one per parameter",
            ));
        }
        Some(_) => return Err(ManifestError::new(key, "expected an array of cell names")),
    };
    let observer = optional_string(section, KEY, "observer")?;
    Ok(StopWhenSection {
        function,
        cells,
        observer,
    })
}

/// An array of nonempty strings without repeats at `key` of `section`, empty when absent; `what`
/// says what each string names.
fn names(
    section: &Table,
    prefix: &str,
    name: &str,
    what: &str,
) -> Result<Vec<String>, ManifestError> {
    let key = join(prefix, name);
    let entries = match section.get(name) {
        None => return Ok(Vec::new()),
        Some(Value::Array(entries)) => entries,
        Some(_) => {
            return Err(ManifestError::new(
                key,
                format!("expected an array of {what}"),
            ));
        }
    };
    let mut names = Vec::with_capacity(entries.len());
    for (index, entry) in entries.iter().enumerate() {
        let name = match entry {
            Value::String(name) if !name.trim().is_empty() => name.clone(),
            _ => {
                return Err(ManifestError::new(
                    format!("{key}[{index}]"),
                    format!("expected a nonempty string, one of the {what}"),
                ));
            }
        };
        if names.contains(&name) {
            return Err(ManifestError::new(key, format!("names `{name}` twice")));
        }
        names.push(name);
    }
    Ok(names)
}

/// A key of `[observe]` a front end that evaluates functions of values reads, as JSON: `observer`
/// and `element`, a nonempty string; `views`, a table of nonempty strings; `components`, an array
/// of tables; `when`, a table. Its meaning is the front end's; kink-flow checks only its shape.
fn front_end_key(
    section: &Table,
    prefix: &str,
    name: &str,
) -> Result<Option<serde_json::Value>, ManifestError> {
    let Some(value) = section.get(name) else {
        return Ok(None);
    };
    let key = join(prefix, name);
    let shaped = match name {
        "observer" | "element" => value.as_str().is_some_and(|text| !text.trim().is_empty()),
        "views" => value.as_table().is_some_and(|views| {
            views
                .values()
                .all(|view| view.as_str().is_some_and(|text| !text.trim().is_empty()))
        }),
        "components" => value
            .as_array()
            .is_some_and(|components| components.iter().all(Value::is_table)),
        "when" => value.is_table(),
        _ => unreachable!("only the front end's keys"),
    };
    if !shaped {
        let expected = match name {
            "observer" | "element" => "a nonempty string",
            "views" => "a table of nonempty strings, a function by cell",
            "components" => "an array of tables",
            _ => "a table",
        };
        return Err(ManifestError::new(key, format!("expected {expected}")));
    }
    serde_json::to_value(value)
        .map(Some)
        .map_err(|e| ManifestError::new(key, format!("cannot be read: {e}")))
}

/// The keys of a point class a front end reads ([`front_end_key`]).
const POINT_FRONT_END_KEYS: [&str; 3] = ["views", "components", "when"];

/// `[observe]`: `point` and `log`, arrays of tables, at least one channel in all, each channel's
/// name unique; `observer`, a front end's ([`front_end_key`]).
fn observe(value: &Value) -> Result<ObserveSection, ManifestError> {
    let section = table(value, "observe")?;
    known_keys(section, "observe", &["observer", "point", "log"])?;
    let observer = front_end_key(section, "observe", "observer")?
        .map(|value| value.as_str().unwrap_or_default().to_owned());
    let entries = |name: &str| -> Result<Vec<&Table>, ManifestError> {
        let key = join("observe", name);
        match section.get(name) {
            None => Ok(Vec::new()),
            Some(Value::Array(entries)) => entries
                .iter()
                .enumerate()
                .map(|(index, entry)| table(entry, &format!("{key}[{index}]")))
                .collect(),
            Some(_) => Err(ManifestError::new(
                key,
                format!("expected [[observe.{name}]] tables"),
            )),
        }
    };
    let mut points = Vec::new();
    for (index, entry) in entries("point")?.into_iter().enumerate() {
        points.push(point_class(entry, &format!("observe.point[{index}]"))?);
    }
    let mut logs = Vec::new();
    for (index, entry) in entries("log")?.into_iter().enumerate() {
        logs.push(log_entry(entry, &format!("observe.log[{index}]"))?);
    }
    if points.is_empty() && logs.is_empty() {
        return Err(ManifestError::new(
            "observe",
            "declares no channel: give [[observe.point]] or [[observe.log]] the observations \
             every run is compared by; without [observe] every run is compared by its end only",
        ));
    }
    let mut seen = BTreeSet::new();
    for name in points
        .iter()
        .map(|point| &point.name)
        .chain(logs.iter().map(|log| &log.name))
    {
        if !seen.insert(name) {
            return Err(ManifestError::new(
                "observe",
                format!("names the channel `{name}` twice: each channel's name is its own"),
            ));
        }
    }
    for (index, log) in logs.iter().enumerate() {
        if let Some(class) = log
            .at
            .iter()
            .find(|class| !points.iter().any(|point| &point.name == *class))
        {
            return Err(ManifestError::new(
                format!("observe.log[{index}].at"),
                format!(
                    "names `{class}`, which is no [[observe.point]] of the declaration: a log is \
                     read at the events of the declaration's point classes"
                ),
            ));
        }
    }
    let section = ObserveSection {
        points,
        logs,
        observer,
    };
    section
        .campaign()
        .map_err(|reason| ManifestError::new("observe", reason))?;
    Ok(section)
}

/// One `[[observe.point]]` at `key`: `name`; `before` and `after`, arrays of rule names, at least
/// one in all and none in both; `stutter`, `"collapse"` or `"count"`, required; `cells`, an array
/// of cell names; and the front end's keys ([`POINT_FRONT_END_KEYS`]).
fn point_class(entry: &Table, key: &str) -> Result<PointSection, ManifestError> {
    known_keys(
        entry,
        key,
        &[
            "name",
            "before",
            "after",
            "stutter",
            "cells",
            "views",
            "components",
            "when",
        ],
    )?;
    let name = required_string(entry, key, "name")?;
    let mut before = names(
        entry,
        key,
        "before",
        "rule names (exact K labels in a K corpus)",
    )?;
    let mut after = names(
        entry,
        key,
        "after",
        "rule names (exact K labels in a K corpus)",
    )?;
    before.sort();
    after.sort();
    if before.is_empty() && after.is_empty() {
        return Err(ManifestError::new(
            key,
            "names no rule: give `before` or `after` the rules whose steps are this class's events",
        ));
    }
    if let Some(rule) = before.iter().find(|rule| after.contains(rule)) {
        return Err(ManifestError::new(
            key,
            format!(
                "names `{rule}` in both before and after: name it on the side whose state each \
                 event observes, or declare two classes"
            ),
        ));
    }
    let stutter = match entry.get("stutter") {
        None => {
            return Err(ManifestError::new(
                join(key, "stutter"),
                "missing required key: say whether an element equal to the previous one is an \
                 element (`count`: how many events there were is observed) or is dropped \
                 (`collapse`: only changes are observed); which is meant is a property of the \
                 specification, so it has no default",
            ));
        }
        Some(Value::String(mode)) if mode == "collapse" => kink_campaign::Stutter::Collapse,
        Some(Value::String(mode)) if mode == "count" => kink_campaign::Stutter::Count,
        Some(_) => {
            return Err(ManifestError::new(
                join(key, "stutter"),
                "expected \"collapse\" or \"count\"",
            ));
        }
    };
    let cells = names(
        entry,
        key,
        "cells",
        "cell names (K cell names in a K corpus)",
    )?;
    let mut front_end = BTreeMap::new();
    for name in POINT_FRONT_END_KEYS {
        if let Some(value) = front_end_key(entry, key, name)? {
            front_end.insert(name.to_owned(), value);
        }
    }
    Ok(PointSection {
        name,
        before,
        after,
        stutter,
        cells,
        front_end,
    })
}

/// One `[[observe.log]]` at `key`: `name`; `cell`, a cell name; `at`, an array of point class
/// names, empty when absent; and the front end's `element` ([`front_end_key`]).
fn log_entry(entry: &Table, key: &str) -> Result<LogSection, ManifestError> {
    known_keys(entry, key, &["name", "cell", "at", "element"])?;
    let name = required_string(entry, key, "name")?;
    let cell = required_string(entry, key, "cell")?;
    let at = names(entry, key, "at", "point class names")?;
    let mut front_end = BTreeMap::new();
    if let Some(value) = front_end_key(entry, key, "element")? {
        front_end.insert("element".to_owned(), value);
    }
    Ok(LogSection {
        name,
        cell,
        at,
        front_end,
    })
}

/// `stop_count` of a program entry named `key`: a positive integer, when given.
fn stop_count(entry: &Table, key: &str) -> Result<Option<std::num::NonZeroU64>, ManifestError> {
    entry
        .contains_key("stop_count")
        .then(|| positive(entry, key, "stop_count", 1))
        .transpose()
        .map(|count| count.and_then(std::num::NonZeroU64::new))
}

/// One `[[program]]` entry: a listed program, or the matches of its `files` or `cases` pattern
/// under the case root `cases` in the order of their ids, each with the entry it came from; `scope`
/// is the flow's definition name ([`SpecDecl::expect_scope`]) and whose case documents it reads.
fn program_entry(
    index: usize,
    value: &Value,
    cases: &CaseRoot,
    scope: (&str, case_document::CaseLevel),
) -> Result<Vec<(Program, String)>, ManifestError> {
    let position = format!("program[{index}]");
    let entry = table(value, &position)?;
    match (entry.get("files"), entry.get("cases")) {
        (None, None) => Ok(vec![(program(&position, entry, cases)?, position)]),
        (Some(_), Some(_)) => Err(ManifestError::new(
            position,
            "has both files and cases; give one",
        )),
        (Some(pattern), None) => files_entry(&position, entry, pattern, cases),
        (None, Some(pattern)) => cases_entry(&position, entry, pattern, cases, scope),
    }
}

/// A pattern entry takes no `id`: its programs' ids are the paths it matches.
fn no_id(entry: &Table, position: &str) -> Result<(), ManifestError> {
    if entry.contains_key("id") {
        return Err(ManifestError::new(
            join(position, "id"),
            "a pattern entry's program ids are the paths it matches; remove id",
        ));
    }
    Ok(())
}

/// What a pattern's matches are: program texts (`[[program]] files`), case documents
/// (`[[program]] cases`) or pattern lists (`[[patterns]] files`).
#[derive(Clone, Copy, Eq, PartialEq)]
enum Matches {
    Texts,
    CaseDocuments,
    PatternLists,
    MutationLists,
}

impl Matches {
    /// What the matches are, as an error names them; `None` for program texts, which may be
    /// written in any format.
    const fn toml_documents(self) -> Option<&'static str> {
        match self {
            Self::Texts => None,
            Self::CaseDocuments => Some("case documents"),
            Self::PatternLists => Some("pattern lists"),
            Self::MutationLists => Some("mutation lists"),
        }
    }
}

/// `[mutations]`: its `lists`, globs of mutation lists under the manifest's directory
/// ([`FlowManifest::mutation_lists`]), each matched as a `[[patterns]] files` glob is (a `.toml`
/// last component, one file without a wildcard; a glob that matches nothing is an error), and a
/// file two globs match is an error: a mutation list is named once.
fn mutation_lists(value: &Value, directory: &Path) -> Result<Vec<String>, ManifestError> {
    let section = table(value, "mutations")?;
    known_keys(section, "mutations", &["lists"])?;
    let key = "mutations.lists";
    let Some(Value::Array(globs)) = section.get("lists") else {
        return Err(ManifestError::new(
            key,
            "expected an array of globs of mutation lists, relative to the manifest's directory",
        ));
    };
    // A mutation list is a statement over one definition, so it is beside the flow.
    let tree = CaseRoot::manifest_directory(directory);
    let mut lists = Vec::new();
    for (index, glob) in globs.iter().enumerate() {
        let key = format!("{key}[{index}]");
        for file in pattern_matches(glob, &key, &tree, Matches::MutationLists)? {
            if lists.contains(&file) {
                return Err(ManifestError::new(
                    &key,
                    format!(
                        "matches {file:?}, which an earlier glob also matches; a mutation list is named once"
                    ),
                ));
            }
            lists.push(file);
        }
    }
    if lists.is_empty() {
        return Err(ManifestError::new(
            key,
            "names no glob: give at least one, or leave [mutations] out",
        ));
    }
    Ok(lists)
}

/// The matches of the pattern `value` (the key `key`) under the tree `tree`; none is an error.
fn pattern_matches(
    value: &Value,
    key: &str,
    tree: &CaseRoot,
    kind: Matches,
) -> Result<Vec<String>, ManifestError> {
    let text = string(value, key)?;
    let pattern = CasePattern::parse(&text, &tree.name)
        .map_err(|message| ManifestError::new(key, message))?;
    // One program text is `file`; a `cases` entry is the one way to name a case document, and a
    // `[[patterns]] files` entry the one way to name a pattern list, so either may name exactly
    // one.
    if kind == Matches::Texts && !pattern.has_wildcard() {
        return Err(ManifestError::new(
            key,
            format!(
                "pattern {text:?} has no wildcard: name one program text with `file`, or match \
                 with `*`, `?` or `**`"
            ),
        ));
    }
    let suffix = ".toml";
    if let Some(documents) = kind.toml_documents()
        && !pattern.ends_with(suffix)
    {
        return Err(ManifestError::new(
            key,
            format!(
                "pattern {text:?}: {documents} are TOML, so the pattern's last component must \
                 end in `{suffix}`"
            ),
        ));
    }
    let matches = pattern
        .matches(&tree.directory)
        .map_err(|message| ManifestError::new(key, message))?;
    if matches.is_empty() {
        let empty = match kind {
            Matches::PatternLists => "an empty list of patterns",
            Matches::MutationLists => "an empty list of mutations",
            Matches::Texts | Matches::CaseDocuments => "an empty corpus",
        };
        return Err(ManifestError::new(
            key,
            format!(
                "pattern {text:?} matches no file in {}; a pattern that matches nothing is an \
                 error, not {empty}",
                tree.name
            ),
        ));
    }
    Ok(matches)
}

/// `files = "<pattern>"`: each match is a program text, as `file = "<match>"`, with the entry's
/// `start_sort`, `variables` and `inputs`.
fn files_entry(
    position: &str,
    entry: &Table,
    pattern: &Value,
    cases: &CaseRoot,
) -> Result<Vec<(Program, String)>, ManifestError> {
    no_id(entry, position)?;
    if let Some(key) = ["file", "text"]
        .into_iter()
        .find(|key| entry.contains_key(*key))
    {
        return Err(ManifestError::new(
            join(position, key),
            "the matches of `files` are the program texts; give no file or text beside it",
        ));
    }
    known_keys(
        entry,
        position,
        &[
            "files",
            "exclude",
            "start_sort",
            "variables",
            "inputs",
            "stop_count",
            "expect",
            "scope",
        ],
    )?;
    let key = join(position, "files");
    let mut excludes = Excludes::read(entry, position, cases)?;
    let rejected = rejected(entry, position)?;
    let start_sort = optional_string(entry, position, "start_sort")?;
    let stop_count = stop_count(entry, position)?;
    let program_scope = program_scope(entry, position)?;
    let variables = variables(entry, position)?;
    let inputs = inputs(entry, position)?;
    let mut matches = pattern_matches(pattern, &key, cases, Matches::Texts)?;
    matches.retain(|id| !excludes.drop(id));
    excludes.removed_something(matches.is_empty())?;
    Ok(matches
        .into_iter()
        .map(|id| {
            let program = Program {
                source: Some(ProgramSource::File(id.clone())),
                id,
                start_sort: start_sort.clone(),
                variables: variables.clone(),
                inputs: inputs.clone(),
                auxiliary: Table::new(),
                case: None,
                case_file: None,
                expect: None,
                expect_for: ExpectFor::default(),
                provenance: None,
                rejected,
                stop_count,
                scope: program_scope,
            };
            (program, key.clone())
        })
        .collect())
}

/// `cases = "<pattern>"`: each match is a case document, each of its cases a program (the one
/// case of a document is the program the match names, a named case `<match>#<name>`), observed
/// with the entry's `stop_count` when it has one, and with the expectation its `expect_for` scopes
/// to `scope`'s name, the flow's definition name, read with `scope`'s level's keys.
fn cases_entry(
    position: &str,
    entry: &Table,
    pattern: &Value,
    cases: &CaseRoot,
    (scope, level): (&str, case_document::CaseLevel),
) -> Result<Vec<(Program, String)>, ManifestError> {
    no_id(entry, position)?;
    // The count of stop events is how the corpus observes a program, not part of the case, so
    // it is one key beside the pattern; it applies to every matched case. `exclude` selects among
    // the matches, and `scope` says which commands read them; neither is part of a case either.
    if let Some(key) = entry
        .keys()
        .find(|key| !["cases", "exclude", "stop_count", "scope"].contains(&key.as_str()))
    {
        return Err(ManifestError::new(
            join(position, key),
            "a case document states its whole case, so an entry with `cases` has no other key \
             but `exclude`, `stop_count` and `scope` (share a value between cases through a file \
             the documents include)",
        ));
    }
    let mut excludes = Excludes::read(entry, position, cases)?;
    let stop_count = stop_count(entry, position)?;
    let program_scope = program_scope(entry, position)?;
    let key = join(position, "cases");
    let mut matches = pattern_matches(pattern, &key, cases, Matches::CaseDocuments)?;
    // A document an exclude holds whole is no part of the corpus, so it is not read.
    matches.retain(|document| !excludes.drop(document));
    let root = cases
        .canonical()
        .map_err(|e| ManifestError::new(&key, format!("cannot resolve {}: {e}", cases.name)))?;
    let mut programs = Vec::new();
    for document in matches {
        for case in case_document::case_document(&root, &document, level)? {
            let program = document_program(&document, case, scope, stop_count, program_scope);
            if !excludes.drop(&program.id) {
                programs.push((program, key.clone()));
            }
        }
    }
    excludes.removed_something(programs.is_empty())?;
    Ok(programs)
}

/// The `exclude` patterns of a `files` or `cases` entry: a program the entry would give is
/// dropped where one of them holds it ([`CasePattern::holds`], the rule a projection's `domain`
/// selects by: its id, or the path of the case document it is a case of). Each must remove some
/// program, judged against the entry's matches before any exclude, and the entry must keep one.
struct Excludes {
    /// Each pattern with its key and whether it has dropped a program yet.
    patterns: Vec<(String, CasePattern, bool)>,
    /// `<position>.exclude`.
    key: String,
}

impl Excludes {
    /// `exclude` of the entry at `position`: absent, a pattern, or a nonempty array of patterns
    /// without repeats, each in the `files` grammar under the case root (no wildcard needed, no suffix: it names
    /// programs, and reads no file).
    fn read(entry: &Table, position: &str, cases: &CaseRoot) -> Result<Self, ManifestError> {
        let key = join(position, "exclude");
        let written = match entry.get("exclude") {
            None => Vec::new(),
            Some(Value::String(pattern)) => vec![(key.clone(), pattern.clone())],
            Some(Value::Array(patterns)) => {
                if patterns.is_empty() {
                    return Err(ManifestError::new(
                        key,
                        "names no pattern: leave `exclude` out to exclude none",
                    ));
                }
                patterns
                    .iter()
                    .enumerate()
                    .map(|(index, pattern)| {
                        let at = format!("{key}[{index}]");
                        match pattern {
                            Value::String(pattern) => Ok((at, pattern.clone())),
                            _ => Err(ManifestError::new(at, "expected a string")),
                        }
                    })
                    .collect::<Result<_, _>>()?
            }
            Some(_) => {
                return Err(ManifestError::new(
                    key,
                    "expected a pattern or an array of patterns",
                ));
            }
        };
        if let Some(at) = (1..written.len()).find(|at| {
            written[..*at]
                .iter()
                .any(|(_, text)| *text == written[*at].1)
        }) {
            return Err(ManifestError::new(
                key,
                format!("names `{}` twice", written[at].1),
            ));
        }
        let patterns = written
            .into_iter()
            .map(|(at, text)| {
                let pattern = CasePattern::parse(&text, &cases.name)
                    .map_err(|message| ManifestError::new(&at, message))?;
                Ok((at, pattern, false))
            })
            .collect::<Result<_, ManifestError>>()?;
        Ok(Self { patterns, key })
    }

    /// Whether some pattern matches `path` (a match's id, a document's path, or a case's id),
    /// marking every pattern that does as having removed a program.
    fn drop(&mut self, path: &str) -> bool {
        let mut dropped = false;
        for (_, pattern, removed) in &mut self.patterns {
            if pattern.matches_path(path) {
                *removed = true;
                dropped = true;
            }
        }
        dropped
    }

    /// Every pattern removed some program, and `empty`, whether the entry kept none, is false.
    /// A pattern that matches only cases of a document another pattern drops whole removes
    /// nothing: that document is not read.
    fn removed_something(&self, empty: bool) -> Result<(), ManifestError> {
        if let Some((at, _, _)) = self.patterns.iter().find(|(_, _, removed)| !removed) {
            return Err(ManifestError::new(
                at,
                "holds no program the entry gives (a match's id, a case document's path, or a \
                 named case's id), so it removes nothing; an exclude pattern that removes \
                 nothing is a mistake, as a pattern that matches nothing is",
            ));
        }
        if empty && !self.patterns.is_empty() {
            return Err(ManifestError::new(
                &self.key,
                "removes every program the entry gives: an entry gives at least one program",
            ));
        }
        Ok(())
    }
}

/// `case` as a document of one case states it: `provenance`, `inputs`, `start_sort`, `expect`
/// (an expected end, or the rejection it states) and every definition's `expect_for`, each as
/// written and only where the case gives it. A document of one case is the whole case in every
/// reader, whichever document the case was read from.
fn case_table(case: &case_document::DocumentCase) -> Table {
    let mut table = Table::new();
    if let Some(provenance) = &case.provenance {
        table.insert("provenance".into(), Value::Table(provenance.table()));
    }
    if !case.inputs.is_empty() {
        table.insert("inputs".into(), Value::Table(case.inputs.clone()));
    }
    if !case.auxiliary.is_empty() {
        table.insert("auxiliary".into(), Value::Table(case.auxiliary.clone()));
    }
    if let Some(start_sort) = &case.start_sort {
        table.insert("start_sort".into(), Value::String(start_sort.clone()));
    }
    if let Some(expect) = &case.expect {
        table.insert("expect".into(), Value::Table(expect.clone()));
    }
    if let Some(stage) = case.rejected {
        table.insert(
            "expect".into(),
            Value::Table(Table::from_iter([(
                "rejected".to_owned(),
                Value::String(stage.as_str().to_owned()),
            )])),
        );
    }
    if !case.expect_for.is_empty() {
        table.insert(
            "expect_for".into(),
            Value::Table(
                case.expect_for
                    .iter()
                    .map(|(name, expect)| (name.clone(), Value::Table(expect.clone())))
                    .collect(),
            ),
        );
    }
    table
}

/// The program of `case`, a case of the case document `document` (its path relative to the case
/// root), as the flow of the definition named `scope` reads it: its id is the document's path,
/// with `#` and the case's name for a named case.
fn document_program(
    document: &str,
    mut case: case_document::DocumentCase,
    scope: &str,
    stop_count: Option<std::num::NonZeroU64>,
    program_scope: ProgramScope,
) -> Program {
    let id = match &case.name {
        Some(name) => format!("{document}#{name}"),
        None => document.to_owned(),
    };
    Program {
        id,
        case: Some(document.to_owned()),
        case_file: case.file,
        expect: case.expect,
        expect_for: ExpectFor {
            definitions: case.expect_for.keys().cloned().collect(),
            scoped: case.expect_for.remove_entry(scope),
            gap: None,
        },
        provenance: case.provenance,
        rejected: case.rejected,
        source: None,
        start_sort: case.start_sort,
        variables: Vec::new(),
        inputs: case.inputs,
        auxiliary: case.auxiliary,
        stop_count,
        scope: program_scope,
    }
}

/// A listed program: `id` and its own keys.
fn program(position: &str, entry: &Table, cases: &CaseRoot) -> Result<Program, ManifestError> {
    let id = required_string(entry, position, "id")?;
    let key = program_key(&id);
    known_keys(
        entry,
        &key,
        &[
            "id",
            "file",
            "text",
            "start_sort",
            "variables",
            "inputs",
            "auxiliary",
            "stop_count",
            "expect",
            "scope",
        ],
    )?;
    // Neither `file` nor `text`: a case of a definition without `$PGM`, whose variables are all
    // bound by name; admission refuses it on a definition that declares `$PGM`.
    let source = match (entry.get("file"), entry.get("text")) {
        (Some(file), None) => Some(ProgramSource::File(relative_path_in(
            file,
            &join(&key, "file"),
            &cases.name,
        )?)),
        (None, Some(Value::String(text))) => Some(ProgramSource::Text(text.clone())),
        (None, Some(_)) => {
            return Err(ManifestError::new(join(&key, "text"), "expected a string"));
        }
        (Some(_), Some(_)) => {
            return Err(ManifestError::new(
                key,
                "has both file and text; give at most one",
            ));
        }
        (None, None) => None,
    };
    let start_sort = optional_string(entry, &key, "start_sort")?;
    if source.is_none() && start_sort.is_some() {
        return Err(ManifestError::new(
            join(&key, "start_sort"),
            "start_sort applies to a program text; this program has none",
        ));
    }
    let inputs = inputs(entry, &key)?;
    let auxiliary = auxiliary(entry, &key)?;
    let variables = variables(entry, &key)?;
    let stop_count = stop_count(entry, &key)?;
    let rejected = rejected(entry, &key)?;
    let program_scope = program_scope(entry, &key)?;
    Ok(Program {
        id,
        source,
        start_sort,
        variables,
        inputs,
        auxiliary,
        case: None,
        case_file: None,
        expect: None,
        expect_for: ExpectFor::default(),
        provenance: None,
        rejected,
        stop_count,
        scope: program_scope,
    })
}

/// `scope` on a `[[program]]` entry: omitted or `"all"` -> [`ProgramScope::All`]; `"compare"` ->
/// [`ProgramScope::Compare`].
fn program_scope(entry: &Table, key: &str) -> Result<ProgramScope, ManifestError> {
    match entry.get("scope") {
        None => Ok(ProgramScope::All),
        Some(Value::String(value)) => match value.as_str() {
            "all" => Ok(ProgramScope::All),
            "compare" => Ok(ProgramScope::Compare),
            other => Err(ManifestError::new(
                join(key, "scope"),
                format!("`{other}` is no program scope; give \"all\" or \"compare\""),
            )),
        },
        Some(_) => Err(ManifestError::new(
            join(key, "scope"),
            "expected a string (\"all\" or \"compare\")",
        )),
    }
}

/// `inputs` of `entry` (a program's or a case document's, named `key`): a table of typed inputs
/// by nonempty input name, kept as written.
fn inputs(entry: &Table, key: &str) -> Result<Table, ManifestError> {
    match entry.get("inputs") {
        None => Ok(Table::new()),
        Some(Value::Table(inputs)) => {
            if let Some(name) = inputs.keys().find(|name| name.is_empty()) {
                return Err(ManifestError::new(
                    join(&join(key, "inputs"), name),
                    "empty input name",
                ));
            }
            Ok(inputs.clone())
        }
        Some(_) => Err(ManifestError::new(
            join(key, "inputs"),
            "expected a table of typed inputs by name",
        )),
    }
}

/// `auxiliary` of `entry` (a program's or a case document's, named `key`): a table of
/// external-oracle inputs by nonempty name, kept as written.
fn auxiliary(entry: &Table, key: &str) -> Result<Table, ManifestError> {
    match entry.get("auxiliary") {
        None => Ok(Table::new()),
        Some(Value::Table(auxiliary)) => {
            if let Some(name) = auxiliary.keys().find(|name| name.is_empty()) {
                return Err(ManifestError::new(
                    join(&join(key, "auxiliary"), name),
                    "empty auxiliary input name",
                ));
            }
            Ok(auxiliary.clone())
        }
        Some(_) => Err(ManifestError::new(
            join(key, "auxiliary"),
            "expected a table of auxiliary inputs by name",
        )),
    }
}

/// `variables` of a program entry named `key`: K text by variable name, sorted by name.
fn variables(entry: &Table, key: &str) -> Result<Vec<(String, String)>, ManifestError> {
    match entry.get("variables") {
        None => Ok(Vec::new()),
        Some(Value::Table(variables)) => Ok(variables
            .iter()
            .map(|(name, text)| {
                let variable_key = join(&join(key, "variables"), name);
                if name.is_empty() {
                    return Err(ManifestError::new(variable_key, "empty variable name"));
                }
                match text {
                    Value::String(text) => Ok((name.clone(), text.clone())),
                    _ => Err(ManifestError::new(variable_key, "expected a string")),
                }
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?
            .into_iter()
            .collect()),
        Some(_) => Err(ManifestError::new(
            join(key, "variables"),
            "expected a table of strings",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `[coverage]` section of `text`, decoded.
    fn section(text: &str) -> Result<CoverageSection, ManifestError> {
        let value: Value = toml::from_str(text).expect("the test's TOML decodes");
        coverage(&value["coverage"])
    }

    /// `[coverage] depth = N` is the shorthand for every deep family at `N`: a manifest that
    /// states each family's depth as `N` computes each family at the depth the shorthand gives,
    /// collects at the same depth and lists under the same bound.
    #[test]
    fn the_shorthand_equals_the_per_family_form() {
        let shorthand = section("[coverage]\ndepth = 3\nmax_obligations = 50\n").unwrap();
        let spelled = section(
            "[coverage]\nmax_obligations = 50\n[coverage.rule_windows]\ndepth = 3\n\
             [coverage.syntax_paths]\ndepth = 3\n",
        )
        .unwrap();
        for kind in [DeepKind::RuleWindows, DeepKind::SyntaxPaths] {
            for asked in [None, NonZeroU64::new(2)] {
                assert_eq!(
                    shorthand.depth_of(kind, asked),
                    spelled.depth_of(kind, asked)
                );
            }
            assert_eq!(shorthand.depth_of(kind, None).get(), 3);
            assert_eq!(
                shorthand.max_obligations_of(kind),
                spelled.max_obligations_of(kind)
            );
            assert!(shorthand.family(kind).selects("M", Some("S"), &["l"]));
            assert!(spelled.family(kind).selects("M", Some("S"), &["l"]));
        }
        assert_eq!(
            shorthand.collection_depth(None),
            spelled.collection_depth(None)
        );
    }

    /// A family's own `depth` and `max_obligations` override the shorthand for it alone, and
    /// `--depth` overrides every family's depth; the run collects at the deepest.
    #[test]
    fn a_family_setting_overrides_the_shorthand_and_depth_overrides_both() {
        let coverage = section(
            "[coverage]\ndepth = 2\nmax_obligations = 10\n[coverage.syntax_paths]\ndepth = 4\n\
             max_obligations = 7\nscope = [\"sort:Pattern\", \"module:IMP-*\"]\n",
        )
        .unwrap();
        assert_eq!(coverage.depth_of(DeepKind::RuleWindows, None).get(), 2);
        assert_eq!(coverage.depth_of(DeepKind::SyntaxPaths, None).get(), 4);
        assert_eq!(coverage.max_obligations_of(DeepKind::RuleWindows).get(), 10);
        assert_eq!(coverage.max_obligations_of(DeepKind::SyntaxPaths).get(), 7);
        assert_eq!(coverage.collection_depth(None).get(), 4);
        let asked = NonZeroU64::new(3);
        assert_eq!(coverage.depth_of(DeepKind::SyntaxPaths, asked).get(), 3);
        assert_eq!(coverage.collection_depth(asked).get(), 3);
        let paths = coverage.family(DeepKind::SyntaxPaths);
        assert!(paths.selects("WHILE", Some("Pattern"), &[]));
        assert!(paths.selects("IMP-SYNTAX", Some("Stmt"), &[]));
        assert!(!paths.selects("WHILE", Some("Patterns"), &[]));
        assert!(!paths.selects("WHILE", None, &["Pattern"]));
        let labelled =
            section("[coverage.rule_windows]\ndepth = 2\nscope = [\"label:t407-*\"]\n").unwrap();
        let windows = labelled.family(DeepKind::RuleWindows);
        assert!(windows.selects("M", None, &["M.t407-a", "t407-a"]));
        assert!(!windows.selects("M", None, &["M.t408-a", "t408-a"]));
        assert!(!windows.selects("M", None, &[]));
        // A family may be turned off by its own depth while the shorthand computes the other.
        let off = section("[coverage]\ndepth = 3\n[coverage.rule_windows]\ndepth = 1\n").unwrap();
        assert_eq!(off.depth_of(DeepKind::RuleWindows, None).get(), 1);
        assert_eq!(off.depth_of(DeepKind::SyntaxPaths, None).get(), 3);
        // `equation_windows` takes the shorthand like the others, and is computed at most at
        // depth 2: its own depth above that is refused, the shorthand's and `--depth`'s capped.
        let equations =
            section("[coverage.equation_windows]\ndepth = 2\nscope = [\"label:t407-*\"]\n")
                .unwrap();
        assert_eq!(
            equations.equation_windows.scope[0].text(),
            "label:t407-*".to_owned()
        );
        assert_eq!(off.depth_of(DeepKind::EquationWindows, None).get(), 3);
        assert_eq!(
            off.computed_depth_of(DeepKind::EquationWindows, None).get(),
            2
        );
        assert_eq!(
            CoverageSection::default()
                .computed_depth_of(DeepKind::EquationWindows, None)
                .get(),
            1
        );
        let error = section("[coverage.equation_windows]\ndepth = 3\n").unwrap_err();
        assert_eq!(error.key, "coverage.equation_windows.depth");
        // Equation edges are reported at every depth: the family asks no deeper collection.
        let shallow = section("[coverage.equation_windows]\ndepth = 2\n").unwrap();
        assert_eq!(shallow.collection_depth(None).get(), 1);
    }

    /// Unknown, ill-typed and contradictory keys of a deep family's section are refused, each
    /// naming its key: a key the section does not know, a requirements section (they deepen
    /// through `mcdc` alone), a pattern that is none, a sort for rules, a pattern named twice, and
    /// a scope or bound for a family computed at depth 1.
    #[test]
    fn contradictory_or_unknown_family_keys_are_refused() {
        for (text, key, says) in [
            (
                "[coverage]\ndepth = 2\n[coverage.rule_windows]\nwidth = 2\n",
                "coverage.rule_windows.width",
                "",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.requirements]\ndepth = 2\n",
                "coverage.requirements",
                "mcdc",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.windows]\ndepth = 2\n",
                "coverage.windows",
                "",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.syntax_paths]\nscope = [\"kind:x\"]\n",
                "coverage.syntax_paths.scope",
                "is no pattern",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.syntax_paths]\nscope = [\"sort:\"]\n",
                "coverage.syntax_paths.scope",
                "is no pattern",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.rule_windows]\nscope = [\"sort:K\"]\n",
                "coverage.rule_windows.scope",
                "a rule has no sort",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.rule_windows]\nscope = [\"label:a\", \"label:a\"]\n",
                "coverage.rule_windows.scope",
                "twice",
            ),
            (
                "[coverage.syntax_paths]\nscope = [\"sort:Pattern\"]\n",
                "coverage.syntax_paths.scope",
                "depth 1",
            ),
            (
                "[coverage]\ndepth = 3\n[coverage.rule_windows]\ndepth = 1\nmax_obligations = 9\n",
                "coverage.rule_windows.max_obligations",
                "depth 1",
            ),
            (
                "[coverage]\ndepth = 2\n[coverage.rule_windows]\ndepth = 0\n",
                "coverage.rule_windows.depth",
                "positive",
            ),
        ] {
            let error = section(text).expect_err(text);
            assert_eq!(error.key, key, "{text}: {error}");
            assert!(error.message.contains(says), "{text}: {error}");
        }
    }

    /// A glob matches a whole name, `*` any run (none included), `?` any one character.
    #[test]
    fn a_scope_glob_matches_whole_names() {
        let label = |glob: &str| ScopePattern {
            key: ScopeKey::Label,
            glob: glob.to_owned(),
        };
        for (glob, name, matches) in [
            ("t407-*", "t407-a", true),
            ("t407-*", "t407-", true),
            ("t407-*", "xt407-a", false),
            ("a?c", "abc", true),
            ("a?c", "ac", false),
            ("*", "", true),
            ("*b*", "abc", true),
            ("*b*c", "abcbd", false),
            ("a*b*c", "aXbYbZc", true),
            ("exact", "exact", true),
            ("exact", "exactly", false),
        ] {
            assert_eq!(label(glob).matches(name), matches, "{glob} on {name}");
        }
    }
}
