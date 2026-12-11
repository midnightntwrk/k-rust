//! Shared execution orchestration and the CLI result contract.
//!
//! ```toml algorithm
//! id = "backend.execution.captured_stdout"
//! name = "find captured stdout buffers in backend execution leaves"
//! sites = ["captured_stdout_buffer", "stdout_stream_buffers", "stdout_stream_buffer", "stream_list_items", "stream_buffer"]
//! variable = "d = distinct backend terms, l = candidate stream-list nodes, b = buffered stdout bytes in the expanded term, h = maximum term depth"
//! counters = []
//! no_counter = "the output byte count and allocations are recorded for captured workloads"
//!
//! [[cost]]
//! mode = "one final leaf"
//! bound = "O(d + l + b * h) term visits and buffer copies; only stream-cell paths are externalized"
//! ```

#![deny(clippy::wildcard_enum_match_arm)]

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    error::Error,
    fmt, fs, io,
    path::{Path, PathBuf},
    time::Duration,
};

use k_rust_backend::{
    builtin::BuiltinEffect,
    confluence::{UnjoinedReason, UnresolvedShape},
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    evaluation::{EvaluationMode, with_evaluation},
    externalize::{self, External},
    fresh::RequestNames,
    rewrite::{
        ExecutionBranchMode, ExecutionLeaf, ExecutionMode, ExecutionOptions, ExecutionResult,
        HaltReason, Pattern,
        execute_disjunction_with_solver_and_io_state_and_observer_with_initial_status,
        execute_disjunction_with_solver_and_observer_with_initial_status, execute_with_solver,
    },
    rule::{ClassifiedAxiom, Predicate, RuleOrigin},
    search::{
        IncompleteSearch, PatternMatchError, SearchEnd, SearchOptions, SearchType,
        match_disjunction_with_solver, search_pattern_disjunction_with_solver,
    },
    simplify::{
        BudgetSubject, ConditionIndeterminacy, ContradictedTotal, ContradictingAxiom,
        SimplificationError, SimplificationOptions, simplify_pattern_with_solver,
    },
    smt::SmtSolver,
    stop::StopCause,
    term::{Sort, Term, TermKind, Variable, names::MintedName},
    transition::{DescriptorTranscriptEntry, ExecutionIoState},
};
use num_bigint::BigInt;
use num_traits::ToPrimitive;

use crate::{
    kore::{
        ast::{Pattern as KorePattern, Sort as KoreSort},
        codec as kore_codec,
        node::{PatternNode, PatternSource, compare, materialize},
        printer::Printer as KorePrinter,
    },
    names::BuiltinSort,
};

use super::{
    Backend, BackendError,
    search::{BackendMatchTarget, MatchOutput, pattern_matches_output, search_output},
};

#[derive(Debug)]
pub struct SearchRunOptions {
    pub search_type: SearchType,
    pub pattern: Option<PathBuf>,
    pub bound: Option<usize>,
}

#[derive(Debug)]
pub struct BackendRunOptions {
    pub depth: u64,
    pub max_simplification_iterations: usize,
    pub breadth_limit: Option<usize>,
    pub execute_to_branch: bool,
    pub cut_point_rules: BTreeSet<String>,
    pub terminal_rules: BTreeSet<String>,
    pub strategy: ExecutionMode,
    pub search: Option<SearchRunOptions>,
    pub match_target: Option<BackendMatchTarget>,
    pub function_symbols: BTreeSet<String>,
    pub stop_leaves: Option<PathBuf>,
    pub step_timeout: Option<Duration>,
    pub moving_average_timeout: bool,
    pub capture_stdout: bool,
    pub execution_input: Option<Vec<u8>>,
    /// The initial patterns' literals whose element the definition leaves open, as written
    /// (`k_rust_backend::definition::Admitted::for_execution`): the run marks every leaf with
    /// each, beside the match target's.
    pub request_literals: Vec<std::sync::Arc<str>>,
    /// The readings the initial patterns' own content rests on
    /// (`k_rust_backend::rewrite::ExecutionOptions::start_readings`): krun's admitted start
    /// writes its `<generatedCounter>` content under `start-counter`'s `initializer-value`
    /// ([`crate::kompile::AdmittedStart::content_readings`]). A default-mode run records each on
    /// every path, and a strict run stops at the start unless [`Self::named_readings`] grants
    /// the reading. `kore-exec` takes them as its caller states them (`--start-readings`, the
    /// `readings` its configure step returned); empty for a pattern as written.
    pub start_readings: Vec<k_rust_backend::open_point::ParameterReading>,
    /// How the run or search reads the parameters of KCore's registry (`--strict-readings`
    /// asks for strict; `k_rust_backend::open_point`).
    pub reading_mode: k_rust_backend::open_point::ReadingMode,
    /// The named readings the run, search and `--pattern` match run under, granted readings
    /// (krun's `--reading`; `k_rust_backend::open_point::NamedReadings`): at a point they name
    /// the work takes their reading in either mode, so a strict run steps on past it, and every
    /// path records them whole. Empty for none.
    pub named_readings: k_rust_backend::open_point::NamedReadings,
    /// The answer of the text the run is over ([`TextAnswer::of`] the sentences
    /// `crate::whole_text` reads once per load): "no model" where a sentence is decided false,
    /// and otherwise a refusal at a sentence not decided, which withholds every final unless the
    /// run decides that the text has no model ([`withheld`]); the default where neither is found.
    pub text: TextAnswer,
}

pub struct BackendRunOutput {
    pub pattern: RunPattern,
    pub exit_code: u8,
    pub captured_stdout: Option<Vec<u8>>,
    pub live_transcript: Option<Vec<DescriptorTranscriptEntry>>,
}

/// The result pattern of a run, kept as the backend data it is externalized from, so that
/// printing it reads the shared backend terms instead of a KORE tree that writes out each shared
/// subterm at every use.
#[derive(Debug)]
pub enum RunPattern {
    /// The filtered, ordered, and deduplicated match conditions of a search or match target.
    Matches(MatchOutput),
    /// The final states of an execution.
    States(StatesOutput),
}

impl RunPattern {
    /// Call `consume` with the source of the result pattern.
    pub fn with_source<R>(&self, consume: impl FnOnce(External<'_>) -> R) -> R {
        match self {
            Self::Matches(output) => output.with_source(consume),
            Self::States(output) => output.with_source(consume),
        }
    }

    /// The result pattern as a tree.
    pub fn to_pattern(&self) -> KorePattern {
        self.with_source(|source| materialize(source))
    }
}

/// The final states of an execution: `\bottom` at `output_sort` for none, the constrained
/// pattern for one, and otherwise the `\or` at `final_sort` of the constrained patterns in the
/// structural order of their KORE. States are never deduplicated here.
#[derive(Debug)]
pub struct StatesOutput {
    states: Vec<Pattern>,
    output_sort: KoreSort,
    final_sort: KoreSort,
}

impl StatesOutput {
    pub const fn new(states: Vec<Pattern>, output_sort: KoreSort, final_sort: KoreSort) -> Self {
        Self {
            states,
            output_sort,
            final_sort,
        }
    }

    /// Call `consume` with the source of the result pattern. The states are ordered by
    /// comparing their sources, which reads each pair only up to its first difference.
    pub fn with_source<R>(&self, consume: impl FnOnce(External<'_>) -> R) -> R {
        let printable = self
            .states
            .iter()
            .map(externalize::Printable::pattern)
            .collect::<Vec<_>>();
        let mut states = printable
            .iter()
            .map(|state| External::Constrained(state.source()))
            .collect::<Vec<_>>();
        states.sort_by(|left, right| compare(*left, *right));
        let source = match states.as_slice() {
            [] => External::Bottom(&self.output_sort),
            [state] => *state,
            states => External::Connective {
                and: false,
                shape: externalize::ConjunctionShape::Flat,
                sort: &self.final_sort,
                operands: states,
            },
        };
        consume(source)
    }
}

/// Execute one already-internalized pattern with the facade's cached solver.
pub fn run(
    definition: &BackendDefinition,
    initial: Pattern,
    options: ExecutionOptions,
    solver: &dyn SmtSolver,
) -> ExecutionResult {
    execute_with_solver(definition, initial, options, solver)
}

/// What the author is told when an equation of a symbol declared `total` (or `functional`)
/// reduced an application of it to bottom (`ContradictedTotal`): the symbol by its K label, the
/// equation with
/// its written position, the application, and the undefined term its result reached.
///
/// The attribute is an axiom k-rust trusts, and the equation is another axiom of the same
/// definition; on this application they contradict each other, so the definition is
/// inconsistent there under k-rust's order of console effects (the one order k-rust fixes that is
/// not a value; a record that read an open value is not ground). The message explains a record
/// of the contradiction, which may be a leaf's halt, a decision on a path, or work on no reported
/// path; the run's answer is then "no model" ([`NoModel`]), and krun prints no final state.
pub fn contradicted_total_message(contradicted: &ContradictedTotal) -> String {
    format!(
        "{} on this input: {}; the one value is trusted, so the definition is inconsistent here under k-rust's order of console effects",
        contradicted_attribute(contradicted),
        contradicting_equation(contradicted),
    )
}

/// The opening of a contradicted-`total` message: which fact stating the one value is
/// contradicted ([`one_value_fact`]).
fn contradicted_attribute(contradicted: &ContradictedTotal) -> String {
    format!(
        "{} of {} is contradicted",
        one_value_fact(contradicted),
        k_label(contradicted.symbol())
    )
}

/// The fact of the text a contradicted-`total` message names as stating the application's one
/// value (`k_rust_backend::simplify::OneValueFacts`): the `total` attribute where the symbol
/// carries it beside `function`, else a written one-value sentence, else `functional` under
/// kk:t397's reading `functional-axiom`. Not the `total` attribute of a symbol that carries
/// none, nor of a hooked symbol whose one value a written sentence states: there the hooked
/// symbol's `total` is not read as stating its value, the written sentence is
/// (kk:t836-written-facts-no-denotation's hook form, its control c4110). Where no sentence is
/// written, a hooked symbol's `total` is named (control c35 names kk:t465-total-with-function).
/// That split is this message's reading of the two controls, pending a8's confirmation.
fn one_value_fact(contradicted: &ContradictedTotal) -> &'static str {
    let facts = contradicted.one_value;
    if facts.total_attribute && !(facts.written_sentence && contradicted.symbol_hooked()) {
        "the `total` attribute"
    } else if facts.written_sentence {
        "the written one-value sentence"
    } else if facts.functional_axiom {
        "the `functional` attribute (read as kk:t397-functional-attribute-alone's functional-axiom)"
    } else {
        "the one value claimed"
    }
}

/// The equation or hook that contradicts a `total` attribute, at the application it reduced to
/// bottom. A hook's record names the entry that settles the hook's no value at that application
/// (`k_rust_backend::simplify::ContradictedTotal::hook_entry`), when one does.
fn contradicting_equation(contradicted: &ContradictedTotal) -> String {
    let application =
        KorePrinter::compact().print_pattern(&externalize::term(&contradicted.application));
    match &contradicted.axiom {
        ContradictingAxiom::Equation(attributes) => {
            let undefined = KorePrinter::compact()
                .print_pattern(&externalize::term(&contradicted.undefined_term));
            format!(
                "its equation {equation} reduces {application} to bottom (undefined at {undefined})",
                equation = attributes.diagnostic_name(k_label),
            )
        }
        ContradictingAxiom::Hook(hook) => {
            let entry = contradicted
                .hook_entry()
                .map(|entry| format!(" ({entry})"))
                .unwrap_or_default();
            format!(
                "its hook {hook} states {application} undefined{entry}, against {fact}, so the text has no model",
                fact = one_value_fact(contradicted),
            )
        }
    }
}

/// The process status of a `krun` or `kore-exec` run whose answer is "no model" ([`NoModel`]):
/// distinct from `1`, every other error's status, from `2`, a usage error's, and from `111`,
/// the status of a final configuration whose exit code does not evaluate. A program's own exit
/// code (`getExitCode`) may be any byte, `3` included; what tells a no-model run apart is the
/// status together with an empty standard output and the `error: no model` line.
pub const NO_MODEL_EXIT: u8 = 3;

/// The process status of a `krun` or `kore-exec` run whose answer is "possibly no model"
/// ([`NoModelAnswer::PossiblyNoModel`]): distinct from [`NO_MODEL_EXIT`], since the run did not
/// establish that the definition has no model, and from `1`, `2` and `111` as that one is. As
/// there, what tells such a run apart is the status together with an empty standard output and
/// the `error: possibly no model` line.
pub const POSSIBLY_NO_MODEL_EXIT: u8 = 4;

/// What a run answers for a contradicted claim on its path, in order of precedence: where the
/// claims of a result answer differently, the least answer is the run's ([`NoModel::of`]). The
/// direct answer orders them alike (`direct_answer::claim_reason`): "no model" is `nomodel(..)`,
/// which comes before any `unsupported`.
///
/// A contradicted ceil axiom has no answer of its own: a ground record of one is a sentence of the
/// text decided false of every model (`crate::whole_text::refuted_ceil_axiom`), so the run's
/// answer is the text's "no model" ([`withheld`]), and a non-ground one rests on the path's
/// condition as a `total` record does. The status a "contradicted ceil lemma" answer once had,
/// `5`, is retired: a withheld claim's record answers nothing, an axiom's answers as above, and
/// the other claims a site applies give no record while their deciders are sound
/// ([`claim_answer`]; a8's ruling 1 on MAINFIX-4 and ruling Q-M5, 2026-12-04).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum NoModelAnswer {
    /// A ground `total` or tie record: the definition has no model ([`claim_means_no_model`]).
    /// A ground ceil axiom's record answers it too, as the text's ([`withheld`]).
    NoModel,
    /// A non-ground `total`, tie or ceil axiom record: the definition may have no model on the
    /// path, undecided ([`claim_means_no_model`]).
    PossiblyNoModel,
}

/// What a contradicted claim answers ([`NoModelAnswer`]), or `None` where it answers nothing.
///
/// A `preserves-definedness` attribute is no axiom: it states no meaning of any symbol, and only
/// licenses a step to skip deciding its result's definedness. Where that result is `\bottom`, the
/// rewrite axiom itself gives the instance no successor, and every axiom of the definition can
/// still hold together: the record names a false licence, not a theory without a model, and the
/// run keeps its finals.
pub fn claim_answer(
    claim: &k_rust_backend::path_facts::ContradictedClaim,
) -> Option<NoModelAnswer> {
    // A tie of two equations of one priority group with values that share no element is two
    // written equations no interpretation satisfies together, as a `total` record is
    // (kk:t836-written-facts-no-denotation, kk:t210-eq-several-owise): ground, no model.
    //
    // A ceil axiom (no `simplification`, the record's `axiom` mark) is a sentence of the theory,
    // true in every model, as an equation is (kk:t217-simp-ens [ruling.kore]): an equation or a
    // hook that reduces to `\bottom` an instance it states defined disagrees with it there, so a
    // ground record leaves the text no model, the text's own answer
    // (`crate::whole_text::refuted_ceil_axiom`, which [`withheld`] reads), and a non-ground one
    // rests on the path's condition as a `total` record does
    // (`krun_answers_a_contradicted_ceil_axiom_written_in_kore` in tests/all/cli.rs).
    let axiom = claim.ceil_equation().is_some_and(|ceil| ceil.axiom);
    if claim.total().is_some() || claim.equation_tie().is_some() || axiom {
        Some(if claim.ground {
            NoModelAnswer::NoModel
        } else {
            NoModelAnswer::PossiblyNoModel
        })
    } else if let Some(ceil) = claim.ceil_equation() {
        // A withheld claim (`withheld_claim`) is no sentence and no step applied it: its record
        // is a diagnostic of the text and answers nothing (a8 ruling A, 2026-12-04).
        //
        // Any other record is of a claim a site applies (`ceil_claim_gate`), which gives no
        // record while its decider is sound (a8's ruling 1 on MAINFIX-4):
        // - a claim a row decides (`DecidedBy`): the row states the claim's condition from the
        //   hook's settled entry, so where the claim states the application defined the hook
        //   gives it a value;
        // - k-rust's own power equation (`OpenPointReading`): it states the application defined
        //   where the reading it is read under gives the power a value, so likewise;
        // - a claim at an unhooked head its equations prove (`Validated`): the proof shows the
        //   claim true in every model of those equations under the readings it took.
        // Were one found, the claim rests on its decider and on the readings it took, so its
        // refutation shows no model only under them, never in every model, and is never
        // nothing: "possibly no model", the finals withheld.
        (!ceil.withheld_claim).then_some(NoModelAnswer::PossiblyNoModel)
    } else {
        None
    }
}

/// Whether a contradicted claim establishes that the definition has no model: a ground `total`
/// (or `functional`), tie or ceil axiom record.
///
/// A `total` declaration is an axiom of the definition, as its equations and its hooks' settled
/// meanings are (kk:t190-eq-ens-total): a symbol so declared denotes exactly one element at every
/// defined argument, at every valuation of its variables. Where one of those meanings reduces
/// such an application to `\bottom` at a valuation that exists, two axioms disagree there, and no
/// model holds both, so the definition has no model at all. A ceil axiom, a ceil sentence without
/// `simplification`, is an axiom alike (kk:t217-simp-ens [ruling.kore]); a ceil claim carrying it
/// restricts no model of the equations (kk:t243-ceil-lemma-fn-undecided), and its record never
/// answers "no model" ([`claim_answer`]).
///
/// That needs the valuation to exist. A [`ground`](k_rust_backend::path_facts::ContradictedClaim::ground)
/// record has one: its application is variable-free and the work that found it `\bottom` assumed
/// nothing but `\top` and read no value a model may choose, so it is a refutation at that input
/// (under k-rust's order of console effects) and the answer is "no model". A non-ground record
/// rests on the path's own condition (the state's variables, an assumption, an open value's
/// reading): the contradiction holds at the valuations that meet it, and is established only
/// where that condition is established satisfiable, by a witness or a decided `sat` of an exact
/// translation. The record carries no such fact, and an execution never asks the solver whether
/// its path condition has an instance (`rewrite::step`'s `SuccessorSatisfiability::NotAsked`;
/// a solver's `sat` is a K valuation only when its translation is exact), the missing check
/// [`tickets::PATH_INSTANCE_CHECK`](crate::direct_answer::tickets::PATH_INSTANCE_CHECK) names.
/// So a non-ground record is a possible contradiction, never "no model": where the condition has
/// no instance, every axiom may hold together. The run then answers "possibly no model"
/// ([`NoModelAnswer::PossiblyNoModel`]), with a ticket of its own.
pub fn claim_means_no_model(claim: &k_rust_backend::path_facts::ContradictedClaim) -> bool {
    claim_answer(claim) == Some(NoModelAnswer::NoModel)
}

/// The answer of a run or a search a contradicted claim on whose path answers
/// ([`claim_answer`]); its finals are withheld whatever the answer.
///
/// - "no model" ([`NoModelAnswer::NoModel`]): no model of the definition reaches a final state,
///   so the run has none to report; `krun` exits with [`NO_MODEL_EXIT`] and names
///   [`tickets::NO_MODEL`](crate::direct_answer::tickets::NO_MODEL).
/// - "possibly no model" ([`NoModelAnswer::PossiblyNoModel`]): the definition may have no model
///   on this path, undecided, so a final reported as an answer would rest on a theory that may
///   have no model there and is no more established than the absence; `krun` exits with
///   [`POSSIBLY_NO_MODEL_EXIT`] and names
///   [`tickets::POSSIBLY_NO_MODEL`](crate::direct_answer::tickets::POSSIBLY_NO_MODEL). It is
///   decided only once krust checks whether the path's condition has an instance
///   ([`tickets::PATH_INSTANCE_CHECK`](crate::direct_answer::tickets::PATH_INSTANCE_CHECK)).
///
/// A text one of whose own sentences krust decides false of every model
/// (`crate::whole_text::read_sentences`, or a ceil axiom the run refutes at a ground input,
/// `crate::whole_text::refuted_ceil_axiom`) has no model whatever the run reaches, so its answer
/// is "no model" too, naming each such sentence ([`Self::sentences`]) and the entry that leaves
/// the text no model by it, beside any claim of the run that answers "no model" ([`withheld`]).
#[derive(Debug)]
pub struct NoModel {
    /// The answer: the least of the claims' answers ([`NoModelAnswer`]'s order), and
    /// [`NoModelAnswer::NoModel`] wherever [`Self::sentences`] is not empty.
    pub answer: NoModelAnswer,
    /// The message of each claim that answers [`Self::answer`] ([`contradicted_claim_message`]).
    pub claims: Vec<String>,
    /// Each sentence of the text's own decided false of every model, with its entry
    /// (`crate::whole_text::FalseSentence`'s rendering); empty for an answer of the run's alone.
    pub sentences: Vec<String>,
    /// The theory's no model that rests on readings the run takes
    /// (`crate::direct_answer::theory_no_model`, [`TextAnswer::over_theory`]), answered before
    /// any run; `None` for an answer of the run's or of the text's sentences.
    pub theory: Option<TheoryNoModel>,
    /// The request's own refusal this answer stands over, kept as secondary information
    /// ([`TextAnswer::over_refusal`]); `None` where the request refused nothing.
    pub over: Option<String>,
    /// The readings the text's no model records ([`Self::sentences`]; the readings report,
    /// `super::readings::reported`): kk:t400-ctor-functional's `one-value` where a sentence's no
    /// model records that entry's value count and a default run names no reading of its point
    /// ([`TextAnswer::records_one_value`]); empty elsewhere.
    pub recorded: Vec<k_rust_backend::open_point::ParameterReading>,
}

/// A no model of the theory that rests on readings ([`NoModel::theory`]): the entries it names,
/// the ids of the readings it rests on and the run takes, and its derivation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoryNoModel {
    pub entries: Vec<String>,
    pub readings: Vec<String>,
    pub cause: String,
}

impl NoModel {
    /// The answer of a result whose list of contradicted claims is `claims`, when one of them
    /// answers ([`claim_answer`]) as a claim of the run's path: a ground ceil axiom's record is a
    /// sentence of the text decided false (`crate::whole_text::refuted_ceil_axiom`), which
    /// [`withheld`] answers as the text's, so it is left out here.
    pub fn of(claims: &[k_rust_backend::path_facts::ContradictedClaim]) -> Option<Self> {
        let path_answer = |claim: &k_rust_backend::path_facts::ContradictedClaim| {
            if crate::whole_text::refuted_ceil_axiom(claim).is_some() {
                None
            } else {
                claim_answer(claim)
            }
        };
        let answer = claims.iter().filter_map(path_answer).min()?;
        let claims = claims
            .iter()
            .filter(|claim| path_answer(claim) == Some(answer))
            .map(contradicted_claim_message)
            .collect::<Vec<_>>();
        Some(Self {
            answer,
            claims,
            sentences: Vec::new(),
            theory: None,
            over: None,
            recorded: Vec::new(),
        })
    }

    /// The process status of the answer: [`NO_MODEL_EXIT`] or [`POSSIBLY_NO_MODEL_EXIT`].
    pub fn exit(&self) -> u8 {
        match self.answer {
            NoModelAnswer::NoModel => NO_MODEL_EXIT,
            NoModelAnswer::PossiblyNoModel => POSSIBLY_NO_MODEL_EXIT,
        }
    }
}

impl fmt::Display for NoModel {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.sentences.is_empty() {
            write!(
                formatter,
                "no model: the text states a sentence of its own that is false of every model, so it has no model, and no answer that presumes one is reported ({}): {}",
                crate::direct_answer::tickets::NO_MODEL,
                self.sentences.join("; ")
            )?;
            if !self.claims.is_empty() {
                write!(
                    formatter,
                    "; the run's path contradicts the definition too: {}",
                    self.claims.join("; ")
                )?;
            }
        } else if let Some(theory) = &self.theory {
            write!(
                formatter,
                "no model: the theory has no model under the readings the run takes ({}), so no answer that presumes one is reported ({}): nomodel({}): {}",
                theory.readings.join(", "),
                crate::direct_answer::tickets::NO_MODEL,
                theory.entries.join(", "),
                theory.cause
            )?;
        } else {
            self.claim_answer(formatter)?;
        }
        match &self.over {
            Some(over) => write!(formatter, "; {}", OverRefusal(over)),
            None => Ok(()),
        }
    }
}

/// The request's own refusal an answer of the text's stands over ([`TextAnswer::over_refusal`]),
/// as the line that keeps it after the answer.
struct OverRefusal<'a>(&'a str);

impl fmt::Display for OverRefusal<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "the request's own refusal, which the text's answer stands over: {}",
            self.0
        )
    }
}

impl NoModel {
    /// The answer of the run's claims alone, without the text's sentences.
    fn claim_answer(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.answer {
            NoModelAnswer::NoModel => write!(
                formatter,
                "no model: the definition contradicts itself on the run's path, so no model of it reaches a final state there and none is reported ({}): {}",
                crate::direct_answer::tickets::NO_MODEL,
                self.claims.join("; ")
            ),
            NoModelAnswer::PossiblyNoModel => write!(
                formatter,
                "possibly no model: the definition may contradict itself on the run's path, undecided, since the condition the contradiction rests on is not established satisfiable; no final state is reported ({}): {}",
                crate::direct_answer::tickets::POSSIBLY_NO_MODEL,
                self.claims.join("; ")
            ),
        }
    }
}

impl Error for NoModel {}

/// The process status of a `krun` or `kore-exec` run refused at the whole text
/// ([`UndecidedText`]): distinct from [`NO_MODEL_EXIT`], since the absence of a model is not
/// decided, from [`POSSIBLY_NO_MODEL_EXIT`], whose question is a path's condition and not a
/// sentence of the text, and from `1`, `2` and `111` as those are (status `5`, a retired
/// answer's, [`NoModelAnswer`], is left unused). As there, what tells such a run apart is the
/// status together with an empty standard output and the `error: undecided text` line.
pub const UNDECIDED_TEXT_EXIT: u8 = 6;

/// The refusal of a run whose text states a sentence of its own that could leave it no model
/// and that krust does not decide (`crate::whole_text`, k-rust-a8's rule of 2026-12-02): a
/// theory with no model has no final configuration in any model (kk:t340-hook-eq-values
/// [ruling] (6)), so finals computed beside such a sentence are supported by nothing. The
/// sentence bears on every model, not only on the steps that reach its symbols, so the refusal
/// stands whatever the run applies; only a run that decides the text has no model answers
/// otherwise ([`withheld`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndecidedText {
    /// The sentence the refusal names (`crate::whole_text::refusing_sentence`).
    pub sentence: crate::whole_text::UndecidedSentence,
    /// The request's own refusal this refusal stands over, kept as secondary information
    /// ([`TextAnswer::over_refusal`]); `None` where the request refused nothing.
    pub over: Option<String>,
    /// The open points a strict run stops at instead, where the sentence's no model is a count
    /// resting on their readings and the request names none of them otherwise
    /// ([`TextAnswer::in_mode`]); `None` elsewhere.
    pub strict_stop: Option<Vec<&'static str>>,
    /// Where the strict stop is at constructor-term-value-count over sentences decided false
    /// whose no model records kk:t400-ctor-functional's value count and does not name it
    /// (`crate::whole_text::FalseSentence::value_count_recorded`), their renderings: the text has
    /// no model under each reading of the point, but a strict run takes none
    /// ([`TextAnswer::in_mode`]). Empty elsewhere, where the stop is a count's.
    pub value_count: Vec<String>,
}

/// A reading a no-junk bound's count may go through: its open point, its reading, and whether a
/// form's readings hold it.
type ValueCountReading = (
    &'static str,
    &'static str,
    fn(crate::whole_text::ValueCountReadings) -> bool,
);

/// The readings the count of a form whose no model rests on value counts may go through
/// (`crate::whole_text::UndecidedForm::value_count_readings`), in the order a strict run's
/// open set names their points: kk:t397-functional-attribute-alone's `functional-axiom`, then
/// kk:t400-ctor-functional's `one-value`; each with whether the form's readings hold it.
const VALUE_COUNT_READINGS: [ValueCountReading; 2] = [
    (
        "functional-attribute-meaning",
        "functional-axiom",
        |readings| readings.functional_axiom,
    ),
    ("constructor-term-value-count", "one-value", |readings| {
        readings.one_value
    }),
];

/// kk:t493-injective-attribute-alone's `unique-output`, which states a generator's at-most part
/// too where it declares `injective{}()` (NJONE-4, KCore): named after
/// [`VALUE_COUNT_READINGS`]' points in a strict run's open set, and never the ground of a default
/// run's refusal (its default reading states no value count).
const STRICT_ONLY_READING: ValueCountReading =
    ("injective-attribute-meaning", "unique-output", |readings| {
        readings.unique_output
    });

impl UndecidedText {
    /// The refusal for a text whose sentences not decided are `found`
    /// (`crate::whole_text::TextSentences::undecided`), or `None` where no form of them refuses
    /// (`crate::whole_text::UndecidedForm::refuses`, `crate::whole_text::refusing_sentence`).
    pub fn of(found: &[crate::whole_text::UndecidedSentence]) -> Option<Self> {
        crate::whole_text::refusing_sentence(found).map(|sentence| Self {
            sentence: sentence.clone(),
            over: None,
            strict_stop: None,
            value_count: Vec::new(),
        })
    }

    /// The ticket the refusal names (`crate::whole_text::UndecidedForm::ticket`).
    pub const fn ticket(&self) -> &'static str {
        self.sentence.form.ticket()
    }

    /// The status a run refused so ends with: a strict stop's `1`, as at every open-point halt,
    /// and otherwise [`UNDECIDED_TEXT_EXIT`].
    pub const fn exit(&self) -> u8 {
        if self.strict_stop.is_some() {
            1
        } else {
            UNDECIDED_TEXT_EXIT
        }
    }
}

impl fmt::Display for UndecidedText {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.value_count.is_empty() {
            write!(
                formatter,
                "in-process backend halted before the run's finals: the text has no model by a \
                 sentence of its own whose no model uses an element only kk:t400-ctor-functional's \
                 reader's test gives, an entry recorded and not named, whose point \
                 constructor-term-value-count a strict run does not take (open-point halt \
                 open(constructor-term-value-count)): {}",
                self.value_count.join("; ")
            )?;
            return match &self.over {
                Some(over) => write!(formatter, "; {}", OverRefusal(over)),
                None => Ok(()),
            };
        }
        if let Some(points) = &self.strict_stop
            && self.sentence.form == crate::whole_text::UndecidedForm::NoJunkUnfree
        {
            write!(
                formatter,
                "in-process backend halted before the run's finals: which elements the sort keeps \
                 rests on the no confusion the readings of {} state at its generators that are \
                 not free, which a strict run does not take (open-point halt open({})): ",
                points.join(" and "),
                points.join(", ")
            )?;
        } else if let Some(points) = &self.strict_stop
            && self.sentence.form == crate::whole_text::UndecidedForm::EquationNonLeftLinearHookless
        {
            write!(
                formatter,
                "in-process backend halted before the run's finals: whether the two equations \
                 both apply rests on whether two domain values of a hookless sort are apart, \
                 which the readings of {} state and a strict run does not take (open-point halt \
                 open({})): ",
                points.join(" and "),
                points.join(", ")
            )?;
        } else if let Some(points) = &self.strict_stop
            && self.sentence.form == crate::whole_text::UndecidedForm::NoJunkCoverageByConstructors
        {
            write!(
                formatter,
                "in-process backend halted before the run's finals: that the sort's elements are \
                 its constructors' rests on the no junk the reading constructors-unless-equated \
                 of {} states, which a strict run does not take (open-point halt open({})): ",
                points.join(" and "),
                points.join(", ")
            )?;
        } else if let Some(points) = &self.strict_stop {
            write!(
                formatter,
                "in-process backend halted before the run's finals: whether the text has a model \
                 is a count resting on the at-most parts the readings of {} state, which a strict \
                 run does not take (open-point halt open({})): ",
                points.join(" and "),
                points.join(", ")
            )?;
        }
        write!(
            formatter,
            "undecided text: the text states a sentence of its own that could leave it no model and that krust does not decide, so no final state is established and none is reported ({}): {}",
            self.ticket(),
            self.sentence
        )?;
        match &self.over {
            Some(over) => write!(formatter, "; {}", OverRefusal(over)),
            None => Ok(()),
        }
    }
}

impl Error for UndecidedText {}

/// The refusal of a request whose answer presumes a model, over a text with a collection sort
/// declared with no `unit{}()` key and no one symbol hooked with its unit hook
/// (`crate::whole_text::UnitKeyAbsent`): the text is valid and loads, and krust answers no final
/// over it, naming [`crate::direct_answer::tickets::COLLECTION_UNIT`] (k-rust-a8's rulings A(i)
/// and CLIREDS-9, 2026-12-04).
/// It is krust's unsupported case, so `krun` exits `1`, as at its other unsupported texts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitKeyUnsupported {
    /// The first such sort, in the sorts' order.
    pub found: crate::whole_text::UnitKeyAbsent,
    /// The request's own refusal this refusal stands over, kept as secondary information
    /// ([`TextAnswer::over_refusal`]); `None` where the request refused nothing.
    pub over: Option<String>,
}

impl UnitKeyUnsupported {
    /// The ticket the refusal names.
    pub const fn ticket(&self) -> &'static str {
        crate::direct_answer::tickets::COLLECTION_UNIT
    }
}

impl fmt::Display for UnitKeyUnsupported {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "unsupported: {}; krust does not run a collection sort with no unit, so no final state is established and none is reported ({})",
            self.found,
            self.ticket()
        )?;
        match &self.over {
            Some(over) => write!(formatter, "; {}", OverRefusal(over)),
            None => Ok(()),
        }
    }
}

impl Error for UnitKeyUnsupported {}

/// What the whole text answers of a request whose answer presumes a model (a final state, a
/// countermodel, a model of a predicate): read once per definition from the sentences
/// `crate::whole_text::read_sentences` finds. A sentence decided false of every model leaves the
/// text no model under every reading, so such an answer is "no model" ([`NoModel`]); a sentence
/// not decided whose form refuses may deny every model, so such an answer is refused
/// ([`UndecidedText`]). An answer that holds in every model (a valid implication, a proved claim,
/// a simplification) holds vacuously where there is none: the undecided refusal answers nothing
/// of it, and a route that reads the theory's answer answers a sentence decided false "no model"
/// over it too, for the information ([`Self::decided_no_model`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TextAnswer {
    /// The sentences of the text's own decided false of every model.
    pub no_model: Vec<crate::whole_text::FalseSentence>,
    /// The refusal at the first sentence not decided whose form refuses.
    pub undecided: Option<UndecidedText>,
    /// The refusal at the first collection sort declared with no `unit{}()` key, which stands
    /// after the two above.
    pub unit_key: Option<UnitKeyUnsupported>,
    /// A no-junk bound whose only ground at some generator is kk:t493's `unique-output`
    /// (`crate::whole_text::strict_open_sentence`): no refusal by default, opened by
    /// [`Self::in_mode`] in a strict run naming no reading of its point, or in a run naming
    /// `unique-output`.
    pub strict_open: Option<UndecidedText>,
    /// Whether the no model of [`Self::no_model`] records kk:t400-ctor-functional's decided
    /// default `one-value` ([`NoModel::recorded`]): some sentence's no model uses an element
    /// only that entry's reader's test gives, and the run, in default mode, names no reading of
    /// its point (`crate::whole_text::FalseSentence::value_count_recorded`, [`Self::in_mode`]).
    pub records_one_value: bool,
    /// A no-junk sentence at a sort its generators do not confine finitely, some of them not
    /// free (`crate::whole_text::constructor_open_sentence`, NJONE-7): no refusal by default,
    /// opened by [`Self::in_mode`] at kk:t396's `constructor-attribute-meaning` in a strict run
    /// naming no reading of it.
    pub constructor_open: Option<UndecidedText>,
    /// A non-left-linear equation separated from its siblings only by two domain values of a
    /// hookless sort (`crate::whole_text::hookless_open_sentence`, KLOPREF-3): no refusal by
    /// default, which records kk:t440's `distinct-elements`; opened by [`Self::in_mode`] at
    /// `hookless-token-literal` in a strict run naming no reading of it, and refused in a run
    /// naming a reading that does not hold the point's sentence (a).
    pub hookless_open: Option<UndecidedText>,
    /// The no-junk bounds that bear on a symbol only where the run meets one of its applications
    /// (`crate::whole_text::RunMet`, KCore's demand route, NJONE-9 (2)), each with the symbol:
    /// [`Self::met_by`] refuses with one once the run is done, where a state it reached holds
    /// the symbol and it refuses in the run's mode (the bool: its form refuses, or, a bound
    /// resting on t493's unique-output alone, [`Self::in_mode`] opens it as [`Self::strict_open`]).
    pub run_met: Vec<(String, UndecidedText, bool)>,
    /// The no-junk coverages that bear on a symbol the run may compute only where the run meets
    /// an application of it at a covered position (`crate::whole_text::CoverageWatch`,
    /// NJCOV-2 (1)), each with the strict stop a refusal by it takes and whether it records
    /// t396's default reading ([`Self::in_mode`]): [`met_in`] refuses with one once the run is
    /// done.
    pub coverage_met: Vec<CoverageMet>,
    /// The readings this answer took where no request named one ([`Self::in_mode`]: t396's
    /// constructors-unless-equated in a default run), each once, in the order taken; empty as
    /// read ([`Self::of`]). A route that reports the readings its answer rests on lists these
    /// beside its own (the RPC server's `readings`, the napi binding's `textAnswer`); a command
    /// also records them for its report (`super::readings`).
    pub readings: Vec<k_rust_backend::open_point::ParameterReading>,
}

/// A no-junk coverage the run may meet ([`TextAnswer::coverage_met`]): the watch, the strict
/// stop its refusal takes, and whether it records kk:t396-ctor-attribute-alone's
/// constructors-unless-equated where it refuses.
pub type CoverageMet = (
    crate::whole_text::CoverageWatch,
    Option<Vec<&'static str>>,
    bool,
);

/// The strict stop of the refusal `undecided` for a run in `mode` under the named readings
/// `named` ([`TextAnswer::in_mode`]): where its sentence is a no-junk bound whose count rests on
/// readings and a strict run names none of them at another reading, it stops at the points of
/// those it does not name, t396's beside them where `constructor_opened`.
fn value_count_stop(
    undecided: &mut UndecidedText,
    mode: k_rust_backend::open_point::ReadingMode,
    named: &k_rust_backend::open_point::NamedReadings,
    constructor_opened: bool,
) {
    let crate::whole_text::UndecidedForm::NoJunkBound(readings) = undecided.sentence.form else {
        return;
    };
    let rested_on = || {
        VALUE_COUNT_READINGS
            .iter()
            .filter(move |(_, _, holds)| holds(readings))
    };
    if mode != k_rust_backend::open_point::ReadingMode::Strict
        || rested_on().any(|(parameter, reading, _)| {
            named
                .reading_of(parameter)
                .is_some_and(|asked| asked != *reading)
        })
    {
        return;
    }
    let constructor_point = crate::direct_answer::CONSTRUCTORS_UNLESS_EQUATED.parameter;
    let unnamed: Vec<&'static str> = rested_on()
        .chain(std::iter::once(&STRICT_ONLY_READING).filter(|(_, _, holds)| holds(readings)))
        .filter(|(parameter, _, _)| named.reading_of(parameter).is_none())
        .map(|(parameter, _, _)| *parameter)
        // t396's point joins a stop that rests on readings; a bound resting on none refuses in
        // both modes, as the direct record keeps it.
        .chain((constructor_opened && !readings.is_empty()).then_some(constructor_point))
        .collect();
    if !unnamed.is_empty() {
        undecided.strict_stop = Some(unnamed);
    }
}

/// kk:t400-ctor-functional's open point, whose reading a no model that records that entry's
/// value count records (`crate::whole_text::FalseSentence::value_count_recorded`).
const VALUE_COUNT_POINT: &str = "constructor-term-value-count";

/// kk:t400-ctor-functional's decided default at [`VALUE_COUNT_POINT`], the reading such a no
/// model records in a default run naming none of the point.
const ONE_VALUE: k_rust_backend::open_point::ParameterReading =
    k_rust_backend::open_point::ParameterReading::at(
        k_rust_backend::open_point::OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
        "one-value",
    );

impl TextAnswer {
    /// The text's answer by its sentences `sentences`.
    pub fn of(sentences: crate::whole_text::TextSentences) -> Self {
        Self {
            constructor_open: crate::whole_text::constructor_open_sentence(&sentences.undecided)
                .map(|sentence| UndecidedText {
                    sentence: sentence.clone(),
                    over: None,
                    strict_stop: None,
                    value_count: Vec::new(),
                }),
            hookless_open: crate::whole_text::hookless_open_sentence(&sentences.undecided).map(
                |sentence| UndecidedText {
                    sentence: sentence.clone(),
                    over: None,
                    strict_stop: None,
                    value_count: Vec::new(),
                },
            ),
            strict_open: crate::whole_text::strict_open_sentence(&sentences.undecided).map(
                |sentence| UndecidedText {
                    sentence: sentence.clone(),
                    over: None,
                    strict_stop: None,
                    value_count: Vec::new(),
                },
            ),
            undecided: UndecidedText::of(&sentences.undecided),
            // Beside a sentence decided false that records nothing, one that records t400's
            // value count ranks below and adds nothing (KCore R3), as the direct record reads
            // them (`direct_answer::whole_text_record`); alone, it records `one-value` by
            // default ([`Self::in_mode`]).
            records_one_value: !sentences.decided_false.is_empty()
                && sentences.without_value_count().is_empty(),
            no_model: if sentences.without_value_count().is_empty() {
                sentences.decided_false
            } else {
                sentences.without_value_count()
            },
            run_met: sentences
                .run_met
                .into_iter()
                .map(|met| {
                    let refuses = met.found.form.refuses();
                    (
                        met.symbol,
                        UndecidedText {
                            sentence: met.found,
                            over: None,
                            strict_stop: None,
                            value_count: Vec::new(),
                        },
                        refuses,
                    )
                })
                .collect(),
            coverage_met: sentences
                .coverage_met
                .into_iter()
                .map(|watch| (watch, None, false))
                .collect(),
            unit_key: sentences
                .unit_key_absent
                .into_iter()
                .next()
                .map(|found| UnitKeyUnsupported { found, over: None }),
            readings: Vec::new(),
        }
    }

    /// This answer for a run in `mode` under the named readings `named`: where the refusal's
    /// sentence is a no-junk sentence that confines its sort finitely
    /// (`crate::whole_text::UndecidedForm::NoJunkBound`) and whose bound rests on readings, a
    /// count through the at-most parts of kk:t400-ctor-functional's `one-value` and, where a
    /// generator declares `functional{}()`, kk:t397-functional-attribute-alone's
    /// `functional-axiom` (k-rust-a8's NJONE ruling; KCore Q-N2), a strict run that names none of
    /// them at another reading stops at the points of those it does not name
    /// ([`UndecidedText::strict_stop`]), as the direct record spells it
    /// (`direct_answer::unlisted_injection_refusal`); a default run, one naming another reading
    /// of one, or one whose bound rests on no reading keeps the refusal. Every other answer is as
    /// read.
    #[must_use]
    pub fn in_mode(
        mut self,
        mode: k_rust_backend::open_point::ReadingMode,
        named: &k_rust_backend::open_point::NamedReadings,
    ) -> Self {
        // A sentence decided false whose no model uses an element only kk:t400-ctor-functional's
        // reader's test gives records that entry and does not name it (t836's naming line,
        // 2026-12-05; a8's OVLTOP-4d ruling 2), as the direct record does
        // (`direct_answer::whole_text_record`): a run naming a reading of the point takes it, a
        // default run takes the decided default `one-value`, recorded, and a strict run naming
        // none stops open at the point, or, where a sentence not decided refuses resting on no
        // reading, refuses there first (a8's OVLTOP-4d ruling 2 (c)): the strict run takes no
        // reading under which the no model would stand over it. Only where every sentence decided
        // false records it ([`Self::of`]: beside one that records nothing it ranks below).
        if self.records_one_value && named.reading_of(VALUE_COUNT_POINT).is_some() {
            self.records_one_value = false;
        }
        if self.records_one_value && mode == k_rust_backend::open_point::ReadingMode::Strict {
            self.records_one_value = false;
            let recorded = std::mem::take(&mut self.no_model);
            if self
                .undecided
                .as_ref()
                .is_some_and(|undecided| undecided.sentence.form.value_count_readings().is_none())
            {
                return self;
            }
            self.undecided = Some(UndecidedText {
                sentence: crate::whole_text::UndecidedSentence {
                    form: recorded[0].form,
                    sentence: recorded[0].sentence.clone(),
                },
                over: None,
                strict_stop: Some(vec![VALUE_COUNT_POINT]),
                value_count: recorded.iter().map(ToString::to_string).collect(),
            });
            return self;
        }
        // A bound resting on t493's unique-output alone at some generator refuses only where the
        // run takes that reading or, strict, names none of the point (KCore Q2).
        if self.undecided.is_none()
            && let Some(open) = self.strict_open.take()
        {
            let asked = named.reading_of(STRICT_ONLY_READING.0);
            if asked == Some(STRICT_ONLY_READING.1)
                || (asked.is_none() && mode == k_rust_backend::open_point::ReadingMode::Strict)
            {
                self.undecided = Some(open);
            }
        }
        // A no-junk sentence at a sort not confined finitely, some generator not free (NJONE-7,
        // KCore's t396 bullet): a strict run naming no reading of t396's point stops open there,
        // beside any other strict stop; every other run answers.
        let constructor_point = crate::direct_answer::CONSTRUCTORS_UNLESS_EQUATED.parameter;
        let constructor_found = self.constructor_open.is_some();
        let constructor_open = self.constructor_open.take().filter(|_| {
            mode == k_rust_backend::open_point::ReadingMode::Strict
                && named.reading_of(constructor_point).is_none()
        });
        let constructor_opened = constructor_open.is_some();
        // A bound the run may meet refuses and stops as one found before the run does.
        let unique_asked = named.reading_of(STRICT_ONLY_READING.0);
        for (_, met, refuses) in &mut self.run_met {
            if let crate::whole_text::UndecidedForm::NoJunkBound(readings) = met.sentence.form
                && readings.unique_output_only
            {
                *refuses = unique_asked == Some(STRICT_ONLY_READING.1)
                    || (unique_asked.is_none()
                        && mode == k_rust_backend::open_point::ReadingMode::Strict);
            }
            value_count_stop(met, mode, named, constructor_opened);
        }
        // A coverage whose no junk is t396's default reading's (NJCOV-2 (2)): a strict run naming
        // no reading of the point stops open there; a default run refuses recording the reading;
        // a run naming a reading refuses as named.
        let by_constructors = |form| {
            (form == crate::whole_text::UndecidedForm::NoJunkCoverageByConstructors
                && named.reading_of(constructor_point).is_none())
            .then_some(mode == k_rust_backend::open_point::ReadingMode::Strict)
        };
        // Taken only where the sentence a watch finds is t396's default reading's, mid-run and
        // at an end alike (`coverage_resting`, lane STRICTREST): a watch of the terms finds
        // sentences of several forms (NJCOV-2e), and one resting on written sentences alone
        // takes no stop and records nothing. An overload watch
        // (lane OVLCOV) finds no no-junk sentence: its form refuses in both modes recording
        // nothing, so it takes neither, at an end or mid-run ([`TextAnswer::watching`]).
        for (watch, stop, records) in &mut self.coverage_met {
            if watch.overload.is_some() {
                continue;
            }
            match by_constructors(crate::whole_text::UndecidedForm::NoJunkCoverageByConstructors) {
                Some(true) => *stop = Some(vec![constructor_point]),
                Some(false) => *records = true,
                None => {}
            }
        }
        if let Some(undecided) = &mut self.undecided {
            match by_constructors(undecided.sentence.form) {
                Some(true) => undecided.strict_stop = Some(vec![constructor_point]),
                Some(false) => {
                    let reading = crate::direct_answer::CONSTRUCTORS_UNLESS_EQUATED;
                    super::readings::take(reading);
                    if !self.readings.contains(&reading) {
                        self.readings.push(reading);
                    }
                }
                None => {}
            }
        }
        // A default run naming no reading of the point answers under the registry's
        // constructors-unless-equated and records it, as the direct record does (k-rust-a8,
        // NJONE-8 (b)); a run naming a reading answers under it, recorded as granted.
        if constructor_found
            && !constructor_opened
            && self.undecided.is_none()
            && named.reading_of(constructor_point).is_none()
        {
            let reading = crate::direct_answer::CONSTRUCTORS_UNLESS_EQUATED;
            super::readings::take(reading);
            if !self.readings.contains(&reading) {
                self.readings.push(reading);
            }
        }
        if self.undecided.is_none()
            && let Some(open) = constructor_open
        {
            self.undecided = Some(UndecidedText {
                strict_stop: Some(vec![constructor_point]),
                ..open
            });
            return self;
        }
        // A non-left-linear equation apart from its siblings only under kk:t440's sentence (a)
        // (KLOPREF-3), as the direct record reads it (`direct_answer::whole_text_record`): a
        // strict run naming no reading of hookless-token-literal stops open there, a run naming
        // a reading without (a) refuses, a default run naming none takes and records
        // distinct-elements, and a run naming distinct-texts or distinct-elements answers.
        if let Some(open) = self.hookless_open.take()
            && self.undecided.is_none()
        {
            let separating = crate::direct_answer::HOOKLESS_DISTINCT_ELEMENTS;
            match named.reading_of(separating.parameter) {
                None if mode == k_rust_backend::open_point::ReadingMode::Strict => {
                    self.undecided = Some(UndecidedText {
                        strict_stop: Some(vec![separating.parameter]),
                        ..open
                    });
                    return self;
                }
                None => {
                    super::readings::take(separating);
                    if !self.readings.contains(&separating) {
                        self.readings.push(separating);
                    }
                }
                Some(reading) if crate::whole_text::hookless_reading_separates(reading) => {}
                Some(_) => {
                    self.undecided = Some(open);
                    return self;
                }
            }
        }
        if let Some(undecided) = &mut self.undecided {
            value_count_stop(undecided, mode, named, constructor_opened);
        }
        self
    }

    /// Configure ONLY the run-time watches (`run_met` and `coverage_met`) for `Backend::run_watch`
    /// in `mode` under `named`, without mutating thread-local reading state (`super::readings::take`)
    /// for pre-run text refusals (`undecided`, `constructor_found`, `hookless_open`), which belong
    /// to the host's pre-run `text_sentences` check rather than the per-request watch.
    #[must_use]
    pub fn for_run_watch(
        sentences: crate::whole_text::TextSentences,
        mode: k_rust_backend::open_point::ReadingMode,
        named: &k_rust_backend::open_point::NamedReadings,
    ) -> Self {
        let mut answer = Self::of(sentences);
        answer.undecided = None;
        let constructor_point = crate::direct_answer::CONSTRUCTORS_UNLESS_EQUATED.parameter;
        let constructor_opened = answer.constructor_open.take().is_some()
            && mode == k_rust_backend::open_point::ReadingMode::Strict
            && named.reading_of(constructor_point).is_none();
        let unique_asked = named.reading_of(STRICT_ONLY_READING.0);
        for (_, met, refuses) in &mut answer.run_met {
            if let crate::whole_text::UndecidedForm::NoJunkBound(readings) = met.sentence.form
                && readings.unique_output_only
            {
                *refuses = unique_asked == Some(STRICT_ONLY_READING.1)
                    || (unique_asked.is_none()
                        && mode == k_rust_backend::open_point::ReadingMode::Strict);
            }
            value_count_stop(met, mode, named, constructor_opened);
        }
        let by_constructors = named.reading_of(constructor_point).is_none();
        for (watch, stop, records) in &mut answer.coverage_met {
            if watch.overload.is_some() || !by_constructors {
                continue;
            }
            if mode == k_rust_backend::open_point::ReadingMode::Strict {
                *stop = Some(vec![constructor_point]);
            } else {
                *records = true;
            }
        }
        answer
    }

    /// This answer once the run is done, where the states it reached apply the symbols `met`
    /// holds of: where nothing refuses yet, the first bound that bears on such a symbol only
    /// where the run meets it ([`Self::run_met`]) refuses, as one found before the run would.
    #[must_use]
    pub fn met_by(mut self, met: impl Fn(&str) -> bool) -> Self {
        if self.undecided.is_none()
            && let Some((_, found, _)) = self
                .run_met
                .iter()
                .find(|(symbol, _, refuses)| *refuses && met(symbol))
        {
            self.undecided = Some(found.clone());
        }
        self
    }

    /// The text's answer of a request whose answer presumes a model, before anything the request
    /// itself found: "no model" where a sentence is decided false, then the refusal, and `Ok`
    /// where the text answers nothing.
    ///
    /// # Errors
    ///
    /// The [`NoModel`] or the [`UndecidedText`] that withholds such an answer.
    pub fn presuming_a_model(&self) -> Result<(), Box<dyn Error + Send + Sync>> {
        if let Some(no_model) = self.no_model_with(Vec::new(), &[]) {
            return Err(no_model.into());
        }
        match (&self.undecided, &self.unit_key) {
            (Some(undecided), _) => Err(undecided.clone().into()),
            (None, Some(unit_key)) => Err(unit_key.clone().into()),
            (None, None) => Ok(()),
        }
    }

    /// The answer of a request whose answer presumes a model and which the request itself
    /// refuses with `refusal` before reading any answer of its own (a granted reading the
    /// definition's load contradicts, for one): the text's answer where it gives one, since a
    /// sentence decided false leaves the text no model under every reading and a sentence not
    /// decided whose form refuses refuses whatever the request asks, keeping `refusal` as
    /// secondary information; otherwise `refusal` itself. Every case is an error.
    pub fn over_refusal(&self, refusal: String) -> Box<dyn Error + Send + Sync> {
        if let Some(mut no_model) = self.no_model_with(Vec::new(), &[]) {
            no_model.over = Some(refusal);
            return no_model.into();
        }
        match (&self.undecided, &self.unit_key) {
            (Some(undecided), _) => UndecidedText {
                over: Some(refusal),
                ..undecided.clone()
            }
            .into(),
            (None, Some(unit_key)) => UnitKeyUnsupported {
                over: Some(refusal),
                ..unit_key.clone()
            }
            .into(),
            (None, None) => refusal.into(),
        }
    }

    /// "No model" where a sentence of the text's own is decided false of every model, whatever
    /// the request would answer: the text has no model under every reading and in either mode
    /// ([`Self::in_mode`] leaves these sentences as read), so a request whose answer holds
    /// vacuously where there is none (a valid implication, an `Unsat` predicate, a proof)
    /// answers "no model" too, as one that presumes a model does (k-rust-a8's THEORYROUTES-2
    /// ruling 1, 2026-12-05). The no model is the information; the vacuous answer is not wrong.
    ///
    /// # Errors
    ///
    /// The [`NoModel`] of those sentences.
    pub fn decided_no_model(&self) -> Result<(), Box<dyn Error + Send + Sync>> {
        match self.no_model_with(Vec::new(), &[]) {
            Some(no_model) => Err(no_model.into()),
            None => Ok(()),
        }
    }

    /// "No model" by the text's sentences decided false, those the load read and those a run
    /// refuted (`refuted`, `crate::whole_text::refuted_ceil_axiom`), with the run's claims
    /// answering "no model" (`claims`); `None` where no sentence is decided false.
    fn no_model_with(
        &self,
        claims: Vec<String>,
        refuted: &[crate::whole_text::FalseSentence],
    ) -> Option<NoModel> {
        let sentences: Vec<String> = self
            .no_model
            .iter()
            .chain(refuted)
            .map(ToString::to_string)
            .collect();
        let records_one_value = self.records_one_value
            && self
                .no_model
                .iter()
                .any(crate::whole_text::FalseSentence::value_count_recorded);
        (!sentences.is_empty()).then(|| NoModel {
            answer: NoModelAnswer::NoModel,
            claims,
            sentences,
            theory: None,
            over: None,
            recorded: if records_one_value {
                vec![ONE_VALUE]
            } else {
                Vec::new()
            },
        })
    }

    /// The answer of a request whose answer presumes a model, by the theory's answer before any
    /// run under the request's mode and named readings, `theory`
    /// (`crate::direct_answer::theory_no_model`), as the direct route answers it: `Ok` where the
    /// theory answers nothing, and the run goes on. Otherwise a sentence of the text decided false
    /// stands first: it leaves the text no model under every reading, so that no model replaces
    /// the theory's, naming no reading. Then the theory's `nomodel` stands, its readings taken
    /// for the run's report ([`NoModel::theory`]); any other answer of the theory's (a strict
    /// stop at a reading it rests on, a hypothesis not applied) is a refusal of the request's own,
    /// which the text's refusals answer over ([`Self::over_refusal`]).
    ///
    /// # Errors
    ///
    /// The answer that withholds every final, as above.
    pub fn over_theory(
        &self,
        theory: Option<crate::direct_answer::DirectRecord>,
    ) -> Result<(), Box<dyn Error + Send + Sync>> {
        let Some(record) = theory else {
            return Ok(());
        };
        self.decided_no_model()?;
        match record.answer {
            crate::direct_answer::DirectAnswer::NoModel { entries, cause } => {
                let taken = k_rust_backend::open_point::NamedReadings::from_ids(&record.readings)
                    .map_err(|error| -> Box<dyn Error + Send + Sync> {
                    format!("the theory's no model names a reading krust cannot take: {error}")
                        .into()
                })?;
                for reading in taken.readings() {
                    super::readings::take(*reading);
                }
                Err(NoModel {
                    answer: NoModelAnswer::NoModel,
                    claims: Vec::new(),
                    sentences: Vec::new(),
                    theory: Some(TheoryNoModel {
                        entries: entries.into_iter().map(str::to_owned).collect(),
                        readings: record.readings,
                        cause,
                    }),
                    over: None,
                    recorded: Vec::new(),
                }
                .into())
            }
            crate::direct_answer::DirectAnswer::Refused { entry, cause } => {
                Err(self.over_refusal(format!("refused ({entry}): {cause}")))
            }
            crate::direct_answer::DirectAnswer::Unsupported { ticket, cause } => {
                Err(self.over_refusal(format!("unsupported ({ticket}): {cause}")))
            }
            crate::direct_answer::DirectAnswer::CouldNotApply { cause, .. } => {
                Err(self.over_refusal(format!("could not apply: {cause}")))
            }
            crate::direct_answer::DirectAnswer::Finals(_)
            | crate::direct_answer::DirectAnswer::Exhausted { .. }
            | crate::direct_answer::DirectAnswer::Unwritable { .. }
            | crate::direct_answer::DirectAnswer::Undetermined { .. } => Ok(()),
        }
    }
}

/// What withholds the finals of a run whose result lists `claims`, over a text that answers as
/// `text` says, in order of precedence: a decided "no model", the run's ([`NoModelAnswer::NoModel`])
/// or the text's ([`TextAnswer::no_model`]), is the answer under every reading of any undecided
/// sentence, so it stands, naming both where both are found; any other answer presumes a model
/// an undecided sentence may deny, so the refusal at the text comes next, before the other
/// answers of a contradicted claim, a halted leaf and the finals; after it the refusal at a
/// collection sort declared with no unit key ([`UnitKeyUnsupported`]); then those answers
/// ([`NoModel`]). `None` where nothing withholds them.
///
/// A ground record of a ceil axiom on `claims` is a sentence of the text decided false of every
/// model (`crate::whole_text::refuted_ceil_axiom`): it joins the text's own, so the answer is the
/// text's "no model", naming the axiom, under every reading.
pub fn withheld(
    claims: &[k_rust_backend::path_facts::ContradictedClaim],
    text: &TextAnswer,
) -> Option<Box<dyn Error>> {
    let refuted: Vec<crate::whole_text::FalseSentence> = claims
        .iter()
        .filter_map(crate::whole_text::refuted_ceil_axiom)
        .collect();
    let no_model = NoModel::of(claims);
    let decided = no_model
        .as_ref()
        .filter(|no_model| no_model.answer == NoModelAnswer::NoModel);
    if let Some(text_no_model) = text.no_model_with(
        decided
            .map(|no_model| no_model.claims.clone())
            .unwrap_or_default(),
        &refuted,
    ) {
        return Some(text_no_model.into());
    }
    match (no_model, &text.undecided, &text.unit_key) {
        (Some(no_model), _, _) if no_model.answer == NoModelAnswer::NoModel => {
            Some(no_model.into())
        }
        (_, Some(undecided), _) => Some(undecided.clone().into()),
        (_, None, Some(unit_key)) => Some(unit_key.clone().into()),
        (Some(no_model), None, None) => Some(no_model.into()),
        (None, None, None) => None,
    }
}

/// What krun tells the author of a contradicted claim a run observed
/// (`k_rust_backend::path_facts::ContradictedClaim`), and who observed it: the rewrite rule whose
/// work did, or the load of the definition.
///
/// A ground `total` record is [`contradicted_total_message`]: the claim is false at that input in
/// every model that agrees with the request's inputs (on the I/O route, the console state too)
/// and with k-rust's order of console effects, and a ground `preserves-definedness` record says
/// the same of the rule's result. A ground record of a ceil axiom (no `simplification`) says the
/// axiom is false at that input, so the text has no model: an axiom holds in every model
/// (`crate::whole_text::refuted_ceil_axiom`). A ground record of any other ceil equation a site
/// applies says the claim is false at that input, which restricts no model of the equations, so
/// it shows no inconsistency either. A non-ground record rests on something that may differ between
/// models of the definition (the state's variables, an assumption that may hold nowhere, a value
/// the definition leaves open), so it shows no inconsistency and is worded as a contradiction
/// where that holds only.
///
/// A ceil-equation record of a withheld claim
/// ([`withheld_claim`](k_rust_backend::path_facts::ContradictedCeilEquation::withheld_claim)),
/// ground or not, says so instead: no step applied the claim, so no result rests on it, and the
/// record answers nothing ([`claim_answer`]; a8 ruling A, 2026-12-04).
pub fn contradicted_claim_message(claim: &k_rust_backend::path_facts::ContradictedClaim) -> String {
    let (attribute, finding, claimant) = if let Some(total) = claim.total() {
        (
            contradicted_attribute(total),
            contradicting_equation(total),
            "one value",
        )
    } else if let Some(preservation) = claim.preservation() {
        let (attribute, finding) = contradicted_preservation(preservation);
        (attribute, finding, "attribute")
    } else if let Some(ceil) = claim.ceil_equation() {
        let (equation, finding) = contradicted_ceil_equation(ceil);
        let claimant = if ceil.axiom {
            "ceil axiom"
        } else {
            "ceil equation"
        };
        (equation, finding, claimant)
    } else if let Some(tie) = claim.equation_tie() {
        let (equations, finding) = contradicted_tie(tie);
        (equations, finding, "pair of equations")
    } else {
        unreachable!("every claim kind of this backend is printed")
    };
    let withheld = claim
        .ceil_equation()
        .is_some_and(|ceil| ceil.withheld_claim);
    let message = if withheld {
        // The claim carries `simplification` and no decider proves it at its head
        // (`definedness::ceil_claim_gate`): no step applied it, so nothing rests on it.
        let withheld = "the ceil equation is a `simplification` claim no decider proves at its head, so it is withheld: no step applied it and no result rests on it";
        if claim.ground {
            format!(
                "{attribute} on this input: {finding}; the claim is false at this input under k-rust's order of console effects; {withheld}"
            )
        } else {
            format!(
                "{attribute}: {finding}; the refutation is not ground (it rests on the state's variables, an assumption or a value the definition leaves open), so the claim is contradicted only where those hold, which may be nowhere; {withheld}"
            )
        }
    } else if claim.ground && claim.ceil_equation().is_some_and(|ceil| ceil.axiom) {
        format!(
            "{attribute} on this input: {finding}; the ceil equation is an axiom (it carries no `simplification`), a sentence of the theory true in every model, so the text has no model under k-rust's order of console effects"
        )
    } else if claim.ground && claim.ceil_equation().is_some() {
        format!(
            "{attribute} on this input: {finding}; the ceil equation is false at this input under k-rust's order of console effects; it restricts none of the equations' models, but no result that rests on it is established"
        )
    } else if claim.ground {
        format!(
            "{attribute} on this input: {finding}; the {claimant} is trusted, so the definition is inconsistent here under k-rust's order of console effects"
        )
    } else if claim.preservation().is_some() {
        format!(
            "{attribute}: {finding}; the step was not decided on a ground instance alone (it rests on the state's variables, an assumption or a value the definition leaves open), so the attribute is contradicted only where the step applies so, which may be nowhere"
        )
    } else {
        format!(
            "{attribute}: {finding}; the refutation is not ground (it rests on the state's variables, an assumption or a value the definition leaves open), so the {claimant} is contradicted only where those hold, which may be nowhere"
        )
    };
    match (&claim.rule, claim.observed_in) {
        (_, k_rust_backend::path_facts::ObservedIn::Load) => {
            format!("{message} (observed when the definition was loaded)")
        }
        (Some(rule), k_rust_backend::path_facts::ObservedIn::Run) => format!(
            "{message} (observed by rule {})",
            rule.label.as_deref().unwrap_or(&rule.unique_id)
        ),
        (None, k_rust_backend::path_facts::ObservedIn::Run) => message,
    }
}

/// The opening and the finding of a tie message: the two equations of one priority group, with
/// their written positions, the application both apply at, and the two values they state there.
fn contradicted_tie(tie: &k_rust_backend::path_facts::ContradictedTie) -> (String, String) {
    let named =
        |label: &Option<String>, id: &String, origin: &Option<k_rust_backend::rule::RuleOrigin>| {
            let position = origin
                .as_ref()
                .and_then(k_rust_backend::rule::RuleOrigin::written_position)
                .map(|position| format!(" at {position}"))
                .unwrap_or_default();
            format!("{}{position}", label.as_deref().unwrap_or(id))
        };
    let print = |term: &k_rust_backend::term::Term| {
        KorePrinter::compact().print_pattern(&externalize::term(term))
    };
    let kind = if tie.owise {
        "owise equations"
    } else {
        "equations"
    };
    (
        format!(
            "the {kind} {} and {}, of one priority",
            named(&tie.label, &tie.rule_id, &tie.origin),
            named(&tie.other_label, &tie.other_rule_id, &tie.other_origin)
        ),
        format!(
            "both apply at {} and state the values {} and {}, which share no element, one of them non-empty",
            print(&tie.application),
            print(&tie.values[0]),
            print(&tie.values[1])
        ),
    )
}

/// The opening and the finding of a contradicted-ceil-equation message: the ceil equation, with
/// its written position, the application it states defined, and where the definition (an
/// equation applied to that application, or the application's own hook) found it undefined.
fn contradicted_ceil_equation(
    ceil: &k_rust_backend::path_facts::ContradictedCeilEquation,
) -> (String, String) {
    let equation = ceil.label.as_deref().unwrap_or(&ceil.rule_id);
    let position = ceil
        .origin
        .as_ref()
        .and_then(k_rust_backend::rule::RuleOrigin::written_position)
        .map(|position| format!(" at {position}"))
        .unwrap_or_default();
    let application = KorePrinter::compact().print_pattern(&externalize::term(&ceil.application));
    let undefined = KorePrinter::compact().print_pattern(&externalize::term(&ceil.undefined_term));
    (
        format!("the ceil equation {equation}{position} is contradicted"),
        format!(
            "it states {application} defined, which the definition reduces to bottom (undefined at {undefined})"
        ),
    )
}

/// The opening and the finding of a contradicted-`preserves-definedness` message: the rule, with
/// its written position, its result term as the step built it, and where its normalization found
/// it undefined.
fn contradicted_preservation(
    preservation: &k_rust_backend::path_facts::ContradictedPreservation,
) -> (String, String) {
    let rule = preservation
        .label
        .as_deref()
        .unwrap_or(&preservation.rule_id);
    let position = preservation
        .origin
        .as_ref()
        .and_then(k_rust_backend::rule::RuleOrigin::written_position)
        .map(|position| format!(" at {position}"))
        .unwrap_or_default();
    let instance = KorePrinter::compact().print_pattern(&externalize::term(&preservation.instance));
    let undefined =
        KorePrinter::compact().print_pattern(&externalize::term(&preservation.undefined_term));
    (
        format!("the `preserves-definedness` attribute of rule {rule}{position} is contradicted"),
        format!("its result {instance} is undefined at {undefined}"),
    )
}

/// What kind of load-time finding a [`ValueClaimFinding`] is, named as the diagnostic `kompile`
/// reports it under.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum ValueClaimFindingCode {
    /// A row of the constructor and overload preconditions the definition violates.
    ValueClaimPrecondition,
    /// A pair of executable equations that is not shown to join, which withdraws value claims;
    /// or, reported whether or not they withdraw any, an equation the evaluator never applies as
    /// written, and an equation not shown consistent with an equation that rewrites some
    /// instances of one of its arguments.
    UnjoinedCriticalPair,
    /// A use the text does not type or bound, seen in a sentence's form
    /// ([`ill_formed_use_findings`]): an arithmetic `Float` application over two formats, or a
    /// machine-integer literal its width cannot hold.
    IllFormedUse,
    /// An `smt-lemma` the solver's prelude leaves out, because its `requires` reads an operand
    /// whose domain no closed formula states ([`smt_lemma_findings`]).
    SmtLemmaLeftOut,
}

impl ValueClaimFindingCode {
    fn diagnostic(self) -> crate::diagnostic::DiagnosticCode {
        match self {
            Self::ValueClaimPrecondition => {
                crate::diagnostic::DiagnosticCode::ValueClaimPrecondition
            }
            Self::UnjoinedCriticalPair => crate::diagnostic::DiagnosticCode::UnjoinedCriticalPair,
            Self::IllFormedUse => crate::diagnostic::DiagnosticCode::IllFormedUse,
            Self::SmtLemmaLeftOut => crate::diagnostic::DiagnosticCode::SmtLemmaLeftOut,
        }
    }
}

/// One finding of the load-time critical-pair check (`k_rust_backend::confluence`), or one
/// ill-formed use the load sees ([`ill_formed_use_findings`]), as data independent of the loaded
/// definition's terms: the equations by unique id, why the check reports them, the symbols whose
/// claims they withdraw, and the text the author is told, rendered once from the verdict. The warning of `krun`, `kprove` and the RPC server
/// ([`value_claim_warnings`]) and the located diagnostic of `kompile`
/// ([`value_claim_diagnostics`]) are both made from it, so a verdict stored or reported as these
/// findings is shown as a computed one is.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct ValueClaimFinding {
    pub code: ValueClaimFindingCode,
    /// The unique id of the pair's first equation, or of the equation of a precondition row
    /// (none for a row about two overloads); none for an equation without a unique id of its
    /// own ([`RuleAttributes::identifier`](k_rust_backend::rule::RuleAttributes::identifier)),
    /// such as a compiler-generated overload axiom.
    pub first: Option<String>,
    /// The unique id of the pair's second equation (the first again for an equation paired with
    /// itself or not paired), none as for `first`; none for a precondition row.
    pub second: Option<String>,
    /// Why the pair does not join, or which precondition the row violates, as the check states
    /// it.
    pub reason: String,
    /// The symbols whose claims the pair withdraws (equation heads and overloaded symbols), by
    /// KORE name, sorted; empty for a row.
    pub withdrawn: Vec<String>,
    /// The text, without a severity prefix.
    pub message: String,
}

/// The findings of the load-time critical-pair check of `definition`: one per row of the
/// constructor and overload preconditions the definition violates, and one per pair of
/// executable equations that does not provably join and withdraws a value claim, naming both
/// equations with their written positions, the overlapped term, why the check does not join
/// it, and the equation heads and overloaded symbols that get no value claim. An equation the
/// evaluator does not apply to every subject it describes (`ComputedBelowRoot`,
/// `UnboundResultVariables`) is named
/// as such whether or not the definition makes claims, with the claims it withdraws if any; an
/// equation holding a literal whose element the definition leaves open (`OpenLiteral`), which an
/// execution applies and marks, is named only where it withdraws a claim; an equation paired
/// with itself because its map or set pattern matches one subject in several ways
/// (`SeveralMatches`) is named as that pair. An inner pair whose second equation, rooted at
/// an equation head or an overloaded symbol, rewrites some instances of an argument of the first
/// (`UnjoinedPair::in_argument`) names the first as not shown consistent with the second, whether
/// or not the definition makes claims, with the claims it withdraws if any.
pub fn value_claim_findings(definition: &BackendDefinition) -> Vec<ValueClaimFinding> {
    /// The characters of the overlapped term a warning prints before it cuts it short.
    const OVERLAP_CHARACTERS: usize = 240;
    let claims = definition.value_claims();
    let equation =
        |rule: &k_rust_backend::rule::RewriteRule| rule.attributes.diagnostic_name(k_label);
    let unique_id =
        |rule: &k_rust_backend::rule::RewriteRule| rule.attributes.identifier().map(str::to_owned);
    // A written meaning of a hook (`UnjoinedPair::hook`), named with the equation it states.
    let meaning = |rule: &k_rust_backend::rule::RewriteRule| {
        let side = |term: &k_rust_backend::term::Term| {
            KorePrinter::compact().print_pattern(&externalize::term(term))
        };
        let rhs = match &rule.rhs {
            k_rust_backend::rule::RuleRhs::Term(term) => side(term),
            k_rust_backend::rule::RuleRhs::Bottom => "\\bottom".to_owned(),
            // A written meaning's right-hand side is a term (`confluence/hooks.rs`).
            k_rust_backend::rule::RuleRhs::Disjunction(_)
            | k_rust_backend::rule::RuleRhs::Top
            | k_rust_backend::rule::RuleRhs::Predicates(_) => "?".to_owned(),
        };
        format!(
            "`{}` ({} = {rhs})",
            rule.attributes
                .label
                .as_deref()
                .unwrap_or(&rule.attributes.unique_id),
            side(&rule.lhs)
        )
    };
    let mut findings = claims
        .violations()
        .iter()
        .map(|violation| {
            let consequence = if violation.kind.withdraws() {
                "no value claims are made through it"
            } else {
                "value claims rest on it"
            };
            let message = match &violation.rule {
                Some(rule) => format!("{} ({}); {consequence}", violation.kind, equation(rule)),
                None => format!("{}; {consequence}", violation.kind),
            };
            ValueClaimFinding {
                code: ValueClaimFindingCode::ValueClaimPrecondition,
                first: violation.rule.as_deref().and_then(unique_id),
                second: None,
                reason: violation.kind.to_string(),
                withdrawn: Vec::new(),
                message,
            }
        })
        .collect::<Vec<_>>();
    for pair in claims.unjoined().iter().filter(|pair| pair.reported()) {
        let alone = std::sync::Arc::ptr_eq(&pair.first, &pair.second) && pair.overlap.is_none();
        let message = if alone
            && pair.reason == UnjoinedReason::Unresolved(UnresolvedShape::SeveralMatches)
        {
            // The equation was checked: two matchings of its left-hand side against one subject
            // are two steps from one term, and that self pair is what does not join.
            format!(
                "the equation {} paired with itself is not shown to join: its map or set pattern can match one collection in several ways, and its right-hand side and `ensures` are not shown to read only variables that every matching binds alike; no value claims are made for {}",
                equation(&pair.first),
                withdrawn_symbols(&pair.withdrawn)
            )
        } else if alone {
            // An equation the evaluator does not apply to every subject it describes: reported
            // whether or not the definition makes claims, naming the claims it withdraws where there are some.
            let claims = if pair.withdrawn.is_empty() {
                String::new()
            } else {
                format!(
                    "; no value claims are made for {}",
                    withdrawn_symbols(&pair.withdrawn)
                )
            };
            if let UnjoinedReason::UnmodelledHook(hook) = &pair.reason {
                // The builtin is applied before any equation, so the equation applies only where
                // the builtin gives no value; where it gives one, the equation is an axiom about
                // the builtin's value that the check has no written meaning to check it against.
                format!(
                    "the equation {} is at a symbol hooked to `{hook}`, which the evaluator applies before any equation, and is not shown to agree with that hook ({}){claims}",
                    equation(&pair.first),
                    pair.reason,
                )
            } else if let UnjoinedReason::OpenLiteral(literal) = &pair.reason {
                // Reported only where it withdraws a claim (`UnjoinedPair::reported`): a run in
                // default reading mode applies the equation, with the residue of the literal, and
                // records the reading; strict mode and every other evaluation withhold it.
                format!(
                    "the equation {} holds the literal `{literal}`, which its width cannot hold (mint-literal-out-of-range): a run applies it with the reading residue and records it, --strict-readings stops at a step depending on it, taking no reading of it, every other evaluation does not apply it, and no overlap of it is decided on that element{claims}",
                    equation(&pair.first),
                )
            } else if let UnjoinedReason::AxiomReading(parameter) = &pair.reason {
                // Reported only where it withdraws a claim, as an open literal's equation: a run
                // in default reading mode applies it and records the reading; strict mode stops.
                format!(
                    "the equation {} states its K text only under a reading of {parameter}: a run applies it with that reading and records it, --strict-readings stops at a step depending on it, every other evaluation does not apply it, and no overlap of it is decided{claims}",
                    equation(&pair.first),
                )
            } else if matches!(pair.reason, UnjoinedReason::ComputedBelowRoot(_)) {
                // The equation matches the application as written: it applies where the subject
                // spells the same application (a stuck or symbolic one), never where the
                // argument holds the value the application computes.
                format!(
                    "the equation {} is applied only where its argument spells the application, never to the value it computes ({}){claims}",
                    equation(&pair.first),
                    pair.reason,
                )
            } else {
                format!(
                    "the equation {} is never applied by the evaluator ({}){claims}",
                    equation(&pair.first),
                    pair.reason,
                )
            }
        } else {
            let overlap = pair.overlap.as_ref().map(|overlap| {
                let mut text = KorePrinter::compact().print_pattern(&externalize::term(overlap));
                if let Some((cut, _)) = text.char_indices().nth(OVERLAP_CHARACTERS) {
                    text.truncate(cut);
                    text.push_str("...");
                }
                text
            });
            if let Some(hook) = &pair.hook {
                // A hook pair: the second side is an equation of the hook's written meaning, an
                // identity of the builtin the evaluator applies before any equation.
                let claims = if pair.withdrawn.is_empty() {
                    String::new()
                } else {
                    format!(
                        "; no value claims are made for {}",
                        withdrawn_symbols(&pair.withdrawn)
                    )
                };
                let overlap = overlap
                    .map(|text| format!(" (at {text})"))
                    .unwrap_or_default();
                format!(
                    "the equation {} is not shown to agree with its hook `{hook}`, which the evaluator applies before any equation, against the meaning of the hook {}{overlap} ({}){claims}",
                    equation(&pair.first),
                    meaning(&pair.second),
                    pair.reason,
                )
            } else if pair.in_argument() {
                // Both equations are axioms: at an instance whose argument the second rewrites,
                // the first's application equals the first's right-hand side and the application
                // with the rewritten argument, which the check does not show equal.
                let claims = if pair.withdrawn.is_empty() {
                    String::new()
                } else {
                    format!(
                        "; no value claims are made for {}",
                        withdrawn_symbols(&pair.withdrawn)
                    )
                };
                let overlap = overlap
                    .map(|text| format!(" (at {text})"))
                    .unwrap_or_default();
                format!(
                    "the equation {} is not shown consistent with the equation {}, which rewrites some instances of an argument of the first's left-hand side{overlap}: the two results are not shown equal ({}){claims}",
                    equation(&pair.first),
                    equation(&pair.second),
                    pair.reason,
                )
            } else {
                let overlap = overlap
                    .map(|text| format!(" overlap at {text} and"))
                    .unwrap_or_default();
                format!(
                    "the equations {} and {}{overlap} are not shown to join ({}); no value claims are made for {}",
                    equation(&pair.first),
                    equation(&pair.second),
                    pair.reason,
                    withdrawn_symbols(&pair.withdrawn)
                )
            }
        };
        let mut withdrawn = pair
            .withdrawn
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>();
        withdrawn.sort();
        findings.push(ValueClaimFinding {
            code: ValueClaimFindingCode::UnjoinedCriticalPair,
            first: unique_id(&pair.first),
            second: unique_id(&pair.second),
            reason: pair.reason.to_string(),
            withdrawn,
            message,
        });
    }
    findings
}

/// The ill-formed uses of `definition` the load sees (GAP category E,
/// `k_rust_backend::ill_formed`), one finding each, located at the sentence that holds it: an
/// arithmetic `Float` application whose operands' forms fix two formats, which no text gives a
/// result format, and a machine-integer literal its width cannot hold, which the literal rule
/// gives no element. Nothing is refused: a run reads the open point the use is at
/// (float-arith-mixed-formats, mint-literal-out-of-range), and every other evaluation withholds
/// its value. A use in a withheld ceil claim
/// ([`Sentence::WithheldCeilClaim`](k_rust_backend::ill_formed::Sentence::WithheldCeilClaim))
/// is named too, but no run attempts the claim, so its finding says the claim is withheld and
/// that no reading of it is taken.
pub fn ill_formed_use_findings(definition: &BackendDefinition) -> Vec<ValueClaimFinding> {
    use k_rust_backend::ill_formed::{IllFormed, Sentence, ill_formed_uses};
    /// The characters of the application a warning prints before it cuts it short.
    const APPLICATION_CHARACTERS: usize = 240;
    /// What a withheld ceil claim's finding says in place of the run's reading.
    const WITHHELD: &str = "the equation is a `simplification` ceil claim no decider proves at its head, so it is withheld and never attempted: no run reads it or takes a reading of it";
    ill_formed_uses(definition)
        .into_iter()
        .map(|found| {
            let (kind, withheld) = match found.sentence {
                Sentence::Rule => ("rule", false),
                Sentence::Equation => ("equation", false),
                Sentence::WithheldCeilClaim => ("equation", true),
            };
            let sentence = format!(
                "the {kind} {}",
                found.attributes.diagnostic_name(k_label)
            );
            let (reason, message) = match &found.found {
                IllFormed::MixedFormats {
                    hook,
                    application,
                    left,
                    right,
                } => {
                    let mut text =
                        KorePrinter::compact().print_pattern(&externalize::term(application));
                    if let Some((cut, _)) = text.char_indices().nth(APPLICATION_CHARACTERS) {
                        text.truncate(cut);
                        text.push_str("...");
                    }
                    // The load names only the hooks of `MIXED_FORMAT_HOOKS`
                    // (`builtin::evident_mixed_formats`): `minFloat` and `maxFloat` take every
                    // pair, their value one operand (kk:t523-float-max-min (2)).
                    let consequence = if withheld {
                        format!("; {WITHHELD}")
                    } else {
                        ", so the registry decides the open point float-arith-mixed-formats (kk:t145-float-arith-two-formats) some-value, a Float of a format no text names: a run takes and records that reading and leaves the application unevaluated, defined, --strict-readings stops at open(float-arith-mixed-formats), and every other evaluation leaves it unevaluated".to_owned()
                    };
                    (
                        format!("`{hook}` over the formats p{}x{} and p{}x{}", left.precision, left.exponent_bits, right.precision, right.exponent_bits),
                        format!(
                            "{sentence} applies `{hook}` to Floats of the formats {left} and {right} ({text}): domains.md gives the operation over one format and names no result format for two{consequence}"
                        ),
                    )
                }
                IllFormed::WideLiteral(literal) => {
                    let consequence = if withheld {
                        format!("; {WITHHELD}")
                    } else {
                        format!(
                            ", so a run takes the reading residue, the value modulo 2^W, and records it at every attempt of the {kind}, and --strict-readings and every other evaluation stop such an attempt at open(mint-literal-out-of-range); Int2MInt of the integer is that element in every model"
                        )
                    };
                    (
                        format!("the machine-integer literal `{literal}` outside its width"),
                        format!(
                            "{sentence} holds the machine-integer literal `{literal}`, whose value its width `W` cannot hold (it is outside [-2^(W-1), 2^W)): domains.md gives it no element (mint-literal-out-of-range){consequence}"
                        ),
                    )
                }
            };
            ValueClaimFinding {
                code: ValueClaimFindingCode::IllFormedUse,
                first: found.attributes.identifier().map(str::to_owned),
                second: None,
                reason,
                withdrawn: Vec::new(),
                message,
            }
        })
        .collect()
}

/// The `smt-lemma`s of `definition` the solver's prelude leaves out
/// (`k_rust_backend::smt::dropped_smt_lemmas`, the computation the prelude states its lemmas
/// by), one finding per lemma, located at the lemma: its `requires` reads an operand whose
/// domain no closed formula over the lemma's variables states, so the lemma, stated without
/// that domain, would assert its equation where K's `requires` is `\bottom`. Leaving it out only
/// weakens what the solver knows, but a proof that needed it is no longer found, so the author
/// is told. A build without a solver states no lemma, and reports none.
#[cfg(feature = "z3-inference")]
pub fn smt_lemma_findings(definition: &BackendDefinition) -> Vec<ValueClaimFinding> {
    /// The characters of the operand a warning prints before it cuts it short.
    const OPERAND_CHARACTERS: usize = 240;
    let mut reported = BTreeSet::new();
    k_rust_backend::smt::dropped_smt_lemmas(definition)
        .into_iter()
        // The equations internalized from one axiom share its unique id and its report.
        .filter(|lemma| reported.insert(lemma.rule.attributes.unique_id.clone()))
        .map(|lemma| {
            let rule = lemma.rule.attributes.diagnostic_name(k_label);
            let message = match &lemma.operand {
                Some(operand) => {
                    let mut text =
                        KorePrinter::compact().print_pattern(&externalize::term(operand));
                    if let Some((cut, _)) = text.char_indices().nth(OPERAND_CHARACTERS) {
                        text.truncate(cut);
                        text.push_str("...");
                    }
                    format!(
                        "`smt-lemma` {rule} is not given to the solver: its `requires` reads {text}, whose domain the prelude cannot state ({}); proofs that need it may not be found. State the operand's domain with an unconditional `#Ceil` equation over functions with an SMT reading.",
                        lemma.reason
                    )
                }
                None => format!(
                    "`smt-lemma` {rule} is not given to the solver: its `requires` holds a predicate the prelude can only abstract; proofs that need it may not be found."
                ),
            };
            ValueClaimFinding {
                code: ValueClaimFindingCode::SmtLemmaLeftOut,
                first: lemma.rule.attributes.identifier().map(str::to_owned),
                second: None,
                reason: lemma.reason.to_string(),
                withdrawn: Vec::new(),
                message,
            }
        })
        .collect()
}

/// The findings of `definition`'s form that are reported for every definition, with or without
/// equation heads: the ill-formed uses ([`ill_formed_use_findings`]), then the `smt-lemma`s the
/// solver's prelude leaves out ([`smt_lemma_findings`]).
fn form_findings(definition: &BackendDefinition) -> Vec<ValueClaimFinding> {
    #[cfg_attr(not(feature = "z3-inference"), allow(unused_mut))]
    let mut findings = ill_formed_use_findings(definition);
    #[cfg(feature = "z3-inference")]
    findings.extend(smt_lemma_findings(definition));
    findings
}

/// Every load-time finding of `definition`: those of the critical-pair check
/// ([`value_claim_findings`]), then the ill-formed uses ([`ill_formed_use_findings`]) and the
/// left-out `smt-lemma`s ([`smt_lemma_findings`]).
fn load_findings(definition: &BackendDefinition) -> Vec<ValueClaimFinding> {
    let mut findings = value_claim_findings(definition);
    findings.extend(form_findings(definition));
    findings
}

/// The warnings `krun`, `kprove` and the RPC server print at load: the findings of the
/// critical-pair check ([`value_claim_findings`]), the ill-formed uses
/// ([`ill_formed_use_findings`]) and the left-out `smt-lemma`s ([`smt_lemma_findings`]).
pub fn value_claim_warnings(definition: &BackendDefinition) -> Vec<String> {
    load_findings(definition)
        .iter()
        .map(value_claim_warning)
        .collect()
}

/// The warning printed for one finding.
pub fn value_claim_warning(finding: &ValueClaimFinding) -> String {
    format!("warning: {}", finding.message)
}

/// The located diagnostics `kompile` reports for the load-time findings: those of the
/// critical-pair check ([`value_claim_findings`]), the ill-formed uses
/// ([`ill_formed_use_findings`]) and the left-out `smt-lemma`s ([`smt_lemma_findings`]), each
/// at the written position of its first sentence in
/// `definition`, or of its second when the first has no unique id of its own, with the input
/// addresses the compiler recorded for that sentence in `provenance`.
pub fn value_claim_diagnostics(
    definition: &BackendDefinition,
    provenance: &std::collections::BTreeMap<String, crate::kompile::EmittedSentenceProvenance>,
) -> Vec<crate::diagnostic::Diagnostic> {
    located_diagnostics(definition, &load_findings(definition), provenance)
}

/// The located diagnostics of the findings reported for every definition, without the
/// critical-pair check's: the ill-formed uses ([`ill_formed_use_findings`]) and the left-out
/// `smt-lemma`s ([`smt_lemma_findings`]), as [`value_claim_diagnostics`] locates them.
pub fn form_diagnostics(
    definition: &BackendDefinition,
    provenance: &std::collections::BTreeMap<String, crate::kompile::EmittedSentenceProvenance>,
) -> Vec<crate::diagnostic::Diagnostic> {
    located_diagnostics(definition, &form_findings(definition), provenance)
}

/// The diagnostic of each of `findings`, at the written position of its sentence in `definition`.
fn located_diagnostics(
    definition: &BackendDefinition,
    findings: &[ValueClaimFinding],
    provenance: &std::collections::BTreeMap<String, crate::kompile::EmittedSentenceProvenance>,
) -> Vec<crate::diagnostic::Diagnostic> {
    if findings.is_empty() {
        return Vec::new();
    }
    // The written positions of the sentences findings name: the executable equations (the
    // critical-pair check's), and the rewrite rules and other equations an ill-formed use is in.
    let rules = definition
        .rewrite_theory()
        .values()
        .flat_map(|priorities| priorities.values().flatten())
        .map(|indexed| &*indexed.rule);
    let equations = [
        definition.function_theory(),
        definition.simplification_theory(),
        definition.ceil_theory(),
    ]
    .into_iter()
    .flat_map(|theory| {
        theory
            .values()
            .flat_map(|priorities| priorities.values().flatten())
            .map(|rule| &**rule)
    });
    let predicate_equations = definition
        .predicate_simplification_theory()
        .values()
        .flatten()
        .map(|rule| &rule.attributes);
    let origins = equations
        .chain(rules)
        .map(|rule| &rule.attributes)
        .chain(predicate_equations)
        .filter_map(|attributes| Some((attributes.identifier()?, attributes.origins.first()?)))
        .collect::<std::collections::BTreeMap<_, _>>();
    findings
        .iter()
        .map(|finding| value_claim_diagnostic(finding, &origins, provenance))
        .collect()
}

/// The diagnostic for one finding, located through `origins` (unique id to written position).
fn value_claim_diagnostic(
    finding: &ValueClaimFinding,
    origins: &std::collections::BTreeMap<&str, &RuleOrigin>,
    provenance: &std::collections::BTreeMap<String, crate::kompile::EmittedSentenceProvenance>,
) -> crate::diagnostic::Diagnostic {
    use crate::diagnostic::{Diagnostic, Severity};
    let located = finding.first.as_deref().or(finding.second.as_deref());
    let (source, location) = located
        .and_then(|id| origins.get(id))
        .map_or((None, None), |origin| written_location(origin));
    Diagnostic {
        severity: Severity::Warning,
        code: finding.code.diagnostic(),
        message: finding.message.clone(),
        source,
        location,
        input_addresses: located
            .and_then(|id| provenance.get(id))
            .map(|entry| entry.input_addresses.clone())
            .unwrap_or_default(),
    }
}

/// The source path and the location a rule's `Source` and `Location` attributes write.
fn written_location(origin: &RuleOrigin) -> (Option<String>, Option<crate::definition::Location>) {
    let source = origin.source.as_deref().map(|source| {
        source
            .strip_prefix("Source(")
            .and_then(|path| path.strip_suffix(')'))
            .unwrap_or(source)
            .to_owned()
    });
    let location = origin.location.as_deref().and_then(|location| {
        let numbers = location
            .strip_prefix("Location(")?
            .strip_suffix(')')?
            .split(',')
            .map(|part| part.trim().parse::<u32>().ok())
            .collect::<Option<Vec<_>>>()?;
        let [start_line, start_column, end_line, end_column] = numbers.as_slice() else {
            return None;
        };
        Some(crate::definition::Location {
            start_line: *start_line,
            start_column: *start_column,
            end_line: *end_line,
            end_column: *end_column,
        })
    });
    (source, location)
}

/// The symbols whose claims a non-joined pair withdraws, by K label, sorted, the first five listed
/// and the rest counted.
fn withdrawn_symbols(withdrawn: &[k_rust_backend::term::Name]) -> String {
    const LISTED_HEADS: usize = 5;
    let mut labels = withdrawn
        .iter()
        .map(|head| k_label(head))
        .collect::<Vec<_>>();
    labels.sort();
    let more = labels.len().saturating_sub(LISTED_HEADS);
    labels.truncate(LISTED_HEADS);
    if more == 0 {
        labels.join(", ")
    } else {
        format!("{} and {more} more", labels.join(", "))
    }
}

/// The K label a KORE symbol name encodes (`LbltDiv'LParUndsRParUnds'M'Unds'Int'Unds'Int` is
/// `tDiv(_)_M_Int_Int`, and a production with `symbol(td)` is `td`), which is how the author
/// wrote or declared the production; the KORE name itself when it is not a label encoding.
pub fn k_label(kore_name: &str) -> String {
    crate::kast::identifier::decode_label(kore_name).unwrap_or_else(|_| kore_name.to_owned())
}

/// How a warning names the equation `rule_id` whose axiom's first written sentence is
/// `origin`: the way every diagnostic names an axiom
/// ([`diagnostic_name`](k_rust_backend::rule::RuleAttributes::diagnostic_name)). Axioms that
/// carry neither a label nor a `UNIQUE_ID` share the id `UNKNOWN`, so the id alone does not say
/// which of them the warning is about; no two axioms of a definition share a first sentence, so
/// the id and the origin together do. The id alone names an equation no axiom of the
/// definition has.
fn rule_description(
    definition: &BackendDefinition,
    rule_id: &str,
    origin: Option<&RuleOrigin>,
) -> String {
    definition
        .classified_axioms()
        .iter()
        .map(ClassifiedAxiom::attributes)
        .find(|attributes| attributes.unique_id == rule_id && attributes.origins.first() == origin)
        .map_or_else(
            || rule_id.to_owned(),
            |attributes| attributes.diagnostic_name(k_label),
        )
}

/// A variable as the author wrote it: the K name a KORE variable name encodes (`VarY` is `Y`),
/// or the KORE name itself when it encodes none.
fn written_variable(definition_name: &str) -> String {
    match crate::kast::identifier::decode_variable(definition_name) {
        (_, Ok(name)) if !name.is_empty() => name,
        _ => definition_name.to_owned(),
    }
}

/// `items` joined as an English list: `A`, `A and B`, `A, B and C`.
fn english_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// Predicates as compact KORE, joined by `, `.
fn printed_predicates(predicates: &[Predicate], result_sort: &Sort) -> String {
    predicates
        .iter()
        .map(|predicate| {
            KorePrinter::compact()
                .print_pattern(&externalize::predicate_pattern(predicate, result_sort))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// What each name the backend made is, for every variable free in `predicates` whose name
/// carries a marker and that `listed` does not already explain.
///
/// A KORE identifier contains neither `#` nor `!`, and every name the backend makes from
/// another one adds one of them, so a marked name is never a name of the request or of the
/// definition: a reader has no other way to know what it stands for. Each marker kind says
/// what kind of name it is (`VariableProvenance::meaning`, `FreshMarker::meaning`), and the
/// name it was made from is given as the author wrote it.
fn minted_name_explanations(
    predicates: &[Predicate],
    listed: &[diagnostic::ConditionRuleVariable],
) -> Vec<String> {
    let free = predicates
        .iter()
        .flat_map(Predicate::free_variables)
        .collect::<BTreeSet<_>>();
    let mut explained = BTreeSet::new();
    free.iter()
        .filter(|variable| !listed.iter().any(|rule| rule.variable == **variable))
        .filter_map(|variable| {
            let minted = MintedName::parse(&variable.name)?;
            let printed = externalize::external_variable_name(&variable.name);
            if !explained.insert(printed.clone()) {
                return None;
            }
            let written = written_variable(&minted.base);
            let mut sentence = match minted.provenance {
                Some(provenance) => {
                    format!(
                        "{printed} is {}, written {written} there",
                        provenance.meaning()
                    )
                }
                None => format!("{printed} is a variable based on {written}"),
            };
            for marker in minted.fresh {
                sentence.push_str(", ");
                sentence.push_str(marker.meaning());
            }
            Some(sentence)
        })
        .collect()
}

/// ` (A and B)` for the explanations `A` and `B`, or nothing when there is none.
fn parenthesized_explanations(explanations: &[String]) -> String {
    if explanations.is_empty() {
        String::new()
    } else {
        format!(" ({})", english_list(explanations))
    }
}

/// The warning for an `UndecidedCondition` diagnostic of the equation `rule_id`.
///
/// Its predicates are printed as KORE, where a variable the equation's left-hand side does not
/// bind keeps the backend's marker (`Eq-hVarY`); the warning says which variable of the
/// equation each such name is, as the author wrote it (`Y`), and what every other marked name
/// it prints is (`minted_name_explanations`). An equation whose result has variables its
/// left-hand side does not bind is not a solver verdict: the backend reports it only when no
/// other equation rewrote the term and the attempt was not made while simplifying the
/// condition of an enclosing attempt that was refuted or superseded, so the warning says that
/// the term was left unevaluated, and why. A solver verdict may be on the equation's
/// `requires` or on the definedness of the terms its match bound, so its warning names the
/// predicates without saying which, and says why they were not decided.
#[allow(clippy::too_many_arguments)]
fn undecided_condition_message(
    definition: &BackendDefinition,
    rule_id: &str,
    origin: Option<&RuleOrigin>,
    reason: &ConditionIndeterminacy,
    predicates: &[Predicate],
    rule_variables: &[Variable],
    result_sort: &Sort,
    depth: u64,
) -> String {
    let rule = rule_description(definition, rule_id, origin);
    let (predicates, rule_variables) = diagnostic::printable_condition(predicates, rule_variables);
    let mut explained = rule_variables
        .iter()
        .map(|rule_variable| {
            format!(
                "{} is the equation's variable {}",
                externalize::external_variable_name(&rule_variable.variable.name),
                written_variable(&rule_variable.definition_name)
            )
        })
        .collect::<Vec<_>>();
    explained.extend(minted_name_explanations(&predicates, &rule_variables));
    let explained = parenthesized_explanations(&explained);
    if let ConditionIndeterminacy::UnboundResultVariables(variables) = reason {
        let variables = variables
            .iter()
            .map(|variable| written_variable(variable))
            .collect::<Vec<_>>();
        let shown = predicates
            .iter()
            .filter(|predicate| !matches!(predicate, Predicate::True))
            .cloned()
            .collect::<Vec<_>>();
        let requires = if shown.is_empty() {
            String::new()
        } else {
            format!(
                "; its requires on this term is {}{explained}",
                printed_predicates(&shown, result_sort)
            )
        };
        return format!(
            "equation {rule} was not applied on a path to the result at depth {depth}: its right-hand side or ensures uses {}, which its left-hand side does not bind, so matching it gives no value for {}; no other equation rewrote the term it matched, which was left unevaluated{requires}",
            english_list(&variables),
            if variables.len() == 1 { "it" } else { "them" },
        );
    }
    format!(
        "condition of equation {rule} remained undecided on a path to the result at depth {depth} because {reason} (predicates: [{}]){explained}; the result may retain an unresolved condition",
        printed_predicates(&predicates, result_sort),
    )
}

/// The warning for an `UndecidedPredicate` diagnostic: the predicate, why it was not decided,
/// and what every marked name it prints is.
fn undecided_predicate_message(
    predicate: &Predicate,
    reason: &ConditionIndeterminacy,
    result_sort: &Sort,
    depth: u64,
) -> String {
    let predicates = std::slice::from_ref(predicate);
    format!(
        "predicate {} remained undecided on a path to the result at depth {depth} because {reason}{}; the result may retain an unresolved constraint",
        printed_predicates(predicates, result_sort),
        parenthesized_explanations(&minted_name_explanations(predicates, &[])),
    )
}

/// The warning for a `RuleConditionUnsimplified` diagnostic, naming the rule as
/// [`rule_description`] does.
fn rule_condition_unsimplified_message(
    definition: &BackendDefinition,
    rule_id: &str,
    origin: Option<&RuleOrigin>,
    limit: usize,
    depth: u64,
) -> String {
    format!(
        "condition of rule {} was decided without full simplification on a path to the result at depth {depth} after budget {limit} was exhausted",
        rule_description(definition, rule_id, origin)
    )
}

/// The warning for a `RuleConditionFailed` diagnostic, naming the rule as [`rule_description`]
/// does.
fn rule_condition_failed_message(
    definition: &BackendDefinition,
    rule_id: &str,
    origin: Option<&RuleOrigin>,
    failure: &SimplificationError,
    depth: u64,
) -> String {
    format!(
        "condition of rule {} was decided without full simplification on a path to the result at depth {depth} because simplifying it failed ({failure}); the rule may have been left unapplied",
        rule_description(definition, rule_id, origin)
    )
}

/// The warning for an `UndefinedInitialInstances` diagnostic: the condition the initial
/// configuration's definedness needs, and that its other instances have no result.
fn undefined_initial_instances_message(definedness: &[Predicate], result_sort: &Sort) -> String {
    format!(
        "the initial configuration is undefined unless [{}] holds; its instances where this fails denote no configuration and have no result",
        printed_predicates(definedness, result_sort),
    )
}

/// The line a proven claim adds when its start's definedness is left open by its constraints
/// (`k_rust_backend::proof::ProofResult::start_defined_where`, a8 Q69): the proof holds where
/// the start is defined, and where that condition fails at every valuation it is vacuous, so the
/// condition is reported with the status. `sort` is the start's sort, the predicates' context.
pub fn proven_where_start_defined_message(definedness: &[Predicate], sort: &Sort) -> String {
    format!(
        "proven where the start is defined, [{}]: its instances where this fails denote no configuration, and the proof says nothing of them; where it fails at every valuation the proof is vacuous",
        printed_predicates(definedness, sort),
    )
}

/// What a path met for a mark of `hook` and `class`: a value the definition leaves open; for
/// `effect-order`, which is not a value, an effect order it leaves open; for
/// `fresh-association`, an instance of the rule whose `UNIQUE_ID` is `hook` (a candidate: its
/// left-hand side matched and its `requires` held, whether its result was defined, undefined or
/// vanished), named as [`rule_named_by_id`] does, whose association of its `!` names with counter
/// offsets the definition leaves open.
fn chosen_value_met(
    definition: &BackendDefinition,
    hook: &str,
    class: k_rust_backend::builtin::ChosenClass,
) -> String {
    match class {
        k_rust_backend::builtin::ChosenClass::EffectOrder => format!(
            "met an effect order of {hook} the definition leaves open ({})",
            class.name()
        ),
        k_rust_backend::builtin::ChosenClass::FreshAssociation => format!(
            "built an instance of rule {}, defined or not, whose association of its fresh variables with counter offsets the definition leaves open ({})",
            rule_named_by_id(definition, hook),
            class.name()
        ),
        k_rust_backend::builtin::ChosenClass::OutsideDomain => format!(
            "read an outcome of {hook} the definition leaves open: its value and, where the definition also admits no value, whether it has one ({})",
            chosen_class_and_row(hook, class)
        ),
        k_rust_backend::builtin::ChosenClass::Order
        | k_rust_backend::builtin::ChosenClass::Item
        | k_rust_backend::builtin::ChosenClass::FreshName
        | k_rust_backend::builtin::ChosenClass::FloatRounding
        | _ => format!(
            "read a value of {hook} the definition leaves open ({})",
            chosen_class_and_row(hook, class)
        ),
    }
}

/// How a warning names a mark of `hook` and `class`: by its class, which is also the name of its
/// registry row (`k_rust_backend::registry_rows::chosen_row`), or by its class and its row where
/// the two differ (`order` and `item`, `outside-domain`). A hook a definition's own table serves
/// outside krust's default table has no row, and is named by its class alone.
fn chosen_class_and_row(hook: &str, class: k_rust_backend::builtin::ChosenClass) -> String {
    match k_rust_backend::registry_rows::chosen_row(hook, class) {
        Some(row) if row != class.name() => format!("{}; registry row {row}", class.name()),
        _ => class.name().to_owned(),
    }
}

/// How a warning names the rewrite rule `rule_id`: as every diagnostic names an axiom
/// ([`diagnostic_name`](k_rust_backend::rule::RuleAttributes::diagnostic_name)), or by the id
/// when no axiom of the definition has it. Every axiom of a compiled definition has an id of its
/// own, so the id alone names the rule.
fn rule_named_by_id(definition: &BackendDefinition, rule_id: &str) -> String {
    definition
        .classified_axioms()
        .iter()
        .map(ClassifiedAxiom::attributes)
        .find(|attributes| attributes.unique_id == rule_id)
        .map_or_else(
            || rule_id.to_owned(),
            |attributes| attributes.diagnostic_name(k_label),
        )
}

/// The warning for an `ImplementationChosenValue` diagnostic, printed once per run: a path to a
/// result read a value the definition leaves open, or met an effect order or a fresh-value
/// association it leaves open, so that result is one model's.
fn implementation_chosen_value_message(
    definition: &BackendDefinition,
    hook: &str,
    class: k_rust_backend::builtin::ChosenClass,
) -> String {
    format!(
        "a path to a result {}; in another model of the definition such a result may differ or be absent",
        chosen_value_met(definition, hook, class)
    )
}

/// Print, once each, the marks of `listed`, the run's list, that no result's warning printed
/// (`run_wide`): work on no reported path read them, a vanished candidate or an absorbed
/// arrival, and in another model of the definition that work may give other results.
fn report_unprinted_marks(
    definition: &BackendDefinition,
    listed: &[k_rust_backend::builtin::ChosenValue],
    run_wide: &HashSet<&BackendDiagnostic>,
) {
    let printed = run_wide
        .iter()
        .filter_map(|diagnostic| {
            if let BackendDiagnostic::ImplementationChosenValue { hook, class } = diagnostic {
                Some((hook.as_str(), *class))
            } else {
                None
            }
        })
        .collect::<HashSet<_>>();
    for chosen in listed {
        if !printed.contains(&(&*chosen.hook, chosen.class)) {
            eprintln!(
                "warning: the run {} on no path to a result; another model of the definition may give other results",
                chosen_value_met(definition, &chosen.hook, chosen.class)
            );
        }
    }
}

/// Print, once each, the records of `listed`, the run's list of contradicted claims, that no
/// result's warning printed (`run_wide`): work on no reported path observed them.
fn report_unprinted_claims(
    listed: &[k_rust_backend::path_facts::ContradictedClaim],
    run_wide: &HashSet<&BackendDiagnostic>,
) {
    for claim in listed {
        let printed = run_wide.iter().any(|diagnostic| {
            matches!(diagnostic, BackendDiagnostic::ContradictedClaim(other) if **other == *claim)
        });
        if !printed {
            eprintln!("warning: {}", contradicted_claim_message(claim));
        }
    }
}

/// Record for the run's report (`super::readings`) the readings `diagnostics` hold, printing
/// nothing: called on every leaf before a failure that returns before the leaves' warnings are
/// printed, so that the report of a failed run lists what the run took up to there.
fn record_readings<'a>(diagnostics: impl IntoIterator<Item = &'a BackendDiagnostic>) {
    for diagnostic in diagnostics {
        if let BackendDiagnostic::ParameterReading(reading) = diagnostic {
            super::readings::take(*reading);
        }
    }
}

/// Print the warnings of `diagnostics`, one result's path, each once. A diagnostic about the
/// initial configuration is on every result's path, and a mark of an open value names no result;
/// `run_wide` keeps those already printed for another result of the run, so each is printed
/// once per run.
fn report_diagnostics<'a>(
    definition: &BackendDefinition,
    diagnostics: impl IntoIterator<Item = &'a BackendDiagnostic>,
    result_sort: &Sort,
    depth: u64,
    run_wide: &mut HashSet<&'a BackendDiagnostic>,
) {
    let mut seen = HashSet::new();
    for diagnostic in diagnostics {
        if !seen.insert(diagnostic) {
            continue;
        }
        match diagnostic {
            BackendDiagnostic::ImplementationChosenValue { hook, class } => {
                if run_wide.insert(diagnostic) {
                    eprintln!(
                        "warning: {}",
                        implementation_chosen_value_message(definition, hook, *class)
                    );
                }
            }
            // A record names no result: once per run.
            BackendDiagnostic::ContradictedClaim(claim) => {
                if run_wide.insert(diagnostic) {
                    eprintln!("warning: {}", contradicted_claim_message(claim));
                }
            }
            // A withdrawn stop names the points no claim rests on: once per run.
            BackendDiagnostic::WithdrawnStartStop { points } => {
                if run_wide.insert(diagnostic) {
                    eprintln!(
                        "note: the start's stop at {} {points} is withdrawn: no claim rests \
                         on it (start-phase, not refuted, the end keeps the definedness)",
                        if points.single().is_some() {
                            "the parameter"
                        } else {
                            "the parameters together"
                        }
                    );
                }
            }
            BackendDiagnostic::UndefinedInitialInstances { definedness } => {
                if run_wide.insert(diagnostic) {
                    eprintln!(
                        "warning: {}",
                        undefined_initial_instances_message(definedness, result_sort)
                    );
                }
            }
            BackendDiagnostic::SimplificationBudgetExhausted { limit, subject } => {
                let subject = match subject {
                    BudgetSubject::Term => "the term",
                    BudgetSubject::Predicates => "predicates",
                };
                eprintln!(
                    "warning: simplification budget {limit} exhausted while simplifying {subject} on a path to the result at depth {depth}; the result may not be fully simplified"
                );
            }
            BackendDiagnostic::UndecidedCondition {
                rule_id,
                origin,
                reason,
                predicates,
                rule_variables,
            } => eprintln!(
                "warning: {}",
                undecided_condition_message(
                    definition,
                    rule_id,
                    origin.as_ref(),
                    reason,
                    predicates,
                    rule_variables,
                    result_sort,
                    depth
                )
            ),
            BackendDiagnostic::UndecidedPredicate { predicate, reason } => eprintln!(
                "warning: {}",
                undecided_predicate_message(predicate, reason, result_sort, depth)
            ),
            BackendDiagnostic::RuleConditionUnsimplified {
                rule_id,
                origin,
                limit,
            } => eprintln!(
                "warning: {}",
                rule_condition_unsimplified_message(
                    definition,
                    rule_id,
                    origin.as_ref(),
                    *limit,
                    depth
                )
            ),
            BackendDiagnostic::RuleConditionFailed {
                rule_id,
                origin,
                failure,
            } => eprintln!(
                "warning: {}",
                rule_condition_failed_message(definition, rule_id, origin.as_ref(), failure, depth)
            ),
            BackendDiagnostic::UnsupportedHookUnevaluated { hook, reason } => eprintln!(
                "warning: hook {hook} was left unevaluated on a path to the result at depth {depth} ({}); the result may not be fully simplified",
                k_rust_backend::registry_rows::refusal_text(hook, reason)
            ),
            // A reading names no result: recorded for the run's report, and warned of once per
            // run when it is not decided (`super::readings`).
            BackendDiagnostic::ParameterReading(reading) => {
                if run_wide.insert(diagnostic) && super::readings::take(*reading) {
                    eprintln!(
                        "warning: the run took the reading {} of the open parameter {}, its default; under another reading the results may differ (--strict-readings stops at a step depending on {}, taking no reading of it)",
                        reading.reading, reading.parameter, reading.parameter
                    );
                }
            }
        }
    }
}

fn captured_stdout_buffer(finals: &[&ExecutionLeaf]) -> Result<Vec<u8>, io::Error> {
    let details = finals
        .iter()
        .map(|leaf| {
            (
                leaf.pattern.constraints.len(),
                stdout_stream_buffers(&leaf.pattern.term),
            )
        })
        .collect::<Vec<_>>();
    let valid_shape =
        finals.len() == 1 && finals[0].pattern.constraints.is_empty() && details[0].1.len() == 1;
    if !valid_shape {
        let summary = details
            .iter()
            .map(|(constraints, buffers)| {
                format!(
                    "constraints={constraints}, stdout stream buffers={}",
                    buffers.len()
                )
            })
            .collect::<Vec<_>>()
            .join("; ");
        return Err(io::Error::other(format!(
            "captured output requires exactly one execution leaf, unconstrained and with exactly one stdout stream buffer; found {} {}{}{}",
            finals.len(),
            if finals.len() == 1 { "leaf" } else { "leaves" },
            if summary.is_empty() { "" } else { ": " },
            summary,
        )));
    }
    let leaf = finals[0];
    // A terminal leaf whose state's claim a strict run stopped at an open point is the user's
    // stop, but not a complete answer: the bytes would be read as the run's output while the
    // state reached rests on that point (named in the refusal).
    if !matches!(
        leaf.halt_reason,
        HaltReason::Stuck | HaltReason::TerminalRule { open: None, .. }
    ) {
        return Err(io::Error::other(format!(
            "captured output requires one complete terminal execution leaf; leaf halted at depth {}: {}",
            leaf.depth,
            leaf.halt_reason.at(&leaf.pattern.term.sort())
        )));
    }
    details[0].1[0].clone().map_err(|character| {
        io::Error::other(format!(
            "captured output writes each character of the stdout stream buffer as one byte, its code point; the buffer holds U+{:04X}, which is above 255 and no byte",
            u32::from(character)
        ))
    })
}

/// The console bytes of a `stdout` stream buffer, or the first character that is no byte.
type StdoutBuffer = Result<Vec<u8>, char>;

fn stdout_stream_buffers(term: &Term) -> Vec<StdoutBuffer> {
    fn visit(term: &Term, memo: &mut HashMap<Term, Vec<StdoutBuffer>>) -> Vec<StdoutBuffer> {
        if let Some(buffers) = memo.get(term) {
            return buffers.clone();
        }
        let mut buffers = Vec::new();
        match term.kind() {
            TermKind::Application { arguments, .. } => {
                if let Some(buffer) = stdout_stream_buffer(External::Term(term)) {
                    buffers.push(buffer);
                }
                for argument in arguments {
                    buffers.extend(visit(argument, memo));
                }
            }
            TermKind::Injection { term, .. } => buffers.extend(visit(term, memo)),
            TermKind::Map { entries, rest, .. } => {
                for (key, value) in entries {
                    buffers.extend(visit(key, memo));
                    buffers.extend(visit(value, memo));
                }
                if let Some(rest) = rest {
                    buffers.extend(visit(rest, memo));
                }
            }
            TermKind::List {
                definition,
                heads,
                rest,
            } => {
                for head in heads {
                    if let Some(buffer) =
                        stdout_stream_buffer(External::Element(&definition.symbols.element, head))
                    {
                        buffers.push(buffer);
                    }
                    buffers.extend(visit(head, memo));
                }
                if let Some((middle, tails)) = rest {
                    buffers.extend(visit(middle, memo));
                    for tail in tails {
                        if let Some(buffer) = stdout_stream_buffer(External::Element(
                            &definition.symbols.element,
                            tail,
                        )) {
                            buffers.push(buffer);
                        }
                        buffers.extend(visit(tail, memo));
                    }
                }
            }
            TermKind::Set {
                definition,
                elements,
                rest,
            } => {
                for element in elements {
                    if let Some(buffer) = stdout_stream_buffer(External::Element(
                        &definition.symbols.element,
                        element,
                    )) {
                        buffers.push(buffer);
                    }
                    buffers.extend(visit(element, memo));
                }
                if let Some(rest) = rest {
                    buffers.extend(visit(rest, memo));
                }
            }
            // The previous KORE-pattern visitor did not descend through an And node.
            TermKind::And(..) | TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        }
        memo.insert(term.clone(), buffers.clone());
        buffers
    }

    visit(term, &mut HashMap::new())
}

fn stdout_stream_buffer<'a, S: PatternSource<'a>>(pattern: S) -> Option<StdoutBuffer> {
    let PatternNode::Application { symbol, arguments } = pattern.node() else {
        return None;
    };
    if !symbol.name.starts_with("Lbl'-LT-'")
        || !symbol.name.contains("'-GT-'")
        || arguments.len() != 1
    {
        return None;
    }
    let items = stream_list_items(arguments.into_iter().next()?)?;
    let [descriptor, mode, buffer] = items.as_slice() else {
        return None;
    };
    if !is_stream_descriptor(descriptor.clone(), "Lbl'Hash'ostream", "SortInt", "1")
        || !domain_value(unwrap_injections(mode.clone()), "SortString", "off")
    {
        return None;
    }
    stream_buffer(buffer.clone())
}

fn stream_list_items<'a, S: PatternSource<'a>>(pattern: S) -> Option<Vec<S>> {
    fn append<'a, S: PatternSource<'a>>(pattern: S, items: &mut Vec<S>) -> bool {
        let PatternNode::Application { symbol, arguments } = unwrap_injections(pattern).node()
        else {
            return false;
        };
        if symbol.name == "Lbl'Unds'List'Unds'" && arguments.len() == 2 {
            append(arguments[0].clone(), items) && append(arguments[1].clone(), items)
        } else if symbol.name == "LblListItem" && arguments.len() == 1 {
            items.push(arguments[0].clone());
            true
        } else {
            false
        }
    }

    let mut items = Vec::new();
    append(pattern, &mut items).then_some(items)
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "PatternNode is syntax; only the listed variants are special here"
)]
fn unwrap_injections<'a, S: PatternSource<'a>>(mut pattern: S) -> S {
    loop {
        match pattern.clone().node() {
            PatternNode::Application { symbol, arguments }
                if symbol.name == "inj" && arguments.len() == 1 =>
            {
                pattern = arguments[0].clone();
            }
            _ => return pattern,
        }
    }
}

fn domain_value<'a, S: PatternSource<'a>>(pattern: S, sort_name: &str, expected: &str) -> bool {
    matches!(pattern.node(), PatternNode::DomainValue { sort, value }
        if matches!(sort.as_ref(), KoreSort::Application { name, arguments }
            if name == sort_name && arguments.is_empty())
        && value.as_utf8().ok() == Some(expected))
}

fn is_stream_descriptor<'a, S: PatternSource<'a>>(
    pattern: S,
    symbol_prefix: &str,
    sort_name: &str,
    value: &str,
) -> bool {
    let PatternNode::Application { symbol, arguments } = unwrap_injections(pattern).node() else {
        return false;
    };
    symbol.name.starts_with(symbol_prefix)
        && arguments.len() == 1
        && domain_value(unwrap_injections(arguments[0].clone()), sort_name, value)
}

fn stream_buffer<'a, S: PatternSource<'a>>(pattern: S) -> Option<StdoutBuffer> {
    let PatternNode::Application { symbol, arguments } = unwrap_injections(pattern).node() else {
        return None;
    };
    if !symbol.name.starts_with("Lbl'Hash'buffer") || arguments.len() != 1 {
        return None;
    }
    let PatternNode::Application {
        symbol: sequence,
        arguments: sequence_arguments,
    } = unwrap_injections(arguments[0].clone()).node()
    else {
        return None;
    };
    if sequence.name != "kseq" || sequence_arguments.len() != 2 {
        return None;
    }
    let PatternNode::Application {
        symbol: terminator,
        arguments: terminator_arguments,
    } = sequence_arguments[1].clone().node()
    else {
        return None;
    };
    if terminator.name != "dotk" || !terminator_arguments.is_empty() {
        return None;
    }
    domain_value_bytes(
        unwrap_injections(sequence_arguments[0].clone()),
        "SortString",
    )
}

/// The console bytes of a `String` buffer: each character is one byte, its code point, as
/// `IO.write` writes it, or the first code point above 255, which is no byte; `None` when the
/// pattern is no domain value of `sort_name`.
fn domain_value_bytes<'a, S: PatternSource<'a>>(
    pattern: S,
    sort_name: &str,
) -> Option<StdoutBuffer> {
    let PatternNode::DomainValue { sort, value } = pattern.node() else {
        return None;
    };
    if !matches!(sort.as_ref(), KoreSort::Application { name, arguments }
        if name == sort_name && arguments.is_empty())
    {
        return None;
    }
    Some(
        value
            .as_utf8()
            .ok()?
            .chars()
            .map(|character| u8::try_from(u32::from(character)).map_err(|_| character))
            .collect(),
    )
}

impl Backend {
    /// `krust krun`'s run driver. Its error is for printing: a stop the operation boundary of
    /// [`Backend::with_solver`] observes (a request cancelled before it starts, or a failed
    /// solver prelude) is a [`BackendError`] that keeps its [`StopCause`], but
    /// a stop during the run (a leaf that fails the run, or a stopped match-target or pattern
    /// simplification) is text. A host that acts on a stop uses [`Backend::execute_kore`] or
    /// [`Backend::search_kore`] and [`BackendError::stop_cause`].
    pub fn run_cli(
        &mut self,
        module: Option<&str>,
        initial: Vec<Pattern>,
        options: BackendRunOptions,
    ) -> Result<BackendRunOutput, Box<dyn Error>> {
        // A "no model" or "possibly no model" answer, and a refusal at the whole text, is no
        // failure: it keeps its type, by which `main` gives it its own status ([`NoModel::exit`],
        // [`UNDECIDED_TEXT_EXIT`]).
        let mut withheld = None;
        let result = self.with_solver(module, |definition, solver| {
            run_backend_with_solver(definition, solver, initial, options).map_err(|error| {
                let message = error.to_string();
                if error.is::<NoModel>() || error.is::<UndecidedText>() {
                    withheld = Some(error);
                }
                BackendError::new(message)
            })
        });
        match (result, withheld) {
            (Err(_), Some(found)) => Err(found),
            (result, _) => result.map_err(Into::into),
        }
    }

    /// The executable patterns of the file `path`, for a run of a program, with their literals
    /// whose element the definition leaves open, as written, which the run marks
    /// ([`BackendRunOptions::request_literals`]).
    pub fn load_patterns(
        &mut self,
        module: Option<&str>,
        path: &Path,
        purpose: &str,
    ) -> Result<ExecutablePatterns, BackendError> {
        self.with_solver(module, |definition, _| {
            load_backend_patterns(definition, path, purpose)
                .map_err(|error| BackendError::new(error.to_string()))
        })
    }

    /// [`Self::load_patterns`] for a pattern already decoded: verify `syntax` as an executable
    /// pattern of the definition of `module` and internalize its disjuncts, for a run of a
    /// program, with their open literals.
    ///
    /// The internal patterns are as deep as `syntax`, and so are the passes that later execute
    /// or drop them, so a caller runs this and everything it does with the result on the stack
    /// `BackendDefinition::operation_depth` measures for `syntax`.
    pub fn internalize_executable(
        &mut self,
        module: Option<&str>,
        syntax: &KorePattern,
    ) -> Result<ExecutablePatterns, BackendError> {
        self.with_solver(module, |definition, _| {
            internalize_executable(definition, syntax)
                .map_err(|error| BackendError::new(error.to_string()))
        })
    }
}

/// What a run states when every initial state had no instance before any step, so its empty
/// result is not one the rules produced: the constraints of its variables, or a function it
/// applies (a refuted `#let` in a function's equation among them), left it no instance.
const INITIAL_BOTTOM_WARNING: &str = "warning: the initial configuration simplified to \\bottom before any rewrite step; check the configuration variables and the functions it applies";

/// The executable patterns of a request for a run of a program, with their literals whose
/// element the definition leaves open, as written, which the run marks
/// ([`BackendRunOptions::request_literals`]).
pub type ExecutablePatterns = (Vec<Pattern>, Vec<std::sync::Arc<str>>);

/// What a run's initial patterns read (their open literals, the readings their start rests on),
/// then what its target reads that is not among them.
fn joined_literals<T: Clone + PartialEq>(initial: &[T], target: &[T]) -> Vec<T> {
    let mut literals = initial.to_vec();
    literals.extend(
        target
            .iter()
            .filter(|literal| !initial.contains(literal))
            .cloned(),
    );
    literals
}

/// Run a program: `krun` and `kore-exec`, search included. The whole run is an execution
/// (`EvaluationMode::Execution`): the engine's execution or search, and the facade's work on its
/// result after the engine returned (the exit code, matching the target).
fn run_backend_with_solver(
    backend: &BackendDefinition,
    solver: &dyn SmtSolver,
    initial: Vec<Pattern>,
    options: BackendRunOptions,
) -> Result<BackendRunOutput, Box<dyn Error>> {
    with_evaluation(EvaluationMode::Execution, || {
        run_backend_in_execution(backend, solver, initial, options)
    })
}

impl TextAnswer {
    /// `run`, with every state a run inside it visits watched against the coverages
    /// [`Self::coverage_met`] (NJCOV-3; `crate::whole_text::state_watch`), and this answer once it
    /// is done: refused by the first coverage a state met, whose path ended there, as [`met_in`]
    /// refuses by one an end holds. The caller answers by the answer returned, never by the run's
    /// result alone, which lacks the paths the watch ended. Where the text is refused already or
    /// no coverage is watched, `run` runs unwatched and the answer is this one.
    pub fn watching<T>(&self, run: impl FnOnce() -> T) -> (T, TextAnswer) {
        let mut text = self.clone();
        if text.undecided.is_some() || text.coverage_met.is_empty() {
            return (run(), text);
        }
        let (watch, found) = crate::whole_text::state_watch(
            text.coverage_met
                .iter()
                .map(|(watch, _, _)| watch.clone())
                .collect(),
        );
        let output = k_rust_backend::rewrite::state_watch::watching(watch, run);
        let found = found.borrow_mut().take();
        if let Some((index, sentence)) = found {
            let (_, strict_stop, records) = &text.coverage_met[index];
            let (strict_stop, records) =
                coverage_resting(&sentence, strict_stop.as_ref(), *records);
            text.coverage_found(sentence, strict_stop, records);
        }
        (output, text)
    }

    /// Refuse by the coverage `sentence` a state of the run met, with the strict stop its
    /// refusal takes, recording kk:t396-ctor-attribute-alone's constructors-unless-equated where
    /// `records` ([`Self::coverage_met`]).
    fn coverage_found(
        &mut self,
        sentence: crate::whole_text::UndecidedSentence,
        strict_stop: Option<Vec<&'static str>>,
        records: bool,
    ) {
        if records {
            let reading = crate::direct_answer::CONSTRUCTORS_UNLESS_EQUATED;
            super::readings::take(reading);
            if !self.readings.contains(&reading) {
                self.readings.push(reading);
            }
        }
        self.undecided = Some(UndecidedText {
            sentence,
            over: None,
            strict_stop,
            value_count: Vec::new(),
        });
    }
}

/// The strict stop and the record a coverage `sentence` a watch found takes, of the `stop` and
/// `records` its watch carries ([`TextAnswer::coverage_met`]): only where the decision rests on
/// kk:t396-ctor-attribute-alone's default no junk, its form
/// [`crate::whole_text::UndecidedForm::NoJunkCoverageByConstructors`]. One resting on written
/// sentences alone takes neither and refuses in both modes. Keyed on what the decision rests on,
/// the same mid-run ([`TextAnswer::watching`]) and at an end ([`met_in`]) (lane STRICTREST,
/// k-rust-a8's ruling of 2026-12-05).
fn coverage_resting(
    sentence: &crate::whole_text::UndecidedSentence,
    stop: Option<&Vec<&'static str>>,
    records: bool,
) -> (Option<Vec<&'static str>>, bool) {
    let by_constructors =
        sentence.form == crate::whole_text::UndecidedForm::NoJunkCoverageByConstructors;
    (
        stop.filter(|_| by_constructors).cloned(),
        records && by_constructors,
    )
}

/// The text's answer `text` once the run reached `states`: a no-junk bound that bears on a symbol
/// only where the run meets it (KCore's demand route, NJONE-9 (2); [`TextAnswer::met_by`]) refuses
/// where a state holds an application of the symbol, in its term or its constraints, which the
/// run left unevaluated: nothing determined it there.
///
/// A no-junk coverage at a symbol the run may compute ([`TextAnswer::coverage_met`],
/// NJCOV-2 (1)) refuses likewise where a state holds an application of the symbol at a covered
/// position, read over the state's term and constraints as KORE patterns, a deferred
/// definedness atom's excepted (`crate::whole_text::coverage_reads`).
///
/// That filter is the coverage read's alone: the no-junk bound's read (`run_met`) still reads
/// every constraint, a deferred definedness atom's subject included, so an application there
/// refuses the bound. That can only refuse more than the coverage read's argument requires (an
/// atom left open carries its own short-circuit reading, which keeps the run undecided).
pub fn met_in<'a>(text: &TextAnswer, states: impl IntoIterator<Item = &'a Pattern>) -> TextAnswer {
    let mut text = text.clone();
    if text.run_met.is_empty() && (text.coverage_met.is_empty() || text.undecided.is_some()) {
        return text;
    }
    let states: Vec<&Pattern> = states.into_iter().collect();
    if text.undecided.is_none() && !text.coverage_met.is_empty() {
        let mut externalized = Vec::new();
        for state in &states {
            externalized.push(k_rust_backend::externalize::term(&state.term));
            for predicate in state
                .constraints
                .iter()
                .filter(|p| crate::whole_text::coverage_reads(p))
            {
                predicate.visit_terms(&mut |term| {
                    externalized.push(k_rust_backend::externalize::term(term));
                });
            }
        }
        let met = text.coverage_met.iter().find_map(|(watch, stop, records)| {
            watch.met_in(&externalized).map(|sentence| {
                let (stop, records) = coverage_resting(&sentence, stop.as_ref(), *records);
                (sentence, stop, records)
            })
        });
        if let Some((sentence, strict_stop, records)) = met {
            text.coverage_found(sentence, strict_stop, records);
            return text;
        }
    }
    if text.run_met.is_empty() {
        return text;
    }
    let mut met: HashSet<String> = HashSet::new();
    for state in states {
        state.term.visit_symbols(&mut |symbol| {
            met.insert(symbol.name.to_string());
        });
        for predicate in &state.constraints {
            predicate.visit_terms(&mut |term| {
                term.visit_symbols(&mut |symbol| {
                    met.insert(symbol.name.to_string());
                });
            });
        }
    }
    text.met_by(|name| met.contains(name))
}

fn run_backend_in_execution(
    backend: &BackendDefinition,
    solver: &dyn SmtSolver,
    initial: Vec<Pattern>,
    options: BackendRunOptions,
) -> Result<BackendRunOutput, Box<dyn Error>> {
    let Some(first_initial) = initial.first() else {
        return Err(io::Error::other("initial pattern has no live disjuncts").into());
    };
    let output_sort = externalize::sort(&first_initial.term.sort());
    // The text's answer: its "no model" stands before every answer below, and its refusal before
    // every one but a decided "no model" ([`withheld`]).
    let text = options.text;
    let mut match_target = options.match_target;
    if let Some(search) = options.search {
        if options.stop_leaves.is_some() {
            return Err(io::Error::other("--stop-leaves is only supported for execution").into());
        }
        let target = match match_target.take() {
            Some(target) => target,
            None => match search.pattern {
                Some(path) => load_backend_target(backend, &path, "search")?,
                None => BackendMatchTarget {
                    pattern: default_search_pattern(&initial)
                        .ok_or_else(|| io::Error::other("initial pattern has no live disjuncts"))?,
                    generated_anonymous_variables: BTreeSet::new(),
                    request_names: RequestNames::default(),
                    request_literals: Vec::new(),
                    readings: Vec::new(),
                },
            },
        };
        // Every state the search visits is watched for a coverage it meets (NJCOV-3).
        let (result, text) = text.watching(|| {
            search_pattern_disjunction_with_solver(
                backend,
                initial,
                &target.pattern,
                SearchOptions {
                    search_type: search.search_type,
                    max_depth: options.depth,
                    max_breadth: options.breadth_limit,
                    max_results: search.bound,
                    max_simplification_iterations: options.max_simplification_iterations,
                    request_names: target.request_names.clone(),
                    evaluation: EvaluationMode::Execution,
                    request_literals: joined_literals(
                        &options.request_literals,
                        &target.request_literals,
                    ),
                    // Every match rests on the readings the target is the target under, as on those
                    // of the start, so the search takes them at its start.
                    start_readings: joined_literals(&options.start_readings, &target.readings),
                    // The output below reads each match's substitution, constraints, pattern, depth
                    // and diagnostics, and an incomplete entry's description; none reads a trace.
                    retain_trace: false,
                    reading_mode: options.reading_mode,
                    named_readings: options.named_readings.clone(),
                },
                solver,
            )
        });
        for effect in &result.effects {
            match effect {
                BuiltinEffect::UserLog(message) => eprintln!("{message}"),
            }
        }
        // Depth and result bounds are limits the user asked for, not engine failures: the
        // states found are still valid answers, so report the truncation and succeed.
        match &result.end {
            SearchEnd::ResultBound(_) => {
                eprintln!("search stopped at the requested result bound; further results may exist")
            }
            // Nothing remained, or the breadth frontier or the stopped state is an entry of
            // `incomplete`, classified below.
            SearchEnd::Exhausted(_) | SearchEnd::BreadthBound(_) | SearchEnd::Stopped(_) => {}
        }
        // The states the search found are those it met (NJONE-9 (2)).
        let text = met_in(
            &text,
            result.matches.iter().map(|matched| &matched.state.pattern),
        );
        if let Some(incomplete) = result.incomplete.iter().find(|incomplete| {
            search_incomplete_disposition(incomplete) == IncompleteDisposition::Failure
        }) {
            record_readings(
                result.matches.iter().flat_map(|matched| {
                    matched.state.diagnostics.iter().chain(&matched.diagnostics)
                }),
            );
            // A path the definition contradicts itself on is reached by no model, whatever the
            // search left undone elsewhere: the answer is no model. A text refused as a whole
            // is refused whatever the search left undone.
            if let Some(withheld) = withheld(&result.contradicted_claims, &text) {
                return Err(withheld);
            }
            return Err(io::Error::other(format!(
                "in-process backend search was incomplete: {}",
                incomplete
            ))
            .into());
        }
        if result.initial_bottom {
            eprintln!("{INITIAL_BOTTOM_WARNING}");
        }
        let mut run_wide = HashSet::new();
        for matched in &result.matches {
            report_diagnostics(
                backend,
                matched.state.diagnostics.iter().chain(&matched.diagnostics),
                &matched.state.pattern.term.sort(),
                matched.state.depth,
                &mut run_wide,
            );
        }
        report_unprinted_marks(backend, &result.implementation_chosen_values, &run_wide);
        report_unprinted_claims(&result.contradicted_claims, &run_wide);
        // A depth-bound entry is the user's limit and lists no result; where a strict search
        // stopped the claim of the term its state reached at an open point (a `=>!` result only
        // the bound selects is that claim), the note names the point, so that the reader learns
        // why no result stands for that state.
        for incomplete in &result.incomplete {
            if let IncompleteSearch::DepthBound {
                state,
                open: Some(reason),
            } = incomplete
            {
                eprintln!(
                    "warning: search reached the depth bound at depth {}; the term the state reached rests on an open point, listed as no result: {}",
                    state.depth,
                    reason.at(&state.pattern.term.sort())
                );
            }
        }
        // The claims' warnings are printed; no match is (`NoModel`, `UndecidedText`).
        if let Some(withheld) = withheld(&result.contradicted_claims, &text) {
            return Err(withheld);
        }
        // The output is one pattern, which has no place for the wire's per-state mark
        // (`wire::UnwritableOutput`): a matched state holding a collection value with no writing
        // in the text's symbols would be written with a plain symbol that states another value,
        // so the search refuses rather than print it.
        if let Some(value) = result
            .matches
            .iter()
            .find_map(|matched| backend.unwritable_value(&matched.state.pattern))
        {
            return Err(unwritable_refusal("a search result", &value).into());
        }
        return Ok(BackendRunOutput {
            pattern: RunPattern::Matches(search_output(
                &result,
                &output_sort,
                &target.generated_anonymous_variables,
                &options.function_symbols,
            )),
            exit_code: 0,
            captured_stdout: None,
            live_transcript: None,
        });
    }
    let execution_options = ExecutionOptions {
        max_depth: options.depth,
        max_breadth: options.breadth_limit,
        max_simplification_iterations: options.max_simplification_iterations,
        mode: options.strategy,
        branch_mode: if options.execute_to_branch {
            ExecutionBranchMode::StopAtBranch
        } else {
            ExecutionBranchMode::ExploreAll
        },
        cut_point_rules: options.cut_point_rules,
        terminal_rules: options.terminal_rules,
        step_timeout: options.step_timeout,
        moving_average_timeout: options.moving_average_timeout,
        retain_trace: false,
        // Executing and then matching a target is one request: no name the execution mints is
        // spelled like a variable of the target either.
        request_names: match_target
            .as_ref()
            .map(|target| {
                let mut names = RequestNames::of(&[&target.pattern]);
                names.extend(&target.request_names);
                names
            })
            .unwrap_or_default(),
        // A run of a program: `Default` is a request whose states a proof may read.
        evaluation: EvaluationMode::Execution,
        request_literals: joined_literals(
            &options.request_literals,
            match_target
                .as_ref()
                .map_or(&[][..], |target| &target.request_literals),
        ),
        // The match of the final states against the target rests on the readings the target is
        // the target under, so every path takes them, as it takes the target's literals.
        start_readings: joined_literals(
            &options.start_readings,
            match_target
                .as_ref()
                .map_or(&[][..], |target| &target.readings),
        ),
        reading_mode: options.reading_mode,
        named_readings: options.named_readings.clone(),
        ..ExecutionOptions::default()
    };
    let live_io = options.execution_input.is_some();
    // Every state the run visits is watched for a coverage it meets (NJCOV-3).
    let ((execution, initial_simplification), text) = text.watching(|| {
        if let Some(input) = options.execution_input {
            execute_disjunction_with_solver_and_io_state_and_observer_with_initial_status(
                backend,
                initial,
                execution_options,
                solver,
                ExecutionIoState::new(input),
                |effect| match effect {
                    BuiltinEffect::UserLog(message) => eprintln!("{message}"),
                },
            )
        } else {
            execute_disjunction_with_solver_and_observer_with_initial_status(
                backend,
                initial,
                execution_options,
                solver,
                |effect| match effect {
                    BuiltinEffect::UserLog(message) => eprintln!("{message}"),
                },
            )
        }
    });
    // Every leaf the run reached is a state it met (NJONE-9 (2)), but one whose halt stopped its
    // normalization and leaves the run no answer there (`met_at_halt`).
    let text = met_in(
        &text,
        execution
            .leaves
            .iter()
            .filter(|leaf| met_at_halt(&leaf.halt_reason))
            .map(|leaf| &leaf.pattern),
    );
    if let Some(leaf) = execution
        .leaves
        .iter()
        .find(|leaf| match &leaf.halt_reason {
            HaltReason::Stopped(cause) => stop_fails_the_run(cause),
            HaltReason::Indeterminate(_) | HaltReason::Simplification(_) => true,
            HaltReason::Stuck
            | HaltReason::Trivial { .. }
            | HaltReason::Vacuous { .. }
            | HaltReason::StopUndecided { .. }
            | HaltReason::ProbeDifference { .. }
            | HaltReason::ProbeDone { .. }
            | HaltReason::ProbeMark { .. }
            // The bound, terminal or cut-point rule, or the branch, the user asked the run to
            // stop at, whether or not a strict run stopped its state's claim at an open point
            // (`open`, noted below): the stop stays the user's, never a failure (ruling a8,
            // 2026-12-02).
            | HaltReason::Branch { .. }
            | HaltReason::CutPointRule { .. }
            | HaltReason::TerminalRule { .. }
            | HaltReason::DepthBound { .. }
            | HaltReason::BreadthBound
            | HaltReason::WorkBound => false,
        })
    {
        record_readings(execution.leaves.iter().flat_map(|leaf| &leaf.diagnostics));
        // A path the definition contradicts itself on is reached by no model, whatever another
        // leaf left undecided: the answer is no model. A text refused as a whole is refused
        // whatever a leaf left undecided.
        if let Some(withheld) = withheld(&execution.contradicted_claims, &text) {
            return Err(withheld);
        }
        let sort = leaf.pattern.term.sort();
        let reason = leaf.halt_reason.at(&sort);
        return Err(io::Error::other(format!(
            "in-process backend halted at depth {}: {reason}",
            leaf.depth
        ))
        .into());
    }
    let mut run_wide = HashSet::new();
    for leaf in &execution.leaves {
        report_diagnostics(
            backend,
            &leaf.diagnostics,
            &leaf.pattern.term.sort(),
            leaf.depth,
            &mut run_wide,
        );
    }
    report_unprinted_marks(backend, &execution.implementation_chosen_values, &run_wide);
    report_unprinted_claims(&execution.contradicted_claims, &run_wide);
    // A depth-bound, terminal, cut-point or branch state a strict run stopped the claim of at an
    // open point is printed with the others, as the state the user's stop made; the note names
    // the point its claim rests on.
    for leaf in &execution.leaves {
        if let HaltReason::DepthBound { open: Some(_) }
        | HaltReason::TerminalRule { open: Some(_), .. }
        | HaltReason::CutPointRule { open: Some(_), .. }
        | HaltReason::Branch { open: Some(_), .. } = &leaf.halt_reason
        {
            eprintln!(
                "warning: execution state at depth {}: {}",
                leaf.depth,
                leaf.halt_reason.at(&leaf.pattern.term.sort())
            );
        }
    }
    // The claims' warnings are printed; no final state is, nor the `--stop-leaves` file, the
    // captured output, the exit code or the `--pattern` match, each of which reads the finals
    // (`NoModel`, `UndecidedText`).
    if let Some(withheld) = withheld(&execution.contradicted_claims, &text) {
        return Err(withheld);
    }
    // The output is one pattern, the `\or` of the finals (or the `--pattern` match of them, or
    // the `--stop-leaves` file of the depth-bounded ones), which has no place for the wire's
    // per-state mark (`wire::UnwritableOutput`): a final holding a collection value with no
    // writing in the text's symbols would be written with a plain symbol that states another
    // value, so the run refuses rather than print it. A `trivial` or `vacuous` leaf is no final
    // and is not printed.
    if let Some(value) = execution
        .leaves
        .iter()
        .filter(|leaf| {
            !matches!(
                leaf.halt_reason,
                HaltReason::Trivial { .. } | HaltReason::Vacuous { .. }
            )
        })
        .find_map(|leaf| backend.unwritable_value(&leaf.pattern))
    {
        return Err(unwritable_refusal("an execution final", &value).into());
    }
    if let Some(path) = options.stop_leaves {
        let depth_bounded = execution
            .leaves
            .iter()
            .filter(|leaf| matches!(leaf.halt_reason, HaltReason::DepthBound { .. }))
            .collect::<Vec<_>>();
        let sort = depth_bounded
            .first()
            .map(|leaf| externalize::sort(&leaf.pattern.term.sort()))
            .unwrap_or_else(|| output_sort.clone());
        let printable = depth_bounded
            .into_iter()
            .map(|leaf| externalize::Printable::pattern(&leaf.pattern))
            .collect::<Vec<_>>();
        let leaves = printable
            .iter()
            .map(|leaf| External::Constrained(leaf.source()))
            .collect::<Vec<_>>();
        // The `\or` of the leaves (of any number), rendered into the file as it is produced from
        // the leaves' terms, so that neither the text nor the KORE tree is held whole.
        let marker = External::Connective {
            and: false,
            shape: externalize::ConjunctionShape::Flat,
            sort: &sort,
            operands: &leaves,
        };
        let mut file = io::BufWriter::with_capacity(1 << 20, fs::File::create(path)?);
        KorePrinter::pretty(100).write_source(marker, &mut file)?;
        file.into_inner().map_err(io::IntoInnerError::into_error)?;
    }
    let final_sort = execution
        .leaves
        .first()
        .map(|leaf| externalize::sort(&leaf.pattern.term.sort()))
        .unwrap_or_else(|| output_sort.clone());
    let initial_is_bottom = initial_simplification.simplified_to_bottom();
    let finals = execution
        .leaves
        .iter()
        .filter(|leaf| {
            !matches!(
                leaf.halt_reason,
                HaltReason::Trivial { .. } | HaltReason::Vacuous { .. }
            )
        })
        .collect::<Vec<_>>();
    let captured_stdout = options
        .capture_stdout
        .then(|| captured_stdout_buffer(&finals))
        .transpose()?;
    let live_transcript = if live_io {
        match execution.leaves.as_slice() {
            [leaf] => Some(leaf.io.transcript().to_vec()),
            leaves if leaves.iter().all(|leaf| leaf.io.transcript().is_empty()) => Some(Vec::new()),
            leaves => {
                return Err(io::Error::other(format!(
                    "--io on cannot select console output from {} retained execution traces",
                    leaves.len()
                ))
                .into());
            }
        }
    } else {
        None
    };
    let (exit_code, exit_readings) = exit_code_of(
        backend,
        solver,
        &finals,
        options.max_simplification_iterations,
        options.reading_mode,
        &options.named_readings,
    )?;
    // The readings the exit code rests on are the run's: recorded, and warned of, as the run's
    // own are.
    let exit_readings = exit_readings
        .into_iter()
        .map(BackendDiagnostic::ParameterReading)
        .collect::<Vec<_>>();
    // Readings are taken only by an evaluation over a final state, whose sort a reading's
    // report does not read.
    if let Some(leaf) = finals.first() {
        let sort = leaf.pattern.term.sort();
        report_diagnostics(backend, &exit_readings, &sort, 0, &mut run_wide);
    }
    if initial_is_bottom {
        eprintln!("{INITIAL_BOTTOM_WARNING}");
    } else if finals.is_empty()
        && execution.leaves.iter().all(|leaf| {
            matches!(
                leaf.halt_reason,
                HaltReason::Trivial { .. } | HaltReason::Vacuous { .. }
            )
        })
    {
        for leaf in &execution.leaves {
            let result_sort = leaf.pattern.term.sort();
            match &leaf.halt_reason {
                HaltReason::Trivial {
                    depth,
                    rule_id,
                    label,
                    obligation,
                    ..
                } => {
                    let obligation = KorePrinter::compact()
                        .print_pattern(&externalize::ml_pattern(obligation, &result_sort));
                    if let Some(rule) = label.as_ref().or(rule_id.as_ref()) {
                        eprintln!(
                            "warning: execution ended with no successor at depth {depth}: rule {rule} applied with an undefined result; refuted obligation {obligation}"
                        );
                    } else {
                        eprintln!(
                            "warning: execution ended with no successor at depth {depth}: the result simplified to bottom; refuted obligation {obligation}"
                        );
                    }
                }
                HaltReason::Vacuous {
                    depth,
                    rule_id,
                    label,
                    constraint,
                    ..
                } => {
                    let constraint = KorePrinter::compact()
                        .print_pattern(&externalize::ml_pattern(constraint, &result_sort));
                    if let Some(rule) = label.as_ref().or(rule_id.as_ref()) {
                        eprintln!(
                            "warning: execution ended with no successor at depth {depth}: rule {rule} applied with a false path constraint; refuted obligation {constraint}"
                        );
                    } else {
                        eprintln!(
                            "warning: execution ended with no successor at depth {depth}: the path constraint is false; refuted obligation {constraint}"
                        );
                    }
                }
                HaltReason::Stopped(_)
                | HaltReason::Stuck
                | HaltReason::Branch { .. }
                | HaltReason::CutPointRule { .. }
                | HaltReason::TerminalRule { .. }
                | HaltReason::StopUndecided { .. }
                | HaltReason::ProbeDifference { .. }
                | HaltReason::ProbeDone { .. }
                | HaltReason::ProbeMark { .. }
                | HaltReason::DepthBound { .. }
                | HaltReason::BreadthBound
                | HaltReason::WorkBound
                | HaltReason::Indeterminate(_)
                | HaltReason::Simplification(_) => {
                    unreachable!("all dropped leaves were checked above")
                }
            }
            // A halt's contradicted claim, its cause, is one of the run's records, whose
            // warnings were printed above.
        }
    }
    if let Some(target) = match_target {
        let subjects = finals
            .iter()
            .map(|leaf| leaf.pattern.clone())
            .collect::<Vec<_>>();
        // The match of the final states is part of the run's answer, so it reads the
        // registry's open parameters as the run's steps do, in a scope of the run's mode (the
        // run's own has closed): a default run takes a parameter's default reading and reports
        // it beside the run's other readings, and a strict run stops the match there, taking
        // none. It runs under the run's named readings, as the run's steps did.
        let readings = k_rust_backend::open_point::ReadingScope::enter_named(
            options.reading_mode,
            options.named_readings.clone(),
        );
        let matches = match_disjunction_with_solver(
            backend,
            &target.pattern,
            &subjects,
            SimplificationOptions {
                max_iterations: options.max_simplification_iterations,
                ..SimplificationOptions::default()
            },
            solver,
        )
        .map_err(|stop| io::Error::other(stop.into_cause().to_string()))?;
        let taken = readings
            .readings()
            .into_iter()
            .map(BackendDiagnostic::ParameterReading)
            .collect::<Vec<_>>();
        let opened = readings.opened();
        drop(readings);
        let target_sort = target.pattern.term.sort();
        report_diagnostics(backend, &taken, &target_sort, 0, &mut run_wide);
        let matches = matches.map_err(|error| match opened {
            Some(point) => io::Error::other(format!(
                "the --pattern match of the final states stopped at a match depending on {point}, taking no reading of it: {}",
                error.at(&target_sort)
            )),
            None => pattern_match_error(&error, &target_sort),
        })?;
        return Ok(BackendRunOutput {
            pattern: RunPattern::Matches(pattern_matches_output(
                &matches,
                &output_sort,
                &target.pattern.term.sort(),
                &target.generated_anonymous_variables,
                &options.function_symbols,
            )),
            exit_code,
            captured_stdout,
            live_transcript,
        });
    }
    let states = finals.iter().map(|leaf| leaf.pattern.clone()).collect();
    Ok(BackendRunOutput {
        pattern: RunPattern::States(StatesOutput::new(states, output_sort, final_sort)),
        exit_code,
        captured_stdout,
        live_transcript,
    })
}

/// The refusal of a run whose printed state, `what`, holds `value`, a collection value with no
/// writing in the text's symbols: it names the sort, the role no symbol plays and the entry that
/// rules a symbol plays a role only by the role's hook.
fn unwritable_refusal(what: &str, value: &externalize::UnwritableValue) -> io::Error {
    io::Error::other(format!(
        "{what} holds a value of the collection sort {}, whose writing needs its {}, which no \
         symbol of the signature plays: a symbol plays a role only by the role's hook ({}), so \
         the result has no writing to print",
        externalize::sort(&value.sort),
        value.role,
        super::UNWRITABLE_ENTRY,
    ))
}

/// Whether a stopped execution leaf fails the run. A cancelled request, a spent bound of polls,
/// an exhausted stack, a hook module's exhausted resource and a failed solver prelude leave the
/// state without an answer; a passed
/// step deadline ends only its state under a bound the run was given, so its leaf is printed
/// like the others.
#[deny(clippy::wildcard_enum_match_arm)]
fn stop_fails_the_run(cause: &StopCause) -> bool {
    match cause {
        StopCause::Cancelled
        | StopCause::PollBound(_)
        | StopCause::StackExhausted(_)
        | StopCause::HookExhausted { .. }
        | StopCause::SolverPrelude(_) => true,
        StopCause::Deadline(_) => false,
    }
}

/// Whether a leaf halted for `reason` is a state the run met at an end, where the coverage and
/// the no-junk bound a run meets are read ([`met_in`]).
///
/// Not a leaf whose halt stopped its state before or within its normalization and leaves the run
/// no answer there: a stop that fails the run ([`stop_fails_the_run`]) holds the state as it stood
/// when the stop was observed, a failed simplification the successor as its step built it (or, at
/// an open point, as far as it went), and the work bound the state as taken from the worklist,
/// not normalized. An application there stands unevaluated only because the evaluation had not
/// reached it: the run matched no pattern against it as written, and the halt is what the run
/// answers there. Read as a coverage met, it would mask that halt: every legacy case of the native
/// kore.k, stopped by its poll bound while normalizing a successor whose `convCtx` application was
/// not yet evaluated, refused at that coverage instead of naming the bound. A passed step
/// deadline's leaf is printed like the others and its state may be settled, so it is read as
/// before: a refusal there is sound.
#[deny(clippy::wildcard_enum_match_arm)]
pub fn met_at_halt(reason: &HaltReason) -> bool {
    match reason {
        HaltReason::Stopped(cause) => !stop_fails_the_run(cause),
        HaltReason::Simplification(_) | HaltReason::WorkBound => false,
        HaltReason::Stuck
        | HaltReason::Indeterminate(_)
        | HaltReason::Trivial { .. }
        | HaltReason::Vacuous { .. }
        | HaltReason::StopUndecided { .. }
        | HaltReason::ProbeDifference { .. }
        | HaltReason::ProbeDone { .. }
        | HaltReason::ProbeMark { .. }
        | HaltReason::Branch { .. }
        | HaltReason::CutPointRule { .. }
        | HaltReason::TerminalRule { .. }
        | HaltReason::DepthBound { .. }
        | HaltReason::BreadthBound => true,
    }
}

/// Whether a state a search left unexplored is a limit the user asked for or an engine failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IncompleteDisposition {
    UserLimit,
    Failure,
}

/// Classify one state a search left unexplored.
#[deny(clippy::wildcard_enum_match_arm)]
fn search_incomplete_disposition(incomplete: &IncompleteSearch) -> IncompleteDisposition {
    match incomplete {
        // The run hit the bound the user asked for, whether or not a strict search stopped the
        // claim of the term its state reached at an open point (`open`, noted in the entry's
        // description): the limit stays the user's, never a failure (ruling a8, 2026-12-02).
        IncompleteSearch::DepthBound { .. } => IncompleteDisposition::UserLimit,
        // An exceeded `--breadth` fails the run although it is a limit the user asked for, like
        // `--depth` and `--bound`; this arm is where that decision is made, apart from the
        // engine failures, so that it can be revisited on its own. Its frontier's open points
        // (`open`) change nothing here.
        IncompleteSearch::BreadthBound { .. } => IncompleteDisposition::Failure,
        IncompleteSearch::Indeterminate { .. }
        | IncompleteSearch::Stopped { .. }
        | IncompleteSearch::Simplification { .. }
        | IncompleteSearch::Match { .. }
        | IncompleteSearch::PlacementBound { .. }
        | IncompleteSearch::Smt { .. } => IncompleteDisposition::Failure,
    }
}

/// Match `Kore.Exec.getExitCode` over the merged, non-bottom final configurations, with the
/// readings of open parameters the evaluation took.
///
/// The exit code is part of the run's answer, so its evaluation reads the registry's open
/// parameters as the run's steps do, in a scope of the run's mode `mode` under its named
/// readings `named` (the run's own scope has closed), as the `--pattern` match of the final
/// states does: a default run takes a parameter's default reading, which the caller records
/// beside the run's other readings, so that the exit code and the recorded readings agree; a
/// strict run takes none, and an exit code that depends on one is no answer of the run, so the
/// run fails naming the point (a8's ruling (a) on route 4, 2026-12-04).
fn exit_code_of(
    backend: &BackendDefinition,
    solver: &dyn SmtSolver,
    finals: &[&ExecutionLeaf],
    max_iterations: usize,
    mode: k_rust_backend::open_point::ReadingMode,
    named: &k_rust_backend::open_point::NamedReadings,
) -> Result<(u8, Vec<k_rust_backend::open_point::ParameterReading>), Box<dyn Error>> {
    if backend.symbols().get("LblgetExitCode").is_none() {
        return Ok((0, Vec::new()));
    }
    let scope = k_rust_backend::open_point::ReadingScope::enter_named(mode, named.clone());
    let code = exit_code_in_scope(backend, solver, finals, max_iterations)?;
    if let Some(point) = scope.opened() {
        return Err(io::Error::other(format!(
            "the exit code of the final states stopped at an evaluation depending on {point}, taking no reading of it"
        ))
        .into());
    }
    Ok((code, scope.readings()))
}

/// [`exit_code_of`]'s evaluation, in the scope it opens.
fn exit_code_in_scope(
    backend: &BackendDefinition,
    solver: &dyn SmtSolver,
    finals: &[&ExecutionLeaf],
    max_iterations: usize,
) -> Result<u8, Box<dyn Error>> {
    let Some(symbol) = backend.symbols().get("LblgetExitCode") else {
        return Ok(0);
    };
    let mut results = BTreeSet::new();
    // Invariant: results contains the distinct satisfiable exit values of leaves already visited.
    for leaf in finals {
        let simplified = simplify_pattern_with_solver(
            backend,
            &Pattern {
                term: Term::application(
                    symbol.clone(),
                    Vec::new(),
                    vec![leaf.pattern.term.clone()],
                ),
                constraints: leaf.pattern.constraints.clone(),
            },
            SimplificationOptions {
                max_iterations,
                ..SimplificationOptions::default()
            },
            solver,
        )
        .map_err(|stop| stop.into_cause().to_string())
        .and_then(|simplified| simplified.map_err(|error| error.to_string()))
        .map_err(|error| {
            io::Error::other(format!(
                "could not evaluate getExitCode on a final configuration: {error}"
            ))
        })?;
        if !simplified
            .constraints
            .iter()
            .any(|predicate| matches!(predicate, Predicate::False))
        {
            results.insert(simplified.term);
        }
    }

    let mut distinct = results.into_iter();
    let Some(term) = distinct.next() else {
        return Ok(111);
    };
    if distinct.next().is_some() {
        return Ok(111);
    }
    Ok(term_exit_code(&term).unwrap_or(111))
}

pub fn term_exit_code(term: &Term) -> Option<u8> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !sort.is_builtin(BuiltinSort::Int) {
        return None;
    }
    let value = value.as_utf8().ok()?.parse::<BigInt>().ok()?;
    let modulus = BigInt::from(256_u16);
    (((value % &modulus) + &modulus) % modulus).to_u8()
}

/// The target of a search given no target pattern: one variable, at the sort of the first
/// initial term, that matches every state the search reaches.
///
/// It is spelled `VarResult`, reference krun's KORE spelling of the K variable `Result`, unless a
/// variable of the request (free or bound, in any initial pattern) is already spelled so; then it
/// is `VarResult{N}` for the least `N` that no request variable spells. The target is a pattern
/// of the request, so its variable must be apart from every request variable: one of the same
/// name would be identified with it by the match, or share its printed name at another sort, and
/// the search would answer about other states than those reached.
///
/// `None` when there is no initial pattern.
pub fn default_search_pattern(initial: &[Pattern]) -> Option<Pattern> {
    let sort = initial.first()?.term.sort();
    let request = RequestNames::of(&initial.iter().collect::<Vec<_>>());
    let name = std::iter::once("VarResult".to_owned())
        .chain((0_u64..).map(|index| format!("VarResult{index}")))
        .find(|name| !request.spells(name))?;
    Some(Pattern {
        term: Term::variable(Variable::new(name, sort)),
        constraints: Vec::new(),
    })
}

/// The search target read from `path`, with the spellings of the target as read, which
/// unfolding its aliases may drop from the internalized pattern.
fn load_backend_target(
    definition: &BackendDefinition,
    path: &Path,
    purpose: &str,
) -> Result<BackendMatchTarget, Box<dyn Error>> {
    let input = fs::read(path)?;
    let syntax = decode_kore_syntax(path, purpose, &input)?;
    // The target of a run of a program, which marks an open literal it reads.
    let literals = k_rust_backend::definition::RequestLiterals::new();
    let pattern = definition
        .verify_standalone_pattern(&syntax, &[])?
        .for_execution(&literals)
        .as_match_target()
        .internalize_pattern()?;
    Ok(BackendMatchTarget {
        pattern,
        generated_anonymous_variables: BTreeSet::new(),
        request_names: RequestNames::of_received(&[&syntax]),
        request_literals: literals.to_vec(),
        readings: Vec::new(),
    })
}

fn load_backend_patterns(
    definition: &BackendDefinition,
    path: &Path,
    purpose: &str,
) -> Result<ExecutablePatterns, Box<dyn Error>> {
    let input = fs::read(path)?;
    let syntax = decode_kore_syntax(path, purpose, &input)?;
    internalize_executable(definition, &syntax)
}

fn internalize_executable(
    definition: &BackendDefinition,
    syntax: &KorePattern,
) -> Result<ExecutablePatterns, Box<dyn Error>> {
    let admitted = definition.verify_standalone_pattern(syntax, &[])?;
    definition.validate_executable_pattern(syntax)?;
    let literals = k_rust_backend::definition::RequestLiterals::new();
    let patterns = admitted
        .for_execution(&literals)
        .internalize_disjunction()?;
    Ok((patterns, literals.to_vec()))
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

fn pattern_match_error(error: &PatternMatchError, sort: &Sort) -> io::Error {
    io::Error::other(format!(
        "KORE pattern match was indeterminate: {}",
        error.at(sort)
    ))
}

#[cfg(test)]
mod captured_stdout_tests {
    use std::sync::Arc;

    use k_rust_backend::{
        rewrite::{ExecutionLeaf, HaltReason, Pattern},
        rule::Predicate,
        term::{CollectionSymbols, ListDefinition, MapDefinition, Sort, Symbol, Term},
        transition::ExecutionIoState,
    };

    use super::{captured_stdout_buffer, stdout_stream_buffers};

    fn app(name: &str, arguments: Vec<Term>) -> Term {
        let sort = Sort::simple("SortK");
        let symbol = Symbol::constructor(name, arguments.iter().map(Term::sort).collect(), sort);
        Term::application(Arc::new(symbol), Vec::new(), arguments)
    }

    fn item(term: Term) -> Term {
        app("LblListItem", vec![term])
    }

    fn list(items: Vec<Term>) -> Term {
        let mut items = items.into_iter();
        let first = items.next().unwrap();
        items.fold(first, |left, right| {
            app("Lbl'Unds'List'Unds'", vec![left, right])
        })
    }

    fn stdout_cell(buffer: Term) -> Term {
        app(
            "Lbl'-LT-'output'-GT-'",
            vec![list(vec![
                item(app(
                    "Lbl'Hash'ostream",
                    vec![Term::raw_domain_value(Sort::simple("SortInt"), "1")],
                )),
                item(Term::raw_domain_value(Sort::simple("SortString"), "off")),
                item(buffer),
            ])],
        )
    }

    fn buffer(value: Term) -> Term {
        app(
            "Lbl'Hash'buffer",
            vec![app("kseq", vec![value, app("dotk", vec![])])],
        )
    }

    #[test]
    fn finds_only_well_shaped_stdout_cells_and_preserves_shared_occurrences() {
        let output = stdout_cell(buffer(Term::raw_domain_value(
            Sort::simple("SortString"),
            "\u{0}ok\u{ff}",
        )));
        let shared = app("wrap", vec![output]);
        let doubled = app("pair", vec![shared.clone(), shared]);
        assert_eq!(
            stdout_stream_buffers(&doubled),
            vec![Ok(vec![0, b'o', b'k', 255]); 2]
        );

        let missing = app("other", vec![]);
        let non_list = app("Lbl'-LT-'output'-GT-'", vec![app("other", vec![])]);
        let non_string = stdout_cell(buffer(Term::raw_domain_value(Sort::simple("SortInt"), "2")));
        let non_buffer = stdout_cell(app("other", vec![]));
        for malformed in [missing, non_list, non_string, non_buffer] {
            assert!(stdout_stream_buffers(&malformed).is_empty());
        }
    }

    fn list_definition(element: &str, sort: &str) -> Arc<ListDefinition> {
        Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: format!("Lbl'Stop'{sort}").into(),
                element: element.into(),
                concat: format!("Lbl'Unds'{sort}'Unds'").into(),
            },
            element_sort: Sort::simple("SortKItem"),
            list_sort: format!("Sort{sort}").into(),
            set_kind: k_rust_backend::term::SetSortKind::Library,
        })
    }

    fn map_definition() -> Arc<MapDefinition> {
        Arc::new(MapDefinition {
            symbols: CollectionSymbols {
                unit: "Lbl'Stop'Map".into(),
                element: "Lbl'UndsPipe'-'-GT-Unds'".into(),
                concat: "Lbl'Unds'Map'Unds'".into(),
            },
            key_sort: Sort::simple("SortKItem"),
            value_sort: Sort::simple("SortKItem"),
            map_sort: "SortMap".into(),
            map_kind: k_rust_backend::term::CollectionSortKind::Library,
        })
    }

    /// The three-item stream list `#ostream(1) "off" #buffer(text)` as an internal list.
    fn stream_items(text: &[u8]) -> Term {
        Term::list(
            list_definition("LblListItem", "List"),
            vec![
                app(
                    "Lbl'Hash'ostream",
                    vec![Term::raw_domain_value(Sort::simple("SortInt"), "1")],
                ),
                Term::raw_domain_value(Sort::simple("SortString"), "off"),
                buffer(Term::raw_domain_value(
                    Sort::simple("SortString"),
                    text.to_vec(),
                )),
            ],
            None,
        )
    }

    fn internal_stdout_cell(text: &[u8]) -> Term {
        app("Lbl'-LT-'stdout'-GT-'", vec![stream_items(text)])
    }

    fn int(value: u32) -> Term {
        Term::raw_domain_value(Sort::simple("SortInt"), value.to_string())
    }

    fn sorted(buffers: Vec<Result<Vec<u8>, char>>) -> Vec<Vec<u8>> {
        let mut buffers = buffers
            .into_iter()
            .collect::<Result<Vec<_>, _>>()
            .expect("every buffer holds bytes");
        buffers.sort();
        buffers
    }

    /// `backend.execution.captured_stdout`: every stdout stream cell of the externalized leaf is
    /// found, wherever an internal Map, List or Set holds it: Map keys, values and rest, List
    /// heads, middle and tails, Set elements and rest.
    #[test]
    fn finds_stdout_cells_held_by_maps_lists_and_sets() {
        let cell = |byte: u8| internal_stdout_cell(&[byte]);
        let map = Term::map(
            map_definition(),
            vec![
                (int(1), app("Lbl'-LT-'thread'-GT-'", vec![cell(b'a')])),
                (app("key", vec![cell(b'b')]), int(2)),
            ],
            Some(app("restMap", vec![cell(b'c')])),
        );
        let list = Term::list(
            list_definition("LblListItem", "List"),
            vec![cell(b'd'), int(3)],
            Some((
                app("middleList", vec![cell(b'e')]),
                vec![int(4), cell(b'f')],
            )),
        );
        let set = Term::set(
            list_definition("LblSetItem", "Set"),
            vec![cell(b'g'), int(5)],
            Some(app("restSet", vec![cell(b'h')])),
        );
        for (collection, expected) in [
            (&map, &b"abc"[..]),
            (&list, &b"def"[..]),
            (&set, &b"gh"[..]),
        ] {
            let configuration = app("Lbl'-LT-'generatedTop'-GT-'", vec![collection.clone()]);
            assert_eq!(
                sorted(stdout_stream_buffers(&configuration)),
                expected.iter().map(|byte| vec![*byte]).collect::<Vec<_>>(),
                "{collection:?}"
            );
        }
        let all = app("top", vec![map, list, set]);
        assert_eq!(
            sorted(stdout_stream_buffers(&all)),
            b"abcdefgh"
                .iter()
                .map(|byte| vec![*byte])
                .collect::<Vec<_>>()
        );
    }

    /// `backend.execution.captured_stdout`: a collection element exists as an application only
    /// in the externalized term, so a List or Set whose element symbol is itself a stdout cell
    /// label holds a stdout cell at each element.
    #[test]
    fn finds_stdout_cells_formed_by_collection_elements() {
        let list = Term::list(
            list_definition("Lbl'-LT-'out'-GT-'", "OutList"),
            vec![stream_items(b"head")],
            Some((app("middle", vec![]), vec![stream_items(b"tail")])),
        );
        let set = Term::set(
            list_definition("Lbl'-LT-'out'-GT-'", "OutSet"),
            vec![stream_items(b"element")],
            None,
        );
        assert_eq!(
            sorted(stdout_stream_buffers(&app("top", vec![list, set]))),
            vec![b"element".to_vec(), b"head".to_vec(), b"tail".to_vec()]
        );
    }

    fn leaf(term: Term, constraints: Vec<Predicate>, halt_reason: HaltReason) -> ExecutionLeaf {
        ExecutionLeaf {
            pattern: Pattern { term, constraints },
            depth: 7,
            trace: Vec::new(),
            branch: Vec::new(),
            observations: Vec::new(),
            effects: Vec::new(),
            io: ExecutionIoState::default(),
            halt_reason,
            diagnostics: Vec::new(),
            stops: 0,
            arrivals: 0,
        }
    }

    /// `backend.execution.captured_stdout`: captured output exists only for one unconstrained,
    /// complete leaf holding exactly one stdout stream, here under a Map-shaped configuration.
    #[test]
    fn captured_output_requires_one_complete_unconstrained_leaf_with_one_stream() {
        let configuration = |cells: &[&[u8]]| {
            Term::map(
                map_definition(),
                cells
                    .iter()
                    .enumerate()
                    .map(|(key, text)| {
                        let key = u32::try_from(key).unwrap();
                        (int(key), internal_stdout_cell(text))
                    })
                    .collect(),
                None,
            )
        };
        let terminal = || HaltReason::TerminalRule {
            rule: "r".into(),
            open: None,
        };
        for halt_reason in [HaltReason::Stuck, terminal()] {
            let leaf = leaf(configuration(&[b"out"]), Vec::new(), halt_reason);
            assert_eq!(captured_stdout_buffer(&[&leaf]).unwrap(), b"out");
        }

        let none = leaf(configuration(&[]), Vec::new(), HaltReason::Stuck);
        let two = leaf(configuration(&[b"1", b"2"]), Vec::new(), HaltReason::Stuck);
        let constrained = leaf(configuration(&[b"out"]), vec![Predicate::True], terminal());
        let one = leaf(configuration(&[b"out"]), Vec::new(), HaltReason::Stuck);
        let bounded = leaf(
            configuration(&[b"out"]),
            Vec::new(),
            HaltReason::DepthBound { open: None },
        );
        for (finals, message) in [
            (vec![], "found 0 leaves"),
            (
                vec![&none],
                "found 1 leaf: constraints=0, stdout stream buffers=0",
            ),
            (
                vec![&two],
                "found 1 leaf: constraints=0, stdout stream buffers=2",
            ),
            (
                vec![&constrained],
                "found 1 leaf: constraints=1, stdout stream buffers=1",
            ),
            (
                vec![&one, &one],
                "found 2 leaves: constraints=0, stdout stream buffers=1; constraints=0, stdout stream buffers=1",
            ),
            (
                vec![&bounded],
                "leaf halted at depth 7: the depth bound was reached",
            ),
        ] {
            let error = captured_stdout_buffer(&finals).unwrap_err().to_string();
            assert!(error.ends_with(message), "{error}");
        }
    }

    /// `backend.execution.captured_stdout`: the console writes each character as one byte, its
    /// code point, so a buffer holding a code point above 255 is that error, as `IO.write`
    /// refuses it, and not a missing buffer.
    #[test]
    fn captured_output_names_a_code_point_above_255() {
        let lambda = leaf(
            internal_stdout_cell("a\u{3bb}\n".as_bytes()),
            Vec::new(),
            HaltReason::Stuck,
        );
        let error = captured_stdout_buffer(&[&lambda]).unwrap_err().to_string();
        assert!(
            error.ends_with("the buffer holds U+03BB, which is above 255 and no byte"),
            "{error}"
        );
        let latin = leaf(
            internal_stdout_cell("\u{e9}".as_bytes()),
            Vec::new(),
            HaltReason::Stuck,
        );
        assert_eq!(captured_stdout_buffer(&[&latin]).unwrap(), [0xe9]);
    }
}

#[cfg(test)]
mod value_claim_finding_tests {
    /// An equation head `w` with two equations at `w(z)` whose results differ.
    const NON_JOINING: &str = r#"[] module MAIN
        sort SortNat{} []
        sort SortS{} []
        symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
        symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
        symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
        symbol m{}(SortNat{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
        symbol w{}(SortNat{}) : SortS{} [anywhere{}()]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())),
            \equals{SortS{}, R}(w{}(X0:SortNat{}), \and{SortS{}}(m{}(z{}()), \top{SortS{}}()))
        ) [anywhere{}(), UNIQUE'Unds'ID{}("w-one-id"), label{}("W.one"),
           org'Stop'kframework'Stop'attributes'Stop'Source{}("Source(/w.k)"),
           org'Stop'kframework'Stop'attributes'Stop'Location{}("Location(6,3,6,20)")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())),
            \equals{SortS{}, R}(w{}(X0:SortNat{}), \and{SortS{}}(m{}(s{}(z{}())), \top{SortS{}}()))
        ) [anywhere{}(), UNIQUE'Unds'ID{}("w-two-id"), label{}("W.two"),
           org'Stop'kframework'Stop'attributes'Stop'Source{}("Source(/w.k)"),
           org'Stop'kframework'Stop'attributes'Stop'Location{}("Location(7,3,7,20)")]
    endmodule []"#;

    /// No equation head and no overloaded symbol, so no value claim can be withdrawn: `pf` is a
    /// declared function defined at `c`, `fa(X, pf(X)) = one` holds `pf`'s application below its
    /// root, and `fb(z) = Y` has a right-hand side variable its left-hand side does not bind.
    const HEAD_FREE_UNAPPLIED: &str = r#"[] module MAIN
        sort SortNat{} []
        sort SortS{} []
        symbol c{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
        symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
        symbol one{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
        symbol pf{}(SortNat{}) : SortNat{} [function{}()]
        symbol fa{}(SortNat{}, SortNat{}) : SortS{} [function{}()]
        symbol fb{}(SortNat{}) : SortS{} [function{}()]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, c{}()), \top{R}())),
            \equals{SortNat{}, R}(pf{}(X0:SortNat{}), \and{SortNat{}}(c{}(), \top{SortNat{}}()))
        ) [UNIQUE'Unds'ID{}("pf-id")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, X:SortNat{}),
                \and{R}(\in{SortNat{}, R}(X1:SortNat{}, pf{}(X:SortNat{})), \top{R}()))),
            \equals{SortS{}, R}(fa{}(X0:SortNat{}, X1:SortNat{}), \and{SortS{}}(one{}(), \top{SortS{}}()))
        ) [UNIQUE'Unds'ID{}("fa-id")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())),
            \equals{SortS{}, R}(fb{}(X0:SortNat{}), \and{SortS{}}(Y:SortS{}, \top{SortS{}}()))
        ) [UNIQUE'Unds'ID{}("fb-id")]
    endmodule []"#;

    /// An equation the evaluator never applies as written (an application of a declared function
    /// below its root, which a normal form never holds, or a right-hand side variable no matching
    /// binds) is still an axiom of the definition, so it is reported whether or not the definition
    /// makes value claims: here it makes none, and each equation is named with its reason and no
    /// withdrawn symbol.
    #[test]
    fn an_equation_never_applied_is_reported_without_any_value_claim() {
        use super::{ValueClaimFindingCode, value_claim_findings};
        let syntax = k_rust_kore::kore::parser::parse_definition(HEAD_FREE_UNAPPLIED)
            .expect("the definition parses");
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN")
                .expect("the definition internalizes");
        let mut findings = value_claim_findings(&definition)
            .into_iter()
            .map(|finding| {
                assert_eq!(finding.code, ValueClaimFindingCode::UnjoinedCriticalPair);
                assert_eq!(finding.first, finding.second, "{finding:?}");
                assert!(finding.withdrawn.is_empty(), "{finding:?}");
                (finding.first.unwrap_or_default(), finding.message)
            })
            .collect::<Vec<_>>();
        findings.sort();
        assert_eq!(
            findings,
            [
                (
                    "fa-id".to_owned(),
                    "the equation fa-id is applied only where its argument spells the application, never to the value it computes (the left-hand side holds an application of `pf` below its root, which the evaluator never rewrites to it)".to_owned()
                ),
                (
                    "fb-id".to_owned(),
                    "the equation fb-id is never applied by the evaluator (the right-hand side has variables the left-hand side does not bind)".to_owned()
                ),
            ]
        );
    }

    /// GAP K3: `f(c(256p8)) = 1` (`open`), an equation holding a literal whose element the
    /// definition leaves open, beside the equation head `c` (`c(255p8) = m(255p8)`, `anywhere`),
    /// and `big() = 256p8`, which no claim rests on. GAP A2: the literal is a machine integer's
    /// (K3 wrote `1.0e400`, which is no open literal: above range, it names no value,
    /// float-literal-above-range).
    const OPEN_LITERAL_EQUATIONS: &str = r#"[] module MAIN
        hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        sort Sort8{} []
        sort SortS{} []
        symbol c{}(SortMInt{Sort8{}}) : SortS{} [anywhere{}()]
        symbol m{}(SortMInt{Sort8{}}) : SortS{} [constructor{}(), functional{}(), injective{}()]
        symbol f{}(SortS{}) : SortInt{} [function{}(), total{}()]
        symbol big{}() : SortMInt{Sort8{}} [function{}()]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, c{}(\dv{SortMInt{Sort8{}}}("256p8"))), \top{R}())),
            \equals{SortInt{}, R}(f{}(X0:SortS{}), \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}()))
        ) [UNIQUE'Unds'ID{}("open")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortMInt{Sort8{}}, R}(X0:SortMInt{Sort8{}}, \dv{SortMInt{Sort8{}}}("255p8")), \top{R}())),
            \equals{SortS{}, R}(c{}(X0:SortMInt{Sort8{}}), \and{SortS{}}(m{}(X0:SortMInt{Sort8{}}), \top{SortS{}}()))
        ) [anywhere{}(), UNIQUE'Unds'ID{}("b")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \top{R}()),
            \equals{SortMInt{Sort8{}}, R}(big{}(), \and{SortMInt{Sort8{}}}(\dv{SortMInt{Sort8{}}}("256p8"), \top{SortMInt{Sort8{}}}()))
        ) [UNIQUE'Unds'ID{}("big")]
    endmodule []"#;

    /// GAP K3 fix round 1: an equation holding an open literal is named only where it withdraws a
    /// claim, and then as one an execution applies and marks and no other evaluation applies, not
    /// as one the evaluator never applies; `big`, which withdraws none, is not named.
    #[test]
    fn an_equation_holding_an_open_literal_is_named_only_where_it_withdraws_a_claim() {
        use super::value_claim_findings;
        let syntax = k_rust_kore::kore::parser::parse_definition(OPEN_LITERAL_EQUATIONS)
            .expect("the definition parses");
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN")
                .expect("the definition internalizes");
        let findings = value_claim_findings(&definition);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let finding = &findings[0];
        assert_eq!(finding.first.as_deref(), Some("open"), "{finding:?}");
        assert!(finding.withdrawn.contains(&"c".to_owned()), "{finding:?}");
        assert!(
            finding.message.starts_with(
                "the equation open holds the literal `256p8`, which its width cannot hold (mint-literal-out-of-range): a run applies it with the reading residue and records it, --strict-readings stops at a step depending on it, taking no reading of it, every other evaluation does not apply it"
            ),
            "{finding:?}"
        );
        assert!(!finding.message.contains("never applied"), "{finding:?}");
    }

    /// GAP K3 fix round 2: `f(g(256p8)) = 1` (`open`) holds an open literal and an application
    /// of the function `g` below its root, beside the control `f2(g(2p8)) = 1` (`control`); no
    /// equation head, so neither withdraws a claim.
    const OPEN_LITERAL_BELOW_ROOT: &str = r#"[] module MAIN
        hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        sort Sort8{} []
        symbol g{}(SortMInt{Sort8{}}) : SortInt{} [function{}(), total{}()]
        symbol f{}(SortInt{}) : SortInt{} [function{}()]
        symbol f2{}(SortInt{}) : SortInt{} [function{}()]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortMInt{Sort8{}}, R}(X0:SortMInt{Sort8{}}, X:SortMInt{Sort8{}}), \top{R}())),
            \equals{SortInt{}, R}(g{}(X0:SortMInt{Sort8{}}), \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}()))
        ) [UNIQUE'Unds'ID{}("g-id")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, g{}(\dv{SortMInt{Sort8{}}}("256p8"))), \top{R}())),
            \equals{SortInt{}, R}(f{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}()))
        ) [UNIQUE'Unds'ID{}("open")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, g{}(\dv{SortMInt{Sort8{}}}("2p8"))), \top{R}())),
            \equals{SortInt{}, R}(f2{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}()))
        ) [UNIQUE'Unds'ID{}("control")]
    endmodule []"#;

    /// GAP K3 fix round 2: an equation that holds an open literal and that no execution applies
    /// (its argument pattern `g(256p8)` never matches the value `g` computes) is named as never
    /// applied to that value, like its control without the literal, and not as one an execution
    /// applies and marks.
    #[test]
    fn an_equation_holding_an_open_literal_below_a_computed_application_is_named_as_never_applied()
    {
        use super::value_claim_findings;
        let syntax = k_rust_kore::kore::parser::parse_definition(OPEN_LITERAL_BELOW_ROOT)
            .expect("the definition parses");
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN")
                .expect("the definition internalizes");
        let mut findings = value_claim_findings(&definition)
            .into_iter()
            .map(|finding| (finding.first.unwrap_or_default(), finding.message))
            .collect::<Vec<_>>();
        findings.sort();
        let never = |id: &str| {
            format!(
                "the equation {id} is applied only where its argument spells the application, never to the value it computes (the left-hand side holds an application of `g` below its root, which the evaluator never rewrites to it)"
            )
        };
        assert_eq!(
            findings,
            [
                ("control".to_owned(), never("control")),
                ("open".to_owned(), never("open")),
            ]
        );
    }

    /// No equation head: a declared function `gg` with two equations at `gg(z)`, one of which
    /// reaches the overloaded `fE` (over `fN`), whose certificates the pair withdraws.
    const OVERLOADED_ONLY: &str = r#"[] module MAIN
        sort SortNat{} []
        sort SortS{} []
        sort SortE{} []
        sort SortN{} []
        symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
        axiom{R} \exists{R}(V:SortE{}, \equals{SortE{}, R}(V:SortE{}, inj{SortN{}, SortE{}}(F:SortN{}))) [subsort{SortN{}, SortE{}}()]
        symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
        symbol m{}(SortNat{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
        symbol e0{}() : SortE{} [constructor{}(), functional{}(), injective{}()]
        symbol fE{}(SortE{}) : SortS{} [function{}()]
        symbol fN{}(SortN{}) : SortS{} [function{}()]
        symbol gg{}(SortNat{}) : SortS{} [function{}()]
        axiom{R} \equals{SortS{}, R}(fE{}(inj{SortN{}, SortE{}}(K0:SortN{})), fN{}(K0:SortN{}))
            [symbol-overload{}(fE{}(), fN{}())]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())),
            \equals{SortS{}, R}(gg{}(X0:SortNat{}), \and{SortS{}}(fE{}(e0{}()), \top{SortS{}}()))
        ) [UNIQUE'Unds'ID{}("to-fe")]
        axiom{R} \implies{R}(
            \and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, z{}()), \top{R}())),
            \equals{SortS{}, R}(gg{}(X0:SortNat{}), \and{SortS{}}(m{}(z{}()), \top{SortS{}}()))
        ) [UNIQUE'Unds'ID{}("to-m")]
    endmodule []"#;

    /// A pair that withdraws the certificates of overloaded functions and no equation head's
    /// claims is reported like one that withdraws a head's, naming the overloaded symbols.
    #[test]
    fn a_pair_that_withdraws_only_overloaded_certificates_is_reported() {
        use super::{ValueClaimFindingCode, value_claim_findings};
        let syntax = k_rust_kore::kore::parser::parse_definition(OVERLOADED_ONLY)
            .expect("the definition parses");
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN")
                .expect("the definition internalizes");
        let findings = value_claim_findings(&definition);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let finding = &findings[0];
        assert_eq!(finding.code, ValueClaimFindingCode::UnjoinedCriticalPair);
        assert_eq!(finding.withdrawn, ["fE", "fN"]);
        assert!(
            finding
                .message
                .ends_with("; no value claims are made for fE, fN"),
            "{finding:?}"
        );
    }

    /// A finding of the critical-pair check is data: its equations by unique id, its reason and
    /// withdrawn symbols, and its message. The warning and the diagnostic are both rendered from it,
    /// and it reads back from its serialized form (the fields a stored or reported verdict holds)
    /// as the same finding.
    #[test]
    fn a_value_claim_finding_renders_the_warning_and_the_diagnostic_and_reads_back() {
        use super::{
            ValueClaimFinding, ValueClaimFindingCode, value_claim_diagnostics,
            value_claim_findings, value_claim_warning, value_claim_warnings,
        };
        let syntax = k_rust_kore::kore::parser::parse_definition(NON_JOINING)
            .expect("the definition parses");
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN")
                .expect("the definition internalizes");
        let findings = value_claim_findings(&definition);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let finding = &findings[0];
        assert_eq!(finding.code, ValueClaimFindingCode::UnjoinedCriticalPair);
        let ids = [finding.first.as_deref(), finding.second.as_deref()];
        assert!(
            ids == [Some("w-one-id"), Some("w-two-id")]
                || ids == [Some("w-two-id"), Some("w-one-id")],
            "{finding:?}"
        );
        assert_eq!(finding.withdrawn, ["w"]);
        assert!(finding.message.contains(&finding.reason), "{finding:?}");
        assert_eq!(
            value_claim_warnings(&definition),
            [format!("warning: {}", finding.message)]
        );

        let diagnostics = value_claim_diagnostics(&definition, &std::collections::BTreeMap::new());
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].code,
            crate::diagnostic::DiagnosticCode::UnjoinedCriticalPair
        );
        assert_eq!(diagnostics[0].message, finding.message);
        assert_eq!(diagnostics[0].source.as_deref(), Some("/w.k"));
        let line = if finding.first.as_deref() == Some("w-one-id") {
            6
        } else {
            7
        };
        assert_eq!(
            diagnostics[0].location.map(|location| location.start_line),
            Some(line)
        );

        let json = serde_json::to_value(finding).expect("a finding serializes");
        let mut keys = json
            .as_object()
            .expect("a finding is an object")
            .keys()
            .cloned()
            .collect::<Vec<_>>();
        keys.sort();
        assert_eq!(
            keys,
            ["code", "first", "message", "reason", "second", "withdrawn"]
        );
        assert_eq!(json["code"], "UnjoinedCriticalPair");
        let read: ValueClaimFinding = serde_json::from_value(json).expect("a finding reads back");
        assert_eq!(&read, finding);
        assert_eq!(
            value_claim_warning(&read),
            value_claim_warnings(&definition)[0]
        );
    }
}

#[cfg(test)]
mod failed_halt_tests {
    use k_rust_backend::{rewrite::HaltReason, stop::StopCause, term::Sort};

    /// A stopped leaf is reported with its cause's text, which names the stack the simplifier
    /// exhausted, not with the variant's `Debug` form (`Stopped(StackExhausted)`).
    #[test]
    fn a_stopped_leaf_is_reported_with_its_cause_text() {
        for cause in [
            StopCause::StackExhausted(k_rust_backend::stop::StackLimit::ThreadBudget(1 << 30)),
            StopCause::Cancelled,
        ] {
            assert_eq!(
                HaltReason::Stopped(cause.clone())
                    .at(&Sort::simple("SortK"))
                    .to_string(),
                cause.to_string()
            );
        }
    }
}

#[cfg(test)]
mod undecided_reason_tests {
    use k_rust_backend::{
        definition::BackendDefinition, simplify::ConditionIndeterminacy, smt::TranslationError,
        term::Sort,
    };

    /// An undecided condition's warning says why in words: a reason is a fact about the solver
    /// or the encoding (it was not asked, it answered `unknown` with its reason, it could not
    /// pose the query), not a Rust value, so no reason's `Debug` text appears in the warning.
    #[test]
    fn every_undecided_reason_is_stated_in_words() {
        let syntax = k_rust_kore::kore::parser::parse_definition(
            "[] module MAIN sort SortS{} [] endmodule []",
        )
        .expect("the definition parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes");
        let reasons = [
            ConditionIndeterminacy::NoSolver,
            ConditionIndeterminacy::ImplicationIndeterminate,
            ConditionIndeterminacy::SmtUnknown("timeout".into()),
            ConditionIndeterminacy::InconsistentPathCondition,
            ConditionIndeterminacy::Untranslatable(TranslationError::UnsupportedPredicate("\\in")),
            ConditionIndeterminacy::NonFunctionalBinding,
        ];
        let mut in_debug = Vec::new();
        for reason in &reasons {
            let message = super::undecided_condition_message(
                &definition,
                "r",
                None,
                reason,
                &[],
                &[],
                &Sort::simple("SortS"),
                0,
            );
            if message.contains(&format!("{reason:?}")) {
                in_debug.push(message);
            }
        }
        assert!(in_debug.is_empty(), "{in_debug:#?}");
    }

    /// Axioms that carry neither a label nor a `UNIQUE_ID` share the id `UNKNOWN`; a warning
    /// about the condition of one of them names that axiom by its own first sentence, where it
    /// is written when the KORE says so and by its place in its module otherwise, so two such
    /// equations are never named alike.
    #[test]
    fn an_unnamed_equation_is_named_by_its_own_sentence() {
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[] module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
                symbol f{}(SortS{}) : SortS{} [function{}()]
                symbol g{}(SortS{}) : SortS{} [function{}()]
                symbol h{}(SortS{}) : SortS{} [function{}()]
                axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    f{}(X:SortS{}), \and{SortS{}}(a{}(), \top{SortS{}}())))
                    [simplification{}()]
                axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    g{}(X:SortS{}), \and{SortS{}}(a{}(), \top{SortS{}}())))
                    [simplification{}(),
                     org'Stop'kframework'Stop'attributes'Stop'Source{}("Source(test.k)"),
                     org'Stop'kframework'Stop'attributes'Stop'Location{}("Location(7,3,7,20)")]
                axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    h{}(X:SortS{}), \and{SortS{}}(a{}(), \top{SortS{}}())))
                    [simplification{}()]
            endmodule []"#,
        )
        .expect("the definition parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes");
        let names = definition
            .classified_axioms()
            .iter()
            .map(|axiom| axiom.attributes())
            .filter(|attributes| attributes.unique_id == "UNKNOWN")
            .map(|attributes| {
                super::rule_description(&definition, "UNKNOWN", attributes.origins.first())
            })
            .collect::<Vec<_>>();
        assert_eq!(
            names,
            [
                "at sentence index 5 (zero-based) of module MAIN",
                "at test.k:7:3",
                "at sentence index 7 (zero-based) of module MAIN"
            ]
        );
    }

    /// The warnings for a rule condition decided unsimplified name the rule as every other
    /// warning does, so two rules that share the id `UNKNOWN` are named by their own sentences.
    #[test]
    fn rule_condition_warnings_name_an_unnamed_rule_by_its_own_sentence() {
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[] module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
                symbol f{}(SortS{}) : SortS{} [function{}()]
                symbol g{}(SortS{}) : SortS{} [function{}()]
                axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    f{}(X:SortS{}), \and{SortS{}}(a{}(), \top{SortS{}}())))
                    [simplification{}()]
                axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    g{}(X:SortS{}), \and{SortS{}}(a{}(), \top{SortS{}}())))
                    [simplification{}(),
                     org'Stop'kframework'Stop'attributes'Stop'Source{}("Source(test.k)"),
                     org'Stop'kframework'Stop'attributes'Stop'Location{}("Location(7,3,7,20)")]
            endmodule []"#,
        )
        .expect("the definition parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes");
        let origins = definition
            .classified_axioms()
            .iter()
            .map(|axiom| axiom.attributes())
            .filter(|attributes| attributes.unique_id == "UNKNOWN")
            .map(|attributes| attributes.origins.first().cloned())
            .collect::<Vec<_>>();
        let unsimplified = origins
            .iter()
            .map(|origin| {
                super::rule_condition_unsimplified_message(
                    &definition,
                    "UNKNOWN",
                    origin.as_ref(),
                    3,
                    2,
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            unsimplified,
            [
                "condition of rule at sentence index 4 (zero-based) of module MAIN was decided without full simplification on a path to the result at depth 2 after budget 3 was exhausted",
                "condition of rule at test.k:7:3 was decided without full simplification on a path to the result at depth 2 after budget 3 was exhausted",
            ]
        );
        let failure = k_rust_backend::simplify::SimplificationError::DisjunctiveResult {
            rule_id: "or-equation".to_owned(),
            alternatives: 2,
        };
        let failed = origins
            .iter()
            .map(|origin| {
                super::rule_condition_failed_message(
                    &definition,
                    "UNKNOWN",
                    origin.as_ref(),
                    &failure,
                    2,
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            failed,
            [
                format!(
                    "condition of rule at sentence index 4 (zero-based) of module MAIN was decided without full simplification on a path to the result at depth 2 because simplifying it failed ({failure}); the rule may have been left unapplied"
                ),
                format!(
                    "condition of rule at test.k:7:3 was decided without full simplification on a path to the result at depth 2 because simplifying it failed ({failure}); the rule may have been left unapplied"
                ),
            ]
        );
    }

    /// Every name a warning prints is the user's or explained: a variable free in the
    /// predicates whose name carries a marker gets a sentence that starts with its printed
    /// name, and a name read from KORE, which carries none, gets no sentence.
    #[test]
    fn every_marked_name_a_warning_prints_is_explained() {
        use k_rust_backend::{
            externalize::external_variable_name,
            rule::Predicate,
            term::{
                Term, Variable,
                names::{FreshMarker, VariableProvenance, with_fresh_marker},
            },
        };

        let syntax = k_rust_kore::kore::parser::parse_definition(
            "[] module MAIN sort SortS{} [] endmodule []",
        )
        .expect("the definition parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes");
        let sort = Sort::simple("SortS");
        let mut names = vec!["VarUser".to_owned()];
        for provenance in VariableProvenance::ALL {
            let marked = Variable::new("VarX", sort)
                .with_provenance(provenance)
                .name
                .to_string();
            names.push(marked.clone());
            for marker in FreshMarker::ALL {
                names.push(with_fresh_marker(&marked, marker, 4));
                names.push(with_fresh_marker("VarZ", marker, 7));
            }
        }
        let predicates = names
            .iter()
            .map(|name| Predicate::Ceil(Term::variable(Variable::new(name.as_str(), sort))))
            .collect::<Vec<_>>();
        for (index, predicate) in predicates.iter().enumerate() {
            let reason = ConditionIndeterminacy::SmtUnknown("timeout".into());
            let condition = super::undecided_condition_message(
                &definition,
                "r",
                None,
                &reason,
                std::slice::from_ref(predicate),
                &[],
                &sort,
                0,
            );
            let predicate = super::undecided_predicate_message(predicate, &reason, &sort, 0);
            let printed = external_variable_name(&names[index]);
            let explained = format!("{printed} is ");
            for message in [condition, predicate] {
                assert_eq!(
                    message.contains(&explained),
                    index != 0,
                    "{}: {message}",
                    names[index]
                );
            }
        }
    }
}

#[cfg(test)]
mod chosen_row_naming_tests {
    use k_rust_backend::builtin::ChosenClass;

    use super::chosen_class_and_row;

    /// A mark's warning names its registry row: an outside-domain mark by its hook's row, an
    /// order mark by collection-member-order, and a class whose name is its row's by that name
    /// alone. A hook with no row (a definition's own table's) is named by its class alone.
    #[test]
    fn a_marks_warning_names_its_registry_row() {
        assert_eq!(
            chosen_class_and_row("FLOAT.root", ChosenClass::OutsideDomain),
            "outside-domain; registry row float-root-off-domain"
        );
        assert_eq!(
            chosen_class_and_row("SET.set2list", ChosenClass::Order),
            "order; registry row collection-member-order"
        );
        assert_eq!(
            chosen_class_and_row("FLOAT.float2int", ChosenClass::FloatRounding),
            "float-rounding"
        );
        assert_eq!(
            chosen_class_and_row("OWN.hook", ChosenClass::OutsideDomain),
            "outside-domain"
        );
    }
}

/// The coverage watch reads no deferred definedness atom (`crate::whole_text::coverage_reads`):
/// an application at a covered position inside `Defined(t)` or `\not(Defined(t))` refuses neither
/// mid-run (`crate::whole_text::state_watch`) nor at an end ([`met_in`]), while the same
/// application in the state's term, or in another constraint, still refuses at
/// KK-KRUST-L3-NOJUNK-COVERAGE.
#[cfg(test)]
mod coverage_watch_atom_tests {
    use std::{collections::BTreeSet, sync::Arc};

    use k_rust_backend::{
        rewrite::Pattern,
        rule::Predicate,
        term::{Sort, Symbol, Term},
    };

    use super::{TextAnswer, met_in};
    use crate::{
        kore::ast::Pattern as KorePattern,
        whole_text::{CoverageWatch, UndecidedForm, state_watch},
    };

    fn app(name: &str, sort: &str, arguments: Vec<Term>) -> Term {
        let symbol = Symbol::constructor(
            name,
            arguments.iter().map(Term::sort).collect(),
            Sort::simple(sort),
        );
        Term::application(Arc::new(symbol), Vec::new(), arguments)
    }

    /// `f(h(b()))`: `h`'s application, unevaluated, at the argument 0 of `f`, which `f`'s
    /// equations cover.
    fn junk_suspect() -> Term {
        app(
            "Lblf",
            "SortP",
            vec![app("Lblh", "SortD", vec![app("Lblb", "SortE", Vec::new())])],
        )
    }

    fn watch() -> CoverageWatch {
        let externalized = k_rust_backend::externalize::term(&junk_suspect());
        let KorePattern::Application { symbol, .. } = &externalized else {
            panic!("f's application externalizes to an application");
        };
        let f = symbol.clone();
        CoverageWatch {
            form: UndecidedForm::NoJunkCoverage,
            confinement: "the no-junk axiom of D".to_owned(),
            covers: vec![(
                "the equation axioms' argument patterns",
                vec![(f, 0)],
                BTreeSet::from(["Lblz".to_owned(), "Lbls".to_owned()]),
            )],
            symbols: BTreeSet::from(["Lblh".to_owned()]),
            terms: None,
            overload: None,
        }
    }

    /// Whether the mid-run watch and the end's reading each refuse `state`.
    fn refused(state: &Pattern) -> (bool, bool) {
        let (mid_run, _) = state_watch(vec![watch()]);
        let text = TextAnswer {
            coverage_met: vec![(watch(), None, false)],
            ..TextAnswer::default()
        };
        (mid_run(state), met_in(&text, [state]).undecided.is_some())
    }

    fn done() -> Term {
        app("Lbldone", "SortP", Vec::new())
    }

    #[test]
    fn an_application_inside_a_deferred_definedness_atom_is_not_refused() {
        for constraint in [
            Predicate::Defined(junk_suspect()),
            Predicate::Not(Arc::new(Predicate::Defined(junk_suspect()))),
        ] {
            let state = Pattern {
                term: done(),
                constraints: vec![constraint.clone()],
            };
            assert_eq!(refused(&state), (false, false), "{constraint:?}");
        }
    }

    #[test]
    fn an_application_in_the_state_or_another_constraint_is_still_refused() {
        let in_term = Pattern {
            term: app("Lblout", "SortQ", vec![junk_suspect()]),
            constraints: vec![Predicate::Defined(junk_suspect())],
        };
        assert_eq!(refused(&in_term), (true, true));
        let in_equals = Pattern {
            term: done(),
            constraints: vec![Predicate::Equals(junk_suspect(), done())],
        };
        assert_eq!(refused(&in_equals), (true, true));
    }
}
