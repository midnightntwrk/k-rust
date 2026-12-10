//! Expectations: the end a case document states its case's run ends in (`expect`), checked
//! against the ends of the case's baseline run.
//!
//! A case may also scope an expectation to one definition, `[expect_for.<definition>]`, the name a
//! flow's definition goes by ([`crate::manifest::SpecDecl::expect_scope`]: a K flow's main module,
//! a KRS flow's facet). `expect` is a claim about the case in every flow that reads it, and a
//! scoped one a claim about it in the flows of that definition, so a flow checks `expect` and the
//! expectation scoped to its own definition, both where the case states both: a scoped
//! expectation adds a check and replaces none. An expectation scoped to another definition is not
//! read: it is no claim about this flow's runs.
//!
//! An expectation states what the specification computes for its case, so a baseline that does
//! not meet it is a finding about the specification against the reference the case was written
//! from. It is reported, and the case is kept (`prune` keeps it), but it counts towards no
//! obligation and no kill ([`refutes`], `crate::results::counts`): a mutant whose ends differ
//! from a baseline the ruling refutes may be the one that is right there, so the difference
//! says nothing of the corpus's power to tell a fault, and an obligation covered only by such a
//! run is covered by behaviour the ruling says is wrong. This is the rule a program whose
//! rejection statement does not hold already follows, which runs nothing. A flow may waive an
//! expectation that does not hold (`[[waiver]] check = "expectation"`,
//! [`crate::manifest::SpecGap`]): a waived one is no finding, and counts towards no obligation
//! either. It may kill, where the baseline reaches what the waiver states ([`waived_at_reaches`]):
//! the waiver then says what the baseline is, so the difference is no longer ambiguous, and a
//! mutant whose ends differ and still miss the ruling is told apart from the specification; one
//! whose ends meet the ruling is a candidate fix, never a kill ([`ruling_verdict`]). A baseline
//! that ends in a ticket (an end the flow declares [`INCOMPLETE`]) is no reference, so it kills
//! nothing whatever its expectation says (kink-campaign's ticket rule makes its pairs unknown,
//! `crate::results::BaselineRunner`), but by this same exception:
//! where the case states a value and the waiver's `reaches` the ticket, the ruling is the
//! reference, a mutant value off it is killed and one that meets it a candidate fix; and a mutant
//! whose own ends are at a ticket is never killed there (`search::waived`; a8's ruling,
//! 2026-12-01: a ticket answer is never a kill). No run
//! depends on an expectation: it is in no digest, no cache key
//! and no stored record (a lock's `[run]` section states each verdict as an output,
//! `[[run.program]]`, and no run reads it, `crate::lock`), and it is checked again by every
//! command that reads it, from the
//! baseline's ends (a live run's, or the stored record's). The exit status of `coverage`, which
//! asks whether each baseline meets its expectation, joins it (`crate::cli::coverage_status`):
//! an expectation that does not hold or a lapsed waiver is a finding, an inconclusive one no
//! answer. A corpus whose expectations all hold counts what it counted before the rule.
//!
//! An expectation of a value is a document of a front end's encoding of ends, which only the
//! front end that reads the definition's ends at its own level can read, the [`EndRenderer`] of
//! the manifest (`EndRenderer::read_expectation`, `EndRenderer::check_expectation`): where the
//! manifest has one, it reads every expectation, and one whose expectation the renderer refuses
//! is refused (`inputs`, `expectation-value`), as a case `krs run --case` refuses before it runs.
//! A K flow without one reads its expectations itself, as K patterns over the end ([`ends`]):
//! `ends`, a list of patterns any of which the end may match, refused `inputs`/`expectation-value`
//! where a pattern does not lower, and `inputs`/`typed-expectation` where the expectation states a
//! value instead, which no K flow has. Any other flow without a renderer refuses a program with
//! `expect` (`inputs`/`typed-expectation`), as a program with typed inputs is refused without a
//! decoder.
//!
//! A program with an expectation its flow checks has an `expectation` member in its row of the
//! coverage, run and query documents and in its row of the check document: `{verdict, detail,
//! difference}`, `verdict`
//! `met`, `unmet` or `inconclusive`, `difference` the front end's document of the first
//! difference where it is `unmet` (null otherwise), and `detail` why it is inconclusive, or how
//! the check compared what kink does not observe in full (null when there is nothing to say). Only a `comparable` baseline
//! has ends kink compares: every other case's expectation is inconclusive, saying why. The check
//! document runs nothing, so it checks an expectation against the program's current result
//! record, and is inconclusive for a program without one. A program with two expectations (`expect`
//! and its flow's `expect_for`) has one member for both ([`combined`]): `unmet` where either is
//! unmet, else `inconclusive` where either is, else `met`, its `detail` naming the expectation
//! that decides it, since both are claims the baseline must meet.
//!
//! A `[[program]]` or `files` entry has no expected end; it may state only that its program is
//! rejected before it runs (`expect = { rejected = "parse" | "input" }`, `Program::rejected`),
//! which kink reads itself and admission decides ([`rejection_check`]: met or unmet, never by a
//! run), so no renderer reads it and it is no expectation of this module's other functions.

pub mod ends;

use crate::admit::{AdmittedSpec, InputFiles};
use crate::evidence::{DeclaredEnd, EndRenderer, Renderer};
use crate::manifest::{CaseRoot, Program, RejectedStage, StopSection, WaiverOutcome};
use crate::results::{
    ProgramResult, ResultClass, record_final_configuration, record_observable_configuration,
};
use k_rust::kore::{ast::Pattern, parser::parse_pattern};
use kink_corpus::admission::AdmissionRefusal;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use toml::Table;

/// What a front end's renderer is given to check an expectation against a baseline's ends
/// ([`EndRenderer::check_expectation`]).
pub struct ExpectationCheck<'a> {
    /// The case's `expect` table, as written.
    pub expect: &'a Table,
    /// Reads the files the expectation names, relative to the file the case is written in.
    pub files: &'a mut dyn InputFiles,
    /// The baseline run's ends, every end of its explored system (the run is complete): final
    /// configurations of the K definition kink judges as the second slot compares them, each
    /// cell of `not_compared` replaced by `\top` of its sort.
    pub ends: &'a BTreeSet<Pattern>,
    /// The cells the second slot leaves out, by K cell name (`ResultProjection::not_compared`),
    /// whose content the ends do not state.
    pub not_compared: &'a [String],
    /// The baseline run's observable ends (blanking only `unobservable` cells, retaining
    /// non-compared observable cells for declared-end classification).
    pub observable_ends: &'a BTreeSet<Pattern>,
    /// The cells omitted from `observable_ends` (`ResultProjection::observable_left_out`:
    /// `unobservable` cells and any enclosing collection cell whose key is unobservable).
    pub observable_left_out: &'a [String],
    /// The corpus's `[stop]`, its rules by exact K label, when it has one: each end is then an
    /// end of the system truncated at the stop, reached at a stop or where the run ended on its
    /// own, which the ends do not say.
    pub stop: Option<&'a StopSection>,
}

/// Whether a baseline meets its case's expectation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExpectationVerdict {
    /// Every end of the baseline agrees with the expectation.
    Met,
    /// An end does not, which the difference shows.
    Unmet,
    /// Nothing can be concluded: no end to compare, or what the expectation states is not what
    /// kink observes of the case.
    Inconclusive,
}

impl ExpectationVerdict {
    /// The verdict's name in documents.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Met => "holds",
            Self::Unmet => "does-not-hold",
            Self::Inconclusive => "inconclusive",
        }
    }
}

/// An expectation's check: its verdict, the first difference where it is unmet, and a detail.
#[derive(Clone, Debug, PartialEq)]
pub struct CheckedExpectation {
    pub verdict: ExpectationVerdict,
    /// Why the verdict is inconclusive, or how a met or unmet verdict compared what kink does not
    /// observe in full.
    pub detail: Option<String>,
    /// The front end's document of the first difference, for an unmet verdict.
    pub difference: Option<Value>,
}

impl CheckedExpectation {
    /// An inconclusive verdict, for `detail`.
    pub fn inconclusive(detail: impl Into<String>) -> Self {
        Self {
            verdict: ExpectationVerdict::Inconclusive,
            detail: Some(detail.into()),
            difference: None,
        }
    }

    /// The row's `expectation` member: `{verdict, detail, difference}`.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "verdict": self.verdict.as_str(),
            "detail": self.detail,
            "difference": self.difference,
        })
    }
}

/// What an expectation is checked against: a program's baseline result, from a live run or a
/// stored record.
#[derive(Clone, Debug)]
pub struct Baseline<'a> {
    /// The result class (a document's program `class`).
    pub class: &'a str,
    /// Its cause, when it has one.
    pub cause: Option<&'a str>,
    /// The run's ends as KORE text, as the result holds them; `None` when it holds none.
    pub ends: Option<Vec<&'a str>>,
    /// The run's observable ends as KORE text (retaining non-compared observable cells for
    /// declared-end classification); `None` when it holds none.
    pub observable_ends: Option<Vec<&'a str>>,
}

impl<'a> Baseline<'a> {
    /// The baseline a result record states.
    #[must_use]
    pub fn of_record(record: &'a Value) -> Self {
        Self {
            class: record["class"].as_str().unwrap_or("error"),
            cause: record["cause"].as_str(),
            ends: record_final_configuration(record),
            observable_ends: record_observable_configuration(record),
        }
    }

    /// The baseline a live run gave.
    #[must_use]
    pub fn of_result(result: &'a ProgramResult) -> Self {
        Self {
            class: result.class.as_str(),
            cause: result.cause.as_deref(),
            ends: result.final_terms(),
            observable_ends: result.observable_terms(),
        }
    }
}

/// The expectations `program`'s flow checks (module documentation), each with the key a case
/// document writes it at: the case's `expect`, then the expectation its `expect_for` scopes to the
/// flow's definition (`expect_for.<definition>`).
pub(crate) fn expectations(program: &Program) -> Vec<(String, &Table)> {
    program
        .expect
        .iter()
        .map(|expect| ("expect".to_owned(), expect))
        .chain(
            program
                .expect_for
                .scoped
                .iter()
                .map(|(definition, expect)| (format!("expect_for.{definition}"), expect)),
        )
        .collect()
}

/// How a flow without a front end's renderer of ends reads its expectations (module
/// documentation).
#[derive(Clone, Copy)]
pub(crate) enum Level<'a> {
    /// The flow has no K declaration: without a renderer it reads no expectation.
    Front,
    /// A K flow, which reads its expectations as K patterns over the end ([`ends`]), with the
    /// reader of its command and the specification its inputs were admitted with; `None` where
    /// the caller holds no specification, which reads only the expectation's form.
    Ends(Option<(&'a ends::EndsReader, &'a AdmittedSpec)>),
}

/// The admission of the expectations `program`'s flow checks ([`expectations`]), when it has one:
/// read by the renderer where the manifest has one, which may refuse one (`expectation-value`,
/// naming it); without one, read as K patterns on a K flow (`level`; [`ends::read`] and
/// [`ends::EndMatcher::admit`]), and refused otherwise (`typed-expectation`). `root` is the
/// canonical case root.
pub(crate) fn admit_expectation(
    renderer: &Renderer,
    level: Level<'_>,
    root: &CaseRoot,
    program: &Program,
) -> Result<(), AdmissionRefusal> {
    let mut expectations = expectations(program);
    if expectations.is_empty() {
        return Ok(());
    }
    // What the flow's waiver states the specification reaches is read as an expectation is, so a
    // waiver whose `reaches` does not read is refused as an expectation that does not read is.
    if let Some(gap) = &program.expect_for.gap {
        expectations.push(("waiver.reaches".to_owned(), &gap.reaches));
    }
    let Some(renderer) = renderer.get() else {
        let Level::Ends(reader) = level else {
            return Err(AdmissionRefusal {
                stage: "inputs".into(),
                reason: "typed-expectation".into(),
                detail: "an expectation is read by the front end that reads the definition's \
                         ends at its own level (the krs front end, `krs kink`), or by a K flow \
                         as K patterns over its end; this flow reads none"
                    .into(),
            });
        };
        for (key, expect) in expectations {
            let expectation = ends::read(expect, &key)?;
            if let Some((reader, spec)) = reader {
                let refused = |detail: String| AdmissionRefusal {
                    stage: "inputs".into(),
                    reason: "expectation-value".into(),
                    detail,
                };
                reader
                    .with(spec, |matcher| matcher.admit(spec, &expectation))
                    .map_err(|why| refused(format!("{key}: {why}")))?
                    .map_err(|why| refused(format!("{key}.{why}")))?;
            }
        }
        return Ok(());
    };
    for (key, expect) in expectations {
        renderer
            .read_expectation(expect, &mut root.case_files(program))
            .map_err(|message| AdmissionRefusal {
                stage: "inputs".into(),
                reason: "expectation-value".into(),
                detail: format!("{key}: {message}"),
            })?;
    }
    Ok(())
}

/// The `expectation` member of `program`'s row (module documentation), when its flow checks an
/// expectation of it ([`expectations`]): each checked against `baseline`, the program's baseline
/// result, or why it has none, and the checks [`combined`]. `root` is the
/// canonical case root, or why it is unavailable, `not_compared` the cells the second slot
/// leaves out and `stop` the manifest's `[stop]`; `level` says how a flow without a renderer
/// reads them ([`Level`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn expectation_value(
    renderer: &Renderer,
    level: Level<'_>,
    root: Result<&CaseRoot, &str>,
    program: &Program,
    baseline: Result<Baseline<'_>, &str>,
    not_compared: &[String],
    observable_left_out: &[String],
    stop: Option<&StopSection>,
) -> Option<Value> {
    expectation_checked(
        renderer,
        level,
        root,
        program,
        baseline,
        not_compared,
        observable_left_out,
        stop,
        true,
    )
}

/// The verdict of the ruling alone, the expectations `program`'s flow checks ([`expectations`])
/// [`combined`], against `ends`, as [`expectation_value`] checks a baseline's, with no waiver
/// read: what a waived program's kill asks of a mutant's ends, which may meet the ruling the
/// specification misses (`crate::search`, "A waived program's kill"). `None` where the flow
/// checks no expectation of the program.
#[allow(clippy::too_many_arguments)]
pub(crate) fn ruling_verdict(
    renderer: &Renderer,
    level: Level<'_>,
    root: Result<&CaseRoot, &str>,
    program: &Program,
    ends: Baseline<'_>,
    not_compared: &[String],
    observable_left_out: &[String],
    stop: Option<&StopSection>,
) -> Option<ExpectationVerdict> {
    let value = expectation_checked(
        renderer,
        level,
        root,
        program,
        Ok(ends),
        not_compared,
        observable_left_out,
        stop,
        false,
    )?;
    [
        ExpectationVerdict::Met,
        ExpectationVerdict::Unmet,
        ExpectationVerdict::Inconclusive,
    ]
    .into_iter()
    .find(|verdict| value["verdict"] == verdict.as_str())
}

/// [`expectation_value`], with the flow's waiver of the expectation read where `with_gap`.
#[allow(clippy::too_many_arguments)]
fn expectation_checked(
    renderer: &Renderer,
    level: Level<'_>,
    root: Result<&CaseRoot, &str>,
    program: &Program,
    baseline: Result<Baseline<'_>, &str>,
    not_compared: &[String],
    observable_left_out: &[String],
    stop: Option<&StopSection>,
    with_gap: bool,
) -> Option<Value> {
    let expectations = expectations(program);
    if expectations.is_empty() {
        return None;
    }
    let checked_against = |expect: &Table| match &baseline {
        Err(reason) => CheckedExpectation::inconclusive(*reason),
        Ok(baseline) => check(
            renderer,
            level,
            root,
            program,
            expect,
            baseline,
            not_compared,
            observable_left_out,
            stop,
            with_gap,
        )
        .unwrap_or_else(CheckedExpectation::inconclusive),
    };
    let checked = expectations
        .into_iter()
        .map(|(key, expect)| (key, checked_against(expect)))
        .collect();
    let ruling = combined(checked);
    let Some(gap) = &program.expect_for.gap.as_ref().filter(|_| with_gap) else {
        return Some(ruling.value());
    };
    Some(with_waiver(ruling, gap, || checked_against(&gap.reaches)))
}

/// An expectation's member under the flow's `[[waiver]]` of its program's expectation
/// ([`crate::manifest::SpecGap`]), `reaches` checking what the waiver states against the same
/// baseline: an expectation that does not hold and whose `reaches` holds is [`WAIVED`] (its
/// `difference` still the ruling's), outcome `waived`; one that holds keeps its verdict, and the
/// waiver has `lapsed`; any other keeps its verdict, outcome `not-waived`. Each has `waiver`:
/// its `cites`, `reason` and `outcome`, and `reaches`, the verdict of what the waiver states where
/// it was checked (an expectation that does not hold), with its `detail`.
fn with_waiver(
    ruling: CheckedExpectation,
    gap: &crate::manifest::SpecGap,
    reaches: impl FnOnce() -> CheckedExpectation,
) -> Value {
    let verdict = ruling.verdict;
    let mut value = ruling.value();
    let mut member = json!({"cites": gap.cites, "reason": gap.reason, "ticket": gap.ticket});
    let outcome = match verdict {
        ExpectationVerdict::Unmet => {
            let reached = reaches();
            member["reaches"] = json!(reached.verdict.as_str());
            member["detail"] = json!(reached.detail);
            if reached.verdict == ExpectationVerdict::Met {
                value["verdict"] = json!(WAIVED);
                WaiverOutcome::Waived
            } else {
                WaiverOutcome::NotWaived
            }
        }
        ExpectationVerdict::Met => WaiverOutcome::Lapsed,
        ExpectationVerdict::Inconclusive => WaiverOutcome::NotWaived,
    };
    member["outcome"] = json!(outcome.as_str());
    value["waiver"] = member;
    value
}

/// The `expectation` verdict of a program whose expectation does not hold and whose flow's waiver
/// states what its specification reaches ([`with_waiver`]): the specification is known not to
/// meet the ruling, in the way the waiver says. Status 0, counted apart; no obligation rests on it,
/// and a kill only as [`waived_at_reaches`] says.
pub const WAIVED: &str = "waived";

/// Whether `expectation`, a program row's `expectation` member (null where it states none),
/// says that the program's run refutes the ruling: `unmet`, or [`WAIVED`] (unmet, and the
/// flow says how). Such a program counts towards no obligation and no kill
/// ([`crate::results::counts`]): its run shows a fault of the specification, and a kill or a
/// covered obligation resting on it would rest on behaviour the ruling says is wrong. The one
/// exception is a kill on a program whose waiver's deviation holds ([`waived_at_reaches`]),
/// judged apart from this predicate.
#[must_use]
pub fn refutes(expectation: &Value) -> bool {
    expectation["verdict"] == ExpectationVerdict::Unmet.as_str() || expectation["verdict"] == WAIVED
}

/// Whether `expectation`, a program row's `expectation` member (null where it states none), says
/// that the program's baseline meets the expectations the flow checks of its case: verdict `holds`
/// (a lapsed waiver's included, since its verdict is the expectation's own).
#[must_use]
pub fn met(expectation: &Value) -> bool {
    expectation["verdict"] == ExpectationVerdict::Met.as_str()
}

/// Whether `expectation`, a program row's `expectation` member, says that the flow waives it and
/// the waiver's stated deviation holds: the expectation does not hold and the baseline reaches
/// the waiver's `reaches` (outcome `waived`, [`with_waiver`]). Such a program's run is refuted by
/// its ruling, yet the waiver states what it is, so a mutant whose ends differ from it and do not
/// meet the ruling either is told apart from the specification by the corpus: the program may
/// kill (`crate::results::kills_waived`), never a mutant that meets the ruling, a candidate fix.
#[must_use]
pub fn waived_at_reaches(expectation: &Value) -> bool {
    expectation["verdict"] == WAIVED
        && expectation["waiver"]["outcome"] == WaiverOutcome::Waived.as_str()
}

/// Whether `expectation`, a program row's `expectation` member, says that the flow's waiver of it
/// has lapsed ([`with_waiver`]): the specification meets the ruling now, so the waiver is stale.
/// Status 1.
#[must_use]
pub fn lapsed(expectation: &Value) -> bool {
    expectation["waiver"]["outcome"] == WaiverOutcome::Lapsed.as_str()
}

/// The one check of the expectations a flow checks of a case, each named by its key: one
/// expectation's check as it is; of two, the first unmet one, else the first inconclusive one,
/// else `met`, since the baseline meets the case's expectations only where it meets each. The
/// detail of two names the expectation it is of: the deciding one's, or every met one's that
/// has one.
fn combined(mut checked: Vec<(String, CheckedExpectation)>) -> CheckedExpectation {
    if checked.len() == 1 {
        return checked.remove(0).1;
    }
    let named = |key: &str, detail: Option<&str>, verdict: &str| match detail {
        Some(detail) => format!("`{key}`: {detail}"),
        None => format!("`{key}`: {verdict}"),
    };
    for verdict in [ExpectationVerdict::Unmet, ExpectationVerdict::Inconclusive] {
        if let Some((key, deciding)) = checked.iter().find(|(_, c)| c.verdict == verdict) {
            return CheckedExpectation {
                verdict,
                detail: Some(named(key, deciding.detail.as_deref(), verdict.as_str())),
                difference: deciding.difference.clone(),
            };
        }
    }
    let details = checked
        .iter()
        .filter_map(|(key, c)| Some(named(key, Some(c.detail.as_deref()?), "holds")))
        .collect::<Vec<_>>();
    CheckedExpectation {
        verdict: ExpectationVerdict::Met,
        detail: (!details.is_empty()).then(|| details.join("; ")),
        difference: None,
    }
}

/// The check of the statement of a program's `[[program]]` or `files` entry that it is rejected
/// before it runs at `stage` (`expect = { rejected = STAGE }`, `crate::admit`, module
/// documentation), as admission decided it: met where `refusal` is the refusal that rejected it
/// at that stage, unmet where admission admitted it (`refusal` is `None`): the specification then
/// accepts what the corpus says it must not. No run decides it, so it is never inconclusive, and it
/// has no difference: no end exists to show.
#[must_use]
pub fn rejection_check(
    stage: RejectedStage,
    refusal: Option<&AdmissionRefusal>,
) -> CheckedExpectation {
    let stated = format!("`expect = {{ rejected = \"{}\" }}`", stage.as_str());
    match refusal {
        Some(refusal) => CheckedExpectation {
            verdict: ExpectationVerdict::Met,
            detail: Some(format!(
                "rejected at `{}`, as the program states ({stated}): {}/{}: {}",
                stage.as_str(),
                refusal.stage,
                refusal.reason,
                refusal.detail
            )),
            difference: None,
        },
        None => CheckedExpectation {
            verdict: ExpectationVerdict::Unmet,
            detail: Some(format!(
                "the program states {stated}, and admission admits it: {}, so the \
                 specification accepts what the corpus says it must not",
                match stage {
                    RejectedStage::Parse => "every K text it binds parses",
                    RejectedStage::Input => "the front end's decoder reads every input it binds",
                }
            )),
            difference: None,
        },
    }
}

/// The finding a program row states of its ends' declared classes (`declared_end`): an end in no
/// declared class that the case does not expect.
pub const UNDECLARED_END: &str = "undeclared-end";
/// The finding of an end whose declared class is not decided.
pub const END_UNDECIDED: &str = "end-undecided";
/// The finding of an end at which ends of both declared classes hold.
pub const END_CLASSES_OVERLAP: &str = "end-classes-overlap";
/// The member of a program row naming the first end of its run that is of an end the flow
/// declares `incomplete`, `{end, ticket}` (`ticket` the end's reason as K text, null where it
/// states none); absent where no end is.
pub const INCOMPLETE: &str = "incomplete";
/// The finding of an end the flow declares `incomplete` whose reason gives no ticket (no value,
/// or a blank one, `crate::declared_ends::blank`).
pub const UNTICKETED_END: &str = "unticketed-end";

/// The detail of an [`UNTICKETED_END`] finding at end `index`, where the refusal at `item` holds.
fn unticketed(index: usize, item: &str) -> String {
    format!(
        "end {index}: the run ends at `{item}`, an end the flow declares incomplete, and its \
         reason gives no ticket (no value, or a blank one): an incomplete end names the work that \
         would give the program a value, so make its reason function give the ticket here"
    )
}

/// The incomplete end an end of declared class `class` is of, `(end, ticket)`, where it is one of
/// an end `incomplete` says the flow declares incomplete: a refusal at such an end, or an end of
/// several refusals each at such an end, named by the first in the order written. Where one of
/// several refusals is not at an incomplete end, the definition refuses the program there
/// (`crate::declared_ends`), and the end is judged by its refusals, so it is none. Every reader of
/// a side's ticket asks this: a baseline's ([`with_declared`], the row's [`INCOMPLETE`]) and a
/// mutant's (`search::waived`: a ticket answer is never a kill), so the two read one rule.
pub(crate) fn incomplete_end<'c>(
    class: &'c DeclaredEnd,
    incomplete: &dyn Fn(&str) -> bool,
) -> Option<(&'c String, &'c Option<String>)> {
    match class {
        DeclaredEnd::Refused { item, text, .. } => incomplete(item).then_some((item, text)),
        DeclaredEnd::Several { ends } => ends
            .first()
            .filter(|_| ends.iter().all(|(item, _, _)| incomplete(item)))
            .map(|(item, text, _)| (item, text)),
        _ => None,
    }
}

/// `row`, a program row whose `ends` are the summaries of `baseline`'s ends, with each end at
/// which no rule applies given its declared class (`crate::evidence`, "Declared ends"), and with
/// `declared_end`, `{finding, detail}`, where those classes are a finding: an end of class
/// `none` that the case does not expect (no expectation the flow checks states `class = "none"`)
/// is [`UNDECLARED_END`], since the definition has no rule there and does not call the state an
/// end; one of both classes is [`END_CLASSES_OVERLAP`]; one whose class is not decided is
/// [`END_UNDECIDED`]; one of a refused end the flow declares incomplete (`incomplete` says which)
/// that states no ticket is [`UNTICKETED_END`]: such an end says that the definition gives the
/// program no value yet, and only its ticket says which work would, so an end with none is the
/// definition's error, never a silence to accept. An end where several refusals hold
/// (`several-ends`) is of one class, `refused`, so it is no finding of its own: the definition
/// contradicts nothing there, it gives several answers of one class, which compare and checks
/// read as several ends, as they read a run with several ends. Each of its refusals is its end's
/// own, so one at an incomplete end that states no ticket is [`UNTICKETED_END`] as where it holds
/// alone, and the end is of an incomplete end (`incomplete`) where every refusal there is: only
/// then does the definition give the program no value on that path. Where several ends are
/// findings the row names the first of the most severe (overlap and an unticketed end, then a
/// gap, then an undecided class), by exit status. A row of a definition that declares no end, and
/// one with no
/// ends, is left as it is. `stop` is whether the corpus has a `[stop]`: an end then has a class
/// only where its `halt` is `own`. `classes` gives the declared classes of ends
/// (`AdmittedSpec::reported_ends`, each with the report a K flow's `[[end]]` gives beside it:
/// its facts), `renderer` reads a case's expected class, and `own` is the
/// flow's own declaration of its ends (`[[end]]`) where it declares them itself: the gap's detail
/// names it, and it says which ends are incomplete.
pub(crate) fn with_declared(
    renderer: &Renderer,
    classes: &dyn Fn(&[Pattern]) -> Option<Vec<crate::declared_ends::ReportedEnd>>,
    own: Option<&crate::declared_ends::KEnds>,
    program: &Program,
    row: &mut Value,
    baseline: &Baseline<'_>,
    stop: bool,
) {
    if baseline.class != ResultClass::Comparable.as_str() {
        return;
    }
    let (Some(texts), Some(summaries)) =
        (baseline.observable_ends.as_ref(), row["ends"].as_array())
    else {
        return;
    };
    if texts.len() != summaries.len() {
        return;
    }
    let mut asked = Vec::new();
    let mut ends = Vec::new();
    for (index, (text, summary)) in texts.iter().zip(summaries).enumerate() {
        if stop && summary["halt"] != "own" {
            continue;
        }
        let Ok(end) = parse_pattern(text) else {
            return;
        };
        asked.push(index);
        ends.push(end);
    }
    if ends.is_empty() {
        return;
    }
    let Some(declared) = classes(&ends) else {
        return;
    };
    // Either expectation the flow checks may state that the gap is meant.
    let gap_expected = renderer.get().is_some_and(|renderer| {
        expectations(program)
            .into_iter()
            .any(|(_, expect)| renderer.expected_class(expect).is_some_and(|c| c == "none"))
    });
    // How the definition declares an end: in the flow's `[[end]]` where it declares them
    // there (`own`), else in the front end's language.
    let incomplete = |item: &str| own.is_some_and(|ends| ends.incomplete(item));
    let declare = if own.is_some() {
        "declare it (a `[[end]]` of the flow whose function holds there), or add the rule that \
         is missing"
    } else {
        "declare it (`#[k::end(..)]`), add the rule that is missing, or state `class = \"none\"` \
         in the case's `expect` where the gap is meant"
    };
    let mut finding: Option<(u8, &'static str, String)> = None;
    for (index, (class, report)) in asked.into_iter().zip(&declared) {
        class.annotate(&mut row["ends"][index]);
        report.annotate(&mut row["ends"][index]);
        // The first end of the run that is of an incomplete end: on that path the definition
        // gives the program no value yet, so the program covers nothing
        // (`crate::results::covers`), and kink-campaign's ticket rule makes its pairs unknown.
        // The ticket is written as the end's reason is: its document where the front end gives
        // one (a K flow: a string's), else its K text.
        if let Some((item, text)) = incomplete_end(class, &incomplete)
            && row.get(INCOMPLETE).is_none_or(Value::is_null)
        {
            let document = match class {
                DeclaredEnd::Refused { reason, .. } => reason.clone(),
                DeclaredEnd::Several { .. } => report
                    .several
                    .first()
                    .and_then(|(reason, _)| reason.clone()),
                _ => None,
            };
            row[INCOMPLETE] =
                json!({"end": item, "ticket": document.unwrap_or_else(|| json!(text))});
        }
        let found = match class {
            DeclaredEnd::Overlap { finished, refused } => Some((
                0,
                END_CLASSES_OVERLAP,
                format!(
                    "end {index}: the declared ends `{finished}` (finished) and `{refused}` \
                     (refused) both hold; an end is of one class, so the definition contradicts \
                     itself: state the two ends so that no state is in both"
                ),
            )),
            DeclaredEnd::None if !gap_expected => Some((
                1,
                UNDECLARED_END,
                format!(
                    "end {index}: no rule applies and no declared end holds, so the definition \
                     does not account for this end: {declare}"
                ),
            )),
            DeclaredEnd::Undecided(detail) => Some((
                2,
                END_UNDECIDED,
                format!("end {index}: whether a declared end holds is not decided: {detail}"),
            )),
            DeclaredEnd::Refused {
                item,
                reason: None,
                text: None,
                ..
            } if incomplete(item) => Some((0, UNTICKETED_END, unticketed(index, item))),
            // One class, `refused`, of several refusals: no finding of its own (above), but each
            // refusal at an incomplete end states its ticket as one alone does.
            DeclaredEnd::Several { ends } => ends
                .iter()
                .find(|(item, text, _)| text.is_none() && incomplete(item))
                .map(|(item, _, _)| (0, UNTICKETED_END, unticketed(index, item))),
            _ => None,
        };
        if let Some(found) = found
            && finding.as_ref().is_none_or(|(rank, ..)| found.0 < *rank)
        {
            finding = Some(found);
        }
    }
    if let Some((_, name, detail)) = finding {
        row["declared_end"] = json!({"finding": name, "detail": detail});
    }
}

/// [`expectation_value`]'s check of `expect` against `baseline`, or why there is none.
#[allow(clippy::too_many_arguments)]
fn check(
    renderer: &Renderer,
    level: Level<'_>,
    root: Result<&CaseRoot, &str>,
    program: &Program,
    expect: &Table,
    baseline: &Baseline<'_>,
    not_compared: &[String],
    observable_left_out: &[String],
    stop: Option<&StopSection>,
    with_gap: bool,
) -> Result<CheckedExpectation, String> {
    let class = baseline.class;
    if class == ResultClass::ComparablePrefix.as_str() {
        return Err(
            "the baseline run is `comparable-prefix`: its bounds cut it before it ended, so it \
             has no end to check an end expectation against; it is compared by its observation \
             channels only"
                .to_owned(),
        );
    }
    if class != ResultClass::Comparable.as_str() {
        let cause = baseline
            .cause
            .map_or_else(String::new, |cause| format!(" ({cause})"));
        return Err(format!(
            "the baseline run is `{class}`{cause}: only a comparable baseline has ends kink \
             compares"
        ));
    }
    let Some(renderer) = renderer.get() else {
        let Level::Ends(Some((reader, spec))) = level else {
            return Err(
                "no front end reads expectations, so admission refuses the case".to_owned(),
            );
        };
        // On a narrowed baseline row (`with_gap`), project each observable end in `row["ends"]`
        // order so `difference.end` indexes `row["ends"]` 1-to-1 while still blanking every
        // `not_compared` cell to `\top`. For mutant rulings (`!with_gap`), keep `baseline.ends`
        // as projected under the caller's view.
        let listed = if with_gap
            && spec.result.state != spec.result.observable_state
            && let Some(obs_texts) = &baseline.observable_ends
        {
            obs_texts
                .iter()
                .map(|text| {
                    parse_pattern(text)
                        .map(|end| crate::projected::project(&spec.result, &end))
                        .map_err(|e| {
                            format!("an observable end of the baseline does not parse: {e}")
                        })
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            baseline
                .ends
                .as_ref()
                .ok_or("the baseline's result holds no ends")?
                .iter()
                .map(|text| {
                    parse_pattern(text)
                        .map_err(|e| format!("an end of the baseline does not parse: {e}"))
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        let expectation = ends::read(expect, "expect").map_err(|refusal| refusal.detail)?;
        return reader
            .with(spec, |matcher| {
                matcher.check(spec, &expectation, &listed, not_compared)
            })
            .and_then(|checked| checked)
            .map_err(|e| format!("the expectation cannot be checked: {e}"));
    };
    let listed = baseline
        .ends
        .as_ref()
        .ok_or("the baseline's result holds no ends")?
        .iter()
        .map(|text| {
            parse_pattern(text).map_err(|e| format!("an end of the baseline does not parse: {e}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let renderer: &dyn EndRenderer = renderer;
    let ends = listed.into_iter().collect::<BTreeSet<_>>();
    let observable_ends = match &baseline.observable_ends {
        Some(texts) if baseline.observable_ends != baseline.ends => texts
            .iter()
            .map(|text| {
                parse_pattern(text)
                    .map_err(|e| format!("an observable end of the baseline does not parse: {e}"))
            })
            .collect::<Result<BTreeSet<_>, _>>()?,
        _ => ends.clone(),
    };
    let root = root?;
    renderer
        .check_expectation(ExpectationCheck {
            expect,
            files: &mut root.case_files(program),
            ends: &ends,
            not_compared,
            observable_ends: &observable_ends,
            observable_left_out,
            stop,
        })
        .map_err(|e| format!("the expectation cannot be checked: {e}"))
}

#[cfg(test)]
mod tests {
    use super::{CheckedExpectation, ExpectationVerdict, combined};
    use serde_json::json;

    fn checked(verdict: ExpectationVerdict, detail: Option<&str>) -> CheckedExpectation {
        CheckedExpectation {
            verdict,
            detail: detail.map(str::to_owned),
            difference: (verdict == ExpectationVerdict::Unmet).then(|| json!({"at": detail})),
        }
    }

    /// One expectation's check is the row's as it is; of two, an unmet one decides, then an
    /// inconclusive one, and both must be met for `met`; the detail names the expectation.
    #[test]
    fn two_expectations_are_met_only_where_each_is() {
        use ExpectationVerdict::{Inconclusive, Met, Unmet};
        let one = checked(Inconclusive, Some("no end"));
        assert_eq!(combined(vec![("expect".into(), one.clone())]), one);
        let unscoped = "expect".to_owned();
        let scoped = "expect_for.X".to_owned();
        let unmet = combined(vec![
            (unscoped.clone(), checked(Inconclusive, Some("no end"))),
            (scoped.clone(), checked(Unmet, None)),
        ]);
        assert_eq!(unmet.verdict, Unmet);
        assert_eq!(
            unmet.detail.as_deref(),
            Some("`expect_for.X`: does-not-hold")
        );
        assert_eq!(unmet.difference, Some(json!({"at": null})));
        let inconclusive = combined(vec![
            (unscoped.clone(), checked(Met, None)),
            (scoped.clone(), checked(Inconclusive, Some("no end"))),
        ]);
        assert_eq!(
            inconclusive,
            CheckedExpectation {
                verdict: Inconclusive,
                detail: Some("`expect_for.X`: no end".to_owned()),
                difference: None,
            }
        );
        let met = combined(vec![
            (unscoped.clone(), checked(Met, Some("cells only"))),
            (scoped.clone(), checked(Met, None)),
        ]);
        assert_eq!(met.verdict, Met);
        assert_eq!(met.detail.as_deref(), Some("`expect`: cells only"));
        let bare = combined(vec![
            (unscoped, checked(Met, None)),
            (scoped, checked(Met, None)),
        ]);
        assert_eq!(bare.detail, None);
    }
}
