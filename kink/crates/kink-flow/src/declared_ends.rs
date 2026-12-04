//! The declared ends of a K flow (`[[end]]`, [`crate::manifest::EndDeclaration`]): their
//! resolution against the compiled definition at admission ([`resolve`]) and the class of each
//! end they give ([`KEnds::classes`]); README, "Declared ends of a K flow".
//!
//! # The contract
//!
//! An end is a state at which no rule applies, and its class is a property of that state alone,
//! so a declared end is a set of configurations: the definition holds it as a `Bool` function of
//! the configuration, true exactly on the end, and a `refused` end may also have a function of
//! the configuration giving its reason. A K definition can define both in K, so a K flow names
//! them by K label, and kink-flow evaluates them in the definition itself, as the definition's
//! own equations compute them. Each takes the configuration as the definition's own sentences
//! name it: its top cells, one parameter per top cell, in the order the configuration declares
//! them, each of its cell's sort (one `TCell` for a configuration wrapped in `<T>`). The
//! generated counter compilation adds beside them is no part of it: no sentence of the
//! definition names it, and every end kink-flow reads has its content erased.
//!
//! # The class of an end
//!
//! At an end every declared end's function is applied to the configuration and evaluated, each
//! within [`END_POLLS`] polls of the backend's one interruption point, with the definition's
//! equations and no implementation-chosen value (kink-native `invariant::evaluate`, the proof
//! route): simplification preserves the term's meaning, so a function that ends at `true` or
//! `false` has that value at the end, and at every configuration the end stands for. The
//! evaluation takes no reading of KCore's registry first, and where that ends short of a value by
//! the definition's own outcome it is made again under the decided readings, as the run that
//! reached the end reads (`under_decided_readings`; kink `trust.md`, "What every verdict holds
//! under"): a value that rests on a reading no registry choice takes is no value here.
//!
//! - where one's value is not decided (the evaluation spent its polls, ended short of `true` or
//!   `false`, or met a term the definition does not hold) the class is `undecided`, whatever the
//!   others answer: the undecided one may be of the other class, or the first in order;
//! - else where ends of both classes hold the definition contradicts itself: `overlap`, naming
//!   the first of each;
//! - else where none holds the end is a gap: `none`;
//! - else where `finished` ends hold, `finished`. Which of them holds decides no verdict (an
//!   accepted end is compared by its cells, never by the end that accepts it), so the summary
//!   names the first, in the order written;
//! - else `refused` ends hold, each giving its own refusal: its end and its reason, the answer a
//!   refusal gives. A `refused` end's reason is its reason function's value there, decided where
//!   the evaluation ends at a term that no longer applies the reason function, and `undecided`
//!   otherwise: a reason that does not evaluate is no reason the definition gives, so where the
//!   reason of any end that holds is undecided, the end is. Where one holds, its refusal is the
//!   end's (`refused`). Where several hold, they are several ends of one item each (decoding
//!   gives a function one entry), so several refusals, even where their reasons are one value:
//!   the end names the refusal, as an implementation's answer names the end it refuses at. The
//!   definition then gives several refusal answers at one configuration, and picking one by the
//!   order written would be a choice it does not make: the outcome is `several-ends`, naming
//!   each refusal in the order written. Its class is `refused` (every end that holds rejects the
//!   program), so acceptance reads it as a rejection; compare and checks read it as several
//!   ends, as a run with ends they tell apart (`several-ends`).
//!
//! An end's `facts` ([`EndReport`]) are evaluated where it holds, as its reason is, and a fact
//! that does not evaluate makes the class `undecided` as a reason that does not evaluate does;
//! a fact's value decides nothing.
//!
//! The ends a command reads are the slot's: each cell the slot leaves out is `\top` of its sort.
//! Each such placeholder becomes a fresh variable of its sort before the functions are applied,
//! so a class decided there holds whatever the cell holds, and one that depends on it ends short
//! of a value: `undecided`.
//!
//! The class is computed again by every command from the ends it reads: it is in no record,
//! digest or key, and it decides no comparison of two runs, which compare the final
//! configurations; only acceptance, findings and summaries read it.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use k_rust::k_rust_backend::definition::BackendDefinition;
use k_rust::k_rust_backend::term::{DomainKind, Sort};
use k_rust::kore::ast::{Pattern, Variable, VariableKind};
use k_rust::names::BuiltinSort;
use kink_corpus::admission::AdmissionRefusal;
use kink_native::invariant::{Invariant, Unvalued, UnvaluedCause, evaluate, evaluate_value};
use serde_json::Value;

use crate::evidence::{DeclaredEnd, EndReader, VALUE_CAP};
use crate::manifest::{EndClass, EndDeclaration, FlowManifest, end_symbol};

/// The polls of the backend's interruption point one evaluation of a declared end's function
/// may make: the budget krs's front end gives each of its own (`krs run`'s default budget of
/// polls), about thirty seconds of simplification on a desktop core. Only work that does not end
/// spends it, and a class it cuts is `undecided`, never a guess.
pub const END_POLLS: u64 = 30_000_000;

/// The stage of every refusal of a K flow's `[[end]]` declaration.
pub const STAGE: &str = "ends";
/// Reason: a flow a front end binds declares `[[end]]`; its front end reads the definition's
/// ends.
pub const FRONT_END_DECLARES: &str = "front-end-declares-ends";
/// Reason: a label names no symbol of the definition.
pub const UNKNOWN_FUNCTION: &str = "unknown-function";
/// Reason: a label names a symbol that is no function, or one with sort parameters.
pub const NOT_A_FUNCTION: &str = "not-a-function";
/// Reason: a function takes another number of parameters than the configuration has top cells.
pub const ARITY: &str = "arity";
/// Reason: a function's parameter is not of its top cell's sort.
pub const PARAMETER_SORT: &str = "parameter-sort";
/// Reason: an end's function does not return `Bool`.
pub const RESULT_SORT: &str = "result-sort";

/// The KORE symbol of the configuration's top, which compilation adds around the declared
/// configuration.
const GENERATED_TOP: &str = "Lbl'-LT-'generatedTop'-GT-'";
/// The sort of the generated counter cell.
const COUNTER_SORT: &str = "SortGeneratedCounterCell";

/// A function of the configuration, resolved: its KORE symbol.
#[derive(Clone, Debug)]
struct Function {
    symbol: String,
    /// Its K label, as written.
    label: String,
    /// Its result sort, as K writes it.
    result: String,
}

/// One declared end, resolved.
#[derive(Clone, Debug)]
struct Resolved {
    class: EndClass,
    /// The end's name in summaries (`declared_by`): its function's K label, as written.
    item: String,
    holds: Function,
    reason: Option<Function>,
    /// Whether the flow declares the end `incomplete` (its reason the ticket of the work that
    /// would give the program a value).
    incomplete: bool,
    /// Its facts, by name, in the order of their names: each evaluated where the end holds, as
    /// its reason is.
    facts: Vec<(String, Function)>,
}

/// A K flow's declared ends, resolved against its compiled definition ([`resolve`]), which give
/// the class of each end ([`Self::classes`]).
pub struct KEnds {
    ends: Vec<Resolved>,
    /// The configuration's top cells, as indices among the arguments of [`GENERATED_TOP`]: what
    /// every function of the configuration is applied to, in order.
    cells: Vec<usize>,
    /// The sort of each top cell, as K writes it, in the order of [`Self::cells`].
    cell_sorts: Vec<String>,
    definition: Arc<BackendDefinition>,
    /// The printer of a refused end's reason and of a fact as K text; `None` where no end has
    /// a reason or a fact.
    printer: Option<EndReader>,
    /// Each end's class and report, by whether the slot leaves cells out and the end, where
    /// every evaluation that decided them is a function of the end and the definition alone (no
    /// work bound and no host stop cut it, kink-native `Unvalued::kept`).
    memo: Mutex<BTreeMap<(bool, Pattern), (DeclaredEnd, EndReport)>>,
}

/// What a K flow's own `[[end]]` reports of an end beside its class ([`DeclaredEnd`], whose
/// shape a front end's renderer builds too, so it holds none of this): the facts of the end that
/// holds, and each `several-ends` entry's reason document and facts. Like the class, it is
/// computed again by every command from the ends a record holds, and is in no record, digest or
/// key; unlike the class, no reader decides anything by it.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct EndReport {
    /// The facts of the end that holds, by name ([`fact_document`]), for a `finished` end (the
    /// one `declared_by` names) or a `refused` one; `None` where the class is another, or the
    /// end declares no fact.
    pub facts: Option<serde_json::Map<String, Value>>,
    /// For a `several-ends` end, each refusal's reason document ([`string_document`]) and
    /// facts, in the order of `declared_ends`; empty for any other class.
    pub several: Vec<(Option<Value>, Option<serde_json::Map<String, Value>>)>,
}

impl EndReport {
    /// Adds the report to `summary`, an end summary [`DeclaredEnd::annotate`] has annotated with
    /// the class this report is of: `facts` where the end has some, and each `declared_ends`
    /// entry's `reason` (where it has a document) and `facts`.
    pub fn annotate(&self, summary: &mut Value) {
        if let Some(facts) = &self.facts {
            summary["facts"] = Value::Object(facts.clone());
        }
        let Some(entries) = summary
            .get_mut("declared_ends")
            .and_then(Value::as_array_mut)
        else {
            return;
        };
        for (entry, (reason, facts)) in entries.iter_mut().zip(&self.several) {
            if let Some(reason) = reason {
                entry["reason"] = reason.clone();
            }
            if let Some(facts) = facts {
                entry["facts"] = Value::Object(facts.clone());
            }
        }
    }
}

impl std::fmt::Debug for KEnds {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KEnds")
            .field("ends", &self.ends)
            .finish_non_exhaustive()
    }
}

/// Refuses `[[end]]` in a flow a front end binds (`FlowManifest::definition`): its front end
/// reads the definition's ends at its own level (krs: `#[k::end(..)]` in Rust), and two
/// declarations of one definition's ends would be two answers to one question.
///
/// # Errors
///
/// The refusal, stage [`STAGE`], reason [`FRONT_END_DECLARES`].
pub fn bound_flow_declares_none(manifest: &FlowManifest) -> Result<(), AdmissionRefusal> {
    match (&manifest.definition, manifest.ends.is_empty()) {
        (Some(definition), false) => Err(AdmissionRefusal {
            stage: STAGE.into(),
            reason: FRONT_END_DECLARES.into(),
            detail: format!(
                "[[end]] declares the ends of a K flow's definition by its K functions; the flow \
                 of `{definition}` is bound by a front end that reads the definition's ends \
                 itself (krs: `#[k::end(finished)]` and `#[k::end(refused)]` in Rust), so \
                 declare them there and remove [[end]]"
            ),
        }),
        _ => Ok(()),
    }
}

/// `manifest`'s `[[end]]` resolved against `definition`, the definition every program runs on,
/// with `printer` writing reasons; `None` where the manifest declares none.
///
/// # Errors
///
/// A refusal of stage [`STAGE`]: a label that names no symbol ([`UNKNOWN_FUNCTION`]), no
/// function ([`NOT_A_FUNCTION`]), a function of another arity ([`ARITY`]), of a parameter that is
/// not the configuration ([`PARAMETER_SORT`]), or an end's function that is not `Bool`
/// ([`RESULT_SORT`]).
pub fn resolve(
    manifest: &FlowManifest,
    definition: &Result<Arc<BackendDefinition>, String>,
    printer: impl FnOnce() -> EndReader,
) -> Result<Option<Arc<KEnds>>, AdmissionRefusal> {
    if manifest.ends.is_empty() {
        return Ok(None);
    }
    let definition = definition.as_ref().map_err(|reason| {
        refusal(
            UNKNOWN_FUNCTION,
            format!("the definition's functions cannot be read: {reason}"),
        )
    })?;
    let parameters = Parameters::of(definition);
    let ends = manifest
        .ends
        .iter()
        .enumerate()
        .map(|(index, end)| resolved(definition, &parameters, index, end))
        .collect::<Result<Vec<_>, _>>()?;
    let printer = ends
        .iter()
        .any(|end| end.reason.is_some() || !end.facts.is_empty())
        .then(printer);
    Ok(Some(Arc::new(KEnds {
        ends,
        cells: parameters.cells.iter().map(|(index, _)| *index).collect(),
        cell_sorts: parameters
            .cells
            .iter()
            .map(|(_, sort)| k_sort(*sort))
            .collect(),
        definition: Arc::clone(definition),
        printer,
        memo: Mutex::new(BTreeMap::new()),
    })))
}

fn refusal(reason: &str, detail: String) -> AdmissionRefusal {
    AdmissionRefusal {
        stage: STAGE.into(),
        reason: reason.into(),
        detail,
    }
}

/// The configuration's top cells, which a function of the configuration takes, in order: each
/// one's index among the arguments of [`GENERATED_TOP`] and its sort (every argument but the
/// generated counter).
struct Parameters {
    cells: Vec<(usize, Sort)>,
}

impl Parameters {
    fn of(definition: &BackendDefinition) -> Self {
        let cells = definition
            .symbols()
            .get(GENERATED_TOP)
            .map(|top| {
                top.argument_sorts
                    .iter()
                    .enumerate()
                    .filter(|(_, sort)| sort.name().as_ref() != COUNTER_SORT)
                    .map(|(index, sort)| (index, *sort))
                    .collect()
            })
            .unwrap_or_default();
        Self { cells }
    }

    /// The parameters a function of the configuration has, as K writes their sorts.
    fn written(&self) -> String {
        format!(
            "({})",
            self.cells
                .iter()
                .map(|(_, sort)| k_sort(*sort))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// A KORE sort as K writes it.
fn k_sort(sort: Sort) -> String {
    let name: &str = sort.name().as_ref();
    name.strip_prefix("Sort").unwrap_or(name).to_owned()
}

/// The `index`th declaration, resolved.
fn resolved(
    definition: &BackendDefinition,
    parameters: &Parameters,
    index: usize,
    end: &EndDeclaration,
) -> Result<Resolved, AdmissionRefusal> {
    let holds = function(
        definition,
        parameters,
        index,
        "function",
        &end.function,
        true,
    )?;
    let reason = end
        .reason
        .as_ref()
        .map(|label| function(definition, parameters, index, "reason", label, false))
        .transpose()?;
    // A fact is resolved as a reason is: a function of the configuration, of any result sort.
    let facts = end
        .facts
        .iter()
        .map(|(name, label)| {
            function(
                definition,
                parameters,
                index,
                &format!("facts.{name}"),
                label,
                false,
            )
            .map(|function| (name.clone(), function))
        })
        .collect::<Result<_, _>>()?;
    Ok(Resolved {
        class: end.class,
        item: end.function.clone(),
        holds,
        reason,
        incomplete: end.incomplete,
        facts,
    })
}

/// The function `label` of `end[index].key`, resolved: a function of the definition without sort
/// parameters, of the configuration alone, `Bool` where `boolean`.
fn function(
    definition: &BackendDefinition,
    parameters: &Parameters,
    index: usize,
    key: &str,
    label: &str,
    boolean: bool,
) -> Result<Function, AdmissionRefusal> {
    let at = format!("end[{index}].{key} `{label}`");
    let symbol = end_symbol(label);
    let declared = definition.symbols().get(symbol.as_str()).ok_or_else(|| {
        refusal(
            UNKNOWN_FUNCTION,
            format!("{at}: the definition declares no symbol of this K label"),
        )
    })?;
    // A declared function; a plain symbol is refused, even an `anywhere` one, which
    // `is_computed` (the disjunction alone) would admit.
    let attributes = &declared.attributes;
    if attributes.is_plain()
        || !(attributes.is_total_function() || attributes.is_partial_function())
    {
        return Err(refusal(
            NOT_A_FUNCTION,
            format!(
                "{at} is no function: an end is declared by a function of the configuration \
                 (`syntax Bool ::= {label}(..) [function]`)"
            ),
        ));
    }
    if !declared.sort_variables.is_empty() {
        return Err(refusal(
            NOT_A_FUNCTION,
            format!("{at} has sort parameters: an end's function is of the configuration alone"),
        ));
    }
    if declared.argument_sorts.len() != parameters.cells.len() {
        return Err(refusal(
            ARITY,
            format!(
                "{at} takes {} parameters, and the configuration has {} top cells: an end's \
                 function takes the configuration, one parameter per top cell, `{label}{}`",
                declared.argument_sorts.len(),
                parameters.cells.len(),
                parameters.written()
            ),
        ));
    }
    if let Some((position, (sort, _))) = declared
        .argument_sorts
        .iter()
        .zip(&parameters.cells)
        .enumerate()
        .find(|(_, (sort, (_, cell)))| *sort != cell)
    {
        return Err(refusal(
            PARAMETER_SORT,
            format!(
                "{at}'s parameter {position} is a `{}`: an end's function takes the \
                 configuration, one parameter per top cell, `{label}{}`",
                k_sort(*sort),
                parameters.written()
            ),
        ));
    }
    if boolean && !declared.result_sort.is_builtin(BuiltinSort::Bool) {
        return Err(refusal(
            RESULT_SORT,
            format!(
                "{at} returns `{}`: an end's function is a `Bool`, true exactly on the end",
                k_sort(declared.result_sort)
            ),
        ));
    }
    Ok(Function {
        symbol,
        label: label.to_owned(),
        result: k_sort(declared.result_sort),
    })
}

/// One evaluation's answer, and whether it may be kept ([`KEnds::memo`]).
struct Answer<T> {
    value: Result<T, String>,
    kept: bool,
}

impl<T> Answer<T> {
    fn of(value: Result<T, Unvalued>) -> Self {
        match value {
            Ok(value) => Self {
                value: Ok(value),
                kept: true,
            },
            Err(unvalued) => Self {
                kept: unvalued.kept(),
                value: Err(unvalued.reason),
            },
        }
    }
}

/// The reading of a refused end's reason ([`KEnds::reason_reading`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReasonReading {
    /// The pattern's text, written as an expectation's, whose condition holds the text read at
    /// the reason's sort.
    pub text: String,
    /// The reason function's K label and result sort, as K writes them.
    pub label: String,
    pub sort: String,
}

impl KEnds {
    /// The pattern that reads `text` as a term of the result sort of the declared refused end
    /// `item`'s reason function, `None` where `item` names no declared end with a reason: the
    /// configuration's top cells bound by variables, and the condition that `text`, a strict
    /// cast to that sort, is of the sort (its sort predicate, which every sort has), so that the
    /// lowering parses it at the sort, as an expectation's pattern is parsed; a text of another
    /// sort does not read. The closing parenthesis is on a line of its own, so a line comment in
    /// the text cannot reach it. The pattern is never matched: the term is taken from its
    /// condition (`crate::expect::ends::EndMatcher::read_reason`).
    #[must_use]
    pub fn reason_reading(&self, item: &str, text: &str) -> Option<ReasonReading> {
        let reason = self
            .ends
            .iter()
            .find(|end| end.class == EndClass::Refused && end.item == item)?
            .reason
            .as_ref()?;
        let body = self
            .cell_sorts
            .iter()
            .enumerate()
            .map(|(index, sort)| format!("KinkReasonCell{index}:{sort}"))
            .collect::<Vec<_>>()
            .join(" ");
        Some(ReasonReading {
            text: format!(
                "{body} requires is{sort}(({text}\n)::{sort})",
                sort = reason.result
            ),
            label: reason.label.clone(),
            sort: reason.result.clone(),
        })
    }

    /// The value of the declared refused end `item`'s reason function at `end` (a final
    /// configuration as the slot compares it, each cell of `not_compared` `\top` of its sort,
    /// which becomes a fresh variable), `None` where `item` has no reason function; `Err` where
    /// the evaluation does not end at a value (module documentation, "The class of an end").
    #[must_use]
    pub fn reason_value(&self, end: &Pattern, item: &str) -> Option<Result<Pattern, String>> {
        let reason = self
            .ends
            .iter()
            .find(|declared| declared.class == EndClass::Refused && declared.item == item)?
            .reason
            .as_ref()?;
        let end = with_variables(end, &mut 0);
        Some(self.reason_term(&end, reason).value)
    }

    /// The document of `value`, a reason's value, where it is a string ([`string_document`]).
    #[must_use]
    pub fn string_document(&self, value: &Pattern) -> Option<Value> {
        string_document(&self.definition, value)
    }

    /// Whether a `finished` end is declared.
    #[must_use]
    pub fn declares_finished(&self) -> bool {
        self.ends.iter().any(|end| end.class == EndClass::Finished)
    }

    /// The class of each of `ends`, in their order (module documentation, "The class of an
    /// end"): each a final configuration as the slot compares it, the counter erased and each
    /// cell of `not_compared` (by K cell name) `\top` of its sort.
    pub fn classes(&self, ends: &[Pattern], not_compared: &[String]) -> Vec<DeclaredEnd> {
        self.reported(ends, not_compared)
            .into_iter()
            .map(|(class, _)| class)
            .collect()
    }

    /// The class of each of `ends`, as [`Self::classes`], each with its report
    /// ([`EndReport`]): the facts and `several-ends` reason documents a summary writes beside it.
    pub fn reported(
        &self,
        ends: &[Pattern],
        not_compared: &[String],
    ) -> Vec<(DeclaredEnd, EndReport)> {
        let left_out = !not_compared.is_empty();
        ends.iter()
            .map(|end| {
                let key = (left_out, end.clone());
                if let Some(known) = self
                    .memo
                    .lock()
                    .ok()
                    .and_then(|memo| memo.get(&key).cloned())
                {
                    return known;
                }
                let (class, report, kept) = self.class(end, left_out);
                if kept && let Ok(mut memo) = self.memo.lock() {
                    memo.insert(key, (class.clone(), report.clone()));
                }
                (class, report)
            })
            .collect()
    }

    /// The class of `end`, its report, and whether every evaluation they read may be kept.
    fn class(&self, end: &Pattern, left_out: bool) -> (DeclaredEnd, EndReport, bool) {
        let end = with_variables(end, &mut 0);
        let mut kept = true;
        let mut held = Vec::new();
        let mut undecided = None;
        for declared in &self.ends {
            let answer = self.holds(&end, &declared.holds);
            kept &= answer.kept;
            match answer.value {
                Ok(true) => held.push(declared),
                Ok(false) => {}
                Err(reason) => {
                    undecided.get_or_insert_with(|| (declared.item.clone(), reason));
                }
            }
        }
        let cells = if left_out {
            "; the corpus leaves cells out of its ends (cells no projection compares, \
             unobservable cells), and the class may depend on their content"
        } else {
            ""
        };
        let none = EndReport::default();
        if let Some((item, reason)) = undecided {
            return (
                DeclaredEnd::Undecided(format!(
                    "whether the declared end `{item}` holds is undecided: {reason}{cells}"
                )),
                none,
                kept,
            );
        }
        let first = |class| held.iter().find(|end| end.class == class);
        if let (Some(finished), Some(refused)) =
            (first(EndClass::Finished), first(EndClass::Refused))
        {
            return (
                DeclaredEnd::Overlap {
                    finished: finished.item.clone(),
                    refused: refused.item.clone(),
                },
                none,
                kept,
            );
        }
        let Some(end_held) = held.first() else {
            return (DeclaredEnd::None, none, kept);
        };
        // The undecided class of an end that holds whose fact `name` does not evaluate.
        let fact_undecided = |item: &str, name: &str, why: &str| {
            DeclaredEnd::Undecided(format!(
                "the declared end `{item}` holds, and the evaluation of its fact `{name}` \
                 {why}{cells}"
            ))
        };
        if end_held.class == EndClass::Finished {
            // Every end that holds is finished: the class is `finished` whichever holds, and no
            // verdict reads which, so the item named is the first (module documentation), and
            // the facts reported are its.
            let facts = match self.facts(&end, end_held, &mut kept) {
                Ok(facts) => facts,
                Err((name, why)) => {
                    return (fact_undecided(&end_held.item, &name, &why), none, kept);
                }
            };
            return (
                DeclaredEnd::Finished {
                    item: end_held.item.clone(),
                },
                EndReport {
                    facts,
                    several: Vec::new(),
                },
                kept,
            );
        }
        // Every end that holds is refused, each giving its own refusal: its end and its reason,
        // with its facts beside them.
        let mut refusals = Vec::with_capacity(held.len());
        for declared in &held {
            let item = declared.item.clone();
            let facts = match self.facts(&end, declared, &mut kept) {
                Ok(facts) => facts,
                Err((name, why)) => return (fact_undecided(&item, &name, &why), none, kept),
            };
            let Some(reason) = &declared.reason else {
                refusals.push((item, None, None, facts));
                continue;
            };
            let answer = self.reason_term(&end, reason);
            kept &= answer.kept;
            match answer.value {
                // An incomplete end's reason is its ticket, the name of the work that would give
                // the program a value. A domain value with no character in it names nothing, so
                // the end states no ticket, as one without a reason function would; the program
                // row's finding says so (`crate::expect::UNTICKETED_END`). Each end that holds
                // gives its own refusal, so this holds of each, however many hold.
                Ok(value) if declared.incomplete && blank(&value) => {
                    refusals.push((item, None, None, facts));
                }
                Ok(value) => refusals.push((
                    item,
                    string_document(&self.definition, &value),
                    Some(self.printed(&value)),
                    facts,
                )),
                Err(why) => {
                    return (
                        DeclaredEnd::Undecided(format!(
                            "the declared end `{item}` holds, and the evaluation of its reason \
                             {why}{cells}"
                        )),
                        none,
                        kept,
                    );
                }
            }
        }
        // Decoding gives each function one entry, so two ends that hold are two items, and two
        // refusals: the definition gives several here, not one. A `several-ends` entry of the
        // class carries its item and its reason's text alone ([`DeclaredEnd::Several`], whose
        // shape krs's front end builds too); its reason's document and facts are the report's.
        match <[_; 1]>::try_from(refusals) {
            Ok([(item, reason, text, facts)]) => (
                DeclaredEnd::Refused { item, reason, text },
                EndReport {
                    facts,
                    several: Vec::new(),
                },
                kept,
            ),
            Err(ends) => {
                let several = ends
                    .iter()
                    .map(|(_, reason, _, facts)| (reason.clone(), facts.clone()))
                    .collect();
                (
                    DeclaredEnd::Several {
                        ends: ends
                            .into_iter()
                            .map(|(item, _, text, _)| (item, text))
                            .collect(),
                    },
                    EndReport {
                        facts: None,
                        several,
                    },
                    kept,
                )
            }
        }
    }

    /// The facts of `declared`, an end that holds at `end`, by name ([`fact_document`]); `None`
    /// where it declares none. A fact is evaluated as a reason is ([`Self::reason_term`]), and,
    /// as of a reason, one that does not evaluate is no value the definition gives there:
    /// `Err` names it and says why, and the end's class is undecided (README, "Declared ends of
    /// a K flow"). `kept` is cleared where an evaluation may not be kept.
    #[allow(clippy::type_complexity)]
    fn facts(
        &self,
        end: &Pattern,
        declared: &Resolved,
        kept: &mut bool,
    ) -> Result<Option<serde_json::Map<String, Value>>, (String, String)> {
        if declared.facts.is_empty() {
            return Ok(None);
        }
        let mut facts = serde_json::Map::new();
        for (name, function) in &declared.facts {
            let answer = self.reason_term(end, function);
            *kept &= answer.kept;
            let value = answer.value.map_err(|why| (name.clone(), why))?;
            facts.insert(
                name.clone(),
                fact_document(&self.definition, &value, || self.printed(&value)),
            );
        }
        Ok(Some(facts))
    }

    /// Whether `function`, a declared end's, holds at `end`.
    fn holds(&self, end: &Pattern, function: &Function) -> Answer<bool> {
        let Some((cells, paths)) = self.applied(end) else {
            return Answer {
                value: Err(not_a_configuration()),
                kept: true,
            };
        };
        Answer::of(under_decided_readings(&self.definition, || {
            evaluate(
                &self.definition,
                &cells,
                Invariant {
                    symbol: &function.symbol,
                    cells: &paths,
                },
                END_POLLS,
            )
        }))
        .map_err(|reason| {
            // kink-native names the function it evaluates an invariant's.
            let reason = reason.replace("the invariant's evaluation", "the evaluation");
            format!("ended short of `true` or `false`: {reason}")
        })
    }

    /// What a function of the configuration is applied to at `end`: its top cells, in order,
    /// each with a path naming it to kink-native's evaluation (an identifier there, the cells
    /// being given); `None` where `end` is no configuration of the top cell.
    fn applied<'e>(&self, end: &'e Pattern) -> Option<(Vec<&'e Pattern>, Vec<Vec<String>>)> {
        let Pattern::Application { symbol, arguments } = end else {
            return None;
        };
        if symbol.name != GENERATED_TOP {
            return None;
        }
        let cells = self
            .cells
            .iter()
            .map(|index| arguments.get(*index))
            .collect::<Option<Vec<_>>>()?;
        let paths = self
            .cells
            .iter()
            .map(|index| vec![GENERATED_TOP.to_owned(), index.to_string()])
            .collect();
        Some((cells, paths))
    }

    /// A reason's value as K text.
    fn printed(&self, value: &Pattern) -> String {
        self.printer.as_ref().map_or_else(
            || value.to_string(),
            |printer| {
                printer.print(value, VALUE_CAP)["text"]
                    .as_str()
                    .map_or_else(|| value.to_string(), str::to_owned)
            },
        )
    }

    /// Whether the end `item` is one the flow declares `incomplete`.
    #[must_use]
    pub fn incomplete(&self, item: &str) -> bool {
        self.ends
            .iter()
            .any(|end| end.incomplete && end.item == item)
    }

    /// Whether the flow declares some end `incomplete`: only then can a run end in a ticket.
    #[must_use]
    pub fn declares_incomplete(&self) -> bool {
        self.ends.iter().any(|end| end.incomplete)
    }

    /// The ends the flow declares `incomplete`, by item, in the order written: what tier 1's
    /// context names of the ticket rule (`search::session`), on which every pair at one depends.
    #[must_use]
    pub fn incomplete_items(&self) -> Vec<&str> {
        self.ends
            .iter()
            .filter(|end| end.incomplete)
            .map(|end| end.item.as_str())
            .collect()
    }

    /// The reason `function` gives at `end`, as a term: its value, where the evaluation ends at a
    /// term that no longer applies the function.
    fn reason_term(&self, end: &Pattern, function: &Function) -> Answer<Pattern> {
        let Some((cells, paths)) = self.applied(end) else {
            return Answer {
                value: Err(not_a_configuration()),
                kept: true,
            };
        };
        // A term that still applies the function is no value, which the evaluation under the
        // decided readings may yet give.
        let answer = Answer::of(under_decided_readings(&self.definition, || {
            evaluate_value(
                &self.definition,
                &cells,
                Invariant {
                    symbol: &function.symbol,
                    cells: &paths,
                },
                END_POLLS,
            )
            .and_then(|value| {
                if applies(&value, &function.symbol) {
                    return Err(Unvalued {
                        reason: format!("ended short of a value, at `{}`", cut(&value.to_string())),
                        cause: UnvaluedCause::Definition,
                    });
                }
                Ok(value)
            })
        }));
        Answer {
            value: answer.value.map_err(|reason| {
                if reason.starts_with("ended short") {
                    reason
                } else {
                    format!("gave no value: {reason}")
                }
            }),
            kept: answer.kept,
        }
    }
}

/// The value `evaluation` (of a declared end's function, or a reason's, at an end) gives, taking
/// no reading first, and else under the decided readings, as the definition's run reads (module
/// documentation, "The class of an end"). Taking no reading, k-rust withholds every step that
/// rests on a reading of KCore's registry (a set of a hookless sort's tokens is two elements only
/// under kk:t440's `distinct-elements`; a `functional`-alone symbol's one value rests on kk:t397's
/// `functional-axiom`), so a value found so holds under every reading and is kept. Where it ends
/// short of a value by the definition's own outcome (a condition or a residual left; never a work
/// bound or the host, which no reading lifts), it is evaluated again in k-rust's default mode
/// (kink-native `execution::under_decided_readings`), as the run is: its value there counts where
/// every reading it took is decided, the readings the run's own verdicts hold under (kink
/// `trust.md`, "What every verdict holds under"); where it needs a reading that is not decided (an
/// undecided parameter's, or krust's own pick at a row decided `rest`), or meets a point it takes
/// no reading of, it gives none, and the reason says so. An evaluation under the readings that the
/// work bound or the host cuts is that answer, which is not kept.
fn under_decided_readings<T>(
    definition: &BackendDefinition,
    evaluation: impl Fn() -> Result<T, Unvalued>,
) -> Result<T, Unvalued> {
    let unvalued = match evaluation() {
        Err(unvalued) if unvalued.cause == UnvaluedCause::Definition => unvalued,
        answer => return answer,
    };
    match kink_native::execution::under_decided_readings(definition, &evaluation) {
        Some(Ok(value)) => Ok(value),
        Some(Err(under)) if under.cause != UnvaluedCause::Definition => Err(under),
        Some(Err(_)) => Err(unvalued),
        None => Err(Unvalued {
            reason: format!(
                "{} (taking no reading), and under the decided readings it rests on a reading \
                 that is not decided or a point that takes none",
                unvalued.reason
            ),
            cause: UnvaluedCause::Definition,
        }),
    }
}

/// The document of a refused end's reason at its declared type, where `value`, the reason's
/// value, is a string: a domain value of a sort `definition` hooks `STRING.String`, under any
/// name (the hook states the sort's domain, never its name: kk:t405-hook-attribute D,
/// [`BackendDefinition::has_domain`]), whose elements are strings and whose stored value is the
/// string the domain value denotes, so its document is that string, as the backend's own
/// string hooks read it. `None` for any other value: a domain value of another domain (or of a
/// sort with no hook, whose texts are tokens, not strings), any term that is not a domain value
/// as written (an injection of a string into a supersort is a value of that supersort), a
/// value at a sort with a variable, or a payload that is no UTF-8 text. The string is the
/// term's own, never read back from its K text.
pub(crate) fn string_document(definition: &BackendDefinition, value: &Pattern) -> Option<Value> {
    let Pattern::DomainValue { sort, value } = value else {
        return None;
    };
    let sort = closed_sort(sort)?;
    if !definition.has_domain(&sort, DomainKind::String) {
        return None;
    }
    value
        .as_utf8()
        .ok()
        .map(|text| Value::String(text.to_owned()))
}

/// The largest integer every JSON reader reads exactly: `2^53 - 1`, past which a reader that
/// holds numbers as binary64 (JavaScript's, TypeScript's) rounds.
const EXACT_JSON_INTEGER: u64 = (1 << 53) - 1;

/// The document of a fact's value `value` (`EndReport::facts`): a domain value is its element,
/// read from the term by the domain the definition hooks its sort with, under any name
/// ([`BackendDefinition::has_domain`]):
///
/// - a string (`STRING.String`) is a JSON string, the string itself ([`string_document`]);
/// - an integer (`INT.Int`) is a JSON integer where its magnitude is at most `2^53 - 1`, which
///   every JSON reader reads exactly, and else a JSON string of its decimal digits (the domain
///   value's canonical text, a `-` and digits), so that no reader rounds it;
/// - a Boolean (`BOOL.Bool`) is a JSON Boolean.
///
/// Any other value (a domain value of another domain, an injection into a supersort, a
/// constructor's term) is `{"text": <K text>}`, its K text as `printed` writes it.
pub(crate) fn fact_document(
    definition: &BackendDefinition,
    value: &Pattern,
    printed: impl FnOnce() -> String,
) -> Value {
    if let Some(document) = string_document(definition, value) {
        return document;
    }
    if let Pattern::DomainValue {
        sort,
        value: stored,
    } = value
        && let Some(sort) = closed_sort(sort)
        && let Ok(text) = stored.as_utf8()
    {
        if definition.has_domain(&sort, DomainKind::Int) {
            if let Ok(integer) = text.parse::<i64>()
                && integer.unsigned_abs() <= EXACT_JSON_INTEGER
            {
                return Value::from(integer);
            }
            let digits = text.strip_prefix('-').unwrap_or(text);
            if !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit()) {
                return Value::String(text.to_owned());
            }
        }
        if definition.has_domain(&sort, DomainKind::Bool) {
            match text {
                "true" => return Value::Bool(true),
                "false" => return Value::Bool(false),
                _ => {}
            }
        }
    }
    serde_json::json!({ "text": printed() })
}

/// `sort` as a backend sort, `None` where it holds a sort variable.
fn closed_sort(sort: &k_rust::kore::ast::Sort) -> Option<Sort> {
    match sort {
        k_rust::kore::ast::Sort::Application { name, arguments } => Some(Sort::application(
            name.as_str(),
            arguments.iter().map(closed_sort).collect::<Option<_>>()?,
        )),
        k_rust::kore::ast::Sort::Variable(_) => None,
    }
}

/// Whether `value`, the value of an incomplete end's reason, names no ticket: a domain value
/// (a `String`'s, say) with no character but white space. Any other term, a constructor's
/// application above all, states something, and so does a domain value with a character.
pub(crate) fn blank(value: &Pattern) -> bool {
    matches!(
        value,
        Pattern::DomainValue { value, .. } if value.as_bytes().iter().all(u8::is_ascii_whitespace)
    )
}

impl<T> Answer<T> {
    fn map_err(self, f: impl FnOnce(String) -> String) -> Self {
        Self {
            value: self.value.map_err(f),
            kept: self.kept,
        }
    }
}

fn not_a_configuration() -> String {
    "the end is no configuration of the definition's top cell, so no function of the \
     configuration applies to it"
        .to_owned()
}

/// Whether `pattern` applies `symbol` anywhere.
fn applies(pattern: &Pattern, symbol: &str) -> bool {
    match pattern {
        Pattern::Application {
            symbol: head,
            arguments,
        } => head.name == symbol || arguments.iter().any(|argument| applies(argument, symbol)),
        Pattern::AssociativeApplication {
            symbol: head,
            arguments,
            ..
        } => head.name == symbol || arguments.iter().any(|argument| applies(argument, symbol)),
        other => other.to_string().contains(symbol),
    }
}

/// `text` cut after 160 characters.
pub(crate) fn cut(text: &str) -> String {
    const SHOWN: usize = 160;
    if text.chars().count() <= SHOWN {
        text.to_owned()
    } else {
        format!("{}...", text.chars().take(SHOWN).collect::<String>())
    }
}

/// `pattern` with each `\top` of a sort, the placeholder of a cell the slot leaves out, replaced
/// by a fresh element variable of its sort, numbered from `fresh` (module documentation, "The
/// class of an end").
fn with_variables(pattern: &Pattern, fresh: &mut usize) -> Pattern {
    match pattern {
        Pattern::Top { sort } => variable(sort, fresh),
        Pattern::Application { symbol, arguments } => Pattern::Application {
            symbol: symbol.clone(),
            arguments: arguments
                .iter()
                .map(|argument| with_variables(argument, fresh))
                .collect(),
        },
        other => other.clone(),
    }
}

/// A fresh element variable of `sort`, the `fresh`th.
fn variable(sort: &k_rust::kore::ast::Sort, fresh: &mut usize) -> Pattern {
    let name = format!("VarKinkEnd'Unds'{fresh}");
    *fresh += 1;
    Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name,
        sort: sort.clone(),
    })
}

impl crate::admit::AdmittedSpec {
    /// The ticket a run answers with at `ends`, its ends where no rule applies as the flow's
    /// second slot projects them (`crate::projected::project`): the first of them, in the order
    /// given, whose declared class is of an end the flow declares incomplete
    /// (`crate::expect::incomplete_end`), as `(end, ticket text)`. The classes are this, the
    /// baseline, definition's own declared-end functions' ([`Self::declared_ends`]): the one
    /// observer for a baseline's row (`incomplete`), a mutant's ends (`search::waived`) and
    /// kink-campaign's `TicketJudge` (`crate::results::BaselineRunner`), so an edit of a declared
    /// end's function changes no class. `None` where the flow declares no incomplete end, or no
    /// declared end reads them.
    #[must_use]
    pub fn ticket(
        &self,
        renderer: &crate::evidence::Renderer,
        ends: &[Pattern],
    ) -> Option<(String, Option<String>)> {
        let own = self
            .ends
            .as_deref()
            .filter(|own| own.declares_incomplete())?;
        let classes = self.declared_ends(renderer, ends, &self.result.not_compared)?;
        classes.iter().find_map(|class| {
            crate::expect::incomplete_end(class, &|item| own.incomplete(item))
                .map(|(end, text)| (end.clone(), text.clone()))
        })
    }

    /// [`Self::declared_ends`], each class with the report the flow's own `[[end]]` gives beside
    /// it ([`EndReport`], its facts; [`KEnds::reported`]); a front end's renderer's classes have
    /// an empty report.
    #[must_use]
    pub fn reported_ends(
        &self,
        renderer: &crate::evidence::Renderer,
        ends: &[Pattern],
        not_compared: &[String],
    ) -> Option<Vec<(DeclaredEnd, EndReport)>> {
        renderer
            .get()
            .and_then(|renderer| renderer.declared_ends(ends, not_compared))
            .map(|classes| {
                classes
                    .into_iter()
                    .map(|class| (class, EndReport::default()))
                    .collect()
            })
            .or_else(|| {
                self.ends
                    .as_ref()
                    .map(|declared| declared.reported(ends, not_compared))
            })
    }

    /// The declared class of each of `ends` (each where no rule applies, as the slot compares
    /// it, each cell of `not_compared` `\top` of its sort): the front end's renderer's where it
    /// reads declared ends (`FlowManifest::end_renderer`), else the flow's own `[[end]]`'s
    /// ([`KEnds::classes`]); `None` where neither reads a declared end. A flow has at most one of
    /// the two: admission refuses `[[end]]` in a flow a front end binds.
    #[must_use]
    pub fn declared_ends(
        &self,
        renderer: &crate::evidence::Renderer,
        ends: &[Pattern],
        not_compared: &[String],
    ) -> Option<Vec<DeclaredEnd>> {
        renderer
            .get()
            .and_then(|renderer| renderer.declared_ends(ends, not_compared))
            .or_else(|| {
                self.ends
                    .as_ref()
                    .map(|declared| declared.classes(ends, not_compared))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::{fact_document, string_document};
    use k_rust::k_rust_backend::definition::BackendDefinition;
    use k_rust::kore::parser::{parse_definition, parse_pattern};
    use serde_json::json;

    /// A refused end's reason is a string document exactly where its value is a domain value of
    /// a sort hooked `STRING.String`, whatever the sort's name: `SortText` hooked so is one, and
    /// its document is the string the domain value denotes (a quote and a backslash in it are
    /// characters of the string, not of its spelling); `SortString` declared without the hook is
    /// a sort of tokens, not strings, so its domain value is no string; nor is an integer, an
    /// injection of a string into a supersort, or a constructor's application.
    #[test]
    fn a_reason_is_a_string_document_exactly_at_a_sort_hooked_string() {
        let definition = BackendDefinition::internalize(
            &parse_definition(
                r#"[]
                module MAIN
                    hooked-sort SortText{} [hook{}("STRING.String"), hasDomainValues{}()]
                    sort SortString{} [hasDomainValues{}()]
                    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                    sort SortKItem{} []
                    sort SortReason{} []
                    symbol inj{From, To}(From) : To []
                    symbol Lblwhy{}() : SortReason{} [constructor{}(), functional{}()]
                endmodule []"#,
            )
            .expect("the fixture parses"),
            "MAIN",
        )
        .expect("the fixture loads");
        let document = |text: &str| {
            string_document(&definition, &parse_pattern(text).expect("the term parses"))
        };
        assert_eq!(
            document(r#"\dv{SortText{}}("KK-1 \"quoted\" back\\slash")"#),
            Some(json!("KK-1 \"quoted\" back\\slash"))
        );
        assert_eq!(document(r#"\dv{SortText{}}("")"#), Some(json!("")));
        // Code points past ASCII, written as KORE escapes, are the string's characters.
        assert_eq!(
            document(r#"\dv{SortText{}}("caf\xe9 Ā \U0001F600")"#),
            Some(json!("caf\u{e9} \u{100} \u{1F600}"))
        );
        assert_eq!(document(r#"\dv{SortString{}}("KK-1")"#), None);
        assert_eq!(document(r#"\dv{SortInt{}}("7")"#), None);
        assert_eq!(
            document(r#"inj{SortText{}, SortKItem{}}(\dv{SortText{}}("KK-1"))"#),
            None
        );
        assert_eq!(document("Lblwhy{}()"), None);
    }

    /// A fact's document is its element where its value is a domain value of a sort hooked
    /// `STRING.String`, `INT.Int` or `BOOL.Bool`, whatever the sort's name; an integer past
    /// `2^53 - 1` in magnitude (`i64::MIN` among them) is the string of its digits; any other value
    /// is its K text.
    #[test]
    fn a_fact_is_its_element_at_a_hooked_sort_and_else_its_text() {
        let definition = BackendDefinition::internalize(
            &parse_definition(
                r#"[]
                module MAIN
                    hooked-sort SortText{} [hook{}("STRING.String"), hasDomainValues{}()]
                    hooked-sort SortNumber{} [hook{}("INT.Int"), hasDomainValues{}()]
                    hooked-sort SortTruth{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                    sort SortInt{} [hasDomainValues{}()]
                    sort SortReason{} []
                    symbol Lblwhy{}() : SortReason{} [constructor{}(), functional{}()]
                endmodule []"#,
            )
            .expect("the fixture parses"),
            "MAIN",
        )
        .expect("the fixture loads");
        let document = |text: &str| {
            fact_document(
                &definition,
                &parse_pattern(text).expect("the term parses"),
                || "TEXT".to_owned(),
            )
        };
        assert_eq!(document(r#"\dv{SortText{}}("a")"#), json!("a"));
        assert_eq!(document(r#"\dv{SortNumber{}}("-7")"#), json!(-7));
        assert_eq!(
            document(r#"\dv{SortNumber{}}("9007199254740991")"#),
            json!(9_007_199_254_740_991_i64)
        );
        assert_eq!(
            document(r#"\dv{SortNumber{}}("9007199254740992")"#),
            json!("9007199254740992")
        );
        assert_eq!(
            document(r#"\dv{SortNumber{}}("-9223372036854775808")"#),
            json!("-9223372036854775808")
        );
        assert_eq!(
            document(r#"\dv{SortNumber{}}("123456789012345678901234567890")"#),
            json!("123456789012345678901234567890")
        );
        assert_eq!(document(r#"\dv{SortTruth{}}("true")"#), json!(true));
        assert_eq!(document(r#"\dv{SortTruth{}}("false")"#), json!(false));
        assert_eq!(document(r#"\dv{SortInt{}}("7")"#), json!({"text": "TEXT"}));
        assert_eq!(document("Lblwhy{}()"), json!({"text": "TEXT"}));
    }
}
