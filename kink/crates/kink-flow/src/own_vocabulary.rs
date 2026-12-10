//! What kink-flow's own front end gives `compare` on a K flow ([`OwnVocabulary`]): an
//! implementation compared by acceptance, by its metrics and, under `kink-implementation/6`, by
//! the K cells of its end (README, "Comparing implementations on a K flow").
//!
//! The protocol gives an implementation the program's inputs and, where it is given `start`, the
//! definition's start, and reads its end. On a K flow the inputs are the program's K texts by
//! configuration variable, each a `{"$text": ..}` document as krs writes a text program. What an
//! acceptance view compares needs no more: the definition's side is whether it accepts the
//! program, from its ends' declared classes and the stop (`crate::compare::ends_acceptance_of`),
//! which the K flow has (`[[end]]`, `crate::declared_ends`), and the implementation's side is its
//! answer's word. A `metric` view reads the answer's `metrics` alone.
//!
//! # End views of K cells
//!
//! A K flow's cell vocabulary is its K terms: a cell is named by its K name (`compare =
//! ["credit"]`) and its content is K text. An end view of an implementation of
//! `kink-implementation/6` compares the cells it names (`compare`), or, written inline without
//! `compare`, every cell the answer states; the answer's `cells` maps each such cell's K name to
//! its content as K text, a JSON string. Each text is read as the content of its cell by the
//! reader `[expect] ends` reads a pattern with (`crate::expect::ends`, [`EndMatcher::read_cell`]):
//! `<cell> text </cell>`, the other cells completed as in a rule, a ground pattern of that cell. A
//! text that does not read, or reads as no ground content of the cell, makes the answer
//! `malformed`, naming the cell and the reader's error. The cell is compared with the
//! definition's end as a ground expectation is (`crate::expect::ends`, "Ground ends"): equal
//! where the two contents have one canonical form under the definition's collection laws (k-rust's
//! `order_collections`), different where they do not, and different where either applies a
//! function of the definition, the difference then naming it (`unevaluated`, `unevaluated f in
//! the implementation's answer` or `.. in the definition's end`): neither side is evaluated, and
//! an answer states a value. So is one holding a set or map concatenation two of whose operands
//! certainly share an element or a key, which has no value (`no_value`, `no value: c shares e in
//! <leg>`). Where the definition's end holds the cell other than as a ground
//! term it is matched, and `not-compared` (`undecided`) where that match is not decided. The definition's run with several ends is `not-compared`
//! (`several-ends`): one answer against several ends is inclusion. A cell the corpus's ends leave
//! out is `left-out` where the view names it, and is not asked where the view compares the cells
//! the answer states. A `different` entry's difference (`kink-k-cell/1`) names the first cell that
//! differs, in the view's order, and both contents as K text on one line, cut. A cell the end
//! holds other than once (multiplicity `*`) has no one content, and is `not-compared`
//! (`unreadable`).
//!
//! What still needs values a K flow has not is refused before anything runs, stage
//! `implementation`, reason `unsupported-front-end`, naming it ([`refusal`]): `given = "start"`
//! (the start as a document), a trace view (channel elements as documents), one of functions of cell values (`views`, `observer`), one of a snapshot
//! projection (a value accepted as a document, where a K text has many spellings), one of a
//! projection without `compare` (every observable cell), and `omits` (every compared cell is one
//! the view names or the answer states, so a cell left unstated is said by the view).
//!
//! # Refusals
//!
//! A `rejected` answer's `refused` names a declared refused end of the flow by its function's K
//! label, as a summary's `declared_by` does. Where the definition rejects the program, it is
//! compared with each end's declared class: the same refused end agrees, any other class differs.
//! At an end where several declared refused ends hold (`several-ends`, `crate::declared_ends`)
//! the definition gives several refusals; an answer that is one of them is one answer against
//! several, a question of inclusion (`several-ends`), as against several ends, and one that is
//! none of them differs.
//! Its `reason` (since `kink-implementation/5`, and under `/6`, kink's protocol) may be K text,
//! read by the same reader as a ground term of the result sort of the declared end's reason
//! function ([`KEnds::reason_reading`]: parsed in a pattern whose condition is the sort's predicate
//! over the text as a strict cast to the sort, and taken from that condition), so a text of
//! another sort makes the answer `malformed`. The answer's term is not evaluated. The
//! definition's reason at each end of that refused class ([`KEnds::reason_value`]) is the
//! definition's own computation of its end, its reason function applied there, and is brought to
//! its normal form under the definition (`crate::pattern::Searcher::simplify`). The two are
//! compared only where both sides state a reason, as `refused.end` is: they agree where their
//! canonical forms are one term, and differ where they are not, or where either still applies a
//! function (the difference's `unevaluated` names it) or holds a concatenation with no value
//! (`no_value`). The canonical `refused`, which an agreeing
//! entry, the lock and an `accepts` snapshot hold, has the answer's term in its canonical form as
//! kink prints it.
//!
//! # Two answers
//!
//! Two implementations a check compares (`[[check]]`, `crate::compare::claims`) are compared by
//! the same readings. A compared cell's two texts are each read as above, and the two ground
//! contents compared by their canonical forms ([`EndMatcher::match_reading`]), neither evaluated:
//! one where the canonical forms are one term, different where they are not or where either
//! applies a function (`unevaluated`, naming the answer, the first or the second, as the
//! difference's `first` and `second` do) or holds a concatenation with no value (`no_value`), so
//! two answers that state one such term are different. The comparison does not depend on which
//! answer is first. A view without `compare` compares the cells both answers state. Two refusals
//! agree where they name one refused end and, where both state a reason, the two reasons, each
//! read as above, have one canonical form; they differ where the ends differ, the reasons are two
//! terms, or one applies a function.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use k_rust::kore::ast::Pattern;
use kink_corpus::ProgramSource;
use serde_json::{Map, Value, json};

use crate::admit::{AdmittedSpec, InputFiles};
use crate::compare::{
    ANSWERS_DIFFERENCE_FORMAT, AnswerRefusals, AnswersQuestion, Distance, EndsJudged, EndsQuestion,
    Judged, NotCompared, Question, RefusalJudged, RefusalQuestion, TraceAnswer, TraceQuestion,
    UNSUPPORTED_FRONT_END, Vocabulary,
};
use crate::declared_ends::{KEnds, ReasonReading};
use crate::evidence::{DeclaredEnd, EndReader, VALUE_CAP};
use crate::expect::ends::{Cause, EndMatcher, K_CELL_FORMAT, Matched, Side, cell_content};
use crate::manifest::{
    AnswerSpace, EndClass, FlowManifest, Given, ImplementationSection, Program, ViewSection,
};
use crate::pattern::LoweredPattern;

/// The format of the difference of a `rejected` answer's refusal from a K flow's declared class
/// of an end ([`OwnVocabulary::judge_refusal`]).
pub const K_REFUSAL_DIFFERENCE_FORMAT: &str = "kink-k-refusal/1";

/// Whether `view` of `manifest` is a metric view: it names a `metric` projection.
fn is_metric(manifest: &FlowManifest, view: &ViewSection) -> bool {
    view.projection
        .as_deref()
        .and_then(|name| manifest.projection(name))
        .is_some_and(|projection| projection.metric.is_some())
}

/// Whether `implementation` declares an end view of K cells ([`refusal`] admits it on a K flow
/// only under `kink-implementation/6`).
fn compares_cells(manifest: &FlowManifest, implementation: &ImplementationSection) -> bool {
    implementation
        .views
        .iter()
        .any(|view| view.is_end() && !is_metric(manifest, view))
}

/// The cells an end view names (`compare`), as written; `None` for a view that names none.
fn named_cells(view: &ViewSection) -> Option<Vec<&str>> {
    view.front_end
        .get("compare")
        .and_then(Value::as_array)
        .map(|cells| cells.iter().filter_map(Value::as_str).collect())
}

/// Why `compare` refuses `implementations` on `manifest` without a front end's vocabulary, or
/// `None` where kink-flow's own front end compares them ([`OwnVocabulary`]): a flow a front end
/// binds, whose front end gave no vocabulary; or, on a K flow, the first implementation given
/// `start`, omitting a cell, with a trace view, or with an end view a K flow cannot compare
/// (module documentation, "End views of K cells"). The refusal is stage `implementation`, reason
/// `unsupported-front-end`, with this detail; a command that refuses what `compare` refuses asks
/// it.
#[must_use]
pub fn refusal<'i>(
    manifest: &FlowManifest,
    implementations: impl IntoIterator<Item = &'i ImplementationSection>,
) -> Option<String> {
    if manifest.definition.is_some() {
        return implementations.into_iter().next().map(|implementation| {
            format!(
                "the implementation `{}`: {UNSUPPORTED_FRONT_END}",
                implementation.name
            )
        });
    }
    let needs = |what: String| {
        Some(format!(
            "{what}, which needs the definition's values as typed documents, which a front end \
             that reads the definition's values reads (the krs front end, `krs kink compare`); \
             kink-flow's own front end reads K terms, so on a K flow it compares an \
             implementation given `inputs` by its acceptance views, its metric views and end \
             views of K cells, each stated as K text"
        ))
    };
    for implementation in implementations {
        let name = &implementation.name;
        if implementation.given == Given::Start {
            return needs(format!(
                "implementation `{name}` is given `start`, the definition's start in its cell \
                 vocabulary"
            ));
        }
        if implementation.answer_space == AnswerSpace::Projected {
            return needs(format!(
                "implementation `{name}` declares `answer_space = \"projected\"`, answering at \
                 view functions' codomain sorts"
            ));
        }
        if !implementation.omits.is_empty() {
            return needs(format!(
                "implementation `{name}` omits cells (`omits`), named in the definition's cell \
                 vocabulary (on a K flow an end view compares the cells it names or the cells the \
                 answer states, so a cell left unstated is said by the view: drop `omits`)"
            ));
        }
        for (index, view) in implementation.views.iter().enumerate() {
            if view.accepts || is_metric(manifest, view) {
                continue;
            }
            let at = format!("implementation `{name}`: views[{index}] `{}`", view.name);
            if view.is_trace() {
                return needs(format!("{at} is a trace view, comparing channel elements"));
            }
            let projection = view
                .projection
                .as_deref()
                .and_then(|projection| manifest.projection(projection));
            if let Some(projection) = projection.as_ref().filter(|p| p.is_snapshot()) {
                return needs(format!(
                    "{at} is an end view of the snapshot projection `{}`, judged against a value \
                     accepted as a document, where a K text has many spellings",
                    projection.name
                ));
            }
            if let Some(key) = ["views", "observer"]
                .into_iter()
                .find(|key| view.front_end.contains_key(*key))
            {
                return needs(format!("{at} compares functions of cell values (`{key}`)"));
            }
            if view.projection.is_some() && named_cells(view).is_none() {
                return needs(format!(
                    "{at} names a projection without `compare`, which compares every observable \
                     cell (on a K flow the projection names the cells it compares, `compare = \
                     [..]`)"
                ));
            }
        }
    }
    None
}

/// kink-flow's own front end's [`Vocabulary`] for a K flow whose compared implementations
/// [`refusal`] accepts (module documentation).
pub struct OwnVocabulary<'m> {
    manifest: &'m FlowManifest,
    /// The flow's declared ends, once its specification is admitted ([`Self::admitted`]).
    ends: OnceLock<Option<Arc<KEnds>>>,
    /// The reader of K cells ([`CellReader`]), once the specification is admitted, where some
    /// implementation declares an end view of K cells.
    cells: RefCell<Option<Result<CellReader, String>>>,
}

/// The reader of an answer's K cells for one command: the expectation matcher of the admitted
/// specification, each text's reading by (cell, text), and the printer of an end's cell.
struct CellReader {
    matcher: EndMatcher,
    read: BTreeMap<(String, String), Result<LoweredPattern, String>>,
    /// Each reason's reading, its canonical form, by the reading's pattern text.
    reasons: BTreeMap<String, Result<Pattern, String>>,
    printer: EndReader,
}

impl CellReader {
    /// The reading of `text` as the content of `cell`, read once per command.
    fn read(&mut self, cell: &str, text: &str) -> Result<LoweredPattern, String> {
        let key = (cell.to_owned(), text.to_owned());
        if let Some(read) = self.read.get(&key) {
            return read.clone();
        }
        let read = self.matcher.read_cell(cell, text);
        self.read.insert(key, read.clone());
        read
    }

    /// The reading of a refused end's reason, its canonical form, read once per command.
    fn reason(&mut self, reading: &ReasonReading) -> Result<Pattern, String> {
        if let Some(read) = self.reasons.get(&reading.text) {
            return read.clone();
        }
        let read = self.matcher.read_reason(reading);
        self.reasons.insert(reading.text.clone(), read.clone());
        read
    }

    /// `term` as K text on one line, cut.
    fn print(&self, term: &Pattern) -> String {
        let printed = self.printer.print(term, VALUE_CAP);
        let text = printed["text"].as_str().unwrap_or_default().to_owned();
        if printed["truncated"] == true {
            format!("{text}...")
        } else {
            text
        }
    }

    /// The content of `cell` in `end` as K text on one line, cut.
    fn printed(&self, end: &Pattern, cell: &str) -> String {
        let Some(content) = cell_content(end, cell) else {
            return format!("(the end holds no one <{cell}>)");
        };
        content
            .iter()
            .map(|term| self.print(term))
            .collect::<Vec<_>>()
            .join(" ")
    }
}

/// `text` on one line (each run of whitespace one space), cut after [`VALUE_CAP`] characters.
fn one_line(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if line.chars().count() <= VALUE_CAP {
        line
    } else {
        format!("{}...", line.chars().take(VALUE_CAP).collect::<String>())
    }
}

impl<'m> OwnVocabulary<'m> {
    /// The vocabulary of `manifest`, a K flow.
    #[must_use]
    pub fn new(manifest: &'m FlowManifest) -> Self {
        Self {
            manifest,
            ends: OnceLock::new(),
            cells: RefCell::new(None),
        }
    }

    /// Gives the vocabulary what the admitted specification `spec` resolves: the flow's declared
    /// ends (`crate::admit::AdmittedSpec::ends`), which a refusal is judged against, and, where
    /// the flow declares an implementation, the reader of K text: of the cells an end view
    /// compares, and of a refusal's reason.
    pub fn admitted(&self, spec: &AdmittedSpec) {
        let _ = self.ends.set(spec.ends.clone());
        if self.manifest.definition.is_none() && !self.manifest.implementations.is_empty() {
            let reader =
                EndMatcher::new(spec, &self.manifest.spec.main_module, self.manifest.budget)
                    .map(|matcher| CellReader {
                        matcher,
                        read: BTreeMap::new(),
                        reasons: BTreeMap::new(),
                        printer: EndReader::of(&spec.compiled),
                    })
                    .map_err(|why| format!("cannot build the reader of K cells: {why}"));
            *self.cells.borrow_mut() = Some(reader);
        }
    }

    /// The reading of `text` as the reason of the declared refused end `end`.
    ///
    /// # Errors
    ///
    /// Where the flow's declared ends are not resolved, or `end` has no reason function.
    fn reason_reading(&self, end: &str, text: &str) -> Result<ReasonReading, String> {
        let ends = self
            .ends
            .get()
            .cloned()
            .flatten()
            .ok_or("the flow's declared ends are not resolved")?;
        ends.reason_reading(end, text).ok_or_else(|| {
            format!(
                "`refused.reason`: the declared refused end `{end}` has no reason function \
                 (`reason`), so the definition states no reason there to compare"
            )
        })
    }

    /// Two reasons compared as ground terms (module documentation, "Refusals"): a function
    /// either applies makes them two, `unevaluated f in <leg>` (`legs` names the left's leg and
    /// the right's); else so does a concatenation of either that has no value, `no value: c
    /// shares e in <leg>` ([`EndMatcher::overlap`]); else they are one where their canonical
    /// forms ([`EndMatcher::canonical`]) are one term, and two, each printed, where they are not.
    /// The definition's refusal and two answers' refusals are judged by it alike.
    fn judge_reasons(
        &self,
        left: &Pattern,
        right: &Pattern,
        legs: [&str; 2],
    ) -> Result<Reasons, String> {
        self.with_cells(|reader| {
            let sides = || [left, right].into_iter().zip(legs);
            let cause = sides()
                .find_map(|(term, leg)| {
                    reader
                        .matcher
                        .unevaluated(term)
                        .map(|function| Cause::unevaluated(&function, leg))
                })
                .or_else(|| {
                    sides().find_map(|(term, leg)| {
                        reader.matcher.overlap(term).map(|no_value| {
                            Cause::no_value(&no_value, &reader.print(&no_value.shared), leg)
                        })
                    })
                });
            if cause.is_none() && reader.matcher.canonical(left) == reader.matcher.canonical(right)
            {
                return Reasons::One;
            }
            Reasons::Two(reader.print(left), reader.print(right), cause)
        })
    }

    /// Why the end views of `implementations` name cells the configuration does not declare,
    /// naming the first such cell and the declared cells: an inline view's `compare` is checked
    /// here, once the specification is admitted, as admission checks a projection's (stage
    /// `result`); `None` where every named cell is declared, or nothing reads cells. A misnamed
    /// cell is the declaration's error, which no answer can repair.
    #[must_use]
    pub fn undeclared_cell<'i>(
        &self,
        implementations: impl IntoIterator<Item = &'i ImplementationSection>,
    ) -> Option<String> {
        let declared = self
            .with_cells(|reader| reader.matcher.configuration_cells())
            .ok()?;
        for implementation in implementations {
            if !compares_cells(self.manifest, implementation) {
                continue;
            }
            for (index, view) in implementation.views.iter().enumerate() {
                if view.projection.is_some() || !view.is_end() {
                    continue;
                }
                if let Some(cell) = named_cells(view)
                    .into_iter()
                    .flatten()
                    .find(|cell| !declared.iter().any(|name| name == cell))
                {
                    return Some(format!(
                        "implementation `{}`: views[{index}] `{}`: `compare` names <{cell}>, \
                         which is no cell of the configuration; name cells the configuration \
                         declares: {}",
                        implementation.name,
                        view.name,
                        declared
                            .iter()
                            .map(|cell| format!("<{cell}>"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
            }
        }
        None
    }

    /// `work` on the reader of K cells.
    fn with_cells<T>(&self, work: impl FnOnce(&mut CellReader) -> T) -> Result<T, String> {
        match self.cells.borrow_mut().as_mut() {
            Some(Ok(reader)) => Ok(work(reader)),
            Some(Err(why)) => Err(why.clone()),
            None => Err("the specification's K cells are not read".to_owned()),
        }
    }

    /// The K label of every declared refused end.
    fn refused_ends(&self) -> impl Iterator<Item = &str> {
        self.manifest
            .ends
            .iter()
            .filter(|end| end.class == EndClass::Refused)
            .map(|end| end.function.as_str())
    }
}

/// The answer's refusal against one declared refused end the answer names, at one end
/// (`judge_refusal`).
enum Against {
    Agrees,
    /// The reasons differ, each printed (the definition's, the answer's), and why where a
    /// function one applies, or a concatenation of one that has no value, makes them two
    /// ([`Reasons::Two`]).
    Differs(String, String, Option<Cause>),
    /// The definition's reason at the end is not decided: why.
    Undecided(String),
}

/// How two reasons stand ([`OwnVocabulary::judge_reasons`]).
enum Reasons {
    One,
    /// Two, each printed, and why where a function one applies, or a concatenation of one that
    /// has no value, makes them two.
    Two(String, String, Option<Cause>),
}

/// Why a K flow states no document a question needs.
fn no_cell_vocabulary(what: &str) -> String {
    format!(
        "a K flow has no cell vocabulary, so kink-flow's own front end writes no {what}: compare \
         it with acceptance views"
    )
}

impl Vocabulary for OwnVocabulary<'_> {
    fn check(&self, implementation: &ImplementationSection) -> Result<(), String> {
        refusal(self.manifest, [implementation]).map_or(Ok(()), Err)
    }

    fn start(&self, _: &Pattern) -> Result<Value, String> {
        Err(no_cell_vocabulary("start"))
    }

    /// The program's K texts by configuration variable (without `$`), each `{"$text": ..}`: its
    /// program text as `PGM`, each `variables` text, and each text its case document binds.
    fn inputs(&self, program: &Program, files: &mut dyn InputFiles) -> Result<Value, String> {
        let mut inputs = Map::new();
        let text = |name: &str, bytes: Vec<u8>| {
            String::from_utf8(bytes).map_err(|error| format!("{name} is not UTF-8: {error}"))
        };
        if let Some(source) = &program.source {
            let program_text = match source {
                ProgramSource::Text(text) => text.clone(),
                ProgramSource::File(path) => {
                    let (name, bytes) = files.read(None, path)?;
                    text(&name, bytes)?
                }
            };
            inputs.insert("PGM".to_owned(), json!({ "$text": program_text }));
        }
        for (name, value) in &program.variables {
            inputs.insert(name.clone(), json!({ "$text": value }));
        }
        for (name, value) in &program.inputs {
            let value = match value {
                toml::Value::String(value) => value.clone(),
                toml::Value::Table(table) if table.len() == 1 => match table.get("$file") {
                    Some(toml::Value::String(path)) => {
                        let (file, bytes) = files.read(None, path)?;
                        text(&file, bytes)?
                    }
                    _ => return Err(format!("input `{name}` is no K text")),
                },
                _ => return Err(format!("input `{name}` is no K text")),
            };
            inputs.insert(name.clone(), json!({ "$text": value }));
        }
        Ok(Value::Object(inputs))
    }

    /// An implementation without an end view of K cells states no cells: `cells = {}`, or no
    /// `cells`, states none. One with such a view states each cell
    /// its views name, and each cell it states is read as K text (module documentation, "End
    /// views of K cells").
    fn read_answer(
        &self,
        implementation: &ImplementationSection,
        cells: &Value,
    ) -> Result<(), String> {
        if !compares_cells(self.manifest, implementation) {
            return match cells.as_object() {
                Some(cells) if cells.is_empty() => Ok(()),
                _ => Err(format!(
                    "{}; an answer compared on a K flow without an end view states no cells \
                     (`{{}}`, or none)",
                    no_cell_vocabulary("cell value")
                )),
            };
        }
        let cells = cells
            .as_object()
            .ok_or("`cells` is not a JSON object of K cell names to K texts")?;
        for view in implementation.views.iter().filter(|view| view.is_end()) {
            if let Some(missing) = named_cells(view)
                .into_iter()
                .flatten()
                .find(|cell| !cells.contains_key(*cell))
            {
                return Err(format!(
                    "states no `{missing}`, which the view `{}` compares",
                    view.name
                ));
            }
        }
        for (cell, text) in cells {
            let text = text
                .as_str()
                .ok_or_else(|| format!("`{cell}` is not a string, the cell's content as K text"))?;
            self.with_cells(|reader| reader.read(cell, text))?
                .map_err(|why| {
                    format!("`{cell}` does not read as the content of <{cell}>: {why}")
                })?;
        }
        Ok(())
    }

    /// The view's cells, each the answer's reading against the definition's one end (module
    /// documentation, "End views of K cells").
    fn compare(&self, question: &Question<'_>) -> Result<Judged, String> {
        let view = question.view;
        if question.ends.len() != 1 {
            return Ok(Judged::NotCompared(NotCompared::SeveralEnds(format!(
                "the definition's run has {} ends: one answer against several ends is a question \
                 of inclusion, which compare does not decide",
                question.ends.len()
            ))));
        }
        let end = question.ends.first().expect("one end");
        let stated = question
            .cells
            .as_object()
            .ok_or("`cells` is not a JSON object")?;
        let named = named_cells(view);
        if let Some(cells) = &named {
            let left_out = cells
                .iter()
                .filter(|cell| question.not_compared.iter().any(|left| left == *cell))
                .map(|cell| format!("`{cell}`"))
                .collect::<Vec<_>>();
            if !left_out.is_empty() {
                return Ok(Judged::NotCompared(NotCompared::LeftOut(format!(
                    "the view compares {}, which the corpus's ends leave out (cells no \
                     projection compares, unobservable cells): the definition's side does not \
                     state {}",
                    left_out.join(", "),
                    if left_out.len() == 1 { "it" } else { "them" }
                ))));
            }
        }
        let compared = named.unwrap_or_else(|| {
            stated
                .keys()
                .map(String::as_str)
                .filter(|cell| !question.not_compared.iter().any(|left| left == cell))
                .collect()
        });
        // A cell the end holds other than once (a cell of multiplicity `*`) has no one content:
        // its pattern would match where some instance holds the text, which is no equality.
        if let Some(cell) = compared
            .iter()
            .find(|cell| cell_content(end, cell).is_none())
        {
            return Ok(Judged::NotCompared(NotCompared::Unreadable(format!(
                "the definition's end holds <{cell}> other than once (a cell of multiplicity \
                 `*`, or none): it has no one content an answer's text could state"
            ))));
        }
        self.with_cells(|reader| {
            let mut differing = Vec::new();
            let mut undecided = None;
            for cell in &compared {
                let text = stated
                    .get(*cell)
                    .and_then(Value::as_str)
                    .ok_or_else(|| format!("the answer states no `{cell}`"))?;
                let lowered = reader.read(cell, text)?;
                match reader.matcher.match_cell(&lowered, end) {
                    Matched::Hit => {}
                    Matched::No => differing.push((*cell, text, None)),
                    matched @ (Matched::Unevaluated { .. } | Matched::NoValue { .. }) => differing
                        .push((
                            *cell,
                            text,
                            matched.cause(
                                |term| reader.print(term),
                                |side| match side {
                                    Side::Pattern => "the implementation's answer",
                                    Side::End => "the definition's end",
                                },
                            ),
                        )),
                    Matched::Undecided(cause) => {
                        undecided.get_or_insert_with(|| {
                            format!(
                                "whether the answer's <{cell}> is the definition's is not \
                                 decided: {cause}"
                            )
                        });
                    }
                }
            }
            let distance = Distance {
                differing_cells: differing.len(),
                compared_cells: compared.len(),
            };
            Ok(match (differing.first(), undecided) {
                (Some((cell, text, cause)), _) => Judged::Different {
                    difference: {
                        let mut difference = json!({
                            "format": K_CELL_FORMAT,
                            "cell": cell,
                            "definition": reader.printed(end, cell),
                            "implementation": one_line(text),
                        });
                        if let Some(cause) = cause {
                            cause.record(&mut difference);
                        }
                        difference
                    },
                    omitted: Vec::new(),
                    distance,
                },
                (None, Some(detail)) => Judged::NotCompared(NotCompared::Undecided(detail)),
                (None, None) => Judged::Equal {
                    omitted: Vec::new(),
                    compared_cells: compared.len(),
                },
            })
        })?
    }

    fn compares_answer_cells(&self) -> bool {
        true
    }

    /// The view's cells of two answers, each answer's text read as [`Self::compare`] reads it,
    /// and the two ground readings compared by their canonical forms, neither evaluated
    /// ([`EndMatcher::match_reading`]; module documentation, "Two answers"). A view without
    /// `compare` compares the cells both answers state.
    fn compare_answers(&self, question: &AnswersQuestion<'_>) -> Result<Judged, String> {
        let object = |cells: &Value| {
            cells
                .as_object()
                .cloned()
                .ok_or("`cells` is not a JSON object")
        };
        let (first, second) = (object(question.cells[0])?, object(question.cells[1])?);
        let compared = named_cells(question.view).unwrap_or_else(|| {
            first
                .keys()
                .map(String::as_str)
                .filter(|cell| second.contains_key(*cell))
                .collect()
        });
        self.with_cells(|reader| {
            let mut differing = Vec::new();
            let mut undecided = None;
            for cell in &compared {
                let text = |cells: &Map<String, Value>| {
                    cells
                        .get(*cell)
                        .and_then(Value::as_str)
                        .map(str::to_owned)
                        .ok_or_else(|| format!("an answer states no `{cell}`"))
                };
                let (texts, readings) = {
                    let texts = [text(&first)?, text(&second)?];
                    let readings = [reader.read(cell, &texts[0])?, reader.read(cell, &texts[1])?];
                    (texts, readings)
                };
                // Both readings are ground and neither is evaluated, so the comparison is
                // the same in either order.
                let matched = reader
                    .matcher
                    .match_reading(&readings[0], &readings[1], cell);
                match matched {
                    Matched::Hit => {}
                    Matched::No => differing.push((*cell, texts, None)),
                    matched @ (Matched::Unevaluated { .. } | Matched::NoValue { .. }) => differing
                        .push((
                            *cell,
                            texts,
                            matched.cause(
                                |term| reader.print(term),
                                |side| match side {
                                    Side::Pattern => "the first answer",
                                    Side::End => "the second answer",
                                },
                            ),
                        )),
                    Matched::Undecided(cause) => {
                        undecided.get_or_insert_with(|| {
                            format!(
                                "whether the two answers' <{cell}> are one is not decided: {cause}"
                            )
                        });
                    }
                }
            }
            let distance = Distance {
                differing_cells: differing.len(),
                compared_cells: compared.len(),
            };
            Ok(match (differing.first(), undecided) {
                (Some((cell, [first, second], cause)), _) => Judged::Different {
                    difference: {
                        let mut difference = json!({
                            "format": ANSWERS_DIFFERENCE_FORMAT,
                            "at": "cell",
                            "cell": cell,
                            "first": one_line(first),
                            "second": one_line(second),
                        });
                        if let Some(cause) = cause {
                            cause.record(&mut difference);
                        }
                        difference
                    },
                    omitted: Vec::new(),
                    distance,
                },
                (None, Some(detail)) => Judged::NotCompared(NotCompared::Undecided(detail)),
                (None, None) => Judged::Equal {
                    omitted: Vec::new(),
                    compared_cells: compared.len(),
                },
            })
        })?
    }

    /// The refused ends by their K labels, and, where both answers state a reason, the
    /// two reasons read as [`Self::judge_refusal`] reads one: they agree where their canonical
    /// forms are one term, and differ otherwise ([`Self::judge_reasons`]).
    fn judge_answer_refusals(
        &self,
        question: &AnswerRefusals<'_>,
    ) -> Result<RefusalJudged, String> {
        let [first, second] = question.canonical;
        let end = first["end"].as_str().unwrap_or_default();
        if first["end"] != second["end"] {
            return Ok(RefusalJudged::Different(json!({
                "format": ANSWERS_DIFFERENCE_FORMAT,
                "at": "refused",
                "first": first,
                "second": second,
            })));
        }
        fn reason(refused: &Value) -> Option<&str> {
            refused.get("reason").and_then(Value::as_str)
        }
        let (Some(left), Some(right)) = (reason(question.written[0]), reason(question.written[1]))
        else {
            return Ok(RefusalJudged::Agree);
        };
        let term = |text: &str| -> Result<Pattern, String> {
            let reading = self.reason_reading(end, text)?;
            self.with_cells(|reader| reader.reason(&reading))?
        };
        let (left, right) = (term(left)?, term(right)?);
        Ok(
            match self.judge_reasons(&left, &right, ["the first answer", "the second answer"])? {
                Reasons::One => RefusalJudged::Agree,
                Reasons::Two(first, second, cause) => {
                    let mut difference = json!({
                        "format": ANSWERS_DIFFERENCE_FORMAT,
                        "at": "refused",
                        "first": {"end": end, "reason": first},
                        "second": {"end": end, "reason": second},
                    });
                    if let Some(cause) = cause {
                        cause.record(&mut difference);
                    }
                    RefusalJudged::Different(difference)
                }
            },
        )
    }

    fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
        Err(no_cell_vocabulary("channel element"))
    }

    fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
        Err(no_cell_vocabulary("channel element"))
    }

    fn declares_finished_end(&self) -> bool {
        self.manifest.declares_finished_end()
    }

    /// `{end, reason}`: `end` the K label of a declared refused end's function, `reason` absent
    /// or null (a K flow's reasons have no typed document).
    fn read_refusal(&self, refused: &Value) -> Result<Value, String> {
        let object = refused
            .as_object()
            .ok_or("`refused` is not a JSON object of `end` and `reason`")?;
        if let Some(key) = object
            .keys()
            .find(|key| !matches!(key.as_str(), "end" | "reason"))
        {
            return Err(format!(
                "`refused` has the key `{key}`: it holds `end` and `reason`"
            ));
        }
        let end = object
            .get("end")
            .and_then(Value::as_str)
            .ok_or("`refused.end` is not a string, the K label of a declared refused end")?;
        if !self.refused_ends().any(|declared| declared == end) {
            let declared = self
                .refused_ends()
                .map(|end| format!("`{end}`"))
                .collect::<Vec<_>>();
            return Err(format!(
                "`refused.end` `{end}` is no declared refused end of the flow ({})",
                if declared.is_empty() {
                    "its [[end]] declares none".to_owned()
                } else {
                    format!("its refused ends: {}", declared.join(", "))
                }
            ));
        }
        if object.get("reason").is_some_and(|reason| !reason.is_null()) {
            return Err(
                "`refused.reason`: a K flow's reasons have no typed document, only K text, so an \
                 answer states the refused end alone"
                    .to_owned(),
            );
        }
        Ok(json!({"end": end, "reason": null}))
    }

    /// [`Self::read_refusal`], and a `reason`: K text, read as a
    /// ground term of the declared refused end's reason sort, in its canonical form (module
    /// documentation, "Refusals"). The canonical document holds that form as kink's printer
    /// prints it, so no order of a set or map in one reason changes it.
    fn read_refusal_of(
        &self,
        _implementation: &ImplementationSection,
        refused: &Value,
    ) -> Result<Value, String> {
        let reason = refused.get("reason").filter(|reason| !reason.is_null());
        if reason.is_none() {
            return self.read_refusal(refused);
        }
        let mut without = refused.clone();
        without["reason"] = Value::Null;
        let canonical = self.read_refusal(&without)?;
        let end = canonical["end"].as_str().unwrap_or_default().to_owned();
        let text = reason
            .and_then(Value::as_str)
            .ok_or("`refused.reason` is not a string, the reason as K text")?;
        let reading = self.reason_reading(&end, text)?;
        // At an end the flow declares incomplete the reason is the ticket: one that reads as a
        // blank domain value (`""`) names no work, which `compare` refuses as no reason at all
        // (`crate::compare::silence`).
        let incomplete = self.manifest.incomplete_ends().contains(&end.as_str());
        let printed = self
            .with_cells(|reader| {
                reader.reason(&reading).map(|term| {
                    (
                        incomplete && crate::declared_ends::blank(&term),
                        reader.print(&term),
                    )
                })
            })?
            .map_err(|why| {
                format!(
                    "`refused.reason` does not read as a ground term of `{}`, the sort of `{}`: \
                     {why}",
                    reading.sort, reading.label
                )
            })?;
        let (blank, printed) = printed;
        if blank {
            return Err(format!(
                "`refused.reason`: `{end}` is an end the flow declares incomplete, and the reason \
                 reads as a blank value: a rejection there names its ticket, the work that would \
                 give the program a value"
            ));
        }
        Ok(json!({"end": end, "reason": printed}))
    }

    /// The canonical reason, K text, read again as a term of the end's reason sort (as
    /// [`Self::read_refusal_of`] read it), and its document where it is a string.
    fn refusal_reason_document(&self, canonical: &Value) -> Option<Value> {
        let end = canonical.get("end")?.as_str()?;
        let text = canonical.get("reason")?.as_str()?;
        let ends = self.ends.get().cloned().flatten()?;
        let reading = self.reason_reading(end, text).ok()?;
        let term = self
            .with_cells(|reader| reader.reason(&reading))
            .ok()?
            .ok()?;
        ends.string_document(&term)
    }

    fn compare_ends(&self, _: &EndsQuestion<'_>) -> Result<EndsJudged, String> {
        Err(no_cell_vocabulary("comparison of ends"))
    }

    /// The answer's refused end against each end's declared class: the same refused end agrees,
    /// any other class (another refused end, a gap) differs, and at an end where the definition
    /// gives several refusals (`several-ends`) the answer's, where it is one of them, is one
    /// answer against several (`several-ends`, as against several ends). Where the answer
    /// states a `reason` (`kink-implementation/6`), it is compared too, as a term with the end's
    /// reason (module documentation, "Refusals"), as a ground term in its canonical form.
    fn judge_refusal(&self, question: &RefusalQuestion<'_>) -> Result<RefusalJudged, String> {
        let stated = question
            .refused
            .get("end")
            .and_then(Value::as_str)
            .ok_or("`refused.end` is not a string")?;
        let ends = self
            .ends
            .get()
            .cloned()
            .flatten()
            .ok_or("the flow's declared ends are not resolved")?;
        // The answer's reason, in its canonical form, where it states one.
        let reason = match question.refused.get("reason").and_then(Value::as_str) {
            None => None,
            Some(text) => {
                let reading = self.reason_reading(stated, text)?;
                Some(self.with_cells(|reader| reader.reason(&reading))??)
            }
        };
        let configurations = question.ends.iter().cloned().collect::<Vec<_>>();
        let classes = ends.classes(&configurations, question.not_compared);
        // The answer's reason against the declared refused end `item`'s at `end`, `item` being
        // the end the answer states: they agree where the answer states none.
        let against = |end: &Pattern, item: &str| -> Result<Against, String> {
            let Some(answer) = &reason else {
                return Ok(Against::Agrees);
            };
            // The definition's reason at the end, as a term, in its normal form under the
            // definition (module documentation, "Refusals").
            let value = match ends.reason_value(end, item) {
                Some(Ok(value)) => self.with_cells(|reader| reader.matcher.normal_form(&value))?,
                Some(Err(why)) => Err(why),
                None => Err("the declared end has no reason function".to_owned()),
            };
            let value = match value {
                Ok(value) => value,
                Err(why) => {
                    return Ok(Against::Undecided(format!(
                        "the definition's reason at its end is not decided ({why}), so the \
                         answer's reason is compared with nothing"
                    )));
                }
            };
            Ok(
                match self.judge_reasons(
                    &value,
                    answer,
                    ["the definition's reason", "the implementation's answer"],
                )? {
                    Reasons::One => Against::Agrees,
                    Reasons::Two(definition, implementation, cause) => {
                        Against::Differs(definition, implementation, cause)
                    }
                },
            )
        };
        let mut agree = 0;
        // Ends where the definition gives several refusals, the answer's among them.
        let mut among = 0;
        let mut first_difference = None;
        let reason_difference = |item: &str, printed: (String, String, Option<Cause>)| {
            let mut difference = json!({
                "format": K_REFUSAL_DIFFERENCE_FORMAT,
                "definition": {"class": "refused", "end": item, "reason": printed.0},
                "implementation": {"class": "refused", "end": stated, "reason": printed.1},
            });
            if let Some(cause) = printed.2 {
                cause.record(&mut difference);
            }
            difference
        };
        for (class, end) in classes.iter().zip(&configurations) {
            match class {
                DeclaredEnd::Refused { item, .. } if item == stated => match against(end, item)? {
                    Against::Agrees => agree += 1,
                    Against::Differs(definition, implementation, cause) => {
                        first_difference.get_or_insert_with(|| {
                            reason_difference(item, (definition, implementation, cause))
                        });
                    }
                    Against::Undecided(detail) => return Ok(RefusalJudged::Undecided(detail)),
                },
                // The definition gives several refusals at this end: the answer's, where it is
                // one of them, is among its answers there and is not its only one.
                DeclaredEnd::Several { ends: several }
                    if several.iter().any(|(item, _, _)| item == stated) =>
                {
                    match against(end, stated)? {
                        Against::Agrees => among += 1,
                        Against::Differs(definition, implementation, cause) => {
                            first_difference.get_or_insert_with(|| {
                                reason_difference(stated, (definition, implementation, cause))
                            });
                        }
                        Against::Undecided(detail) => {
                            return Ok(RefusalJudged::Undecided(detail));
                        }
                    }
                }
                DeclaredEnd::Undecided(reason) => {
                    return Ok(RefusalJudged::Undecided(reason.clone()));
                }
                other => {
                    let printed = match &reason {
                        Some(answer) => Some(self.with_cells(|reader| reader.print(answer))?),
                        None => None,
                    };
                    first_difference.get_or_insert_with(|| {
                        let end = match other {
                            DeclaredEnd::Finished { item } | DeclaredEnd::Refused { item, .. } => {
                                json!(item)
                            }
                            DeclaredEnd::Several { ends } => {
                                json!(ends.iter().map(|(item, _, _)| item).collect::<Vec<_>>())
                            }
                            _ => Value::Null,
                        };
                        let mut difference = json!({
                            "format": K_REFUSAL_DIFFERENCE_FORMAT,
                            "definition": {"class": other.word(), "end": end},
                            "implementation": {"class": "refused", "end": stated},
                        });
                        if let Some(printed) = printed {
                            difference["implementation"]["reason"] = json!(printed);
                        }
                        difference
                    });
                }
            }
        }
        Ok(match first_difference {
            None if among == 0 => RefusalJudged::Agree,
            Some(difference) if agree == 0 && among == 0 => RefusalJudged::Different(difference),
            None => RefusalJudged::SeveralEnds(format!(
                "the answer's refusal `{stated}` is one of several refusals the definition gives \
                 at {among} of its {} ends: one answer against several refusals is a question \
                 of inclusion",
                classes.len()
            )),
            Some(_) if among == 0 => RefusalJudged::SeveralEnds(format!(
                "the answer's refusal `{stated}` is the refusal of {agree} of the definition's \
                 {} ends: one answer against several ends is a question of inclusion",
                classes.len()
            )),
            Some(_) => RefusalJudged::SeveralEnds(format!(
                "the answer's refusal `{stated}` is the refusal of {agree} of the definition's \
                 {} ends, and one of several it gives at {among}: one answer against several \
                 ends is a question of inclusion",
                classes.len()
            )),
        })
    }
}
