//! Expectations of a K flow: a case's expected end stated as K patterns over the final
//! configuration (`expect = { ends = ["<k> .K </k> <out> 3 </out>", ...] }`).
//!
//! A K flow's ends are configurations of the K definition kink judges, and no front end gives
//! them values, so an expectation of a value (the krs front end's halt, cells by Rust field
//! path, declared class) has nothing to be read against. What kink can read of an end is a K
//! term, and it already reads K patterns over states: a query pattern ("Checking a pattern") is
//! written as a rule's left-hand side, a configuration fragment with `...` and omitted cells
//! completed as in a rule, variables and an optional `requires`. An expectation of a K flow is a
//! list of such patterns, each a reading of the end the case is written to have: the run meets it
//! when every end of the run matches one of them. The list is a set of acceptable ends, so a case
//! whose run may end in one of several configurations (a nondeterministic definition, or a case
//! whose author accepts either of two results) states each, and a case with one expected end
//! states one.
//!
//! An element of the list may also state cells by name and content, `{ cells = { answer =
//! "done(1)" } }` ([`EndPattern::Cells`]): the pattern made of those cells, each `<cell> content
//! </cell>`, every other cell left out as a written pattern leaves out a cell it does not write,
//! so the cells of one table describe one end that matches all of them. It is for a content built
//! by a printer that prints terms, not cells (k-rust's binding prints a cell application as
//! `` `<answer>`(..) ``, which no rule parses). Its text is composed by the one composition of a
//! cell's text (`cells_text`), which an implementation's answer is read with too
//! ([`EndMatcher::read_cell`]), and lowered as a written pattern is, so the refusals below apply
//! to it; unlike an answer's, its contents may hold variables, since it is a pattern. A table may
//! also state `requires`, the K text of a condition on those variables (`{ cells = { answer =
//! "open(S)" }, requires = ".." }`, [`EndPattern::Guarded`]), written after the cells, a line
//! break and `requires`, so that a condition built by the same printer as the contents needs no
//! composed text either; such a pattern is symbolic ("Ground ends"). A table states nothing else.
//! A cell the configuration does not declare is refused before any text is composed, naming the
//! declared cells.
//!
//! The patterns are lowered by the same lowering a query pattern is ([`Lowering`]), in the
//! specification's main module, with the expectation's own `imports` beside it (as a pattern
//! list's `imports`); a pattern that does not lower refuses the case at admission
//! (`inputs`/`expectation-value`, naming the pattern), as a query refuses an invalid pattern
//! before it asks it. Among those is a pattern that writes a capitalised name where the name is
//! also a token (`crate::pattern`, "Tokens and variables"): it reads as a variable, which every
//! end would match. Any key besides `ends` and `imports` is a front end's expectation of a
//! value, which a K flow reads none of: the case keeps the refusal it had (`inputs`/
//! `typed-expectation`), its detail naming the key and pointing to `ends`.
//!
//! # Ground ends
//!
//! A pattern that states its cells as ground terms is compared with an end by k-rust's canonical
//! form, not by a matcher. Two ground terms are one term under the definition exactly where they
//! are one term up to the laws the definition states of its terms' identity; the laws k-rust
//! writes in one form are the collection laws its hooks state (the unit, associativity and, for
//! SET and MAP, commutativity of a collection's concatenation), and
//! `k_rust::kore::canonical::order_collections` under `CollectionLaws::of` the compiled
//! definition writes each ground term in that one form ([`Searcher::canonical`]). kink writes no
//! second form. A pattern is ground for this ([`EndMatcher::ground_cells`]) where its conditions
//! are all `\top`, every variable of its body is of a cell sort and occurs once (a completion, a
//! whole cell the pattern omits, as a rule omits it), and its body is made of cells; its stated
//! cells are the maximal applications of a cell symbol that hold no variable, and the end must
//! apply each one's symbol exactly once, to arguments that hold no variable and no placeholder.
//! Each stated cell's content is then compared with the end's: a hit where every pair has one
//! canonical form, a `no` otherwise. A function of the definition left in a compared cell of
//! either side (an application of a symbol declared neither a constructor nor an injection and
//! not a collection's symbol by its hook, `Searcher::unevaluated`; never told from its name)
//! makes the two different, with the reason `unevaluated f in <leg>` ([`Matched::Unevaluated`]):
//! an end is a value, and the comparison does not evaluate either side. An expectation that
//! applies a function in its body is refused at admission (`expectation-value`), so the
//! expectation states the value it means. A SET or MAP concatenation in a compared cell of either
//! side whose operands certainly share an element or a key (`Searcher::overlap`, k-rust's
//! `CollectionLaws::overlap`) has no value, and makes the two different too, with the reason
//! `no value: c shares e in <leg>` ([`Matched::NoValue`]); an expectation whose body holds one is
//! refused at admission, naming the concatenation and what its operands share. Finding none
//! proves nothing, and is never read as a fact. While the matcher is kept beside the canonical form,
//! a ground comparison whose canonical forms differ is also asked of the matcher, and a match it
//! finds is written to standard error as a warning naming both canonical forms; the canonical
//! forms decide. Every other pattern (a frame, an anonymous or named variable in a cell's
//! content, a `requires`, a stated cell the end leaves out or holds other than once) is
//! symbolic, and is matched as below (`trust.md`, "What an expected end and a compared cell
//! trust").
//!
//! Each end is matched against each symbolic pattern alone, by a search of depth 0 from the end
//! ([`Searcher::match_end`]), whose answer is read by the answer rules of a query ([`judge`]):
//! a decided match is a hit, a match refuted with every premise of a query's `no` (no undecided
//! solver answer, no value the definition leaves open read, no exclusion, the definition's data)
//! is a `no`, and anything else is undecided, with the query's own cause. So:
//! - an end matches the expectation where some pattern hits it;
//! - an end fails it where every pattern is a `no` at it;
//! - otherwise whether it matches is undecided.
//!
//! The expectation is `met` when every end matches it, `unmet` when some end fails it (the first
//! such end, in the order the row's `ends` lists them, by its index and its configuration printed
//! as kill evidence prints a value (`crate::evidence`, "Printing": K text on one line, cut at
//! [`VALUE_CAP`]), with the patterns, is the difference), and
//! `inconclusive` otherwise: an undecided end, a baseline with no end, or one that is not
//! `comparable` (`crate::expect`). A match is of one configuration: under `[stop]` an end is where
//! the case's run ends as the corpus observes it, at a stop event or at its own end, and the
//! patterns are matched against that configuration, whichever it is; the depth-0 search asks
//! of that state alone, so the successors a stop leaf has are no part of the question.
//!
//! An end is recorded as the second slot compares it: `<generatedCounter>`'s content erased, and,
//! where the slot leaves cells out (`result`, "Which cells are compared"), each left-out cell's
//! content replaced by `\top` of its sort, which states nothing about it. Each such placeholder is
//! matched as a fresh variable of its sort, which stands for every content the cell can have: a
//! decided match with no condition that matches the end itself (not an instance of it) holds of
//! every content, so it is a hit. A match failure is a refutation only where the pattern leaves
//! every such cell out ([`leaves_out`]): it then matches each placeholder by a variable of its own
//! (an omitted cell, a frame, an anonymous variable) that nothing else constrains, which matches
//! any content, so the failure is decided by the cells the pattern states. A pattern that states
//! a left-out cell (or may: a collection on the way, a variable it names again) can fail at the
//! placeholder, which says nothing of the content, so its failure is undecided, saying why. So a
//! flow whose slot leaves a cell out finds an end unmet when its compared cells differ from every
//! pattern, each pattern leaving the left-out cells out. A
//! pattern that states `<generatedCounter>`'s content is refused at admission, since no end states
//! it.
//!
//! Like every expectation, this one is in no digest, cache key, stored record or lock: the
//! patterns are lowered and matched by every command that reports the expectation, from the
//! baseline's ends, and the matching uses a searcher of its own, built once per command and only
//! when a case states such an expectation, so the query cache, the result cache and every
//! answer are as without it.

use crate::{
    admit::AdmittedSpec,
    declared_ends::ReasonReading,
    evidence::{EndReader, VALUE_CAP},
    expect::{CheckedExpectation, ExpectationVerdict},
    manifest::Budget,
    pattern::{Facts, LoweredPattern, Lowering, Route, Searcher, judge},
};
use k_rust::kast::Label;
use k_rust::kompile::encode_kore_label;
use k_rust::kore::{
    ast::{Pattern, Variable, VariableKind},
    printer::Printer,
    walk,
};
use kink_corpus::admission::AdmissionRefusal;
use kink_native::execution::SolverProfile;
use serde_json::json;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use toml::{Table, Value as TomlValue};

/// The key of a K flow's expectation that lists its patterns.
pub const ENDS: &str = "ends";
/// The key of a K flow's expectation that lists the K modules its patterns name beside the main
/// module, as a pattern list's `imports`.
pub const IMPORTS: &str = "imports";
/// The key of a table element of `ends`, which states cells by K name and content
/// ([`EndPattern::Cells`]).
pub const CELLS: &str = "cells";
/// The key of a table element of `ends` that states the pattern's condition beside its cells
/// ([`EndPattern::Guarded`]).
pub const REQUIRES: &str = "requires";
/// The K name of the cell whose content every recorded end erases.
const GENERATED_COUNTER_CELL: &str = "generatedCounter";
/// The format of the difference an unmet expectation of a K flow carries: the end that matches
/// none of the patterns, by its index in the row's `ends` (`end`) and as its configuration printed
/// (`configuration`, `{text, rendering, truncated}`, [`EndReader::print`] at [`VALUE_CAP`]), and
/// the patterns as written (each a string or a table of `cells`, [`EndPattern::value`]). The
/// configuration is the recorded end, each left-out cell's placeholder as it is
/// recorded; it shows a reader what the patterns were matched against, and decides nothing.
pub const K_ENDS_FORMAT: &str = "kink-k-ends/1";
/// The KORE symbol of `<generatedCounter>`, whose content every recorded end erases.
const GENERATED_COUNTER: &str = "Lbl'-LT-'generatedCounter'-GT-'";

/// One element of a K flow's `ends`, as written (module documentation).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EndPattern {
    /// K text written as a rule's left-hand side.
    Text(String),
    /// Cells by K name, each with the K text of its content (`{ cells = { answer = ".." } }`):
    /// the pattern that states each cell, `<cell> content </cell>`, and leaves every other cell
    /// out, as a written pattern leaves out a cell it does not write (`cells_text`).
    Cells(BTreeMap<String, String>),
    /// Cells by K name and content, as [`Self::Cells`], and the K text of a condition
    /// (`{ cells = { answer = "open(S)" }, requires = ".." }`): the pattern of those cells with
    /// `requires` and that text after them, so a content's variables are constrained by a
    /// condition built by the same printer as the content.
    Guarded {
        cells: BTreeMap<String, String>,
        requires: String,
    },
}

impl EndPattern {
    /// The element as written, as a document prints it: the text, or `{"cells": {..}}`.
    #[must_use]
    pub fn value(&self) -> serde_json::Value {
        match self {
            Self::Text(text) => json!(text),
            Self::Cells(cells) => json!({ CELLS: cells }),
            Self::Guarded { cells, requires } => json!({ CELLS: cells, REQUIRES: requires }),
        }
    }
}

/// A K flow's expectation as written (module documentation).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EndsExpectation {
    /// The patterns, each K text written as a rule's left-hand side or cells by name and
    /// content; the end is expected to match one of them.
    pub patterns: Vec<EndPattern>,
    /// The K modules the patterns name beside the main module.
    pub imports: Vec<String>,
}

/// A refusal of the expectation at `key` (`expect`, `expect_for.<definition>`) at stage `inputs`.
fn refusal(reason: &str, key: &str, detail: impl std::fmt::Display) -> AdmissionRefusal {
    AdmissionRefusal {
        stage: "inputs".into(),
        reason: reason.into(),
        detail: format!("{key}{detail}"),
    }
}

/// A nonempty list of distinct nonempty strings at `key`.`name`, or the refusal that names it.
fn strings(value: &TomlValue, key: &str, name: &str) -> Result<Vec<String>, AdmissionRefusal> {
    let refused = |detail: String| refusal("expectation-value", key, detail);
    let items = value.as_array().ok_or_else(|| {
        refused(format!(
            ".{name}: expected an array of K texts, found {}",
            value.type_str()
        ))
    })?;
    if items.is_empty() {
        return Err(refused(format!(".{name}: an empty list states nothing")));
    }
    let mut seen = BTreeSet::new();
    items
        .iter()
        .enumerate()
        .map(|(index, item)| {
            let text = item.as_str().ok_or_else(|| {
                refused(format!(
                    ".{name}[{index}]: expected a string, found {}",
                    item.type_str()
                ))
            })?;
            if text.trim().is_empty() {
                return Err(refused(format!(".{name}[{index}]: an empty text")));
            }
            if !seen.insert(text) {
                return Err(refused(format!(
                    ".{name}[{index}]: `{text}` is listed twice"
                )));
            }
            Ok(text.to_owned())
        })
        .collect()
}

/// The elements of `ends` at `key` (module documentation): a nonempty list of distinct elements,
/// each a nonempty string or a table whose one key `cells` is a nonempty table of nonempty
/// strings, or the refusal that names the element.
fn end_patterns(value: &TomlValue, key: &str) -> Result<Vec<EndPattern>, AdmissionRefusal> {
    let refused = |detail: String| refusal("expectation-value", key, detail);
    let items = value.as_array().ok_or_else(|| {
        refused(format!(
            ".{ENDS}: expected an array of K texts, found {}",
            value.type_str()
        ))
    })?;
    if items.is_empty() {
        return Err(refused(format!(".{ENDS}: an empty list states nothing")));
    }
    let mut seen = BTreeSet::new();
    let mut patterns = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let at = format!(".{ENDS}[{index}]");
        let pattern = match item {
            TomlValue::String(text) => {
                if text.trim().is_empty() {
                    return Err(refused(format!("{at}: an empty text")));
                }
                EndPattern::Text(text.clone())
            }
            TomlValue::Table(table) => match cells_element(table, &at, &refused)? {
                (cells, None) => EndPattern::Cells(cells),
                (cells, Some(requires)) => EndPattern::Guarded { cells, requires },
            },
            other => {
                return Err(refused(format!(
                    "{at}: expected a string or a table of `{CELLS}`, found {}",
                    other.type_str()
                )));
            }
        };
        if seen.contains(&pattern) {
            return Err(refused(match &pattern {
                EndPattern::Text(text) => format!("{at}: `{text}` is listed twice"),
                EndPattern::Cells(_) | EndPattern::Guarded { .. } => {
                    format!("{at}: the table is listed twice")
                }
            }));
        }
        seen.insert(pattern.clone());
        patterns.push(pattern);
    }
    Ok(patterns)
}

/// The cells of a table element of `ends` at `at` (`.ends[i]`): its key `cells`, a nonempty
/// table of each cell's K name and the nonempty K text of its content, and the nonempty K text of
/// its optional `requires`. A table element states nothing else: a pattern written otherwise is
/// a string.
fn cells_element(
    table: &Table,
    at: &str,
    refused: &impl Fn(String) -> AdmissionRefusal,
) -> Result<(BTreeMap<String, String>, Option<String>), AdmissionRefusal> {
    if let Some(other) = table.keys().find(|name| *name != CELLS && *name != REQUIRES) {
        return Err(refused(format!(
            "{at}.{other}: a table element of `{ENDS}` states only `{CELLS}`, cells by name and \
             content, and `{REQUIRES}`, their condition; a pattern written otherwise is written in \
             the string form, as a rule's left-hand side"
        )));
    }
    let requires = match table.get(REQUIRES) {
        None => None,
        Some(value) => {
            let text = value.as_str().ok_or_else(|| {
                refused(format!(
                    "{at}.{REQUIRES}: expected the K text of the condition, found {}",
                    value.type_str()
                ))
            })?;
            if text.trim().is_empty() {
                return Err(refused(format!("{at}.{REQUIRES}: an empty text")));
            }
            Some(text.to_owned())
        }
    };
    let cells = table.get(CELLS).ok_or_else(|| {
        refused(format!(
            "{at}: states no `{CELLS}`: a table element of `{ENDS}` states cells by name and \
             content, `{{ {CELLS} = {{ k = \".K\" }} }}`"
        ))
    })?;
    let cells = cells.as_table().ok_or_else(|| {
        refused(format!(
            "{at}.{CELLS}: expected a table of each cell's content as K text, found {}",
            cells.type_str()
        ))
    })?;
    if cells.is_empty() {
        return Err(refused(format!(
            "{at}.{CELLS}: an empty table states no cell"
        )));
    }
    let cells = cells
        .iter()
        .map(|(cell, content)| {
            let text = content.as_str().ok_or_else(|| {
                refused(format!(
                    "{at}.{CELLS}.{cell}: expected the K text of the cell's content, found {}",
                    content.type_str()
                ))
            })?;
            if text.trim().is_empty() {
                return Err(refused(format!("{at}.{CELLS}.{cell}: an empty text")));
            }
            Ok((cell.clone(), text.to_owned()))
        })
        .collect::<Result<_, _>>()?;
    Ok((cells, requires))
}

/// `expect`, the expectation a K flow checks at `key`, read as K patterns (module
/// documentation): refused `typed-expectation` at a key that is no part of such an expectation
/// (a front end's expectation of a value), and `expectation-value` where `ends` is missing or
/// not a nonempty list of distinct elements (`end_patterns`), or `imports` not a nonempty list
/// of distinct nonempty strings.
///
/// # Errors
///
/// The refusal, its detail naming the key.
pub fn read(expect: &Table, key: &str) -> Result<EndsExpectation, AdmissionRefusal> {
    if let Some(other) = expect.keys().find(|name| *name != ENDS && *name != IMPORTS) {
        return Err(refusal(
            "typed-expectation",
            key,
            format!(
                ".{other}: a K flow reads no expectation of a value (`{other}` is a front end's, \
                 such as the krs front end's halt, cells and class, which kink-flow's K front end \
                 has no values for); state the end as K patterns over the final configuration, \
                 `{ENDS} = [\"<k> ... </k>\"]`, written as a rule's left-hand side, met when \
                 every end of the run matches one of them"
            ),
        ));
    }
    let patterns = expect.get(ENDS).ok_or_else(|| {
        refusal(
            "expectation-value",
            key,
            format!(
                ": states no `{ENDS}`: a K flow's expectation lists the ends it accepts as K \
                 patterns, `{ENDS} = [\"<k> ... </k>\"]`"
            ),
        )
    })?;
    Ok(EndsExpectation {
        patterns: end_patterns(patterns, key)?,
        imports: match expect.get(IMPORTS) {
            None => Vec::new(),
            Some(imports) => strings(imports, key, IMPORTS)?,
        },
    })
}

/// Lowers and matches a K flow's expectations for one command (module documentation): the
/// specification's lowering, a searcher of its own, and each pattern's lowering, once per
/// command.
pub struct EndMatcher {
    lowering: Lowering,
    searcher: Searcher,
    /// Why the definition has no data (`crate::pattern::no_data`), which keeps every `no`.
    no_data: Option<String>,
    lowered: BTreeMap<(Vec<String>, String), Result<LoweredPattern, String>>,
    /// The printer of an unmet end's configuration, built on the first unmet end.
    printer: Option<EndReader>,
}

impl EndMatcher {
    /// The matcher of `spec`, whose main module is `main_module`, under the manifest's `budget`.
    ///
    /// # Errors
    ///
    /// Why the specification's lowering or searcher cannot be built.
    pub fn new(spec: &AdmittedSpec, main_module: &str, budget: Budget) -> Result<Self, String> {
        Ok(Self {
            lowering: Lowering::new(spec, main_module)?,
            searcher: Searcher::new(spec, main_module, budget)?,
            no_data: crate::pattern::no_data(&spec.data),
            lowered: BTreeMap::new(),
            printer: None,
        })
    }

    /// The lowering of `text` under `imports`, refused where it states `<generatedCounter>`'s
    /// content, which no recorded end states (module documentation).
    fn lower(&mut self, imports: &[String], text: &str) -> Result<LoweredPattern, String> {
        let key = (imports.to_vec(), text.to_owned());
        if let Some(lowered) = self.lowered.get(&key) {
            return lowered.clone();
        }
        let lowered = self
            .lowering
            .lower_importing(text, imports, self.searcher.definition())
            .and_then(|lowered| {
                if states_counter(&lowered) {
                    Err(
                        "the pattern states the content of <generatedCounter>, which every \
                         recorded end erases, so no end states it: leave the cell out"
                            .to_owned(),
                    )
                } else {
                    Ok(lowered)
                }
            });
        self.lowered.insert(key, lowered.clone());
        lowered
    }

    /// The lowering of `pattern`, an element of `ends`, under `imports`: a text as written, and a
    /// table of cells as the pattern of those cells ([`Self::lower_cells`], each content a pattern,
    /// so it may hold variables), each cell one the configuration declares.
    fn lower_pattern(
        &mut self,
        imports: &[String],
        pattern: &EndPattern,
    ) -> Result<LoweredPattern, Unlowered> {
        let lowered = self.lower_pattern_as_written(imports, pattern)?;
        if let Some(function) = self.applied_function(&lowered) {
            return Err(Unlowered::Function(function));
        }
        if let Some(overlap) = self.body_overlap(&lowered) {
            return Err(Unlowered::NoValue(overlap));
        }
        Ok(lowered)
    }

    /// A concatenation of the body of `lowered` (its configuration, not its conditions, as
    /// [`Self::applied_function`] reads it) whose operands certainly share an element or a key
    /// ([`Searcher::overlap`]): the body then has no value under any valuation of its variables,
    /// so no end matches it, and an expectation that writes it states no end (module
    /// documentation, "Ground ends"). An overlap only in a condition, such as a `requires`, is
    /// not read here, as a function there is not.
    fn body_overlap(&self, lowered: &LoweredPattern) -> Option<NoValue> {
        let body = match &lowered.target {
            Pattern::And { arguments, .. } => arguments.first()?,
            target => target,
        };
        self.overlap(body)
    }

    /// The first function of the definition the body of `lowered` applies (its configuration,
    /// not its conditions, which hold the sort tests and the `requires`), as a K label where it
    /// decodes: an expectation states an end, and an end is a value, so a pattern that applies a
    /// function is refused (module documentation, "Ground ends"). A cell's own symbol is
    /// walked through.
    fn applied_function(&self, lowered: &LoweredPattern) -> Option<String> {
        let body = match &lowered.target {
            Pattern::And { arguments, .. } => arguments.first()?,
            target => target,
        };
        let cells = self.searcher.cells();
        let mut pending = vec![body];
        while let Some(node) = pending.pop() {
            match node {
                Pattern::Application { symbol, arguments }
                    if cells.symbols.contains(&symbol.name) =>
                {
                    pending.extend(arguments);
                }
                Pattern::Variable(_) => {}
                term => {
                    if let Some(function) = self.searcher.unevaluated(term) {
                        return Some(function_name(&function));
                    }
                }
            }
        }
        None
    }

    /// [`Self::lower_pattern`] before its check for a function.
    fn lower_pattern_as_written(
        &mut self,
        imports: &[String],
        pattern: &EndPattern,
    ) -> Result<LoweredPattern, Unlowered> {
        match pattern {
            EndPattern::Text(text) => self.lower(imports, text).map_err(Unlowered::Pattern),
            EndPattern::Cells(cells) | EndPattern::Guarded { cells, .. } => {
                // Each name is checked before it is written into the pattern's text. The
                // counter's cell goes on to the lowering, which refuses a pattern stating its
                // content with the reason.
                let declared = self.configuration_cells();
                if let Some(cell) = cells.keys().find(|cell| {
                    cell.as_str() != GENERATED_COUNTER_CELL
                        && !declared.iter().any(|name| name == *cell)
                }) {
                    return Err(Unlowered::Cell(format!(
                        "`{cell}` is no cell of the configuration, whose cells are {}",
                        declared
                            .iter()
                            .map(|name| format!("`{name}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )));
                }
                let requires = match pattern {
                    EndPattern::Guarded { requires, .. } => Some(requires.as_str()),
                    _ => None,
                };
                let cells = cells
                    .iter()
                    .map(|(cell, text)| (cell.as_str(), text.as_str()))
                    .collect::<Vec<_>>();
                self.lower_cells_with(imports, &cells, requires, false)
                    .map_err(Unlowered::Pattern)
            }
        }
    }

    /// Lowers each pattern of `expectation`, the first that does not lower giving why; `spec` is
    /// the specification the matcher was built for, whose printer shows a shared element or key.
    ///
    /// # Errors
    ///
    /// Why the first pattern that does not lower is refused, from its place in `ends`
    /// (`ends[i]: the pattern does not lower: ..` with k-rust's message, `ends[i].cells: ..`
    /// for a cell the configuration does not declare, or `ends[i]: ..` for a function it applies
    /// or a concatenation of it that has no value).
    pub fn admit(
        &mut self,
        spec: &AdmittedSpec,
        expectation: &EndsExpectation,
    ) -> Result<(), String> {
        for (index, pattern) in expectation.patterns.iter().enumerate() {
            if let Err(why) = self.lower_pattern(&expectation.imports, pattern) {
                return Err(match why {
                    Unlowered::Pattern(why) => {
                        format!("{ENDS}[{index}]: the pattern does not lower: {why}")
                    }
                    Unlowered::Cell(why) => format!("{ENDS}[{index}].{CELLS}: {why}"),
                    Unlowered::Function(_) | Unlowered::NoValue(_) => {
                        format!("{ENDS}[{index}]: {}", self.unlowered_text(spec, &why))
                    }
                });
            }
        }
        Ok(())
    }

    /// The printer of `spec`'s terms, built on its first use.
    fn printer(&mut self, spec: &AdmittedSpec) -> &EndReader {
        self.printer
            .get_or_insert_with(|| EndReader::of(&spec.compiled))
    }

    /// Why a pattern does not lower ([`Unlowered::text`]), a shared element or key printed by
    /// `spec`'s printer.
    fn unlowered_text(&mut self, spec: &AdmittedSpec, why: &Unlowered) -> String {
        let printer = self.printer(spec);
        why.text(|term| print_term(printer, term))
    }

    /// The check of `expectation` against `ends`, a comparable baseline's ends in the order its
    /// row lists them (module documentation); `not_compared` are the cells the second slot leaves
    /// out, and `spec` the specification the matcher was built for, whose printer shows an unmet
    /// end.
    ///
    /// # Errors
    ///
    /// Why the expectation cannot be checked: a pattern that does not lower.
    pub fn check(
        &mut self,
        spec: &AdmittedSpec,
        expectation: &EndsExpectation,
        ends: &[Pattern],
        not_compared: &[String],
    ) -> Result<CheckedExpectation, String> {
        let lowered = expectation
            .patterns
            .iter()
            .enumerate()
            .map(|(index, pattern)| {
                self.lower_pattern(&expectation.imports, pattern)
                    .map_err(|why| (index, why))
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(|(index, why)| {
                format!(
                    "{ENDS}[{index}] does not lower: {}",
                    self.unlowered_text(spec, &why)
                )
            })?;
        if ends.is_empty() {
            return Ok(CheckedExpectation::inconclusive(
                "the baseline run has no end (no path of it ends in a configuration), so no end \
                 states the expected end",
            ));
        }
        let mut undecided = None;
        for (index, end) in ends.iter().enumerate() {
            let recorded = end;
            let at = MatchedEnd::of(end);
            let left_out = &at.left_out;
            let mut first_unknown = None;
            let mut unvalued = None;
            let mut hit = false;
            for (pattern, lowered) in lowered.iter().enumerate() {
                match self.matched(&at, lowered) {
                    Matched::Hit => {
                        hit = true;
                        break;
                    }
                    Matched::No => {}
                    matched @ (Matched::Unevaluated { .. } | Matched::NoValue { .. }) => {
                        if unvalued.is_none() {
                            let printer = self.printer(spec);
                            unvalued = matched.cause(
                                |term| print_term(printer, term),
                                |side| match side {
                                    Side::Pattern => "the pattern",
                                    Side::End => "the baseline end",
                                },
                            );
                        }
                    }
                    Matched::Undecided(cause) => {
                        first_unknown.get_or_insert((pattern, cause));
                    }
                }
            }
            if hit {
                continue;
            }
            match first_unknown {
                None => {
                    let configuration = self.printer(spec).print(recorded, VALUE_CAP);
                    return Ok(CheckedExpectation {
                        verdict: ExpectationVerdict::Unmet,
                        detail: Some(format!(
                            "end {index} of the baseline matches none of the {} pattern(s) of \
                             `{ENDS}`: each pattern's match against it is refuted{}",
                            lowered.len(),
                            unvalued
                                .map(|cause| format!(" ({})", cause.reason))
                                .unwrap_or_default()
                        )),
                        difference: Some(json!({
                            "format": K_ENDS_FORMAT,
                            "end": index,
                            "configuration": configuration,
                            ENDS: expectation
                                .patterns
                                .iter()
                                .map(EndPattern::value)
                                .collect::<Vec<_>>(),
                        })),
                    });
                }
                Some((pattern, cause)) => {
                    undecided.get_or_insert_with(|| {
                        let left_out = if left_out.is_empty() {
                            String::new()
                        } else {
                            format!(
                                "; the end leaves out the content of the cells {}, which the \
                                 second slot does not compare, so a pattern that states one is \
                                 decided only where it matches whatever the content",
                                not_compared
                                    .iter()
                                    .map(|cell| format!("<{cell}>"))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        };
                        format!(
                            "end {index}: no pattern of `{ENDS}` is shown to match it, and \
                             whether `{ENDS}[{pattern}]` does is not decided: {cause}{left_out}"
                        )
                    });
                }
            }
        }
        Ok(match undecided {
            Some(detail) => CheckedExpectation::inconclusive(detail),
            None => CheckedExpectation {
                verdict: ExpectationVerdict::Met,
                detail: None,
                difference: None,
            },
        })
    }
}

/// An end prepared for matching (module documentation): the recorded end, the path to each
/// placeholder of a left-out cell, the end with each placeholder a fresh variable, those
/// variables' names, and the exclusion of the state.
struct MatchedEnd<'e> {
    recorded: &'e Pattern,
    placeholders: Vec<Vec<usize>>,
    end: Pattern,
    left_out: BTreeSet<String>,
}

impl<'e> MatchedEnd<'e> {
    fn of(recorded: &'e Pattern) -> Self {
        let placeholders = placeholder_paths(recorded);
        let (end, left_out) = with_variables(recorded);
        Self {
            recorded,
            placeholders,
            end,
            left_out,
        }
    }
}

/// Why an element of `ends` does not lower: k-rust's message or a check of the lowered pattern
/// (`Pattern`), or a cell of a table the configuration does not declare (`Cell`).
enum Unlowered {
    Pattern(String),
    Cell(String),
    /// The pattern applies this function ([`EndMatcher::applied_function`]).
    Function(String),
    /// A concatenation of the pattern's body has no value ([`EndMatcher::body_overlap`]).
    NoValue(NoValue),
}

impl Unlowered {
    /// Why the pattern is refused, a shared element or key printed by `print`.
    fn text(&self, print: impl Fn(&Pattern) -> String) -> String {
        match self {
            Self::Pattern(why) | Self::Cell(why) => why.clone(),
            Self::Function(function) => format!(
                "the pattern applies the function `{function}`, which an end does not hold \
                 evaluated: an expectation states an end as a value, so write the value the \
                 function has"
            ),
            Self::NoValue(NoValue {
                concatenation,
                shared,
            }) => format!(
                "the pattern's `{concatenation}` has two operands that share `{}`, so it has no \
                 value and no end matches it: an expectation states an end as a value, so write \
                 each element or key once",
                print(shared)
            ),
        }
    }
}

/// A concatenation that has no value (`Searcher::overlap`): its symbol as a K label where it
/// decodes, and the element (a SET's) or the key (a MAP's) two of its operands share, in
/// k-rust's canonical form. A SET concatenation of two sets with an element in common is
/// undefined (kk:t35-set-concat-overlap); so is a MAP concatenation of two maps with a key in
/// common, even where the two bind it to one value (kk:t36-map-concat).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NoValue {
    pub concatenation: String,
    pub shared: Pattern,
}

/// `term` as K text on one line by `printer`, cut at [`VALUE_CAP`] (`...` where cut).
fn print_term(printer: &EndReader, term: &Pattern) -> String {
    let printed = printer.print(term, VALUE_CAP);
    let text = printed["text"].as_str().unwrap_or_default().to_owned();
    if printed["truncated"] == true {
        format!("{text}...")
    } else {
        text
    }
}

/// The K text of the pattern that states each of `cells`, a cell's K name and the K text of its
/// content: `<cell> text`, a line break and `</cell>`, the cells one after another, each on lines
/// of its own, so the closing tag stands on a line of its own and a line comment in a text cannot
/// reach it. The other cells are completed as in a rule. This is the one composition of a cell's
/// text: an answer's cell ([`EndMatcher::read_cell`]) and a table element of `ends`
/// ([`EndPattern::Cells`]) are both read through it.
fn cells_text<'c>(cells: impl IntoIterator<Item = (&'c str, &'c str)>) -> String {
    cells
        .into_iter()
        .map(|(cell, text)| format!("<{cell}> {text}\n</{cell}>"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// How one lowered pattern stands to one end: a decided match, a refuted one, a ground
/// comparison one side of which applies a function or has no value (module documentation,
/// "Ground ends"), or none of these, with the query's cause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Matched {
    Hit,
    No,
    /// A compared cell of `side` applies `function` (its K label where it decodes, else its KORE
    /// name), left unevaluated: the two sides are different, whatever the other states.
    Unevaluated {
        function: String,
        side: Side,
    },
    /// A compared cell of `side` holds a SET or MAP concatenation whose operands certainly share
    /// an element or a key ([`NoValue`]): that cell has no value, so the two sides are different,
    /// whatever the other states.
    NoValue {
        no_value: NoValue,
        side: Side,
    },
    Undecided(String),
}

/// The side of a ground comparison ([`Matched::Unevaluated`]): the pattern (an expectation, an
/// answer's reading, a pair's first reading) or the end it is compared with (a recorded end, a
/// pair's second reading).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    Pattern,
    End,
}

impl Matched {
    /// Why a ground comparison is different without comparing the two sides' forms: a function
    /// one side leaves unevaluated ([`Cause::unevaluated`]) or a concatenation of one side that
    /// has no value ([`Cause::no_value`]), the leg named by `leg` from the side and a shared
    /// element or key printed by `print`; `None` for any other match.
    #[must_use]
    pub fn cause(
        &self,
        print: impl Fn(&Pattern) -> String,
        leg: impl Fn(Side) -> &'static str,
    ) -> Option<Cause> {
        match self {
            Self::Unevaluated { function, side } => Some(Cause::unevaluated(function, leg(*side))),
            Self::NoValue { no_value, side } => Some(Cause::no_value(
                no_value,
                &print(&no_value.shared),
                leg(*side),
            )),
            _ => None,
        }
    }
}

/// The key of a difference's reason that one side applies a function, left unevaluated.
pub const UNEVALUATED: &str = "unevaluated";
/// The key of a difference's reason that a concatenation of one side has no value.
pub const NO_VALUE: &str = "no_value";

/// Why two ground sides are different though their forms were not compared: the key the
/// difference writes the reason under ([`UNEVALUATED`] or [`NO_VALUE`]) and the reason.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cause {
    pub key: &'static str,
    pub reason: String,
}

impl Cause {
    /// `unevaluated `f` in <leg>`: the side `leg` applies the function `function`, so it states no
    /// value the other could be compared with.
    #[must_use]
    pub fn unevaluated(function: &str, leg: &str) -> Self {
        Self {
            key: UNEVALUATED,
            reason: format!("unevaluated `{function}` in {leg}"),
        }
    }

    /// `no value: `c` shares `e` in <leg>`: the side `leg` holds the concatenation `c` of
    /// `no_value`, two of whose operands share `e` (`shared`, printed), so it has no value
    /// (kk:t35-set-concat-overlap for an element, kk:t36-map-concat for a key; [`NoValue`]).
    #[must_use]
    pub fn no_value(no_value: &NoValue, shared: &str, leg: &str) -> Self {
        Self {
            key: NO_VALUE,
            reason: format!(
                "no value: `{}` shares `{shared}` in {leg}",
                no_value.concatenation
            ),
        }
    }

    /// Writes the reason into `difference` under its key.
    pub fn record(&self, difference: &mut serde_json::Value) {
        difference[self.key] = json!(self.reason);
    }
}

/// The K label of the KORE symbol `name` where it decodes, else `name`.
fn function_name(name: &str) -> String {
    k_rust::kast::identifier::decode_label(name).unwrap_or_else(|_| name.to_owned())
}

/// The cells a ground comparison compares ([`EndMatcher::ground_cells`]): each stated cell's
/// content in the pattern and the content of the end's one application of the same symbol.
type GroundCells<'p, 'e> = Vec<(&'p [Pattern], &'e [Pattern])>;

/// The format of a K cell difference (`crate::own_vocabulary`): `{format, cell, definition,
/// implementation}`, the cell's K name and each side's content as K text on one line, cut.
pub const K_CELL_FORMAT: &str = "kink-k-cell/1";

impl EndMatcher {
    /// The match of `lowered` against the prepared end `at` (module documentation): a hit, a `no`
    /// where every premise of a query's `no` holds and the pattern leaves out every placeholder,
    /// else undecided with the query's cause.
    fn matched(&mut self, at: &MatchedEnd<'_>, lowered: &LoweredPattern) -> Matched {
        if let Some(cells) = self.ground_cells(lowered, at.recorded) {
            let matched = self.compare_ground(&cells);
            if matched != Matched::Hit && self.searched(at, lowered) == Matched::Hit {
                self.disagreement(&cells, &matched);
            }
            return matched;
        }
        self.searched(at, lowered)
    }

    /// The comparison of a ground pattern with an end, cell by cell (module documentation,
    /// "Ground ends"): a function in a compared cell of either side, the pattern's first, makes
    /// them different ([`Matched::Unevaluated`]); else so does a concatenation of either side,
    /// the pattern's first, that has no value ([`Matched::NoValue`]); else they match exactly
    /// where each pair of contents has one canonical form ([`Searcher::canonical`]).
    fn compare_ground(&self, cells: &GroundCells<'_, '_>) -> Matched {
        for side in [Side::Pattern, Side::End] {
            if let Some(function) = cells
                .iter()
                .flat_map(|(pattern, end)| match side {
                    Side::Pattern => pattern.iter(),
                    Side::End => end.iter(),
                })
                .find_map(|term| self.searcher.unevaluated(term))
            {
                return Matched::Unevaluated {
                    function: function_name(&function),
                    side,
                };
            }
        }
        for side in [Side::Pattern, Side::End] {
            if let Some(no_value) = cells
                .iter()
                .flat_map(|(pattern, end)| match side {
                    Side::Pattern => pattern.iter(),
                    Side::End => end.iter(),
                })
                .find_map(|term| self.overlap(term))
            {
                return Matched::NoValue { no_value, side };
            }
        }
        let one = cells.iter().all(|(pattern, end)| {
            pattern.len() == end.len()
                && pattern.iter().zip(end.iter()).all(|(left, right)| {
                    self.searcher.canonical(left) == self.searcher.canonical(right)
                })
        });
        if one { Matched::Hit } else { Matched::No }
    }

    /// The diagnostic of a ground comparison that is not a hit where the backend's matcher finds
    /// a match (module documentation, "Ground ends"): written to standard error with both
    /// canonical forms of each differing cell, or the function left unevaluated, and no part of
    /// any verdict or record.
    fn disagreement(&self, cells: &GroundCells<'_, '_>, matched: &Matched) {
        if let Matched::Unevaluated { function, .. } = matched {
            eprintln!(
                "kink-flow: warning: a compared ground cell applies the function `{function}`, \
                 unevaluated, where the backend's matcher matches the two sides; the comparison \
                 evaluates nothing (it is different)"
            );
            return;
        }
        if let Matched::NoValue { no_value, .. } = matched {
            eprintln!(
                "kink-flow: warning: a compared ground cell holds `{}` with two operands that \
                 share `{}`, which has no value, where the backend's matcher matches the two \
                 sides; a term with no value is no value of a cell (the comparison is different)",
                no_value.concatenation,
                Printer::compact().print_pattern(&no_value.shared)
            );
            return;
        }
        let print = |terms: &[Pattern]| {
            terms
                .iter()
                .map(|term| Printer::compact().print_pattern(&self.searcher.canonical(term)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        for (pattern, end) in cells {
            let (left, right) = (print(pattern), print(end));
            if left != right {
                eprintln!(
                    "kink-flow: warning: the canonical forms of a ground cell differ, `{left}` \
                     against `{right}`, where the backend's matcher matches them; the canonical \
                     forms decide (the comparison is different)"
                );
            }
        }
    }

    /// The cells of a ground comparison of `lowered` with `end`, a recorded end (module
    /// documentation, "Ground ends"), or `None` where it is no such comparison and the backend's
    /// matcher decides. It is one where:
    /// - every condition of the lowered target is `\top` (no `requires`, no sort test of a
    ///   variable the text writes);
    /// - every variable of the body is of a cell sort ([`crate::pattern::Cells`]) and occurs once
    ///   in the target: a completion, standing for a whole cell the pattern omits;
    /// - the body is made of cells: walked from its top, every node is a variable, an application
    ///   of a cell symbol that holds a variable (walked on), or one that holds none, a stated cell;
    /// - it states some cell, and `end` applies each stated cell's symbol exactly once, to
    ///   arguments that hold no variable and no `\top` (a left-out cell's placeholder).
    fn ground_cells<'p, 'e>(
        &self,
        lowered: &'p LoweredPattern,
        end: &'e Pattern,
    ) -> Option<GroundCells<'p, 'e>> {
        let (body, conditions) = match &lowered.target {
            Pattern::And { arguments, .. } => {
                let (body, conditions) = arguments.split_first()?;
                (body, conditions)
            }
            target => (target, &[][..]),
        };
        if !conditions
            .iter()
            .all(|condition| matches!(condition, Pattern::Top { .. }))
        {
            return None;
        }
        let cells = self.searcher.cells();
        let mut occurrences = BTreeMap::<String, usize>::new();
        walk::for_each_post_order(&lowered.target, |node| {
            if let Pattern::Variable(variable) = node {
                *occurrences.entry(variable.name.clone()).or_default() += 1;
            }
        });
        let mut stated = Vec::new();
        let mut pending = vec![body];
        while let Some(node) = pending.pop() {
            match node {
                Pattern::Variable(variable) => {
                    if !cells.sorts.contains(&variable.sort)
                        || occurrences.get(&variable.name) != Some(&1)
                    {
                        return None;
                    }
                }
                Pattern::Application { symbol, arguments }
                    if cells.symbols.contains(&symbol.name) =>
                {
                    if arguments.iter().any(holds_variable) {
                        pending.extend(arguments);
                    } else {
                        stated.push((symbol.name.as_str(), arguments.as_slice()));
                    }
                }
                _ => return None,
            }
        }
        if stated.is_empty() {
            return None;
        }
        stated
            .into_iter()
            .map(|(symbol, content)| {
                let mut found = Vec::new();
                collect_applications(end, symbol, &mut found);
                match found.as_slice() {
                    [one]
                        if !one
                            .iter()
                            .any(|term| holds_variable(term) || holds_top(term)) =>
                    {
                        Some((content, *one))
                    }
                    _ => None,
                }
            })
            .collect()
    }

    /// The match of `lowered` against the prepared end `at` by the backend's matcher (module
    /// documentation): a hit, a `no` where every premise of a query's `no` holds and the pattern
    /// leaves out every placeholder, else undecided with the query's cause.
    fn searched(&mut self, at: &MatchedEnd<'_>, lowered: &LoweredPattern) -> Matched {
        let refutable = at
            .placeholders
            .iter()
            .all(|path| leaves_out(lowered, at.recorded, path));
        let state = self.searcher.state_exclusion(&at.end);
        let outcome = self
            .searcher
            .match_end(&at.end, lowered, &at.left_out, refutable);
        let answer = judge(
            &outcome,
            &Facts {
                exclusions: self.searcher.exclusions(),
                state,
                baseline_class: Some("comparable"),
                baseline_cause: None,
                profile: SolverProfile::BUILD,
                no_data: self.no_data.clone(),
                route: Route::Search,
            },
        );
        match answer.answer {
            "hit" => Matched::Hit,
            "no" => Matched::No,
            _ => Matched::Undecided(answer.cause.unwrap_or_default()),
        }
    }

    /// The reading of `text` as the content of the cell `cell` (its K name), read as an
    /// expectation's pattern is (`<cell> text </cell>`, the other cells completed as in a rule)
    /// and checked to be a ground pattern of that cell: the lowered target applies the cell's
    /// label exactly once (a text that closes the cell and opens it again states more than the
    /// cell) and its content holds no variable (an anonymous variable, a frame `...` or a named
    /// variable stands for many contents). Such a pattern is ground, and is compared with an end
    /// by the canonical form of its content (module documentation, "Ground ends"); the reading
    /// itself, K text lowered into a pattern by k-rust's parser and compiler, is a premise of the
    /// comparison (`trust.md`).
    ///
    /// # Errors
    ///
    /// Why the text is no content of the cell: k-rust's message where it does not lower, or the
    /// part that is not ground.
    pub fn read_cell(&mut self, cell: &str, text: &str) -> Result<LoweredPattern, String> {
        if text.trim().is_empty() {
            return Err("an empty text".to_owned());
        }
        self.lower_cells(&[], &[(cell, text)], true)
    }

    /// The lowering of the pattern that states each of `cells` (a cell's K name and the K text of
    /// its content, [`cells_text`]) under `imports`, checked to state each cell's content alone:
    /// the lowered target applies each cell's label exactly once ([`stated_once`]). Where
    /// `ground`, each content must also hold no variable ([`ground_content`]), as an answer's
    /// must; an expectation's content is a pattern, and may.
    fn lower_cells(
        &mut self,
        imports: &[String],
        cells: &[(&str, &str)],
        ground: bool,
    ) -> Result<LoweredPattern, String> {
        self.lower_cells_with(imports, cells, None, ground)
    }

    /// [`Self::lower_cells`] with a table element's `requires`, where it states one, written after
    /// the cells (`cells_text`, a line break, `requires` and the condition's text).
    fn lower_cells_with(
        &mut self,
        imports: &[String],
        cells: &[(&str, &str)],
        requires: Option<&str>,
        ground: bool,
    ) -> Result<LoweredPattern, String> {
        let mut text = cells_text(cells.iter().copied());
        if let Some(requires) = requires {
            text.push_str("\nrequires ");
            text.push_str(requires);
        }
        let lowered = self.lower(imports, &text)?;
        for (cell, _) in cells {
            let content = stated_once(&lowered, cell)?;
            if ground {
                ground_content(content, cell)?;
            }
        }
        Ok(lowered)
    }

    /// The reading of a refused end's reason as a term
    /// ([`crate::declared_ends::KEnds::reason_reading`]): its pattern lowered as an expectation's
    /// is, in the main module, so the text is parsed at the reason's sort, then the term taken
    /// from the pattern's condition, checked to be one ground term (the condition is a
    /// conjunction of sort predicates, the cells' over their variables and the text's over the
    /// term alone), in its canonical form ([`Self::canonical`]). It is not evaluated: an answer
    /// states the reason its run ended with, and a function it leaves in it is its own.
    ///
    /// # Errors
    ///
    /// Why the text is no ground term of the reason's sort: k-rust's message where it does not
    /// lower (a text of another sort does not), or the part that is not one ground term.
    pub fn read_reason(&mut self, reading: &ReasonReading) -> Result<Pattern, String> {
        let lowered = self.lower(&[], &reading.text)?;
        let term = one_ground_term(&lowered).map_err(|why| {
            format!("{why}: an answer states the reason its run refused with, one ground term")
        })?;
        Ok(self.canonical(&term))
    }

    /// `term` in k-rust's canonical form under the definition (`Searcher::canonical`).
    #[must_use]
    pub fn canonical(&self, term: &Pattern) -> Pattern {
        self.searcher.canonical(term)
    }

    /// The normal form of the ground term `term` under the definition (`Searcher::simplify`).
    ///
    /// # Errors
    ///
    /// Why the backend does not simplify it.
    pub fn normal_form(&mut self, term: &Pattern) -> Result<Pattern, String> {
        self.searcher.simplify(term)
    }

    /// The cells of the configuration by K name, the top cell and `generatedCounter` left out,
    /// as an unknown cell of a pattern is named against.
    #[must_use]
    pub fn configuration_cells(&self) -> Vec<String> {
        self.lowering.configuration_cells()
    }

    /// The first function of the definition `term` applies, as a K label where it decodes, or
    /// `None` where it applies none (`Searcher::unevaluated`).
    #[must_use]
    pub fn unevaluated(&self, term: &Pattern) -> Option<String> {
        self.searcher
            .unevaluated(term)
            .map(|function| function_name(&function))
    }

    /// A concatenation of `term` that certainly has no value, its symbol as a K label where it
    /// decodes (`Searcher::overlap`). `None` proves nothing.
    #[must_use]
    pub fn overlap(&self, term: &Pattern) -> Option<NoValue> {
        self.searcher.overlap(term).map(|overlap| NoValue {
            concatenation: function_name(&overlap.concatenation),
            shared: overlap.shared,
        })
    }

    /// The match of a reading ([`Self::read_cell`], [`Self::read_reason`]) against `end`, a
    /// recorded end.
    pub fn match_cell(&mut self, lowered: &LoweredPattern, end: &Pattern) -> Matched {
        let at = MatchedEnd::of(end);
        self.matched(&at, lowered)
    }
}

impl EndMatcher {
    /// The comparison of `lowered` with `other`, two readings of one cell's content
    /// ([`Self::read_cell`]), both ground: a function either applies makes them different, the
    /// first's ([`Side::Pattern`]) before the second's ([`Side::End`]); else they are one where
    /// their contents have one canonical form (module documentation, "Ground ends"). Neither is
    /// evaluated, so the question is the same in either order. Where they are not one, the
    /// backend's matcher is asked too, `other` made an end of the configuration its own
    /// reading completes, every other cell left out as a recorded end leaves out a cell (`\top`
    /// of its sort), and a match it finds is reported as a disagreement, which decides nothing.
    pub fn match_reading(
        &mut self,
        lowered: &LoweredPattern,
        other: &LoweredPattern,
        cell: &str,
    ) -> Matched {
        let (Some(first), Some(second)) = (
            cell_content(&lowered.target, cell),
            cell_content(&other.target, cell),
        ) else {
            return Matched::Undecided(format!("a reading holds no one <{cell}>"));
        };
        let cells = vec![(first, second)];
        let matched = self.compare_ground(&cells);
        if matched == Matched::Hit {
            return matched;
        }
        let body = match &other.target {
            Pattern::And { arguments, .. } => arguments.first().unwrap_or(&other.target),
            target => target,
        };
        let end = walk::rebuild(body, |node, children: Vec<Pattern>| match node {
            Pattern::Variable(variable) => Pattern::Top {
                sort: variable.sort.clone(),
            },
            Pattern::Application { symbol, .. } => Pattern::Application {
                symbol: symbol.clone(),
                arguments: children,
            },
            Pattern::AssociativeApplication {
                associativity,
                symbol,
                ..
            } => Pattern::AssociativeApplication {
                associativity: *associativity,
                symbol: symbol.clone(),
                arguments: children,
            },
            other => other.clone(),
        });
        let at = MatchedEnd::of(&end);
        if self.searched(&at, lowered) == Matched::Hit {
            self.disagreement(&cells, &matched);
        }
        matched
    }
}

/// The KORE symbol of the cell whose K name is `cell`: its label `<cell>`, encoded.
fn cell_symbol(cell: &str) -> String {
    encode_kore_label(&Label::new(format!("<{cell}>"))).name
}

/// The content of the cell `cell` (its K name) in `end`, a configuration: the arguments of its
/// one application, or `None` where `end` applies it other than once.
#[must_use]
pub fn cell_content<'e>(end: &'e Pattern, cell: &str) -> Option<&'e [Pattern]> {
    let symbol = cell_symbol(cell);
    let mut found = Vec::new();
    collect_applications(end, &symbol, &mut found);
    match found.as_slice() {
        [one] => Some(one),
        _ => None,
    }
}

/// Every argument list of an application of `symbol` in `pattern`, outermost first.
fn collect_applications<'p>(pattern: &'p Pattern, symbol: &str, found: &mut Vec<&'p [Pattern]>) {
    match pattern {
        Pattern::Application {
            symbol: head,
            arguments,
        } => {
            if head.name == symbol {
                found.push(arguments);
            }
            for argument in arguments {
                collect_applications(argument, symbol, found);
            }
        }
        Pattern::AssociativeApplication {
            symbol: head,
            arguments,
            ..
        } => {
            if head.name == symbol {
                found.push(arguments);
            }
            for argument in arguments {
                collect_applications(argument, symbol, found);
            }
        }
        other => {
            for child in walk::children(other) {
                collect_applications(child, symbol, found);
            }
        }
    }
}

/// Whether `pattern` holds a `\top`, the placeholder of a left-out cell's content.
fn holds_top(pattern: &Pattern) -> bool {
    let mut holds = false;
    walk::for_each_post_order(pattern, |node| {
        holds |= matches!(node, Pattern::Top { .. });
    });
    holds
}

/// Whether `pattern` holds a variable.
fn holds_variable(pattern: &Pattern) -> bool {
    let mut holds = false;
    walk::for_each_post_order(pattern, |node| {
        holds |= matches!(node, Pattern::Variable(_));
    });
    holds
}

/// The content of `cell` in `lowered`, the lowering of a pattern that states it
/// ([`EndMatcher::lower_cells`]), where its target applies the cell's label once. The text cannot
/// write past the cell otherwise: the closing tag follows it on a line of its own, so a text that
/// closes the cell must open it again to leave the pattern balanced, which applies the label
/// twice, in the body or in a condition.
fn stated_once<'l>(lowered: &'l LoweredPattern, cell: &str) -> Result<&'l [Pattern], String> {
    cell_content(&lowered.target, cell).ok_or_else(|| {
        format!(
            "the text states more than the content of <{cell}> (it closes the cell and opens it \
             again): write the cell's content alone"
        )
    })
}

/// That `content`, the content of `cell` an answer states ([`EndMatcher::read_cell`]), holds no
/// variable: it is one ground term of the cell.
fn ground_content(content: &[Pattern], cell: &str) -> Result<(), String> {
    if content.iter().any(holds_variable) {
        return Err(format!(
            "the text holds a variable (a named or anonymous variable, or `...`), which stands for \
             many contents of <{cell}>: an answer states the content its run ended with, a ground \
             term"
        ));
    }
    Ok(())
}

/// The KORE symbol of `andBool`.
const AND_BOOL: &str = "Lbl'Unds'andBool'Unds'";

/// The term a reason's reading states ([`EndMatcher::read_reason`]): its condition is
/// `\equals(conjunction, true)`, each conjunct a sort predicate (`Lblis..`) of one argument, the
/// cells' over their variables and exactly one over a term that holds no variable, the text's,
/// injected into `K` (`kseq(inj(term), dotk)`), which is returned without the injection.
fn one_ground_term(lowered: &LoweredPattern) -> Result<Pattern, String> {
    let shape = || "the text does not read as one term".to_owned();
    let conditions = match &lowered.target {
        Pattern::And { arguments, .. } => arguments.get(1..).unwrap_or_default(),
        _ => &[],
    };
    let [Pattern::Equals { left, right, .. }] = conditions else {
        return Err(shape());
    };
    let holds = match (left.as_ref(), right.as_ref()) {
        (Pattern::DomainValue { .. }, holds) | (holds, Pattern::DomainValue { .. }) => holds,
        _ => return Err(shape()),
    };
    let mut conjuncts = vec![holds];
    let mut terms = Vec::new();
    while let Some(conjunct) = conjuncts.pop() {
        let Pattern::Application { symbol, arguments } = conjunct else {
            return Err("the text adds a condition of its own".to_owned());
        };
        match (symbol.name.as_str(), arguments.as_slice()) {
            (AND_BOOL, [left, right]) => conjuncts.extend([left, right]),
            (name, [argument]) if name.starts_with("Lblis") => {
                if !holds_variable(argument) {
                    terms.push(uninjected(argument));
                }
            }
            _ => return Err("the text adds a condition of its own".to_owned()),
        }
    }
    match terms.as_slice() {
        [term] => Ok((*term).clone()),
        _ => Err(shape()),
    }
}

/// `pattern` without its injection into `K`: `kseq(inj(t), dotk)` is `t`, `kseq(t, dotk)` is `t`.
fn uninjected(pattern: &Pattern) -> &Pattern {
    let item = match pattern {
        Pattern::Application { symbol, arguments } if symbol.name == "kseq" => {
            match arguments.as_slice() {
                [item, Pattern::Application { symbol, .. }] if symbol.name == "dotk" => item,
                _ => return pattern,
            }
        }
        _ => pattern,
    };
    match item {
        Pattern::Application { symbol, arguments } if symbol.name == "inj" => {
            match arguments.as_slice() {
                [term] => term,
                _ => item,
            }
        }
        _ => item,
    }
}

/// The K flow's reader of expectations, held by the program inputs of one command: its
/// [`EndMatcher`], built on the first expectation it reads, for the specification those inputs
/// were admitted with.
pub struct EndsReader {
    main_module: String,
    budget: Budget,
    matcher: RefCell<Option<Result<EndMatcher, String>>>,
}

impl EndsReader {
    /// The reader of a flow whose main module is `main_module`, under the manifest's `budget`.
    #[must_use]
    pub const fn new(main_module: String, budget: Budget) -> Self {
        Self {
            main_module,
            budget,
            matcher: RefCell::new(None),
        }
    }

    /// `work` on the matcher of `spec`, built on first use.
    ///
    /// # Errors
    ///
    /// Why the matcher cannot be built.
    pub fn with<T>(
        &self,
        spec: &AdmittedSpec,
        work: impl FnOnce(&mut EndMatcher) -> T,
    ) -> Result<T, String> {
        let mut matcher = self.matcher.borrow_mut();
        let matcher = matcher.get_or_insert_with(|| {
            EndMatcher::new(spec, &self.main_module, self.budget)
                .map_err(|why| format!("cannot build the matcher of the expected ends: {why}"))
        });
        match matcher {
            Ok(matcher) => Ok(work(matcher)),
            Err(why) => Err(why.clone()),
        }
    }
}

/// Whether `lowered`'s target states `<generatedCounter>`'s content: it applies the cell's symbol
/// to anything but a variable the compiler minted.
fn states_counter(lowered: &LoweredPattern) -> bool {
    let mut states = false;
    walk::for_each_post_order(&lowered.target, |node| {
        if let Pattern::Application { symbol, arguments } = node
            && symbol.name == GENERATED_COUNTER
        {
            states |= !arguments.iter().all(|argument| {
                matches!(argument, Pattern::Variable(variable)
                    if lowered.minted.contains(&variable.name))
            });
        }
    });
    states
}

/// The path to each `\top` placeholder of `end`, the argument index of each step from its top
/// application, in the order [`with_variables`] numbers them.
fn placeholder_paths(end: &Pattern) -> Vec<Vec<usize>> {
    let mut paths = Vec::new();
    let mut pending = vec![(end, Vec::new())];
    while let Some((node, path)) = pending.pop() {
        if matches!(node, Pattern::Top { .. }) {
            paths.push(path);
            continue;
        }
        let children = walk::children(node);
        for (index, child) in children.into_iter().enumerate().rev() {
            let mut deeper = path.clone();
            deeper.push(index);
            pending.push((child, deeper));
        }
    }
    paths
}

/// Whether `lowered` leaves out the content at `path` of `end` (module documentation): following
/// `path` from the top, the pattern's body applies each symbol the end applies there, with the
/// end's arguments, until it holds a variable, at the content's own position one of the content's
/// sort, that occurs nowhere else in the target (its body and its `requires`), or at that position
/// the cell's label over such variables (`<c> _ </c>`). That matches every content, so a match
/// failure of the pattern is a failure at a part of the end it states. Anything else (an application of other arguments, a collection, a variable the pattern
/// names again) may state the content, and is not taken to leave it out.
fn leaves_out(lowered: &LoweredPattern, end: &Pattern, path: &[usize]) -> bool {
    let body = match &lowered.target {
        Pattern::And { arguments, .. } => match arguments.first() {
            Some(body) => body,
            None => return false,
        },
        target => target,
    };
    let once = |name: &str| {
        let mut count = 0usize;
        walk::for_each_post_order(&lowered.target, |node| {
            if let Pattern::Variable(variable) = node
                && variable.name == name
            {
                count += 1;
            }
        });
        count == 1
    };
    let (mut node, mut at) = (body, end);
    for &index in path {
        match (node, at) {
            (Pattern::Variable(variable), _) => return once(&variable.name),
            (
                Pattern::Application { symbol, arguments },
                Pattern::Application {
                    symbol: end_symbol,
                    arguments: end_arguments,
                },
            ) if symbol == end_symbol && arguments.len() == end_arguments.len() => {
                match (arguments.get(index), end_arguments.get(index)) {
                    (Some(argument), Some(end_argument)) => (node, at) = (argument, end_argument),
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    match (node, at) {
        (Pattern::Variable(variable), Pattern::Top { sort }) => {
            variable.sort == *sort && once(&variable.name)
        }
        // The cell written with a content that states nothing (`<c> _ </c>`): its label, which
        // every content of the cell has, over variables each of which occurs once.
        (Pattern::Application { symbol, arguments }, Pattern::Top { .. }) => symbol
            .name
            .starts_with("Lbl'-LT-'")
            && arguments.iter().all(
                |argument| matches!(argument, Pattern::Variable(variable) if once(&variable.name)),
            ),
        _ => false,
    }
}

/// `end` with each `\top` of a sort, the placeholder of a left-out cell's content, replaced by a
/// fresh element variable of that sort, and the names of those variables (module
/// documentation); `end` as it is where it holds none.
fn with_variables(end: &Pattern) -> (Pattern, BTreeSet<String>) {
    let mut placeholders = false;
    walk::for_each_post_order(end, |node| {
        placeholders |= matches!(node, Pattern::Top { .. });
    });
    if !placeholders {
        return (end.clone(), BTreeSet::new());
    }
    let mut names = BTreeSet::new();
    let rebuilt = walk::rebuild(end, |node, children: Vec<Pattern>| match node {
        Pattern::Top { sort } => {
            let name = format!("VarLeftOut'Unds'{}", names.len());
            names.insert(name.clone());
            Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name,
                sort: sort.clone(),
            })
        }
        Pattern::Application { symbol, .. } => Pattern::Application {
            symbol: symbol.clone(),
            arguments: children,
        },
        Pattern::AssociativeApplication {
            associativity,
            symbol,
            ..
        } => Pattern::AssociativeApplication {
            associativity: *associativity,
            symbol: symbol.clone(),
            arguments: children,
        },
        other => other.clone(),
    });
    (rebuilt, names)
}
