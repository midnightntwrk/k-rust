//! `krs kink compare`'s cell vocabulary: kink-flow's [`Vocabulary`] implemented with krs-exec's
//! ends, so that an implementation of a KRS corpus's system is given its start and writes its
//! end as `krs run --output end` writes an end's `cells` (cells by Rust field path, values as
//! documents of the typed encoding), and is compared with the definition as `krs compare`
//! compares two ends, each view's `compare`, `views` and `observer` read as a case's
//! expectation reads them.
//!
//! - The request's `start` is the `cells` of the end document of the definition's start, the
//!   state of its depth-0 run, every cell stated; its `inputs` are the program's typed inputs,
//!   each decoded at its parameter's declared type and written as its canonical document, by the
//!   parameter's Rust name, a program file bound to the main parameter included (its bytes as a
//!   `Bytes` document, a text program as `{"$text": ..}`), so a request is a function of the
//!   values, never of the files that hold them.
//! - An answer's `cells` are read as an end document's: a path the configuration does not
//!   declare and a value of another type make it malformed, and so does a cell it does not state
//!   that it does not omit (`omits`), among the observable leaf cells, which every view may read.
//! - A view compares its `compare` cells (default: every observable leaf cell the implementation
//!   states), through its `views` functions, resolved in its `observer` (default: the
//!   definition). A view naming a projection compares what the projection does, resolved once
//!   for the command ([`super::projections`]), and a projection without `compare` compares every
//!   observable leaf cell. A compared cell the implementation omits makes the view
//!   `not-compared` (`omitted`), as does one the corpus's ends leave out (the projections' cells,
//!   `left-out`), and so does a view of the stated cells that compares none (none is stated
//!   outside the cells the corpus's ends leave out: `compared-nothing`).
//! - Each end view is resolved once per command: its observation and observer on first use, and
//!   what it compares (its cells, the refusals above, its comparison checked) once per set of
//!   cells the corpus's ends leave out, which a command does not change; a question only binds
//!   the view's functions in the instances loaded on its thread, once per pair of instances
//!   ([`super::render::Observers::bound_views`]).
//! - The definition's ends are kink's (its baseline run, truncated at `[stop]`), each read as a
//!   krs-exec end with the cells kink leaves out unstated; both sides are compared by their
//!   cells, since kink-flow compares the words `stopped` and `final` itself. Where the definition
//!   has several ends and they differ under the view from each other, one answer cannot be
//!   compared with them by equality: `several-ends`.
//! - The answers of two subjects of a check (`[[check]]`) are compared under their views of one
//!   end projection as one answer is compared with the definition's end, each read as an end
//!   document, the view's cells decided with the cells either side omits and the corpus's ends
//!   leave out ([`Vocabulary::compare_answers`]).
//! - A trace view (`channels`) compares no cell: it compares the implementation's record of the
//!   corpus's `[observe]` channels with the definition's ([`super::traces`]). The request's
//!   `observe` asks each channel in the declaration's own vocabulary
//!   ([`krs_exec::ResolvedObservations::channel_shapes`]), and a view over a channel some
//!   component of which has no value with a document is refused before any run, since no
//!   implementation can state an element of it. An implementation with no end view states the
//!   cells it likes: those it states are read as an end's, and none is demanded.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use k_rust::kore::ast::Pattern;
use kink_flow::compare::{ANSWERS_DIFFERENCE_FORMAT, AnswerRefusals, AnswersQuestion};
use kink_flow::{
    AnswerSpace, Distance, EndsJudged, EndsQuestion, ImplementationSection, Judged, NotCompared,
    Program, Question, RefusalJudged, RefusalQuestion, TraceAnswer, TraceQuestion, ViewSection,
    Vocabulary,
};
use krs_exec::{
    Compared, Comparison, ConfigValue, End, EndClass, EndError, Ends, Halt, ProjectedCells,
    Semantics, Side, ValueIndex,
};
use serde_json::{Value, json};

use super::inputs::{KrsInputs, ManifestFiles};
use super::observe::KrsObservations;
use super::projections::{KrsProjections, Observation, leaves, within};
use super::render::{Observer, Observers, read_ends, unstated, with_declared_classes};
use crate::DEFAULT_VIEW_BUDGET;

/// The vocabulary of one emission, over the decoder's native compile and the corpus's
/// observers.
pub(crate) struct KrsImplementations {
    inputs: Arc<KrsInputs>,
    observers: Arc<Observers>,
    /// The corpus's `[observe]`, which a trace view's channels are of; `None` without one.
    observations: Option<Arc<KrsObservations>>,
    /// The corpus's end projections, resolved once for the command.
    projections: Arc<KrsProjections>,
    /// Each end view resolved so far, by implementation and view name ([`Self::view`]).
    views: Mutex<BTreeMap<(String, String), Arc<ResolvedView>>>,
    /// Per-implementation codomain cell schemas for `answer_space = "projected"` implementations,
    /// populated during [`Vocabulary::check`] from the full implementation declaration so every
    /// cell viewed by any of its end views decodes in its codomain sort.
    projected_schemas: Mutex<BTreeMap<String, Arc<ProjectedCells>>>,
    /// How many end views were resolved, and how many decisions of what one compares were made
    /// ([`Self::decided`]).
    counts: [AtomicUsize; 2],
}

/// One end view of one implementation, resolved once per command: its observation (a named
/// projection's, or its own keys' for an inline view), its observer prepared (`None`: the
/// definition), and what it compares given the cells the corpus's ends leave out and the cells
/// left unstated (`omits`: the implementation's, or both sides' of two answers compared), decided
/// once per such pair of sets ([`KrsImplementations::decided`]).
struct ResolvedView {
    observation: Arc<Observation>,
    observer: Option<Arc<Observer>>,
    decided: Mutex<Vec<(Unstated, Decision)>>,
}

/// The cells a decision of what an end view compares is taken without: those the corpus's ends
/// leave out and those an answer compared may omit, each by declared path.
type Unstated = (Vec<String>, Vec<String>);

/// What one end view compares: its compared cells by path and the cells it leaves out because
/// the implementation omits them (the row's `omits`), or why it is not compared.
type Decision = Result<(Vec<String>, Vec<String>), NotCompared>;

impl KrsImplementations {
    pub(crate) fn new(
        inputs: Arc<KrsInputs>,
        observers: Arc<Observers>,
        observations: Option<Arc<KrsObservations>>,
        projections: Arc<KrsProjections>,
    ) -> Self {
        Self {
            inputs,
            observers,
            observations,
            projections,
            views: Mutex::new(BTreeMap::new()),
            projected_schemas: Mutex::new(BTreeMap::new()),
            counts: [AtomicUsize::new(0), AtomicUsize::new(0)],
        }
    }

    /// The work counters of the command's resolution of projections and views, by name: each a
    /// function of the corpus's declarations, never of how many programs were compared
    /// (`kink.projections.resolved`, `kink.views.resolved`, `kink.views.decided`,
    /// `kink.views.bound`).
    pub(crate) fn counters(&self) -> [(&'static str, usize); 4] {
        [
            ("kink.projections.resolved", self.projections.resolved()),
            (
                "kink.views.resolved",
                self.counts[0].load(Ordering::Relaxed),
            ),
            ("kink.views.decided", self.counts[1].load(Ordering::Relaxed)),
            ("kink.views.bound", self.observers.bindings()),
        ]
    }

    /// The corpus's `[observe]`, which a trace is a record of.
    fn observations(&self) -> Result<&KrsObservations, String> {
        self.observations
            .as_deref()
            .ok_or_else(|| "the corpus declares no `[observe]`, so it has no channel".to_owned())
    }

    /// The end view `view` of `implementation`, resolved on first use: a view naming a projection
    /// takes the projection's resolution, by name; an inline view is read from its keys and its
    /// observer prepared.
    fn view(
        &self,
        implementation: &ImplementationSection,
        view: &ViewSection,
    ) -> Result<Arc<ResolvedView>, String> {
        let key = (implementation.name.clone(), view.name.clone());
        let mut views = self.views.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(resolved) = views.get(&key) {
            return Ok(Arc::clone(resolved));
        }
        let (observation, observer) = if let Some(name) = &view.projection {
            let projection = self.projections.get(name).ok_or_else(|| {
                format!(
                    "view `{}`: `{name}` is no end projection of the flow",
                    view.name
                )
            })?;
            (
                Arc::clone(&projection.observation),
                projection.observer.clone(),
            )
        } else {
            let observation = Observation::of_view(view);
            let observer = match &observation.observer {
                Some(name) => self
                    .observers
                    .get(name)
                    .map_err(|reason| format!("view `{}`: `observer`: {reason}", view.name))?,
                None => None,
            };
            (Arc::new(observation), observer)
        };
        let resolved = Arc::new(ResolvedView {
            observation,
            observer,
            decided: Mutex::new(Vec::new()),
        });
        self.counts[0].fetch_add(1, Ordering::Relaxed);
        views.insert(key, Arc::clone(&resolved));
        Ok(resolved)
    }

    /// What `resolved`, the end view `view`, compares given the cells the corpus's ends leave
    /// out (`left_out`, by declared path) and those an answer compared may omit (`omits`),
    /// decided on first use for that pair of sets ([`comparison`]); `semantics` and `observer`
    /// the instances loaded on this thread.
    fn decided(
        &self,
        resolved: &ResolvedView,
        semantics: &Semantics,
        observer: Option<&Semantics>,
        (omits, view): (&[String], &ViewSection),
        left_out: &[&str],
    ) -> Result<Decision, String> {
        let mut decided = resolved
            .decided
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some((_, decision)) = decided.iter().find(|((cells, omitted), _)| {
            omitted.as_slice() == omits
                && cells
                    .iter()
                    .map(String::as_str)
                    .eq(left_out.iter().copied())
        }) {
            return Ok(decision.clone());
        }
        let decision = comparison(
            &self.observers,
            semantics,
            observer,
            (omits, view),
            &resolved.observation,
            left_out,
        )?;
        self.counts[1].fetch_add(1, Ordering::Relaxed);
        decided.push((
            (
                left_out.iter().map(|&cell| cell.to_owned()).collect(),
                omits.to_vec(),
            ),
            decision.clone(),
        ));
        Ok(decision)
    }

    /// `body` with the definition's semantics and the observer of `resolved`, when it has one
    /// other than the definition, each loaded on this thread.
    fn with_observer<T>(
        &self,
        need: &str,
        resolved: &ResolvedView,
        body: impl FnOnce(&mut Semantics, Option<&mut Semantics>) -> Result<T, String>,
    ) -> Result<T, String> {
        self.inputs
            .with_semantics_mut(need, |semantics| match &resolved.observer {
                Some(observer) => observer.with_loaded(|loaded| body(semantics, Some(loaded))),
                None => body(semantics, None),
            })
    }

    /// Build the combined [`ProjectedCells`] schema across all non-omitted end views of
    /// `implementation`, refusing conflicting views (including viewed vs unviewed) on the same
    /// leaf cell.
    fn build_projected_schema(
        &self,
        implementation: &ImplementationSection,
    ) -> Result<Arc<ProjectedCells>, String> {
        let mut projected = ProjectedCells::default();
        for view in implementation.views.iter().filter(|view| view.is_end()) {
            let resolved = self.view(implementation, view)?;
            // Normalize the observer name: an explicit `observer = "<subject>"` resolves to
            // `resolved.observer == None` (the compared definition itself), matching an omitted
            // `observer`.
            let observer_name = resolved
                .observer
                .as_ref()
                .and(resolved.observation.observer.as_deref());
            self.with_observer(
                "resolving projected answer views",
                &resolved,
                |semantics, observer| {
                    let Ok((compare, _)) = self.decided(
                        &resolved,
                        semantics,
                        observer.as_deref(),
                        (&implementation.omits, view),
                        &[],
                    )?
                    else {
                        // A view that is `NotCompared::Omitted` or `ComparedNothing` compares no
                        // cell and imposes no schema requirement.
                        return Ok(());
                    };
                    let bound = self
                        .observers
                        .bound_views(semantics, observer.as_deref(), &resolved.observation.views)
                        .map_err(|error| format!("view `{}`: {error}", view.name))?;
                    projected
                        .insert_views(&bound, observer_name)
                        .map_err(|error| format!("view `{}`: {error}", view.name))?;
                    let viewed = bound.named();
                    let all = semantics.cells();
                    let compared_leaves = semantics
                        .compared_leaves(&Comparison {
                            compare: Some(compare),
                            ..Comparison::default()
                        })
                        .map_err(|error| format!("view `{}`: {error}", view.name))?;
                    for path in compared_leaves {
                        if viewed.contains_key(&path) {
                            continue;
                        }
                        if let Some(cell) = all.iter().find(|cell| cell.path == path) {
                            projected
                                .insert_raw(&cell.symbol, &cell.path)
                                .map_err(|error| format!("view `{}`: {error}", view.name))?;
                        }
                    }
                    Ok(())
                },
            )?;
        }
        Ok(Arc::new(projected))
    }

    /// Return the cached [`ProjectedCells`] schema for `implementation` (populated from the full
    /// declaration during [`Vocabulary::check`]), falling back to building it on demand without
    /// caching a potentially view-filtered declaration.
    fn projected_schema(
        &self,
        implementation: &ImplementationSection,
    ) -> Result<Arc<ProjectedCells>, String> {
        if let Some(schema) = self
            .projected_schemas
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&implementation.name)
            .cloned()
        {
            return Ok(schema);
        }
        self.build_projected_schema(implementation)
    }
}

/// The class both sides' ends are read with: kink-flow compares the words itself.
const fn stuck() -> EndClass {
    EndClass {
        halt: Halt::Stuck,
        rule: None,
        declared: None,
    }
}

/// Whether the cells at `left` and `right` overlap: one is, or holds, the other.
fn overlap(left: &str, right: &str) -> bool {
    within(left, right) || within(right, left)
}

/// What the end view `view`, observing `observation`, compares of answers that may omit the cells
/// `omits` (an implementation's `omits`, or both sides' of two answers), its views bound in `observer`
/// (else `semantics`) through `observers`, given the cells the corpus's ends leave out
/// (`left_out`, by declared path): `Ok(Err(..))` when it is not compared (a compared cell omitted
/// or left out, or no cell compared), `Err` when it is no comparison of the definition.
fn comparison(
    observers: &Observers,
    semantics: &Semantics,
    observer: Option<&Semantics>,
    (omits, view): (&[String], &ViewSection),
    observation: &Observation,
    left_out: &[&str],
) -> Result<Decision, String> {
    let refuse = |error: EndError| format!("view `{}`: {error}", view.name);
    let cells = semantics.cells();
    // The compared cells the implementation omits, and those the corpus's ends leave out: a
    // projection without `compare` compares every observable cell, whichever the implementation
    // states.
    let compared = observation.named(&cells, left_out);
    let omitted = compared
        .iter()
        .filter(|path| omits.iter().any(|cell| overlap(path, cell)))
        .cloned()
        .collect::<Vec<_>>();
    if !omitted.is_empty() {
        return Ok(Err(NotCompared::Omitted(omitted)));
    }
    if let Some(path) = compared
        .iter()
        .find(|path| left_out.iter().any(|cell| overlap(path, cell)))
    {
        return Ok(Err(NotCompared::LeftOut(format!(
            "the view compares `{path}`, which the corpus's ends leave out (cells no projection \
             compares, unobservable cells): the corpus does not observe it, and the definition's \
             side does not state it"
        ))));
    }
    let compare = if observation.cells == super::projections::Cells::Stated {
        let left_out_or_omitted = left_out
            .iter()
            .copied()
            .chain(omits.iter().map(String::as_str))
            .collect::<Vec<_>>();
        leaves(&cells, &left_out_or_omitted)
            .into_iter()
            .map(str::to_owned)
            .collect()
    } else {
        compared
    };
    // What the comparison leaves out because the implementation omits it, for the row.
    let omits = omits
        .iter()
        .filter(|cell| compare.iter().all(|path| !overlap(path, cell)))
        .cloned()
        .collect::<Vec<_>>();
    let comparison = Comparison {
        compare: Some(compare),
        views: observers
            .bound_views(semantics, observer, &observation.views)
            .map_err(refuse)?,
    };
    semantics.check_comparison(&comparison).map_err(refuse)?;
    let compare = comparison.compare.unwrap_or_default();
    // A view of the stated cells where none is stated and kept compares nothing: an agreement on
    // no cell would hold of any answer.
    if compare.is_empty() {
        let cause = if leaves(&cells, left_out).is_empty() {
            "the corpus's ends keep no cell (cells no projection compares, unobservable cells)"
        } else {
            "the cells the answers compared may omit (`omits`) are every cell the corpus's ends \
             keep"
        };
        return Ok(Err(NotCompared::ComparedNothing(format!(
            "the view compares no cell: {cause}, so it would agree with any answer"
        ))));
    }
    Ok(Ok((compare, omits)))
}

/// An answer's `cells` read as an end of the definition.
fn answer_end(semantics: &Semantics, cells: &Value) -> Result<End, String> {
    semantics
        .read_end(&json!({"halt": Halt::Stuck.as_str(), "cells": cells}))
        .map_err(|error| error.to_string())
}

/// An `answer_space = "projected"` answer's `cells` read as an end whose viewed cells are
/// decoded directly at their view functions' codomain sorts.
fn projected_answer_end(
    semantics: &Semantics,
    projected: &ProjectedCells,
    cells: &Value,
) -> Result<End, String> {
    semantics
        .read_projected_end(
            projected,
            &json!({"halt": Halt::Stuck.as_str(), "cells": cells}),
        )
        .map_err(|error| error.to_string())
}

/// A `rejected` answer's `refused` (`{end, reason}`) read as an end document's declared class
/// (`class = "refused"`, its `end` and its `reason`), with no cell: the refusal the
/// implementation names, in the definition's vocabulary. The reader refuses an `end` that is no
/// declared refused end of the definition and a `reason` not of that end's reason type.
fn refusal_end(semantics: &Semantics, refused: &Value) -> Result<End, String> {
    let mut document = json!({"halt": Halt::Stuck.as_str(), "cells": {}, "class": "refused"});
    document["end"] = refused["end"].clone();
    if let Some(reason) = refused.get("reason") {
        document["reason"] = reason.clone();
    }
    semantics
        .read_end(&document)
        .map_err(|error| error.to_string())
}

impl Vocabulary for KrsImplementations {
    fn check(&self, implementation: &ImplementationSection) -> Result<(), String> {
        self.inputs
            .with_semantics("checking an implementation's cells", |semantics| {
                let cells = semantics.cells();
                if let Some(cell) = implementation
                    .omits
                    .iter()
                    .find(|cell| !cells.iter().any(|known| known.path == **cell))
                {
                    return Err(format!(
                        "omits: `{cell}` is no cell of the definition (its cells: {})",
                        cells
                            .iter()
                            .map(|cell| cell.path.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
                Ok(())
            })?;
        for (index, view) in implementation.views.iter().enumerate() {
            // An acceptance view compares whether each side accepts the program: no cell.
            if view.accepts {
                continue;
            }
            // A trace view compares channels, never cells: it is no end view over every cell.
            if let Some(channels) = &view.channels {
                self.observations()
                    .and_then(|observations| {
                        observations.with_resolved(|resolved| resolved.document_forms(channels))
                    })
                    .map_err(|reason| {
                        format!(
                            "views[{index}].channels: {reason}; no implementation can state an                              element of it, so the view `{}` would compare nothing",
                            view.name
                        )
                    })?;
                continue;
            }
            let resolved = self.view(implementation, view)?;
            self.with_observer(
                "resolving an implementation's views",
                &resolved,
                |semantics, observer| {
                    self.decided(
                        &resolved,
                        semantics,
                        observer.as_deref(),
                        (&implementation.omits, view),
                        &[],
                    )
                    .map(|_| ())
                },
            )?;
        }
        if implementation.answer_space == AnswerSpace::Projected {
            let schema = self.build_projected_schema(implementation)?;
            self.projected_schemas
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .insert(implementation.name.clone(), schema);
        }
        Ok(())
    }

    fn start(&self, state: &Pattern) -> Result<Value, String> {
        self.inputs
            .with_semantics("writing the definition's start", |semantics| {
                let end = semantics
                    .read_configuration(state, stuck(), &BTreeSet::new())
                    .map_err(|error| error.to_string())?;
                let mut document = semantics
                    .end_document(&end)
                    .map_err(|error| error.to_string())?;
                Ok(document["cells"].take())
            })
    }

    fn inputs(
        &self,
        program: &Program,
        files: &mut dyn kink_flow::admit::InputFiles,
    ) -> Result<Value, String> {
        self.inputs
            .with_semantics("writing a program's typed inputs", |semantics| {
                let mut inputs = serde_json::Map::new();
                for (name, document) in &program.inputs {
                    let document =
                        krs_exec::toml_document(document).map_err(|error| error.to_string())?;
                    let parameter = semantics
                        .parameter(name)
                        .map_err(|error| error.to_string())?
                        .clone();
                    let value = match semantics
                        .decode_input(name, &document, &mut ManifestFiles(files))
                        .map_err(|error| error.to_string())?
                    {
                        ConfigValue::Value(value) => semantics
                            .encode(&value, &parameter.ty)
                            .map_err(|error| format!("`{name}`: {error}"))?,
                        ConfigValue::Term(term) => {
                            let kast = k_rust::kast::json::to_string(&term)
                                .map_err(|error| format!("`{name}`: {error}"))?;
                            let kast: serde_json::Value = serde_json::from_str(&kast)
                                .map_err(|error| format!("`{name}`: {error}"))?;
                            json!({ "$kast": kast })
                        }
                        ConfigValue::Text(text) => json!({ "$text": text }),
                        ConfigValue::TextFile(file) => json!({ "$text": file.text }),
                    };
                    inputs.insert(parameter.name.clone(), value);
                }
                if let Some(source) = &program.source {
                    let (name, bytes) = match source {
                        kink_corpus::ProgramSource::Text(text) => {
                            ("the program text".to_owned(), text.clone().into_bytes())
                        }
                        kink_corpus::ProgramSource::File(path) => files.read(None, path)?,
                    };
                    let value = match semantics
                        .program_file(&name, bytes)
                        .map_err(|error| error.to_string())?
                    {
                        krs_exec::ProgramFile::Bytes { parameter, value } => {
                            let ty = semantics
                                .parameter(&parameter)
                                .map_err(|error| error.to_string())?
                                .ty
                                .clone();
                            let document = semantics
                                .encode(&value, &ty)
                                .map_err(|error| format!("`{parameter}`: {error}"))?;
                            (parameter, document)
                        }
                        krs_exec::ProgramFile::Text(text) => (
                            semantics
                                .program_parameter()
                                .map_err(|error| error.to_string())?
                                .name
                                .clone(),
                            json!({ "$text": text.text }),
                        ),
                    };
                    inputs.insert(value.0, value.1);
                }
                Ok(Value::Object(inputs))
            })
    }

    fn read_answer(
        &self,
        implementation: &ImplementationSection,
        cells: &Value,
    ) -> Result<(), String> {
        if implementation.answer_space == AnswerSpace::Projected {
            let projected = self.projected_schema(implementation)?;
            let omitted = implementation
                .omits
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>();
            let mut required_cells = BTreeSet::<String>::new();
            for view in implementation.views.iter().filter(|view| view.is_end()) {
                let resolved = self.view(implementation, view)?;
                self.inputs
                    .with_semantics("collecting projected answer cells", |semantics| {
                        let all = semantics.cells();
                        let named = resolved.observation.named(&all, &[]);
                        // Match `comparison()`: any view (including inline `Cells::Stated` views
                        // with viewed cells) whose named cells overlap `omits` is
                        // `NotCompared::Omitted` and compares nothing, so it must not demand
                        // partial cells (which could also drop a `Map` key and trigger
                        // `UncomparedKey`).
                        if named
                            .iter()
                            .any(|path| omitted.iter().any(|cell| overlap(path, cell)))
                        {
                            return Ok(());
                        }
                        let compared =
                            if resolved.observation.cells == super::projections::Cells::Stated {
                                leaves(&all, &omitted)
                                    .into_iter()
                                    .map(str::to_owned)
                                    .collect::<Vec<_>>()
                            } else {
                                named
                            };
                        for cell in compared {
                            required_cells.insert(cell);
                        }
                        Ok(())
                    })?;
            }
            return self.inputs.with_semantics(
                "reading a projected implementation's end",
                |semantics| {
                    let end = projected_answer_end(semantics, &projected, cells)?;
                    if !implementation.has_end_view() || required_cells.is_empty() {
                        return Ok(());
                    }
                    let stated = Comparison {
                        compare: Some(required_cells.into_iter().collect()),
                        ..Comparison::default()
                    };
                    semantics
                        .check_stated_projected(&stated, &projected, &end, "implementation")
                        .map_err(|error| match error {
                            EndError::MissingCell { .. } => format!(
                                "{error}; an implementation with `answer_space = \"projected\"` \
                                 states every cell compared by its end views that it does not \
                                 declare in `omits`"
                            ),
                            other => other.to_string(),
                        })
                },
            );
        }
        self.inputs
            .with_semantics("reading an implementation's end", |semantics| {
                let end = answer_end(semantics, cells)?;
                // Only an end view compares cells: without one, the cells stated are read, and
                // none is demanded.
                if !implementation.has_end_view() {
                    return Ok(());
                }
                let all = semantics.cells();
                let omitted = implementation
                    .omits
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>();
                let stated = Comparison {
                    compare: Some(
                        leaves(&all, &omitted)
                            .into_iter()
                            .map(str::to_owned)
                            .collect(),
                    ),
                    ..Comparison::default()
                };
                semantics
                    .check_stated(&stated, &end, "implementation")
                    .map_err(|error| match error {
                        EndError::MissingCell { .. } => format!(
                            "{error}; an implementation states every observable cell it does not \
                         declare in `omits`"
                        ),
                        other => other.to_string(),
                    })
            })
    }

    fn compare(&self, question: &Question<'_>) -> Result<Judged, String> {
        let Question {
            implementation,
            view,
            cells,
            ends,
            not_compared,
        } = *question;
        let resolved = self.view(implementation, view)?;
        let impl_projected = implementation.answer_space == AnswerSpace::Projected;
        let projected_schema = if impl_projected {
            Some(self.projected_schema(implementation)?)
        } else {
            None
        };
        self.with_observer(
            "comparing an implementation's end",
            &resolved,
            |semantics, observer| {
                let all = semantics.cells();
                let unstated = unstated(&all, not_compared);
                let left_out = unstated
                    .iter()
                    .map(|cell| cell.path.as_str())
                    .collect::<Vec<_>>();
                let (compare, omitted) = match self.decided(
                    &resolved,
                    semantics,
                    observer.as_deref(),
                    (&implementation.omits, view),
                    &left_out,
                )? {
                    Ok(decided) => decided,
                    Err(reason) => return Ok(Judged::NotCompared(reason)),
                };
                let mut comparison = Comparison {
                    compare: Some(compare),
                    views: self
                        .observers
                        .bound_views(semantics, observer.as_deref(), &resolved.observation.views)
                        .map_err(|error| format!("view `{}`: {error}", view.name))?,
                };
                let definition = match read_ends(semantics, ends, &stuck(), &unstated) {
                    Ok(ends) => Ends {
                        ends,
                        incomplete: None,
                    },
                    Err(detail) => return Ok(Judged::NotCompared(NotCompared::Unreadable(detail))),
                };
                let answered = Ends::one(match &projected_schema {
                    Some(schema) => projected_answer_end(semantics, schema, cells)?,
                    None => answer_end(semantics, cells)?,
                });
                let sides = sides(&definition, &answered);
                if let Some(reason) = evaluate_views_for_sides(
                    semantics,
                    observer,
                    &mut comparison,
                    &sides,
                    [true, !impl_projected],
                ) {
                    return Ok(Judged::NotCompared(reason));
                }
                judge_projected(
                    semantics,
                    &comparison,
                    sides,
                    omitted,
                    [false, impl_projected],
                )
            },
        )
    }

    fn compares_answer_cells(&self) -> bool {
        true
    }

    /// Two answers' cells under the two implementations' views of one end projection, compared
    /// as [`Self::compare`] compares an answer's cells with the definition's end: an end view is
    /// one comparison of an end's cells (its compared cells, through its views, in its observer),
    /// and the second side is a second answer read by the reader of the first
    /// ([`answer_end`]), so the comparison asks whether the two readings are one end under the
    /// view, whichever is called the first. What the view compares is decided as for one
    /// implementation's row ([`comparison`]), with the cells either answer may leave unstated
    /// (both `omits`) and the cells the corpus's ends leave out (`not_compared`). A compared cell
    /// either side omits is no cell both answers state. One the corpus's ends leave out is no
    /// part of what the corpus observes of an end, which is what the view is a view of: the two
    /// rows of the view do not compare it, so the two answers are compared on the question the
    /// rows answer. Either way the view is `not-compared` there for the reason it is for a row.
    /// The first difference is `kink-answers/1` at a cell ([`pair_difference`]).
    fn compare_answers(&self, question: &AnswersQuestion<'_>) -> Result<Judged, String> {
        let AnswersQuestion {
            implementations,
            view,
            cells,
            not_compared,
        } = *question;
        let resolved = self.view(implementations[0], view)?;
        let projected = implementations.map(|imp| imp.answer_space == AnswerSpace::Projected);
        let schema_of = |i: usize| -> Result<Option<Arc<ProjectedCells>>, String> {
            Ok(if projected[i] {
                Some(self.projected_schema(implementations[i])?)
            } else {
                None
            })
        };
        let schemas = [schema_of(0)?, schema_of(1)?];
        let omits = implementations
            .iter()
            .flat_map(|implementation| implementation.omits.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        self.with_observer(
            "comparing two implementations' ends",
            &resolved,
            |semantics, observer| {
                let all = semantics.cells();
                let unstated = unstated(&all, not_compared);
                let left_out = unstated
                    .iter()
                    .map(|cell| cell.path.as_str())
                    .collect::<Vec<_>>();
                let (compare, omitted) = match self.decided(
                    &resolved,
                    semantics,
                    observer.as_deref(),
                    (&omits, view),
                    &left_out,
                )? {
                    Ok(decided) => decided,
                    Err(reason) => return Ok(Judged::NotCompared(reason)),
                };
                let mut comparison = Comparison {
                    compare: Some(compare),
                    views: self
                        .observers
                        .bound_views(semantics, observer.as_deref(), &resolved.observation.views)
                        .map_err(|error| format!("view `{}`: {error}", view.name))?,
                };
                let decode_side = |i: usize| -> Result<Ends, String> {
                    Ok(Ends::one(match &schemas[i] {
                        Some(schema) => projected_answer_end(semantics, schema, cells[i])?,
                        None => answer_end(semantics, cells[i])?,
                    }))
                };
                let answered = [decode_side(0)?, decode_side(1)?];
                let sides = [
                    Side {
                        name: &implementations[0].name,
                        ends: &answered[0],
                    },
                    Side {
                        name: &implementations[1].name,
                        ends: &answered[1],
                    },
                ];
                if let Some(reason) = evaluate_views_for_sides(
                    semantics,
                    observer,
                    &mut comparison,
                    &sides,
                    [!projected[0], !projected[1]],
                ) {
                    return Ok(Judged::NotCompared(reason));
                }
                Ok(
                    match judge_projected(semantics, &comparison, sides, omitted, projected)? {
                        Judged::Different {
                            difference,
                            omitted,
                            distance,
                        } => Judged::Different {
                            difference: pair_difference(&difference)?,
                            omitted,
                            distance,
                        },
                        judged => judged,
                    },
                )
            },
        )
    }

    /// The definition's ends against a mutant's, both K ends of the definition read with the
    /// cells the record leaves out unstated, compared on the projection's cells through its views
    /// evaluated in its one observer, as two sets ([`Semantics::compare_ends`]); a view whose
    /// evaluation stops or has no value, a side that cannot be read and a compared cell the
    /// record leaves out are inconclusive.
    fn compare_ends(&self, question: &EndsQuestion<'_>) -> Result<EndsJudged, String> {
        let EndsQuestion {
            projection,
            baseline,
            mutant,
            not_compared,
        } = *question;
        let resolved = self
            .projections
            .get(&projection.name)
            .ok_or_else(|| format!("`{}` is no end projection of the flow", projection.name))?;
        let judge = |semantics: &mut Semantics, mut observer: Option<&mut Semantics>| {
            let all = semantics.cells();
            let unstated = unstated(&all, not_compared);
            let left_out = unstated
                .iter()
                .map(|cell| cell.path.as_str())
                .collect::<Vec<_>>();
            let compare = resolved.observation.named(&all, &left_out);
            if let Some(path) = compare
                .iter()
                .find(|path| left_out.iter().any(|cell| overlap(path, cell)))
            {
                return Ok(EndsJudged::Inconclusive(format!(
                    "the projection compares `{path}`, which the record leaves out"
                )));
            }
            let mut comparison = Comparison {
                compare: Some(compare),
                views: self
                    .observers
                    .bound_views(semantics, observer.as_deref(), &resolved.observation.views)
                    .map_err(|error| format!("projection `{}`: {error}", projection.name))?,
            };
            let read = |semantics: &Semantics, ends| {
                read_ends(semantics, ends, &stuck(), &unstated).map(|ends| Ends {
                    ends,
                    incomplete: None,
                })
            };
            let (definition, mutated) = match (read(semantics, baseline), read(semantics, mutant)) {
                (Ok(definition), Ok(mutated)) => (definition, mutated),
                (Err(detail), _) | (_, Err(detail)) => {
                    return Ok(EndsJudged::Inconclusive(detail));
                }
            };
            if let Some(reason) = evaluate_views(
                semantics,
                observer.as_deref_mut(),
                &mut comparison,
                &sides(&definition, &mutated),
            ) {
                return Ok(EndsJudged::Inconclusive(reason.detail()));
            }
            let left = Side {
                name: "baseline",
                ends: &definition,
            };
            let right = Side {
                name: "mutant",
                ends: &mutated,
            };
            Ok(match semantics.compare_ends(&comparison, left, right) {
                Ok(Compared::Equal) => EndsJudged::Equal,
                Ok(Compared::Differs(difference)) => EndsJudged::Different(
                    serde_json::to_value(&*difference).map_err(|error| error.to_string())?,
                ),
                Ok(Compared::Inconclusive(reason)) => EndsJudged::Inconclusive(reason),
                Err(error) => EndsJudged::Inconclusive(error.to_string()),
            })
        };
        self.inputs
            .with_semantics_mut("comparing a mutant's ends", |semantics| {
                match &resolved.observer {
                    Some(observer) => observer.with_loaded(|loaded| judge(semantics, Some(loaded))),
                    None => judge(semantics, None),
                }
            })
    }

    fn observe_request(&self, channels: &[String]) -> Result<Vec<Value>, String> {
        self.observations()?.with_resolved(|resolved| {
            resolved.document_forms(channels)?;
            let shapes = resolved.channel_shapes(channels)?;
            channels
                .iter()
                .map(|name| {
                    shapes
                        .iter()
                        .find(|shape| shape["name"] == name.as_str())
                        .cloned()
                        .ok_or_else(|| format!("`[observe]` has no shape of the channel `{name}`"))
                })
                .collect()
        })
    }

    fn declares_finished_end(&self) -> bool {
        self.inputs
            .with_semantics("reading the definition's declared ends", |semantics| {
                Ok(semantics.declares_finished_end())
            })
            .unwrap_or(false)
    }

    fn read_refusal(&self, refused: &Value) -> Result<Value, String> {
        self.inputs
            .with_semantics("reading an implementation's refusal", |semantics| {
                let declared = refusal_end(semantics, refused)?
                    .class
                    .declared
                    .unwrap_or_default();
                Ok(json!({
                    "end": declared.end,
                    "reason": declared.reason.and_then(|reason| reason.document),
                }))
            })
    }

    /// Two `rejected` answers' refusals, each read as a declared class of the definition
    /// ([`refusal_end`]), compared on the parts both state: their ends by item, then their
    /// reasons, where both state one. Two refusals of one end have reasons of one type, the
    /// declared result type of that end's reason, and each reason is a value of the definition
    /// read at it. Where both are data (no function application and no opaque part,
    /// [`is_data`]) each is its own value, so they are one value exactly when they are equal:
    /// equal reasons agree and others differ (`kink-answers/1` at `refused`, each side its canonical
    /// refusal). A reason that applies a function (`$call`) states a computation, whose value
    /// another spelling may state, and equality of the two terms does not decide it: undecided.
    fn judge_answer_refusals(
        &self,
        question: &AnswerRefusals<'_>,
    ) -> Result<RefusalJudged, String> {
        let different = || {
            RefusalJudged::Different(json!({
                "format": ANSWERS_DIFFERENCE_FORMAT,
                "at": "refused",
                "first": question.canonical[0],
                "second": question.canonical[1],
            }))
        };
        self.inputs
            .with_semantics("comparing two implementations' refusals", |semantics| {
                let declared = |refused: &Value| {
                    refusal_end(semantics, refused)
                        .map(|end| end.class.declared.unwrap_or_default())
                };
                let (first, second) = (
                    declared(question.written[0])?,
                    declared(question.written[1])?,
                );
                if first.end != second.end {
                    return Ok(different());
                }
                let (Some(one), Some(other)) = (&first.reason, &second.reason) else {
                    // A reason one side does not state is compared with nothing.
                    return Ok(RefusalJudged::Agree);
                };
                let values = semantics.values();
                Ok(if one.value == other.value {
                    RefusalJudged::Agree
                } else if is_data(values, &one.value) && is_data(values, &other.value) {
                    different()
                } else {
                    RefusalJudged::Undecided(format!(
                        "the two reasons, `{}` and `{}`, are other terms and one of them applies \
                         a function or holds a part with no value of its own, so whether they \
                         are one value is not decided",
                        one.text, other.text
                    ))
                })
            })
    }

    /// Each definition end gets its declared class as an expectation's comparison gives it
    /// ([`with_declared_classes`]), and is compared with the answer's refusal under a comparison
    /// of no cell, so only the parts of the declared class both state decide
    /// ([`krs_exec::Semantics::compare_ends`]).
    ///
    /// An end at which several refused ends hold gives several refusals, each its end and its
    /// reason, and the answer's one refusal is compared with each. Where it agrees with one, it
    /// is one of the definition's answers there and not its only one: whether one answer
    /// against several conforms is a question of inclusion, which compare does not decide
    /// (`SeveralEnds`). Where it agrees with none (its end is none of theirs, or it is one of
    /// theirs with another reason), it is no answer the definition gives there: a difference,
    /// whose definition side lists every refusal.
    fn judge_refusal(&self, question: &RefusalQuestion<'_>) -> Result<RefusalJudged, String> {
        self.inputs
            .with_semantics_mut("comparing an implementation's refusal", |semantics| {
                let answered = Ends::one(refusal_end(semantics, question.refused)?);
                let cells = semantics.cells();
                let unstated = unstated(&cells, question.not_compared);
                let left_out = !unstated.is_empty();
                let ends = read_ends(semantics, question.ends, &stuck(), &unstated)?;
                let class = answered.ends[0].class.clone();
                let stated = class
                    .declared
                    .as_ref()
                    .and_then(|declared| declared.end.clone());
                let ends =
                    match with_declared_classes(semantics, question.ends, ends, &class, left_out) {
                        Ok(ends) => ends,
                        Err(reason) => return Ok(RefusalJudged::Undecided(reason)),
                    };
                let comparison = Comparison {
                    compare: Some(Vec::new()),
                    ..Comparison::default()
                };
                let compare = |end: End| -> Result<Compared, String> {
                    let one = Ends::one(end);
                    semantics
                        .compare_ends(
                            &comparison,
                            Side {
                                name: "definition",
                                ends: &one,
                            },
                            Side {
                                name: "implementation",
                                ends: &answered,
                            },
                        )
                        .map_err(|error| error.to_string())
                };
                let total = ends.len();
                let mut agree = 0;
                // Ends at which the definition gives several refusals, the answer's among them.
                let mut among = 0;
                let mut first = None;
                for end in ends {
                    let several = end
                        .class
                        .declared
                        .as_ref()
                        .map(|declared| declared.refusals.clone())
                        .unwrap_or_default();
                    if several.is_empty() {
                        match compare(end)? {
                            Compared::Equal => agree += 1,
                            Compared::Differs(difference) => {
                                if first.is_none() {
                                    first = Some(*difference);
                                }
                            }
                            Compared::Inconclusive(reason) => {
                                return Ok(RefusalJudged::Undecided(reason));
                            }
                        }
                        continue;
                    }
                    let order = several.iter().collect::<Vec<_>>();
                    let mut difference = None;
                    let mut agrees = false;
                    for refusal in order {
                        let mut one = end.clone();
                        one.class.declared = Some(krs_exec::DeclaredEnd {
                            class: Some(krs_exec::DeclaredClass::Refused),
                            end: refusal.end.clone(),
                            reason: refusal.reason.clone(),
                            refusals: Vec::new(),
                        });
                        match compare(one)? {
                            Compared::Equal => {
                                agrees = true;
                                break;
                            }
                            Compared::Differs(differs) => {
                                difference.get_or_insert(*differs);
                            }
                            Compared::Inconclusive(reason) => {
                                return Ok(RefusalJudged::Undecided(reason));
                            }
                        }
                    }
                    if agrees {
                        among += 1;
                    } else if first.is_none() {
                        // The difference is shown against the whole end, every refusal listed.
                        first = match compare(end)? {
                            Compared::Differs(whole) => Some(*whole),
                            _ => difference,
                        };
                    }
                }
                let stated = stated.unwrap_or_default();
                Ok(match first {
                    None if among == 0 => RefusalJudged::Agree,
                    Some(difference) if agree == 0 && among == 0 => RefusalJudged::Different(
                        serde_json::to_value(&difference).map_err(|error| error.to_string())?,
                    ),
                    None => RefusalJudged::SeveralEnds(format!(
                        "the answer's refusal `{stated}` agrees with one of the several refusals \
                         the definition gives at {among} of its {total} ends: one answer against \
                         several refusals is a question of inclusion, which compare does not \
                         decide"
                    )),
                    Some(_) if among == 0 => RefusalJudged::SeveralEnds(format!(
                        "the refusal the answer names agrees with {agree} of the definition's \
                         {total} ends and not the others: one answer against several ends is \
                         a question of inclusion, which compare does not decide"
                    )),
                    Some(_) => RefusalJudged::SeveralEnds(format!(
                        "the answer's refusal `{stated}` agrees with {agree} of the definition's \
                         {total} ends, is one of several refusals it gives at {among}, and \
                         differs at the others: one answer against several ends is a question \
                         of inclusion, which compare does not decide"
                    )),
                })
            })
    }

    fn judge_trace(&self, question: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
        let mut answer = self
            .observations()?
            .with_resolved(|resolved| super::traces::judge(resolved, question))?;
        if let TraceAnswer::Judged(judged) = &mut answer
            && judged
                .iter()
                .any(|judged| matches!(judged, kink_flow::TraceJudged::Different(_)))
        {
            self.inputs
                .with_semantics("naming a difference's rule", |semantics| {
                    super::traces::name_rules(semantics, judged);
                    Ok(())
                })?;
        }
        Ok(answer)
    }
}

/// The reason of a view not compared because the definition gives several ends, or several
/// refusals, where the answer gives one (kink-flow's `NotCompared::SeveralEnds`).
const SEVERAL_ENDS: &str = "several-ends";

/// Add to each compare summary in `document` the count of its views not compared at several
/// ends: `summary.krs.several_ends = {not_compared, required}`, over the views of `rows` beside
/// it whose verdict is `not-compared` for the reason `several-ends`, and those of them that are
/// required.
///
/// kink-flow's summary counts every `not-compared` verdict as one, whatever its reason. A view
/// not compared at several ends is one whose answer may be one of the definition's answers there
/// (an answer agreeing with one of several refusals, or with some of several ends): compare
/// does not decide it, so it is never a difference, and a corpus whose answers all fall there
/// would show no finding while comparing nothing there. The count shows that in the summary.
/// A compare summary is an object `summary` whose `verdicts` counts `not-compared`, beside an
/// array `rows` (the compare document's own, and each program's part a coverage or admit
/// document embeds); the count is a function of the rows, so annotating twice gives what
/// annotating once does.
pub(crate) fn count_several_ends(document: &mut Value) {
    match document {
        Value::Object(object) => {
            let counts = match (object.get("summary"), object.get("rows")) {
                (Some(summary), Some(Value::Array(rows)))
                    if summary["verdicts"].get("not-compared").is_some() =>
                {
                    let several = rows
                        .iter()
                        .flat_map(|row| row["views"].as_array().into_iter().flatten())
                        .filter(|view| {
                            view["verdict"] == "not-compared" && view["reason"] == SEVERAL_ENDS
                        });
                    let (mut all, mut required) = (0_usize, 0_usize);
                    for view in several {
                        all += 1;
                        required += usize::from(view["required"] == true);
                    }
                    Some(json!({"not_compared": all, "required": required}))
                }
                _ => None,
            };
            if let Some(counts) = counts
                && let Some(summary) = object.get_mut("summary").and_then(Value::as_object_mut)
            {
                let krs = summary
                    .entry("krs")
                    .or_insert_with(|| Value::Object(serde_json::Map::new()));
                if let Some(krs) = krs.as_object_mut() {
                    krs.insert("several_ends".into(), counts);
                }
            }
            for (key, value) in object.iter_mut() {
                if key != "summary" {
                    count_several_ends(value);
                }
            }
        }
        Value::Array(values) => values.iter_mut().for_each(count_several_ends),
        _ => {}
    }
}

/// The line `--output text` adds after a compare document's own text where some view was not
/// compared at several ends ([`count_several_ends`]): kink-flow's verdict line counts them among
/// every `not-compared`. `None` where none was, or the document has no compare summary.
pub(crate) fn several_ends_line(document: &Value) -> Option<String> {
    let counts = &document["summary"]["krs"]["several_ends"];
    let all = counts["not_compared"].as_u64().filter(|all| *all > 0)?;
    Some(format!(
        "not compared at several ends (one answer against several of the definition's, which \
         compare does not decide): {all} ({} required)\n",
        counts["required"].as_u64().unwrap_or(0)
    ))
}

/// The two sides of a comparison, named as a difference shows them.
fn sides<'e>(definition: &'e Ends, answered: &'e Ends) -> [Side<'e>; 2] {
    [
        Side {
            name: "definition",
            ends: definition,
        },
        Side {
            name: "implementation",
            ends: answered,
        },
    ]
}

/// Whether `value` is data: no opaque part and no application of a function, every constructor
/// one the definition declares (named by its full path among the constructors,
/// [`ValueIndex::decl`]), so that it is its own value and two such values are one value exactly
/// when they are equal.
fn is_data(values: &ValueIndex, value: &krs_exec::Value) -> bool {
    use krs_exec::Value as Term;
    match value {
        Term::Ctor(ctor) => {
            values
                .decl(ctor.decl().path())
                .is_ok_and(|decl| decl == *ctor.decl())
                && ctor
                    .fields()
                    .iter()
                    .all(|(_, field)| is_data(values, field))
        }
        Term::Seq(items) | Term::List(items) => items.iter().all(|item| is_data(values, item)),
        Term::Set(items) => items.iter().all(|item| is_data(values, item)),
        Term::Map(entries) => entries
            .iter()
            .all(|(key, value)| is_data(values, key) && is_data(values, value)),
        Term::Opaque(_) => false,
        Term::Int(_)
        | Term::Bool(_)
        | Term::String(_)
        | Term::Bytes(_)
        | Term::Float(_)
        | Term::Token { .. } => true,
    }
}

/// The first difference of two answers ([`ANSWERS_DIFFERENCE_FORMAT`]) from krs's first
/// difference of their ends (`difference`, its sides the first and the second): `at = "cell"`,
/// `cell` the differing cell (instances indexed or keyed), `path` the position inside it where
/// the values first differ (the cell's path followed by the segments), and each side's value
/// there as a difference shows a value (its canonical document, or K text where it has none),
/// `null` for a side that lacks the position. Both ends are read with one class, so they differ
/// at a cell.
fn pair_difference(difference: &Value) -> Result<Value, String> {
    let Some(cell) = difference["cell"].as_str() else {
        return Err(format!(
            "two answers read with one class differ at no cell: {difference}"
        ));
    };
    Ok(json!({
        "format": ANSWERS_DIFFERENCE_FORMAT,
        "at": "cell",
        "cell": cell,
        "path": difference["path"],
        "first": difference["left"]["value"],
        "second": difference["right"]["value"],
    }))
}

/// Evaluate `comparison`'s views at both sides' ends, in `observer` (else `semantics`): why the
/// view is not compared when an evaluation stops before it ends (`undecided`) or has no value
/// (`unreadable`), else `None`.
fn evaluate_views(
    semantics: &mut Semantics,
    observer: Option<&mut Semantics>,
    comparison: &mut Comparison,
    sides: &[Side<'_>; 2],
) -> Option<NotCompared> {
    evaluate_views_for_sides(semantics, observer, comparison, sides, [true, true])
}

/// [`evaluate_views`], evaluating views only on sides where `evaluate_side[i]` is `true`.
fn evaluate_views_for_sides(
    semantics: &mut Semantics,
    observer: Option<&mut Semantics>,
    comparison: &mut Comparison,
    sides: &[Side<'_>; 2],
    evaluate_side: [bool; 2],
) -> Option<NotCompared> {
    if comparison.views.is_empty() || !evaluate_side.iter().any(|&eval| eval) {
        return None;
    }
    let (observer, subject) = match observer {
        Some(observer) => (observer, Some(&*semantics)),
        None => (&mut *semantics, None),
    };
    match comparison.views.evaluate_within_sides(
        observer,
        subject,
        sides,
        &evaluate_side,
        Some(DEFAULT_VIEW_BUDGET),
    ) {
        Ok(()) => None,
        Err(error @ EndError::ViewStopped { .. }) => {
            Some(NotCompared::Undecided(error.to_string()))
        }
        Err(error) => Some(NotCompared::Unreadable(error.to_string())),
    }
}

/// The verdict of `comparison` of the left side's ends with the right side's one answered end,
/// where `projected[0]` / `projected[1]` mark whether each side already holds codomain values;
/// `omitted` are the cells left out because an implementation omits them.
fn judge_projected(
    semantics: &Semantics,
    comparison: &Comparison,
    [left, right]: [Side<'_>; 2],
    omitted: Vec<String>,
    projected: [bool; 2],
) -> Result<Judged, String> {
    let compared = match semantics.compare_ends_projected(comparison, left, right, projected) {
        Ok(compared) => compared,
        Err(error @ EndError::MissingCell { .. }) => {
            return Ok(Judged::NotCompared(NotCompared::LeftOut(error.to_string())));
        }
        Err(error) => return Err(error.to_string()),
    };
    // The view's compared leaf cells, which every difference names as `compared` and an equal
    // comparison has no document to name.
    let compared_cells = semantics
        .compared_leaves(comparison)
        .map_err(|error| error.to_string())?
        .len();
    Ok(match compared {
        Compared::Equal => Judged::Equal {
            omitted,
            compared_cells,
        },
        Compared::Inconclusive(reason) => Judged::NotCompared(NotCompared::Undecided(reason)),
        Compared::Differs(difference) => {
            // Several ends that differ from each other under the view: one answer is compared
            // with them by inclusion, not equality.
            if left.ends.ends.len() > 1 {
                let first = Ends::one(left.ends.ends[0].clone());
                let one = Side {
                    name: left.name,
                    ends: &first,
                };
                if semantics
                    .compare_ends_projected(comparison, left, one, [projected[0], projected[0]])
                    .map_err(|error| error.to_string())?
                    != Compared::Equal
                {
                    return Ok(Judged::NotCompared(NotCompared::SeveralEnds(format!(
                        "the definition's run has {} ends that differ under the view: one answer \
                         against several ends is a question of inclusion, which compare does not \
                         decide",
                        left.ends.ends.len()
                    ))));
                }
            }
            // The first difference's cell (none where the classes differ) and every other
            // compared cell that differs: one full walk of the compared cells gives both.
            let distance = Distance {
                differing_cells: usize::from(difference.cell.is_some())
                    + difference.also_differ.len(),
                compared_cells,
            };
            let mut difference =
                serde_json::to_value(&*difference).map_err(|error| error.to_string())?;
            // Both sides were read with one class: kink-flow compared their words.
            for side in ["left", "right"] {
                if let Some(side) = difference[side].as_object_mut() {
                    side.remove("class");
                }
            }
            Judged::Different {
                difference,
                omitted,
                distance,
            }
        }
    })
}
