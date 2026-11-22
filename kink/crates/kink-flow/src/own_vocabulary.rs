//! What kink-flow's own front end gives `compare` on a K flow ([`OwnVocabulary`]): an
//! implementation compared by acceptance alone (README, "Comparing implementations on a K flow").
//!
//! The protocol (`kink-implementation/1` to `/3`) gives an implementation the program's inputs
//! and, where it is given `start`, the definition's start, and reads its end; an end view and a
//! trace view compare cell values and channel elements, each in the definition's cell vocabulary,
//! a typed encoding of the definition's values, which a front end that reads the definition's
//! values has (krs) and a K flow has not: its terms are K terms. What an acceptance view
//! compares needs none of it. The definition's side is whether it accepts the program, from its
//! ends' declared classes and the stop (`crate::compare::ends_acceptance_of`), which the K flow
//! has (`[[end]]`, `crate::declared_ends`); the implementation's side is its answer's word; and
//! the request needs only the program's inputs, which on a K flow are K texts by configuration
//! variable, each a `{"$text": ..}` document as krs writes a text program. A `metric` view reads
//! the answer's `metrics` alone. So a K flow is compared where every view of every compared
//! implementation is an acceptance or a metric view, each implementation is given `inputs` and
//! omits no cell ([`refusal`]); anything else is refused as before, stage `implementation`,
//! reason `unsupported-front-end`, naming what needs the cell vocabulary.
//!
//! A `rejected` answer's `refused` names a declared refused end of the flow by its function's K
//! label, as a summary's `declared_by` does, and states no reason: a K flow's reasons have no
//! typed document, only K text. Where the definition rejects the program, it is compared with
//! each end's declared class: the same refused end agrees, any other class differs.

use std::sync::{Arc, OnceLock};

use k_rust::kore::ast::Pattern;
use kink_corpus::ProgramSource;
use serde_json::{Map, Value, json};

use crate::admit::InputFiles;
use crate::compare::{
    EndsJudged, EndsQuestion, Judged, Question, RefusalJudged, RefusalQuestion, TraceAnswer,
    TraceQuestion, UNSUPPORTED_FRONT_END, Vocabulary,
};
use crate::declared_ends::KEnds;
use crate::evidence::DeclaredEnd;
use crate::manifest::{EndClass, FlowManifest, Given, ImplementationSection, Program};

/// The format of the difference of a `rejected` answer's refusal from a K flow's declared class
/// of an end ([`OwnVocabulary::judge_refusal`]).
pub const K_REFUSAL_DIFFERENCE_FORMAT: &str = "kink-k-refusal/1";

/// Why `compare` refuses `implementations` on `manifest` without a front end's vocabulary, or
/// `None` where kink-flow's own front end compares them ([`OwnVocabulary`]): a flow a front end
/// binds, whose front end gave no vocabulary; or, on a K flow, the first implementation given
/// `start`, omitting a cell, or with a view that is neither an acceptance view nor a metric view
/// (each needs the definition's cell vocabulary). The refusal is stage `implementation`, reason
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
            "{what}, which needs the definition's cell vocabulary, values a front end that reads \
             the definition's values reads (the krs front end, `krs kink compare`); kink-flow's \
             own front end reads K terms, so on a K flow it compares an implementation by its \
             acceptance views and its metric views alone, given `inputs`"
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
        if !implementation.omits.is_empty() {
            return needs(format!(
                "implementation `{name}` omits cells (`omits`), named in the definition's cell \
                 vocabulary"
            ));
        }
        if let Some((index, view)) = implementation.views.iter().enumerate().find(|(_, view)| {
            !view.accepts
                && !view
                    .projection
                    .as_deref()
                    .and_then(|name| manifest.projection(name))
                    .is_some_and(|projection| projection.metric.is_some())
        }) {
            let what = if view.channels.is_some() {
                "a trace view, comparing channel elements"
            } else {
                "an end view, comparing cell values"
            };
            return needs(format!(
                "implementation `{name}`: views[{index}] `{}` is {what}",
                view.name
            ));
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
}

impl<'m> OwnVocabulary<'m> {
    /// The vocabulary of `manifest`, a K flow.
    #[must_use]
    pub fn new(manifest: &'m FlowManifest) -> Self {
        Self {
            manifest,
            ends: OnceLock::new(),
        }
    }

    /// Gives the vocabulary the flow's declared ends, resolved at admission
    /// (`crate::admit::AdmittedSpec::ends`), which a refusal is judged against.
    pub fn admitted(&self, ends: Option<Arc<KEnds>>) {
        let _ = self.ends.set(ends);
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

    /// An answer compared by acceptance states no cells: a K flow has no cell vocabulary to read
    /// them in. `cells = {}` (which the first protocol requires of an end) states none.
    fn read_answer(&self, _: &ImplementationSection, cells: &Value) -> Result<(), String> {
        match cells.as_object() {
            Some(cells) if cells.is_empty() => Ok(()),
            _ => Err(format!(
                "{}; an answer compared on a K flow states no cells (`{{}}`, or none where its \
                 protocol allows)",
                no_cell_vocabulary("cell value")
            )),
        }
    }

    fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
        Err(no_cell_vocabulary("cell value"))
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

    fn compare_ends(&self, _: &EndsQuestion<'_>) -> Result<EndsJudged, String> {
        Err(no_cell_vocabulary("comparison of ends"))
    }

    /// The answer's refused end against each end's declared class: the same refused end agrees,
    /// any other class (another refused end, a gap) differs.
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
        let configurations = question.ends.iter().cloned().collect::<Vec<_>>();
        let classes = ends.classes(&configurations, question.not_compared);
        let mut agree = 0;
        let mut first_difference = None;
        for class in &classes {
            match class {
                DeclaredEnd::Refused { item, .. } if item == stated => agree += 1,
                DeclaredEnd::Undecided(reason) => {
                    return Ok(RefusalJudged::Undecided(reason.clone()));
                }
                other => {
                    first_difference.get_or_insert_with(|| {
                        let end = match other {
                            DeclaredEnd::Finished { item } | DeclaredEnd::Refused { item, .. } => {
                                json!(item)
                            }
                            _ => Value::Null,
                        };
                        json!({
                            "format": K_REFUSAL_DIFFERENCE_FORMAT,
                            "definition": {"class": other.word(), "end": end},
                            "implementation": {"class": "refused", "end": stated},
                        })
                    });
                }
            }
        }
        Ok(match first_difference {
            None => RefusalJudged::Agree,
            Some(difference) if agree == 0 => RefusalJudged::Different(difference),
            Some(_) => RefusalJudged::SeveralEnds(format!(
                "the answer's refused end `{stated}` is the class of {agree} of the definition's \
                 {} ends: one answer against several ends is a question of inclusion",
                classes.len()
            )),
        })
    }
}
