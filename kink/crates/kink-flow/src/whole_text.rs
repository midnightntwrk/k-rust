//! k-rust's whole-text answer about the definition a `run` loads (`definition_whole_text`): the
//! sentences of the definition's own theory that k-rust decides false of every model, and those
//! it does not decide (k-rust `whole_text::read_sentences`, through `Backend::text_sentences`).
//!
//! A theory with no model has no final configuration in any model, so where a sentence of the
//! definition is decided false every answer about its runs is vacuous. k-rust's library
//! execute, which every kink run uses, does not apply that answer (it only watches visited states
//! for coverage/overload/run-met hazards via `CompiledRunWatch`, FACADEWATCH); krust's command
//! line and RPC do (`backend::execution::TextAnswer`). This module reports it and nothing else:
//! it refuses nothing and changes no row's class, no verdict, no record and no cache key. The
//! report is asked once per loaded definition, after admission and before any program runs, so it
//! is outside every run's clock and poll budget, and is persisted in the cache's
//! `memo/whole_text/<spec>.json` under the same contract as `memo/census/<spec>.json` when no
//! stack stop occurred.
//!
//! - The run document's top-level [`MEMBER`] is `"none"` where no sentence is decided false or
//!   undecided, `{decided_false: [id, ..], undecided: [{id, form}, ..]}` otherwise (each `id` the
//!   sentence as k-rust names it, each `form` k-rust's name of the undecided form, in k-rust's
//!   order), and `{not_read: "<error>"}` where the backend holds no text to read
//!   (`Backend::text_sentences`'s error, which is not "none"). [`COUNTS_MEMBER`] counts both
//!   lists where the text was read.
//! - Each program row carries [`ROW_MEMBER`]` = true` where a sentence is decided false, and
//!   nothing otherwise ([`WholeText::mark_rows`]).
//! - [`lines`]: one stderr line where a sentence is decided false or the text was not read.

use k_rust::backend::Backend;
use k_rust::whole_text::TextSentences;
use serde_json::{Value, json};

/// The run document's member holding the answer ([`WholeText::value`]).
pub const MEMBER: &str = "definition_whole_text";

/// The run document's member counting the answer's two lists ([`WholeText::counts`]).
pub const COUNTS_MEMBER: &str = "definition_whole_text_counts";

/// The program row's member that says a sentence of the definition is decided false.
pub const ROW_MEMBER: &str = "definition_nomodel";

/// One undecided sentence entry in a whole-text report.
#[derive(Clone, Debug, Eq, PartialEq)]
struct UndecidedEntry {
    id: String,
    form: String,
}

/// The read whole-text report summary, independent of runtime watch state.
#[derive(Clone, Debug)]
struct WholeTextSummary {
    decided_false: Vec<String>,
    undecided: Vec<UndecidedEntry>,
    had_stack_stop: bool,
}

impl PartialEq for WholeTextSummary {
    fn eq(&self, other: &Self) -> bool {
        self.decided_false == other.decided_false && self.undecided == other.undecided
    }
}

impl Eq for WholeTextSummary {}

/// k-rust's whole-text answer about one loaded definition, or why it was not read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WholeText(Result<WholeTextSummary, String>);

impl WholeText {
    /// The answer for the definition `backend` loaded, for its main module. A backend that holds
    /// no text of the module answers "not read" with k-rust's reason.
    #[must_use]
    pub fn of(backend: &Backend) -> Self {
        Self::new(
            backend
                .text_sentences(None)
                .map_err(|error| error.to_string()),
        )
    }

    /// The answer `sentences`, or `Err` with why the text was not read.
    #[must_use]
    pub fn new(sentences: Result<TextSentences, String>) -> Self {
        Self(sentences.map(|sentences| WholeTextSummary {
            decided_false: sentences
                .decided_false
                .into_iter()
                .map(|found| found.sentence)
                .collect(),
            undecided: sentences
                .undecided
                .into_iter()
                .map(|found| UndecidedEntry {
                    id: found.sentence,
                    form: found.form.name().to_owned(),
                })
                .collect(),
            had_stack_stop: sentences.had_stack_stop,
        }))
    }

    /// Whether this answer may be persisted in the disk memo: only a read text whose checks hit
    /// no host stack stop.
    #[must_use]
    pub fn memoisable(&self) -> bool {
        self.0
            .as_ref()
            .is_ok_and(|summary| !summary.had_stack_stop)
    }

    /// The memo payload value, or `None` where this answer is not [`Self::memoisable`].
    #[must_use]
    pub fn to_memo_value(&self) -> Option<Value> {
        let summary = self.0.as_ref().ok()?;
        if summary.had_stack_stop {
            return None;
        }
        Some(json!({
            "decided_false": summary.decided_false,
            "undecided": summary
                .undecided
                .iter()
                .map(|entry| json!({"id": entry.id, "form": entry.form}))
                .collect::<Vec<_>>(),
        }))
    }

    /// Reconstruct a cached answer from its memo payload (`Self::to_memo_value`), or `None` on
    /// any malformed payload.
    #[must_use]
    pub fn from_memo_value(value: &Value) -> Option<Self> {
        let obj = value.as_object()?;
        if obj.len() != 2 {
            return None;
        }
        let decided_false = obj
            .get("decided_false")?
            .as_array()?
            .iter()
            .map(|item| item.as_str().map(str::to_owned))
            .collect::<Option<Vec<_>>>()?;
        let undecided = obj
            .get("undecided")?
            .as_array()?
            .iter()
            .map(|item| {
                let entry = item.as_object()?;
                if entry.len() != 2 {
                    return None;
                }
                Some(UndecidedEntry {
                    id: entry.get("id")?.as_str()?.to_owned(),
                    form: entry.get("form")?.as_str()?.to_owned(),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self(Ok(WholeTextSummary {
            decided_false,
            undecided,
            had_stack_stop: false,
        })))
    }

    /// Whether a sentence of the definition is decided false of every model.
    #[must_use]
    pub fn no_model(&self) -> bool {
        self.0
            .as_ref()
            .is_ok_and(|summary| !summary.decided_false.is_empty())
    }

    /// The document's [`MEMBER`] (module documentation).
    #[must_use]
    pub fn value(&self) -> Value {
        match &self.0 {
            Err(error) => json!({"not_read": error}),
            Ok(summary) if summary.decided_false.is_empty() && summary.undecided.is_empty() => {
                json!("none")
            }
            Ok(summary) => json!({
                "decided_false": summary.decided_false,
                "undecided": summary
                    .undecided
                    .iter()
                    .map(|entry| json!({"id": entry.id, "form": entry.form}))
                    .collect::<Vec<_>>(),
            }),
        }
    }

    /// The document's [`COUNTS_MEMBER`]: `{decided_false, undecided}`, the length of each list;
    /// `None` where the text was not read, so that no count reads as zero.
    #[must_use]
    pub fn counts(&self) -> Option<Value> {
        self.0.as_ref().ok().map(|summary| {
            json!({
                "decided_false": summary.decided_false.len(),
                "undecided": summary.undecided.len(),
            })
        })
    }

    /// Mark each program row with [`ROW_MEMBER`] where a sentence is decided false; leave every
    /// row as it is otherwise, so a definition with a model gives the rows it gave before.
    pub fn mark_rows(&self, rows: &mut [Value]) {
        if self.no_model() {
            for row in rows {
                row[ROW_MEMBER] = json!(true);
            }
        }
    }

    /// Set the document's [`MEMBER`] and [`COUNTS_MEMBER`].
    pub fn annotate(&self, document: &mut Value) {
        document[MEMBER] = self.value();
        if let Some(counts) = self.counts() {
            document[COUNTS_MEMBER] = counts;
        }
    }
}

/// The line the command prints on stderr from a run document's [`MEMBER`], whatever the output:
/// how many sentences are decided false and how many undecided, or why the text was not read;
/// none where the answer is `"none"` or the document has no answer.
#[must_use]
pub fn lines(document: &Value) -> Vec<String> {
    let answer = &document[MEMBER];
    if let Some(error) = answer["not_read"].as_str() {
        return vec![format!(
            "the definition's whole text was not read (no report of its sentences): {error}"
        )];
    }
    // Undecided sentences alone print nothing: every K flow has some (the prelude's), and the
    // document lists them.
    let count = |list: &str| answer[list].as_array().map(Vec::len);
    match (count("decided_false"), count("undecided")) {
        (Some(decided_false), Some(undecided)) if decided_false > 0 => vec![format!(
            "the definition's whole text: {decided_false} sentences decided false (no model: \
             every answer is vacuous), {undecided} undecided"
        )],
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A definition with no sentence decided false or undecided answers `"none"`, counts zero of
    /// each, marks no row and prints no line.
    #[test]
    fn a_text_with_no_such_sentence_answers_none() {
        let answer = WholeText::new(Ok(TextSentences::default()));
        assert!(!answer.no_model());
        let mut document = json!({"programs": [{"id": "p"}]});
        answer.annotate(&mut document);
        assert_eq!(document[MEMBER], "none");
        assert_eq!(
            document[COUNTS_MEMBER],
            json!({"decided_false": 0, "undecided": 0})
        );
        let mut rows = vec![json!({"id": "p"})];
        answer.mark_rows(&mut rows);
        assert_eq!(rows, vec![json!({"id": "p"})]);
        assert!(lines(&document).is_empty());
    }

    /// A backend seeded with a loaded definition holds no text: the answer is "not read" with
    /// k-rust's reason, which is no count and no mark, and one line says so.
    #[test]
    fn a_text_not_read_is_not_none() {
        let answer = WholeText::new(Err("the backend holds no text".into()));
        let mut document = json!({});
        answer.annotate(&mut document);
        assert_eq!(
            document[MEMBER],
            json!({"not_read": "the backend holds no text"})
        );
        assert!(document.get(COUNTS_MEMBER).is_none());
        let mut rows = vec![json!({"id": "p"})];
        answer.mark_rows(&mut rows);
        assert!(rows[0].get(ROW_MEMBER).is_none());
        let lines = lines(&document);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(lines[0].contains("not read"), "{lines:?}");
        assert!(!answer.memoisable());
        assert!(answer.to_memo_value().is_none());
    }

    /// Memo serialization round-trips cleanly and refuses to persist reports that hit a host stack
    /// stop.
    #[test]
    fn memo_round_trip_and_stack_stop_guard() {
        let mut clean = TextSentences::default();
        clean.undecided.push(k_rust::whole_text::UndecidedSentence {
            form: k_rust::whole_text::UndecidedForm::HookNeverPaired,
            sentence: "example".to_owned(),
        });
        let report = WholeText::new(Ok(clean));
        assert!(report.memoisable());
        let payload = report.to_memo_value().expect("clean report is memoisable");
        let restored = WholeText::from_memo_value(&payload).expect("valid payload parses");
        assert_eq!(restored, report);
        assert_eq!(restored.value(), report.value());
        assert_eq!(restored.counts(), report.counts());

        let stopped = TextSentences {
            had_stack_stop: true,
            ..TextSentences::default()
        };
        let stopped_report = WholeText::new(Ok(stopped));
        assert!(!stopped_report.memoisable());
        assert!(stopped_report.to_memo_value().is_none());
    }

    /// `memo::whole_text_key` changes whenever the specification digest, evaluation build
    /// identity, or (under the Z3 profile) solver budget changes, and is distinct from
    /// `memo::census_key`.
    #[test]
    fn whole_text_key_varies_by_spec_build_and_budget() {
        let spec_a = kink_patch::sha256(b"spec-a");
        let spec_b = kink_patch::sha256(b"spec-b");
        let build_a = kink_patch::sha256(b"build-a");
        let build_b = kink_patch::sha256(b"build-b");
        let budget_a = crate::manifest::Budget::default();
        let budget_b = crate::manifest::Budget {
            smt_resource_limit: std::num::NonZeroU32::new(
                budget_a.smt_resource_limit.get().saturating_add(1),
            )
            .unwrap(),
            ..budget_a
        };

        let base = crate::memo::whole_text_key(spec_a, build_a, budget_a);
        assert_ne!(base, crate::memo::whole_text_key(spec_b, build_a, budget_a));
        assert_ne!(base, crate::memo::whole_text_key(spec_a, build_b, budget_a));
        assert_ne!(base, crate::memo::census_key(spec_a, build_a, budget_a));
        if kink_native::solver_value(budget_a.backend_options()).is_some() {
            assert_ne!(base, crate::memo::whole_text_key(spec_a, build_a, budget_b));
        } else {
            assert!(base.get("smt").is_none());
        }
    }
}
