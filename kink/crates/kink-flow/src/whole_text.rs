//! k-rust's whole-text answer about the definition a `run` loads (`definition_whole_text`): the
//! sentences of the definition's own theory that k-rust decides false of every model, and those
//! it does not decide (k-rust `whole_text::read_sentences`, through `Backend::text_sentences`).
//!
//! A theory with no model has no final configuration in any model, so where a sentence of the
//! definition is decided false every answer about its runs is vacuous. k-rust's library
//! execute, which every kink run uses, does not apply that answer; krust's command line and RPC
//! do (`backend::execution::TextAnswer`). This module reports it and nothing else: it refuses
//! nothing and changes no row's class, no verdict, no record and no cache key. The report is
//! asked once per loaded definition, after admission and before any program runs, so it is
//! outside every run's clock and poll budget, and it is never cached.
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
//!
//! The `undecided` list is not yet the same on every run of k-rust on one text (k-rust lane
//! NMWHOLE-3), so a reader compares `decided_false` alone.

use k_rust::backend::Backend;
use k_rust::whole_text::TextSentences;
use serde_json::{Value, json};

/// The run document's member holding the answer ([`WholeText::value`]).
pub const MEMBER: &str = "definition_whole_text";

/// The run document's member counting the answer's two lists ([`WholeText::counts`]).
pub const COUNTS_MEMBER: &str = "definition_whole_text_counts";

/// The program row's member that says a sentence of the definition is decided false.
pub const ROW_MEMBER: &str = "definition_nomodel";

/// k-rust's whole-text answer about one loaded definition, or why it was not read.
#[derive(Clone, Debug)]
pub struct WholeText(Result<TextSentences, String>);

impl WholeText {
    /// The answer for the definition `backend` loaded, for its main module. A backend that holds
    /// no text of the module answers "not read" with k-rust's reason.
    #[must_use]
    pub fn of(backend: &Backend) -> Self {
        Self(
            backend
                .text_sentences(None)
                .map_err(|error| error.to_string()),
        )
    }

    /// The answer `sentences`, or `Err` with why the text was not read.
    #[must_use]
    pub const fn new(sentences: Result<TextSentences, String>) -> Self {
        Self(sentences)
    }

    /// Whether a sentence of the definition is decided false of every model.
    #[must_use]
    pub fn no_model(&self) -> bool {
        self.0
            .as_ref()
            .is_ok_and(|sentences| !sentences.decided_false.is_empty())
    }

    /// The document's [`MEMBER`] (module documentation).
    #[must_use]
    pub fn value(&self) -> Value {
        match &self.0 {
            Err(error) => json!({"not_read": error}),
            Ok(sentences)
                if sentences.decided_false.is_empty() && sentences.undecided.is_empty() =>
            {
                json!("none")
            }
            Ok(sentences) => json!({
                "decided_false": sentences
                    .decided_false
                    .iter()
                    .map(|found| found.sentence.as_str())
                    .collect::<Vec<_>>(),
                "undecided": sentences
                    .undecided
                    .iter()
                    .map(|found| json!({"id": found.sentence, "form": found.form.name()}))
                    .collect::<Vec<_>>(),
            }),
        }
    }

    /// The document's [`COUNTS_MEMBER`]: `{decided_false, undecided}`, the length of each list;
    /// `None` where the text was not read, so that no count reads as zero.
    #[must_use]
    pub fn counts(&self) -> Option<Value> {
        self.0.as_ref().ok().map(|sentences| {
            json!({
                "decided_false": sentences.decided_false.len(),
                "undecided": sentences.undecided.len(),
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
    // Undecided sentences alone print nothing: every K flow has some (the prelude's), and their
    // count is not yet stable across runs (NMWHOLE-3); the document lists them.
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
    }
}
