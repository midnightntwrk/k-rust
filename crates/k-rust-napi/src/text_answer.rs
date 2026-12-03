//! The whole text's answer of a backend's module (`NativeBackend::text_answer`), as a host of the
//! binding reads it: what `k_rust::backend::execution::TextAnswer` decides of a request whose
//! answer presumes a model (a final state, a countermodel, a model of a predicate), the answer
//! `krun`, `kprove` and the RPC server apply before reporting one. A sentence of the text's own
//! decided false of every model leaves the text no model under every reading, so the answer is
//! "no model"; otherwise a sentence not decided whose form refuses may deny every model, so the
//! answer is that refusal; otherwise the text answers nothing. The document carries the CLI's own
//! message and process status for each, so a host never composes either.

use k_rust::backend::execution::{NO_MODEL_EXIT, TextAnswer, UNDECIDED_TEXT_EXIT};
use k_rust::direct_answer::tickets;
use serde_json::{Value, json};

/// The JSON document of `answer`: `{kind: "none"}`, `{kind: "noModel", ticket, exit, message,
/// sentences}` or `{kind: "refused", ticket, exit, message, sentence}`. `message` is the error
/// `krun` prints after `error: ` for the answer, `exit` its status (`NO_MODEL_EXIT`,
/// `UNDECIDED_TEXT_EXIT`). A decided "no model" comes before the refusal: it is the answer under
/// every reading of the sentence not decided (`TextAnswer::presuming_a_model`).
pub(crate) fn document(answer: &TextAnswer) -> Value {
    let message = match answer.presuming_a_model() {
        Ok(()) => return json!({ "kind": "none" }),
        Err(withheld) => withheld.to_string(),
    };
    match (answer.no_model.is_empty(), &answer.undecided) {
        (false, _) => json!({
            "kind": "noModel",
            "ticket": tickets::NO_MODEL,
            "exit": NO_MODEL_EXIT,
            "message": message,
            "sentences": answer
                .no_model
                .iter()
                .map(|found| json!({
                    "form": found.form.name(),
                    "entry": found.entry,
                    "sentence": found.sentence,
                    "witness": found.witness,
                }))
                .collect::<Vec<_>>(),
        }),
        (true, Some(undecided)) => json!({
            "kind": "refused",
            "ticket": undecided.ticket(),
            "exit": UNDECIDED_TEXT_EXIT,
            "message": message,
            "sentence": {
                "form": undecided.sentence.form.name(),
                "sentence": undecided.sentence.sentence,
            },
        }),
        // `presuming_a_model` withholds an answer only where one of the two is found.
        (true, None) => json!({ "kind": "none" }),
    }
}
