//! The whole text's answer of a backend's module (`NativeBackend::text_answer`), as a host of the
//! binding reads it: what `k_rust::backend::execution::TextAnswer` decides of a request whose
//! answer presumes a model (a final state, a countermodel, a model of a predicate), the answer
//! `krun`, `kprove` and the RPC server apply before reporting one. A sentence of the text's own
//! decided false of every model leaves the text no model under every reading, so the answer is
//! "no model"; otherwise a sentence not decided whose form refuses may deny every model, so the
//! answer is that refusal; otherwise the text answers nothing. The document carries the CLI's own
//! message and process status for each, so a host never composes either, and the readings the
//! answer took.

use k_rust::backend::execution::{NO_MODEL_EXIT, TextAnswer, UNDECIDED_TEXT_EXIT};
use k_rust::direct_answer::tickets;
use serde_json::{Value, json};

/// The answer `textAnswer` gives of a text by its sentences `sentences`: the binding names no
/// reading mode, no readings and no start, so the default answer of the text's own sentences
/// (`TextAnswer::in_mode` in default mode, naming none), with the readings it took.
pub(crate) fn default_answer(sentences: k_rust::whole_text::TextSentences) -> TextAnswer {
    TextAnswer::of(sentences).in_mode(
        k_rust::k_rust_backend::open_point::ReadingMode::Default,
        &k_rust::k_rust_backend::open_point::NamedReadings::default(),
    )
}

/// The JSON document of `answer`: `{kind: "none", readings}`, `{kind: "noModel", ticket, exit,
/// message, sentences, readings}` or `{kind: "refused", ticket, exit, message, sentence,
/// readings}`. `message` is the error `krun` prints after `error: ` for the answer, `exit` its
/// status (`NO_MODEL_EXIT`, `UNDECIDED_TEXT_EXIT`). A decided "no model" comes before the
/// refusal: it is the answer under every reading of the sentence not decided
/// (`TextAnswer::presuming_a_model`). `readings` lists the readings the answer took
/// (`TextAnswer::readings`) as full reading ids, as the CLI's direct record prints them
/// (`k_rust::direct_answer::reading_id`), sorted: none under "no model", which holds under every
/// reading and so takes none (`k_rust::backend::readings`, a8's Ruling 1).
pub(crate) fn document(answer: &TextAnswer) -> Value {
    let readings = if answer.no_model.is_empty() {
        reading_ids(answer)
    } else {
        Vec::new()
    };
    let message = match answer.presuming_a_model() {
        Ok(()) => return json!({ "kind": "none", "readings": readings }),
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
            "readings": readings,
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
            "readings": readings,
        }),
        // `presuming_a_model` withholds an answer only where one of the two is found.
        (true, None) => json!({ "kind": "none", "readings": readings }),
    }
}

/// The full reading ids of the readings `answer` took, sorted, each once.
fn reading_ids(answer: &TextAnswer) -> Vec<String> {
    answer
        .readings
        .iter()
        .map(|reading| {
            k_rust::direct_answer::reading_id(reading.parameter, reading.reading)
                .expect("a text answer takes readings of krust's registry only")
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}
