//! The whole text's answer of a backend's module (`NativeBackend::text_answer`), as a host of the
//! binding reads it: what `k_rust::backend::execution::TextAnswer` decides of a request whose
//! answer presumes a model (a final state, a countermodel, a model of a predicate), the answer
//! `krun`, `kprove` and the RPC server apply before reporting one, in the reading mode the host
//! names. A sentence of the text's own decided false of every model leaves the text no model
//! under every reading, so the answer is "no model"; otherwise the theory's no model that rests
//! on a reading (`k_rust::direct_answer::theory_no_model`) is "no model" too in default mode,
//! recording the readings it rests on, and a strict request stops at the point they read
//! (k-rust-a8's THEORYROUTES ruling of 2026-12-05: every route whose answer presumes a model
//! answers through it); otherwise a sentence not decided whose form refuses may deny every
//! model, so the answer is that refusal; otherwise the text answers nothing. The document
//! carries the CLI's own message and process status for each, so a host never composes either,
//! and the readings the answer took (a8's RPCSTART ruling 3).

use k_rust::backend::execution::{NoModel, TextAnswer, UndecidedText};
use k_rust::backend::{Backend, BackendError};
use k_rust::direct_answer::{DirectAnswer, DirectRecord, tickets};
use k_rust::k_rust_backend::open_point::{NamedReadings, ReadingMode};
use serde_json::{Value, json};

/// The status `krun` exits with where the theory stops a strict run at a reading it rests on, or
/// refuses before any run, with no refusal of the text's own to stand over it: the status of
/// every other error.
const STOPPED_EXIT: u8 = 1;

/// The document of the text of `module` (the backend's main module when `None`) for a request in
/// `mode` naming no readings and no start ([`document`]): the text's own sentences, read as
/// `TextAnswer::in_mode` reads them in `mode`, under what its theory answers in `mode`.
///
/// # Errors
///
/// Where the module cannot be selected, the backend holds no text of it, or the theory's no
/// model rests on a reading krust's registry does not name.
pub(crate) fn of_backend(
    backend: &Backend,
    module: Option<&str>,
    mode: ReadingMode,
) -> Result<Value, BackendError> {
    let none = NamedReadings::default();
    let answer = TextAnswer::of(backend.text_sentences(module)?).in_mode(mode, &none);
    let theory = backend.theory_no_model(module, mode, &none)?;
    Ok(document(&answer, theory))
}

/// The JSON document of `answer`, the text's answer in the request's mode, under `theory`, what
/// the theory answers in that mode before any run: `{kind: "none", readings}`, `{kind:
/// "noModel", ticket, exit, message, sentences, entries, readings}`, `{kind: "refused", ticket,
/// exit, message, sentence, readings}` or `{kind: "stopped", ticket?, exit, message, readings}`.
/// `message` is the error `krun` prints after `error: ` for the answer, `exit` its status
/// (`NO_MODEL_EXIT`, the refusal's, or 1 for a stop). A decided "no model" comes first: it is
/// the answer under every reading (`sentences` its sentences, `entries` theirs, `readings`
/// empty, since it takes none); then the theory's no model (`sentences` empty, `entries` the
/// theory's, `readings` the ids of the readings it rests on, which the request takes); then the
/// theory's other answers (a strict stop, a hypothesis not applied), over which the text's
/// refusal stands where it has one (`TextAnswer::over_theory`); then the refusal
/// (`TextAnswer::presuming_a_model`). Every other kind's `readings` lists the readings the
/// text's answer took (`TextAnswer::readings`, none in strict mode), as full reading ids
/// (`k_rust::direct_answer::reading_id`), sorted.
pub(crate) fn document(answer: &TextAnswer, theory: Option<DirectRecord>) -> Value {
    let ticket = theory.as_ref().and_then(|record| match &record.answer {
        DirectAnswer::Refused { entry, .. } => Some(*entry),
        DirectAnswer::Unsupported { ticket, .. } => Some(*ticket),
        _ => None,
    });
    let taken = reading_ids(answer);
    let (withheld, by_theory) = match answer.over_theory(theory) {
        Err(withheld) => (withheld, true),
        Ok(()) => match answer.presuming_a_model() {
            Ok(()) => return json!({ "kind": "none", "readings": taken }),
            Err(withheld) => (withheld, false),
        },
    };
    let message = withheld.to_string();
    if let Some(no_model) = withheld.downcast_ref::<NoModel>() {
        let (sentences, entries, readings) = match &no_model.theory {
            Some(theory) => (Vec::new(), theory.entries.clone(), theory.readings.clone()),
            None => {
                let mut entries: Vec<String> = answer
                    .no_model
                    .iter()
                    .map(|found| found.entry.to_string())
                    .collect();
                entries.sort();
                entries.dedup();
                let sentences = answer
                    .no_model
                    .iter()
                    .map(|found| {
                        json!({
                            "form": found.form.name(),
                            "entry": found.entry,
                            "sentence": found.sentence,
                            "witness": found.witness,
                        })
                    })
                    .collect();
                (sentences, entries, Vec::new())
            }
        };
        return json!({
            "kind": "noModel",
            "ticket": tickets::NO_MODEL,
            "exit": no_model.exit(),
            "message": message,
            "sentences": sentences,
            "entries": entries,
            "readings": readings,
        });
    }
    if let Some(undecided) = withheld.downcast_ref::<UndecidedText>() {
        return json!({
            "kind": "refused",
            "ticket": undecided.ticket(),
            "exit": undecided.exit(),
            "message": message,
            "sentence": {
                "form": undecided.sentence.form.name(),
                "sentence": undecided.sentence.sentence,
            },
            "readings": taken,
        });
    }
    if by_theory {
        let mut stopped = json!({
            "kind": "stopped",
            "exit": STOPPED_EXIT,
            "message": message,
            "readings": taken,
        });
        if let Some(ticket) = ticket {
            stopped["ticket"] = json!(ticket);
        }
        return stopped;
    }
    // `presuming_a_model` withholds an answer with a decided no model or an undecided refusal,
    // read above, or with the refusal at a collection sort declared with no unit key, which this
    // document does not carry (as before the theory's answer was read here).
    json!({ "kind": "none", "readings": taken })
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
