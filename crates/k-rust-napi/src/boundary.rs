//! The boundary checker's verdict (`kore::boundary::boundary_reading`) on a KORE text, as the
//! JSON the binding returns.
//!
//! The module uses no Node-API item, so `tests/boundary.rs` compiles it on its own: this crate's
//! library has no test harness (its code links against Node's symbols).

use k_rust::kore::{
    boundary::{Reason, boundary_reading},
    parser::parse_definition,
};
use serde_json::{Value, json};

/// The boundary verdict on the part of the KORE definition `text` reached from `main_module` by
/// its imports, as one JSON object:
///
/// - `verdict`: `"inside"`, `"outside"` or `"unjudged"`; outside where `outside` is not empty,
///   else unjudged where `unjudged` is not empty, else inside;
/// - `outside`: the reasons a clause of the decided boundary fails;
/// - `unjudged`: the reasons the checker does not judge the text (a limit of the checker, never
///   outside), listed also when the verdict is outside;
/// - `repairs`: each sentence set aside as a repair, `{module, sentence, entry}`: a registered
///   erratum's catalogue id, or `t493-same-head-anywhere`;
/// - `scope`: the modules reached, in the order the text writes them.
///
/// Each reason is `{module, sentence, clause, fact, form, symbols}`: `sentence` its index among
/// the module's sentences from 0 (`null` only for `main-module-absent`), `clause` its name
/// (`unstated-fact`, `equated-constructor` and `overload-vs-no-confusion` are outside;
/// `unread-axiom`, `fact-in-unread-axiom`, `one-value-at-some-instances`, `law-on-constructor`,
/// `no-junk-unstated`, `no-junk-omits-constructor`, `main-module-absent` and `import-absent` are
/// unjudged), `fact` (`one-value`, `one-way`,
/// `apart`) or `null`, `form` the unread axiom's form or `null`.
///
/// # Errors
///
/// A text that does not parse.
pub fn kompile_boundary(text: &str, main_module: &str) -> Result<String, String> {
    let definition =
        parse_definition(text).map_err(|error| format!("not a KORE definition: {error}"))?;
    let reading = boundary_reading(&definition, main_module);
    Ok(json!({
        "verdict": reading.verdict().as_str(),
        "outside": reading.outside.iter().map(reason_json).collect::<Vec<_>>(),
        "unjudged": reading.unjudged.iter().map(reason_json).collect::<Vec<_>>(),
        "repairs": reading
            .repairs
            .iter()
            .map(|(module, sentence, repair)| {
                json!({ "module": module, "sentence": sentence, "entry": repair.id() })
            })
            .collect::<Vec<_>>(),
        "scope": reading.scope,
    })
    .to_string())
}

fn reason_json(reason: &Reason) -> Value {
    json!({
        "module": reason.module,
        "sentence": reason.sentence,
        "clause": reason.clause.name(),
        "fact": reason.clause.fact().map(|fact| fact.as_str()),
        "form": reason.clause.form(),
        "symbols": reason.symbols,
    })
}
