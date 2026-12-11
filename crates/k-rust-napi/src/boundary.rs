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
///   erratum's catalogue id (the sentence matched as its aliases expand it), or
///   `t493-same-head-anywhere`;
/// - `scope`: the modules reached, in the order the text writes them;
/// - `conventions`: `{subsortPairs, apartByT401, t818, statedByT407}`, the facts conventions alone state: the
///   pairs of the written subsort relation, closed under transitivity
///   (kk:t399-inj-coherence-convention, the injection one-to-one at each), the pairs of a
///   constructor-like symbol and a subsort of its sort stated apart (kk:t401-inj-ctor-distinct),
///   and what kk:t818-kore-anywhere-apart's decided default (congruence-apart) states of
///   evaluated anywhere symbols, `{apartByClass, apartByCongruence, oneWay}`: the pairs with a
///   constructor or injected subsort apart by root class, those of one root class the
///   congruence rules, and the symbols whose one way it rules; and the overload members' facts
///   kk:t407-overload-uncovered's decided default states at the families its closure test reads
///   as closed under meets (overload-equal).
///
/// Each reason is `{module, sentence, clause, fact, form, symbols}`: `sentence` its index among
/// the module's sentences from 0 (`null` only for `main-module-absent`), `clause` its name
/// (`unstated-fact`, `equated-constructor`, `overload-vs-no-confusion` and
/// `recursive-alias-applied` are outside; every other clause is unjudged: `unread-axiom`,
/// `alias-expansion-unread`, `fact-in-unread-axiom`,
/// `one-value-at-some-instances`, `law-on-constructor`, `unit-shape-open`,
/// `variant-beside-unit-law`, `overload-member-fact`, `no-junk-unstated`,
/// `no-junk-omits-constructor`, `injection-not-unique`, `subsort-axiom-not-injection`,
/// `injection-off-relation`, `subsort-cycle`, `injections-meet-unruled`,
/// `no-junk-omits-subsort`, `evaluated-fact-unstated`, `many-valued-right-side`,
/// `main-module-absent` and `import-absent`), `fact` (`one-value`, `one-way`, `apart`) or
/// `null`, `form` the unread axiom's form or `null`.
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
        "conventions": {
            "subsortPairs": reading.subsort_pairs,
            "apartByT401": reading.apart_by_t401,
            "t818": {
                "apartByClass": reading.t818.apart_by_class,
                "apartByCongruence": reading.t818.apart_by_congruence,
                "oneWay": reading.t818.one_way,
            },
            "statedByT407": reading.stated_by_t407,
        },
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
