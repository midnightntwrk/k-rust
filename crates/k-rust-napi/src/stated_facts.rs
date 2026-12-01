//! What k-rust-kore's stated-fact reader (`kore::stated_facts::stated_fact`) recognises in each
//! non-rule axiom of a KORE text, as the JSON the binding returns.
//!
//! `stated_fact` is the one reader of the facts a sentence states of its symbols by its form
//! (one value, apart, one way): the backend's load and its axiom classification call it, so an
//! axiom reported with a fact here is one the backend reads as that fact. Each axiom is read in
//! the whole text, as the backend reads a text it loads.
//!
//! The module uses no Node-API item, so `tests/stated_facts.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use k_rust::kore::{
    ast::{Pattern, Sentence},
    errata::{self, Declarations},
    parser::parse_definition,
    stated_facts::{StatedFact, passed_silence, stated_fact},
    walk::for_each_post_order,
};
use serde_json::{Value, json};

/// Each axiom of the KORE definition `text` that holds no `\rewrites` (a rule's axiom holds one;
/// so a text `wrapRewriteSides` accepts has its rule axioms exactly where this has none), in
/// module order and, within one, sentence order, as the JSON array of one object per axiom:
///
/// - `module`, and `sentence`: its index among the module's sentences, from 0, every kind counted;
/// - `fact`: what `stated_fact` recognises it as, `{form, symbols}` with `form` `"one-value"`
///   (`symbols` the one symbol), `"apart"` (the two, in the order the axiom writes them) or
///   `"one-way"` (the one), or `null` where it recognises none;
/// - `erratum`: the id of the catalogue entry ruling it a compiler erratum
///   (`kore::errata::matching_in`), or `null`; an erratum states no fact;
/// - `silence`: `{entry, point}` of the named silence it stands at
///   (`kore::stated_facts::passed_silence`), or `null`; such an axiom states no fact either.
///
/// An axiom with a `fact` has `erratum` and `silence` `null`. One carrying `simplification{}()`
/// is a claim of no theory and has neither a fact nor a silence. Claims are not axioms and are
/// not reported.
///
/// # Errors
///
/// A text that does not parse.
pub fn stated_fact_axioms(text: &str) -> Result<String, String> {
    let definition =
        parse_definition(text).map_err(|error| format!("not a KORE definition: {error}"))?;
    let declarations = Declarations::indexed(&definition);
    let mut axioms = Vec::new();
    for module in &definition.modules {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            if holds_rewrites(pattern) {
                continue;
            }
            let fact = stated_fact(&declarations, sentence).map(|fact| fact_json(&fact));
            let erratum = errata::matching_in(&declarations, sentence).map(|erratum| erratum.id());
            let silence = passed_silence(&declarations, sentence)
                .map(|silence| json!({ "entry": silence.entry, "point": silence.point }));
            axioms.push(json!({
                "module": module.name,
                "sentence": index,
                "fact": fact,
                "erratum": erratum,
                "silence": silence,
            }));
        }
    }
    Ok(Value::Array(axioms).to_string())
}

fn holds_rewrites(pattern: &Pattern) -> bool {
    let mut found = false;
    for_each_post_order(pattern, |node| {
        found |= matches!(node, Pattern::Rewrites { .. });
    });
    found
}

fn fact_json(fact: &StatedFact) -> Value {
    match fact {
        StatedFact::OneValue(symbol) => json!({ "form": "one-value", "symbols": [symbol] }),
        // One value at the instances of the written sort arguments only, each printed as KORE
        // by the k-rust printer; the axiom's sort variables stand for any sort. A form of its
        // own, so that no reader keyed on `one-value` takes it for every instance.
        StatedFact::OneValueAt {
            symbol,
            sort_arguments,
        } => json!({
            "form": "one-value-at",
            "symbols": [symbol],
            "instance": sort_arguments.iter().map(ToString::to_string).collect::<Vec<_>>(),
        }),
        StatedFact::Apart(f, g) => json!({ "form": "apart", "symbols": [f, g] }),
        StatedFact::OneWay(symbol) => json!({ "form": "one-way", "symbols": [symbol] }),
    }
}
