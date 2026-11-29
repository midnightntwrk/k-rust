//! The JSON behind `statedFactAxioms` (`src/stated_facts.rs`), compiled here on its own: the
//! crate's library links against Node's symbols and has no test harness.

#[path = "../src/stated_facts.rs"]
mod stated_facts;

use serde_json::{Value, json};

fn axioms(text: &str) -> Value {
    serde_json::from_str(&stated_facts::stated_fact_axioms(text).unwrap_or_else(|e| panic!("{e}")))
        .unwrap()
}

#[test]
fn each_form_and_no_form_is_reported_and_rules_and_claims_are_not() {
    let text = "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} []\n  symbol f{}(S{}) : S{} []\n  \
                axiom {R} \\exists{R}(V:S{}, \\equals{S{}, R}(V:S{}, f{}(X:S{}))) []\n  \
                axiom {} \\not{S{}}(\\and{S{}}(f{}(X:S{}), a{}())) []\n  \
                axiom {} \\implies{S{}}(\\and{S{}}(f{}(X:S{}), f{}(Y:S{})), f{}(\\and{S{}}(X:S{}, Y:S{}))) []\n  \
                axiom {R} \\exists{R}(V:S{}, \\equals{S{}, R}(V:S{}, a{}())) [simplification{}()]\n  \
                axiom {} \\rewrites{S{}}(a{}(), a{}()) []\n  \
                claim {R} \\exists{R}(V:S{}, \\equals{S{}, R}(V:S{}, a{}())) []\n  \
                axiom {R} \\top{R}() []\nendmodule []\n";
    assert_eq!(
        axioms(text),
        json!([
            { "module": "M", "sentence": 3, "fact": { "form": "one-value", "symbols": ["f"] },
              "erratum": null, "silence": null },
            { "module": "M", "sentence": 4, "fact": { "form": "apart", "symbols": ["f", "a"] },
              "erratum": null, "silence": null },
            { "module": "M", "sentence": 5, "fact": { "form": "one-way", "symbols": ["f"] },
              "erratum": null, "silence": null },
            { "module": "M", "sentence": 6, "fact": null, "erratum": null, "silence": null },
            { "module": "M", "sentence": 9, "fact": null, "erratum": null, "silence": null },
        ])
    );
}

#[test]
fn a_text_that_does_not_parse_is_refused() {
    let error = stated_facts::stated_fact_axioms("module M").expect_err("refused");
    assert!(error.starts_with("not a KORE definition"), "{error}");
}

/// c320, the control the LLVM wrap was found on, K-shaped (KK-KSHAPE): each non-rule axiom in
/// written order and the fact it states by its form.
///
/// - The hand-written ones: `∃Val. Val = go` and `∃Val. Val = c(K0, …, K9)`, one value each of
///   go and c; `¬(go ∧ c(X0, …))`, go and c apart.
/// - kompile's, which the shaping added: its no-confusion axiom `¬(go ∧ c(Y0, …))`, the same apart
///   fact stated again; its injectivity axiom `c(X…) ∧ c(Y…) → c(X0 ∧ Y0, …)`, c one way; the
///   functional axioms of the three total hooks isNaN, precision and exponentBits, one value
///   each (lt, eq, ge and le are not total and get none); and its no-junk axiom
///   `go ∨ ∃X0…X9. c(X0, …) ∨ ⊥`, which states what SortS holds, a fact of the sort and of no
///   symbol's value, apartness or injectivity, so no fact.
#[test]
fn c320s_fact_axioms_are_recognised() {
    let text = include_str!(
        "../../../krs/semantics/kore/native/controls/c320-floatslice-values/c320-floatslice-values.kore"
    );
    let facts: Vec<Value> = axioms(text)
        .as_array()
        .unwrap()
        .iter()
        .map(|axiom| axiom["fact"].clone())
        .collect();
    assert_eq!(
        facts,
        [
            json!({ "form": "one-value", "symbols": ["Lblgo"] }),
            json!({ "form": "one-value", "symbols": ["Lblc"] }),
            json!({ "form": "apart", "symbols": ["Lblgo", "Lblc"] }),
            json!({ "form": "apart", "symbols": ["Lblgo", "Lblc"] }),
            json!({ "form": "one-way", "symbols": ["Lblc"] }),
            json!({ "form": "one-value", "symbols": ["LblisNaN"] }),
            json!({ "form": "one-value", "symbols": ["Lblprec"] }),
            json!({ "form": "one-value", "symbols": ["Lblexpb"] }),
            Value::Null,
        ]
    );
}
