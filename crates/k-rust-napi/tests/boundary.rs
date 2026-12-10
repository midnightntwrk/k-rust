//! The JSON behind `kompileBoundary` (`src/boundary.rs`), compiled here on its own: the crate's
//! library links against Node's symbols and has no test harness.

#[path = "../src/boundary.rs"]
mod boundary;

use serde_json::{Value, json};

fn verdict(text: &str, main: &str) -> Value {
    serde_json::from_str(&boundary::kompile_boundary(text, main).unwrap_or_else(|e| panic!("{e}")))
        .unwrap()
}

#[test]
fn an_unstated_fact_is_outside_and_named() {
    let text = "[]\nmodule M\n  sort SortS{} []\n  symbol c{}() : SortS{} []\nendmodule []\n";
    assert_eq!(
        verdict(text, "M"),
        json!({
            "verdict": "outside",
            "outside": [{
                "module": "M", "sentence": 1, "clause": "unstated-fact", "fact": "one-value",
                "form": null, "symbols": ["c"],
            }],
            "unjudged": [{
                "module": "M", "sentence": 1, "clause": "no-junk-unstated", "fact": null,
                "form": null, "symbols": ["SortS{}", "c"],
            }],
            "repairs": [],
            "scope": ["M"],
            "conventions": {
                "subsortPairs": 0, "apartByT401": 0,
                "t818": { "apartByClass": 0, "apartByCongruence": 0, "oneWay": 0 },
            },
        })
    );
}

#[test]
fn an_injection_off_the_relation_is_named_with_its_sorts() {
    let text = "[]\nmodule M\n  sort SortS{} []\n  sort SortT{} []\n  symbol inj{From, To}(From) : To [sortInjection{}()]\n  symbol a{}() : SortS{} [constructor{}(), functional{}()]\n  axiom{R} \\rewrites{SortT{}}(inj{SortS{}, SortT{}}(a{}()), inj{SortS{}, SortT{}}(a{}())) []\nendmodule []\n";
    let found = verdict(text, "M");
    assert_eq!(found["verdict"], "unjudged");
    assert_eq!(found["unjudged"][0]["clause"], "injection-off-relation");
    assert_eq!(found["unjudged"][0]["sentence"], 4);
    assert_eq!(
        found["unjudged"][0]["symbols"],
        json!(["inj", "SortS{}", "SortT{}"])
    );
}

#[test]
fn an_unread_axiom_is_unjudged_with_its_form() {
    let text = "[]\nmodule M\n  sort SortS{} []\n  symbol c{}() : SortS{} [constructor{}(), functional{}()]\n  axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(), \\top{SortS{}}())) []\nendmodule []\n";
    let found = verdict(text, "M");
    assert_eq!(found["verdict"], "unjudged");
    assert_eq!(found["unjudged"][0]["form"], "not");
    assert_eq!(found["unjudged"][0]["clause"], "unread-axiom");
}

#[test]
fn a_text_that_does_not_parse_is_an_error() {
    assert!(boundary::kompile_boundary("module", "M").is_err());
}
