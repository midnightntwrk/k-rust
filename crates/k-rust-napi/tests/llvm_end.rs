//! The JSON behind `normalizeLlvmEnd` and `KoreDefinition.normalizeEndKoreSpelling`
//! (`src/llvm_end.rs`), compiled here on its own: the crate's library links against Node's symbols
//! and has no test harness. Finals are read back through k-rust-kore's KORE JSON reader and
//! compared as patterns.

#[path = "../src/llvm_end.rs"]
mod llvm_end;

use k_rust::kore::parser::{parse_definition, parse_pattern};
use k_rust::kore::{ast::Pattern, json as kore_json};
use serde_json::{Value, json};

const C320_DIR: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../krs/semantics/kore/native/controls/c320-floatslice-values"
);

const C320: &str = include_str!(
    "../../../krs/semantics/kore/native/controls/c320-floatslice-values/c320-floatslice-values.kore"
);

/// The end the LLVM backend wrote for c320 wrapped by `addKPrelude` and `wrapRewriteSides` (kink's
/// bisection, its variant v5), the pattern alone.
const C320_LLVM_END: &str = "\\or{SortGeneratedTopCell{}}(Lblc{}(\\dv{SortF{}}(\"0.15000000000000000e4\"),\\dv{SortF{}}(\"0.500000000e0f\"),\\dv{SortF{}}(\"0.12500000000000000e0\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortN{}}(\"24\"),\\dv{SortN{}}(\"11\")))";

fn normalized(definition: &str, end: &str) -> Value {
    serde_json::from_str(
        &llvm_end::normalize_llvm_end(definition, end).unwrap_or_else(|error| panic!("{error}")),
    )
    .unwrap()
}

fn finals(result: &Value) -> Vec<Pattern> {
    result["finals"]
        .as_array()
        .unwrap()
        .iter()
        .map(|document| kore_json::from_str(document.as_str().unwrap()).unwrap())
        .collect()
}

/// LLVM's end of c320 and the control's own expected end are one set of finals by meaning: the
/// Float spellings differ and are one value each.
#[test]
fn c320s_llvm_end_is_its_expected_end() {
    let end_toml: toml::Value =
        toml::from_str(&std::fs::read_to_string(format!("{C320_DIR}/end.toml")).unwrap()).unwrap();
    let blocks = end_toml["end"].as_array().unwrap();
    assert_eq!(blocks.len(), 1);
    let expected = blocks[0]["finals"].as_array().unwrap();
    assert_eq!(expected.len(), 1);
    let llvm = normalized(C320, C320_LLVM_END);
    let control = normalized(C320, expected[0].as_str().unwrap());
    assert_eq!(finals(&llvm).len(), 1);
    assert_eq!(finals(&llvm), finals(&control));
    assert_eq!(
        llvm["floats"],
        json!([
            { "sort": "SortF", "written": "0.15000000000000000e4",
              "canonical": "1.5000000000000000e+03p53x11" },
            { "sort": "SortF", "written": "0.500000000e0f", "canonical": "5.00000000e-01p24x8" },
            { "sort": "SortF", "written": "0.12500000000000000e0",
              "canonical": "1.2500000000000000e-01p53x11" },
        ])
    );
}

#[test]
fn duplicates_and_order_do_not_count_and_a_refusal_names_why() {
    let one = "Lblc{}(\\dv{SortF{}}(\"1.0\"),\\dv{SortF{}}(\"1.0\"),\\dv{SortF{}}(\"1.0\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortN{}}(\"1\"),\\dv{SortN{}}(\"1\"))";
    let two = "Lblgo{}()";
    let forward = normalized(
        C320,
        &format!("\\or{{SortGeneratedTopCell{{}}}}({one},{two},{one})"),
    );
    let backward = normalized(
        C320,
        &format!("\\or{{SortGeneratedTopCell{{}}}}({two},{one})"),
    );
    assert_eq!(finals(&forward).len(), 2);
    assert_eq!(forward, backward);
    let error = llvm_end::normalize_llvm_end(C320, "Lblc{}(\\dv{SortF{}}(\"x\"))").unwrap_err();
    assert!(error.contains("no canonical Float text"), "{error}");
}

#[test]
fn kore_k_spelling_respells_finite_floats_and_keeps_a_nan_as_written() {
    let end = "Lblc{}(\\dv{SortF{}}(\"0.15000000000000000e4\"),\\dv{SortF{}}(\"NaN\"),\\dv{SortF{}}(\"-0.0\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortN{}}(\"1\"),\\dv{SortN{}}(\"1\"))";
    let result: Value = serde_json::from_str(
        &llvm_end::normalize_llvm_end_kore_spelling(C320, end)
            .unwrap_or_else(|error| panic!("{error}")),
    )
    .expect("JSON");
    assert_eq!(
        result["floats"],
        json!([
            { "sort": "SortF", "written": "0.15000000000000000e4", "canonical": "1500.0p53x11" },
            { "sort": "SortF", "written": "-0.0", "canonical": "-0.0p53x11" },
        ])
    );
    assert_eq!(finals(&result).len(), 1);
    let error =
        llvm_end::normalize_llvm_end_kore_spelling(C320, "Lblc{}(\\dv{SortF{}}(\"1.0e400\"))")
            .unwrap_err();
    assert!(error.contains("no kore.k spelling"), "{error}");
}

/// A definition with a Float sort `F`, a sort `T` that is no Float, and a constructor over both.
const SPELLING: &str = "[]\nmodule M\n  sort S{} []\n  sort T{} []\n  \
                        hooked-sort F{} [hook{}(\"FLOAT.Float\")]\n  \
                        symbol c{}(F{}, T{}) : S{} []\nendmodule []\n";

/// `normalize_end_kore_spelling` of the finals `finals` (KORE texts) at `S{}`, each passed as KORE
/// JSON v1 as the binding receives them.
fn spelled(finals: &[&str]) -> Result<Value, String> {
    let definition = parse_definition(SPELLING).unwrap();
    let sort =
        kore_json::to_value(&parse_pattern("\\bottom{S{}}()").unwrap()).unwrap()["term"]["sort"]
            .to_string();
    let documents: Vec<String> = finals
        .iter()
        .map(|text| kore_json::to_string(&parse_pattern(text).unwrap()).unwrap())
        .collect();
    llvm_end::normalize_end_kore_spelling(&definition, &sort, &documents)
        .map(|result| serde_json::from_str(&result).unwrap())
}

fn pattern(text: &str) -> Pattern {
    parse_pattern(text).unwrap()
}

/// Only a `\dv` at the Float sort is respelled, and reported as `normalizeLlvmEndKoreSpelling`
/// reports it; the same text at another sort and a NaN stay as written.
#[test]
fn end_kore_spelling_respells_float_dvs_alone() {
    let written = "c{}(\\dv{F{}}(\"1.5000000000000000e+03p53x11\"),\
                   \\dv{T{}}(\"1.5000000000000000e+03p53x11\"))";
    let result = spelled(&[written]).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        finals(&result),
        vec![pattern(
            "c{}(\\dv{F{}}(\"1500.0p53x11\"),\\dv{T{}}(\"1.5000000000000000e+03p53x11\"))"
        )]
    );
    assert_eq!(
        result["floats"],
        json!([
            { "sort": "F", "written": "1.5000000000000000e+03p53x11", "canonical": "1500.0p53x11" },
        ])
    );
    let nan = "c{}(\\dv{F{}}(\"NaN\"),\\dv{T{}}(\"x\"))";
    let result = spelled(&[nan]).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(finals(&result), vec![pattern(nan)]);
    assert_eq!(result["floats"], json!([]));
}

/// Two finals that write one Float value two ways are one final once respelled.
#[test]
fn end_kore_spelling_merges_finals_equal_after_respelling() {
    let result = spelled(&[
        "c{}(\\dv{F{}}(\"1.5000000000000000e+03p53x11\"),\\dv{T{}}(\"x\"))",
        "c{}(\\dv{F{}}(\"0.15e4\"),\\dv{T{}}(\"x\"))",
    ])
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        finals(&result),
        vec![pattern("c{}(\\dv{F{}}(\"1500.0p53x11\"),\\dv{T{}}(\"x\"))")]
    );
    assert_eq!(
        result["floats"],
        json!([
            { "sort": "F", "written": "1.5000000000000000e+03p53x11", "canonical": "1500.0p53x11" },
            { "sort": "F", "written": "0.15e4", "canonical": "1500.0p53x11" },
        ])
    );
}

/// An above-range Float throws, naming the literal.
#[test]
fn end_kore_spelling_refuses_an_above_range_float() {
    let error = spelled(&["c{}(\\dv{F{}}(\"1.0e400\"),\\dv{T{}}(\"x\"))"]).unwrap_err();
    assert!(error.contains("1.0e400"), "{error}");
    assert!(error.contains("no kore.k spelling"), "{error}");
    assert!(!error.contains("LLVM"), "{error}");
}
