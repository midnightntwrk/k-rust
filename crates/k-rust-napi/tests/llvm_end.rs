//! The JSON behind `normalizeLlvmEnd` (`src/llvm_end.rs`), compiled here on its own: the crate's
//! library links against Node's symbols and has no test harness. Finals are read back through
//! k-rust-kore's KORE JSON reader and compared as patterns.

#[path = "../src/llvm_end.rs"]
mod llvm_end;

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
