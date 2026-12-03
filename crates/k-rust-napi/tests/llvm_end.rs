//! The JSON behind `normalizeLlvmEnd` and `KoreDefinition.normalizeEndKoreSpelling`
//! (`src/llvm_end.rs`), compiled here on its own: the crate's library links against Node's symbols
//! and has no test harness. Finals are read back through k-rust-kore's KORE JSON reader and
//! compared as patterns.

#[path = "../src/llvm_end.rs"]
mod llvm_end;

use k_rust::kore::parser::{parse_definition, parse_pattern};
use k_rust::kore::{ast::Pattern, json as kore_json};
use serde_json::{Value, json};

#[path = "../../k-rust/tests/support/kore_root.rs"]
mod kore_root;

/// The directory of the native control c320 in the corpus the tests read
/// (`kore_root::kore_root`).
fn c320_dir() -> std::path::PathBuf {
    kore_root::kore_root().join("native/controls/c320-floatslice-values")
}

/// c320's definition, read from the corpus at run time.
static C320: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    std::fs::read_to_string(c320_dir().join("c320-floatslice-values.kore")).unwrap()
});

/// The end the LLVM backend wrote for c320 wrapped by `addKPrelude` and `wrapRewriteSides` (kink's
/// bisection, its variant v5), the pattern alone; re-recorded 2026-11-29 through llvm-direct.mts
/// after c320 gained `ge` and `le` (its last two arguments).
const C320_LLVM_END: &str = "\\or{SortGeneratedTopCell{}}(Lblc{}(\\dv{SortF{}}(\"0.15000000000000000e4\"),\\dv{SortF{}}(\"0.500000000e0f\"),\\dv{SortF{}}(\"0.12500000000000000e0\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortN{}}(\"24\"),\\dv{SortN{}}(\"11\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\")))";

fn normalized(definition: &str, end: &str) -> Value {
    normalized_at(definition, end, None)
}

/// [`normalized`] of an end at the sort `sort` (a KORE JSON v1 sort), when given.
fn normalized_at(definition: &str, end: &str, sort: Option<&str>) -> Value {
    serde_json::from_str(
        &llvm_end::normalize_llvm_end(definition, end, sort)
            .unwrap_or_else(|error| panic!("{error}")),
    )
    .unwrap()
}

/// The KORE JSON v1 document of the sort `name{}`.
fn sort_json(name: &str) -> String {
    kore_json::to_value(&parse_pattern(&format!("\\bottom{{{name}{{}}}}()")).unwrap()).unwrap()
        ["term"]["sort"]
        .to_string()
}

/// The text of the native control `name`'s definition.
fn control(name: &str) -> String {
    std::fs::read_to_string(
        kore_root::kore_root().join(format!("native/controls/{name}/{name}.kore")),
    )
    .unwrap()
}

/// The finals of the control `name`'s end.toml that a run taking the registry's decided defaults
/// ends in: its one `[[end]]` block's where that end is decided, else, where the end is open on a
/// reading, `[default_end]`'s; `None` where it gives neither. LLVM models no open point, so its
/// end is compared with that default-mode end.
fn control_finals(name: &str) -> Option<Vec<String>> {
    let end_toml: toml::Value = toml::from_str(
        &std::fs::read_to_string(
            kore_root::kore_root().join(format!("native/controls/{name}/end.toml")),
        )
        .unwrap(),
    )
    .unwrap();
    let blocks = end_toml["end"].as_array().unwrap();
    assert_eq!(blocks.len(), 1, "{name}");
    let default_end = blocks[0]
        .get("open")
        .and_then(|_| end_toml.get("default_end"))
        .and_then(|default| default.get("finals"));
    blocks[0].get("finals").or(default_end).map(|finals| {
        finals
            .as_array()
            .unwrap()
            .iter()
            .map(|text| text.as_str().unwrap().to_owned())
            .collect()
    })
}

/// LLVM's search interpreter writes `(null)` for the sort of a final, which fills no place it could
/// take a sort from: a final that is an injection gets `(null)` as its target sort. Each end here is
/// the one LLVM wrote for the control (kink's LLVM evidence run, 2026-11-29); read at the start's
/// sort, it is one final, the one the control's end.toml gives where it gives finals, and
/// otherwise (c442 and c702, whose ends are `unsupported`: the free-constructor hypothesis
/// decides them for LLVM) the start's rewrite or the start itself.
#[test]
fn an_injection_finals_null_target_sort_is_the_start_sort() {
    for (name, start_sort, end, expected) in [
        (
            "c440-param-inj-step",
            "SortT",
            "\\or{SortGeneratedTopCell{}}(inj{SortS{}, (null)}(Lblb{}()))",
            None,
        ),
        (
            "c442-param-inj-unwritten-pair",
            "SortT",
            "\\or{SortGeneratedTopCell{}}(inj{SortS{}, (null)}(Lblb{}()))",
            Some("inj{SortS{}, SortT{}}(Lblb{}())"),
        ),
        (
            "c443-param-inj-triangle",
            "SortU",
            "\\or{SortGeneratedTopCell{}}(inj{SortS{}, (null)}(Lbla{}()))",
            None,
        ),
        (
            "c701-inj-inj-apart",
            "SortT",
            "\\or{SortGeneratedTopCell{}}(inj{SortB{}, (null)}(Lblb{}()))",
            None,
        ),
        (
            "c702-inj-inj-common-lower",
            "SortT",
            "\\or{SortGeneratedTopCell{}}(inj{SortB{}, (null)}(Lblb{}()))",
            Some("inj{SortB{}, SortT{}}(Lblb{}())"),
        ),
    ] {
        let definition = control(name);
        let sort = sort_json(start_sort);
        let expected = match expected {
            Some(text) => vec![text.to_owned()],
            None => control_finals(name).unwrap_or_else(|| panic!("{name} gives no finals")),
        };
        let llvm = finals(&normalized_at(&definition, end, Some(&sort)));
        let wanted: Vec<Pattern> = expected
            .iter()
            .flat_map(|text| finals(&normalized_at(&definition, text, Some(&sort))))
            .collect();
        assert_eq!(llvm.len(), 1, "{name}");
        assert_eq!(llvm, wanted, "{name}");
    }
}

/// A final that is a `\dv` gets `(null)` as its sort: c80's end, read at the start's sort, is
/// c80's expected end, the literal kept as written (SortInt carries no hook).
#[test]
fn a_domain_value_finals_null_sort_is_the_start_sort() {
    let name = "c80-h1-unhooked-sortint";
    let definition = control(name);
    let sort = sort_json("SortInt");
    let llvm = normalized_at(
        &definition,
        "\\or{SortGeneratedTopCell{}}(\\dv{(null)}(\"+007\"))",
        Some(&sort),
    );
    let expected = control_finals(name).unwrap();
    assert_eq!(expected, ["\\dv{SortInt{}}(\"+007\")"]);
    assert_eq!(finals(&llvm), vec![pattern(&expected[0])]);
    assert_eq!(llvm["floats"], json!([]));
    // `(null)` inside a literal is the literal's text, not a sort.
    let literal = normalized_at(&definition, "\\dv{(null)}(\"(null)\")", Some(&sort));
    assert_eq!(
        finals(&literal),
        vec![pattern("\\dv{SortInt{}}(\"(null)\")")]
    );
}

/// `(null)` is read only as a final's own sort, and only given the end's sort; elsewhere the end
/// is refused naming the final and why, and a text that is no pattern stays "not a KORE pattern".
#[test]
fn a_null_sort_no_end_sort_gives_is_refused_naming_the_final() {
    let definition = control("c440-param-inj-step");
    let sort = sort_json("SortT");
    let refused = |end: &str, sort: Option<&str>| {
        llvm_end::normalize_llvm_end(&definition, end, sort).unwrap_err()
    };
    let unsorted = refused("inj{SortS{}, (null)}(Lblb{}())", None);
    assert!(
        unsorted.contains("inj{SortS{}, (null)}(Lblb{}())"),
        "{unsorted}"
    );
    assert!(unsorted.contains("no end sort was given"), "{unsorted}");
    let nested = refused(
        "inj{SortS{}, (null)}(inj{SortS{}, (null)}(Lblb{}()))",
        Some(&sort),
    );
    assert!(nested.contains("a sort other than its own"), "{nested}");
    let source = refused("inj{(null), SortT{}}(Lblb{}())", Some(&sort));
    assert!(source.contains("a sort other than its own"), "{source}");
    let broken = refused("inj{SortS{}, (nil)}(Lblb{}())", Some(&sort));
    assert!(broken.contains("the end is not a KORE pattern"), "{broken}");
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
///
/// The finals are the control's default end: c320's end is open at t397 and t400's count in
/// strict mode (T400-END, a8 2026-12-02), and its finals stand under the defaults
/// (`[default_end]`), the finals LLVM's end is compared with.
#[test]
fn c320s_llvm_end_is_its_expected_end() {
    let end_toml: toml::Value =
        toml::from_str(&std::fs::read_to_string(c320_dir().join("end.toml")).unwrap()).unwrap();
    let expected = end_toml["default_end"]["finals"].as_array().unwrap();
    assert_eq!(expected.len(), 1);
    let llvm = normalized(&C320, C320_LLVM_END);
    let control = normalized(&C320, expected[0].as_str().unwrap());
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
        &C320,
        &format!("\\or{{SortGeneratedTopCell{{}}}}({one},{two},{one})"),
    );
    let backward = normalized(
        &C320,
        &format!("\\or{{SortGeneratedTopCell{{}}}}({two},{one})"),
    );
    assert_eq!(finals(&forward).len(), 2);
    assert_eq!(forward, backward);
    let error =
        llvm_end::normalize_llvm_end(&C320, "Lblc{}(\\dv{SortF{}}(\"x\"))", None).unwrap_err();
    assert!(error.contains("no canonical Float text"), "{error}");
}

#[test]
fn kore_k_spelling_respells_finite_floats_and_keeps_a_nan_as_written() {
    let end = "Lblc{}(\\dv{SortF{}}(\"0.15000000000000000e4\"),\\dv{SortF{}}(\"NaN\"),\\dv{SortF{}}(\"-0.0\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortN{}}(\"1\"),\\dv{SortN{}}(\"1\"))";
    let result: Value = serde_json::from_str(
        &llvm_end::normalize_llvm_end_kore_spelling(&C320, end, None)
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
    let result: Value = serde_json::from_str(
        &llvm_end::normalize_llvm_end_kore_spelling(
            &C320,
            "Lblc{}(\\dv{SortF{}}(\"1.0e400\"))",
            None,
        )
        .unwrap_or_else(|error| panic!("{error}")),
    )
    .expect("JSON");
    assert_eq!(
        result["floats"],
        json!([
            {
                "sort": "SortF",
                "written": "1.0e400",
                "canonical": format!("1{}.0p53x11", "0".repeat(400)),
            },
        ])
    );
    let error = llvm_end::normalize_llvm_end_kore_spelling(
        &C320,
        "Lblc{}(\\dv{SortF{}}(\"1.0x\"))",
        None,
    )
    .unwrap_err();
    assert!(error.contains("no kore.k spelling"), "{error}");
}

/// A definition with a Float sort `F`, a sort `T` that is no Float, and a constructor over both.
const SPELLING: &str = "[]\nmodule M\n  sort S{} []\n  sort T{} []\n  \
                        hooked-sort F{} [hook{}(\"FLOAT.Float\")]\n  \
                        symbol c{}(F{}, T{}) : S{} []\nendmodule []\n";

/// `normalize_end_kore_spelling` of the finals `finals` (KORE texts) at `S{}`, each passed as KORE
/// JSON v1 as the binding receives them, of a ground start (the finals here are ground).
fn spelled(finals: &[&str]) -> Result<Value, String> {
    let definition = parse_definition(SPELLING).unwrap();
    let sort =
        kore_json::to_value(&parse_pattern("\\bottom{S{}}()").unwrap()).unwrap()["term"]["sort"]
            .to_string();
    let documents: Vec<String> = finals
        .iter()
        .map(|text| kore_json::to_string(&parse_pattern(text).unwrap()).unwrap())
        .collect();
    let start = kore_json::to_string(&parse_pattern("\\bottom{S{}}()").unwrap()).unwrap();
    llvm_end::normalize_end_kore_spelling(&definition, &sort, &documents, &start)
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

/// An above-range Float is written as its own rational's exact decimal and `pNxM`, and reported
/// as respelled; two literals of one rational and format are one final.
#[test]
fn end_kore_spelling_writes_an_above_range_float_as_its_rational() {
    let result = spelled(&[
        "c{}(\\dv{F{}}(\"1.0e39f\"),\\dv{T{}}(\"x\"))",
        "c{}(\\dv{F{}}(\"10.0e38f\"),\\dv{T{}}(\"x\"))",
    ])
    .unwrap_or_else(|error| panic!("{error}"));
    let text = "1000000000000000000000000000000000000000.0p24x8";
    assert_eq!(
        finals(&result),
        vec![pattern(&format!(
            "c{{}}(\\dv{{F{{}}}}(\"{text}\"),\\dv{{T{{}}}}(\"x\"))"
        ))]
    );
    assert_eq!(
        result["floats"],
        json!([
            { "sort": "F", "written": "1.0e39f", "canonical": text },
            { "sort": "F", "written": "10.0e38f", "canonical": text },
        ])
    );
}
