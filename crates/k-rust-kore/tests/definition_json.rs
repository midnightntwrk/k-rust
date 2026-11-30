//! KORE definition JSON is lossless: text → JSON → definition gives the AST the text parses to,
//! and so the text `Printer` prints from it.

use k_rust_kore::kore::definition_json::{definition_from_str, definition_to_string};
use k_rust_kore::kore::json::Error;
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::printer::Printer;

/// Every sentence kind, hooked and plain declarations, sort parameters, an alias, a claim, set
/// and element variables, every connective, a domain value and string with escapes, an
/// associative application, and attributes on the definition, a module and sentences. The text is
/// valid KORE, so U+00E9 is written as its escape: a raw one is a spelling of the text, which
/// definition JSON does not keep (`a_raw_character_is_a_spelling_json_does_not_keep`).
const EVERY_SHAPE: &str = r#"
[topAttribute{}("definition \"quoted\" \xe9")]
module FIRST
  sort SortNat{} [hasDomainValues{}()]
  hooked-sort SortMap{} [hook{}("MAP.Map")]
  sort SortList{S} []
  symbol zero{}() : SortNat{} [constructor{}(), functional{}()]
  hooked-symbol plus{}(SortNat{}, SortNat{}) : SortNat{} [hook{}("INT.add"), function{}()]
  symbol cons{S}(S, SortList{S}) : SortList{S} []
  alias weakExistsFinally{A}(A) : A where weakExistsFinally{A}(@X:A) := @X:A []
  axiom{R} \equals{SortNat{}, R}(plus{}(X:SortNat{}, zero{}()), X:SortNat{}) [label{}("plus-zero"), simplification{}("")]
  axiom{R} \implies{R}(\and{R}(\top{R}(), \not{R}(\bottom{R}())), \or{R}(\ceil{SortNat{}, R}(X:SortNat{}), \floor{SortNat{}, R}(X:SortNat{})))
    []
  axiom{R} \iff{R}(\in{SortNat{}, R}(X:SortNat{}, \dv{SortNat{}}("1")), \next{R}(\mu{}(@S:R, @S:R))) []
  axiom{} \exists{SortNat{}}(Y:SortNat{}, \forall{SortNat{}}(Z:SortNat{}, \rewrites{SortNat{}}(Y:SortNat{}, Z:SortNat{}))) []
  axiom{} \nu{}(@T:SortNat{}, \left-assoc{}(plus{}(zero{}(), zero{}(), zero{}()))) []
  axiom{} \right-assoc{}(plus{}(zero{}(), zero{}())) [string{}("tab\tnewline\n")]
endmodule [moduleAttribute{}()]
module SECOND
  import FIRST [private{}()]
  claim{} \implies{SortNat{}}(zero{}(), weakExistsFinally{SortNat{}}(zero{}())) [label{}("a-claim")]
endmodule []
"#;

fn round_trip(text: &str) {
    let parsed = parse_definition(text).unwrap();
    for pretty in [false, true] {
        let json = definition_to_string(&parsed, pretty);
        let read = definition_from_str(&json).unwrap();
        assert_eq!(
            read, parsed,
            "the AST read back from the JSON (pretty: {pretty})"
        );
        assert_eq!(
            Printer::pretty(100).print_definition(&read),
            Printer::pretty(100).print_definition(&parsed),
        );
    }
}

#[test]
fn every_sentence_and_pattern_shape_round_trips() {
    round_trip(EVERY_SHAPE);
}

/// Definition JSON holds a literal's code points, not its spelling: a text with a raw U+00E9 and
/// one with `\xe9` give one AST and one JSON document, which prints as the valid text. The raw
/// character is a fact of the KORE text, which the text's own printing keeps.
#[test]
fn a_raw_character_is_a_spelling_json_does_not_keep() {
    let text = |literal: &str| {
        format!("[note{{}}(\"a{literal}b\")]\nmodule M\nendmodule []\n")
    };
    let raw = parse_definition(&text("\u{e9}")).unwrap();
    let escaped = parse_definition(&text(r"\xe9")).unwrap();
    assert_eq!(raw, escaped);
    let json = definition_to_string(&raw, false);
    assert_eq!(json, definition_to_string(&escaped, false));
    let printed = |definition| Printer::pretty(100).print_definition(definition);
    let read = definition_from_str(&json).unwrap();
    assert_eq!(printed(&read), printed(&escaped));
    assert_ne!(printed(&raw), printed(&escaped));
}

#[test]
fn a_kompiled_definition_round_trips() {
    round_trip(include_str!(
        "../../k-rust-backend/tests/fixtures/fun-prelude-hooked-equations.kore"
    ));
}

#[test]
fn a_document_of_another_format_version_or_shape_is_refused() {
    let json = definition_to_string(&parse_definition(EVERY_SHAPE).unwrap(), false);
    let refused = |document: &str| definition_from_str(document).unwrap_err();
    assert!(matches!(
        refused(&json.replacen("KORE-DEFINITION", "KORE", 1)),
        Error::UnsupportedFormat(format) if format == "KORE"
    ));
    assert!(matches!(
        refused(&json.replacen(r#""version":1"#, r#""version":2"#, 1)),
        Error::UnsupportedVersion(2)
    ));
    assert!(matches!(
        refused(&json.replacen(r#""tag":"Import""#, r#""tag":"Include""#, 1)),
        Error::Shape(message) if message.contains("Include")
    ));
    assert!(matches!(
        refused(&json.replacen(r#""tag":"Import","#, r#""tag":"Import","extra":0,"#, 1)),
        Error::Shape(message) if message.contains("extra")
    ));
}
