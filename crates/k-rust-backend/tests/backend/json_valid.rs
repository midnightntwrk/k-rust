//! `JSON.isValid`, declared by a definition as kore.k declares it (`(SortString{}) : SortBool{}`,
//! `function`, `total`), is whether a String is written in valid JSON (json.md:34-35): a Bool
//! the text settles at every String (kk:t475-json-string-conversions (4), (6), and the grammar
//! kk:t805-json-valid-text-edges and kk:t838-string2json-valid-text-grammar read). So it is
//! evaluated in every evaluation mode and in a strict reading scope, taking no reading and
//! emitting no diagnostic; at a variable it stays unevaluated.

use k_rust_backend::{
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    evaluation::{EvaluationMode, with_evaluation},
    open_point::{ReadingMode, ReadingScope},
    simplify::SimplificationOptions,
    term::Term,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped};

const FIXTURE: &str = r#"[]
module MAIN
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol LblisValidJson{}(SortString{}) : SortBool{}
    [function{}(), total{}(), hook{}("JSON.isValid")]
endmodule []"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(FIXTURE).expect("JSON.isValid fixture should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("JSON.isValid fixture should internalize")
}

fn simplified(definition: &BackendDefinition, source: &str) -> (Term, Vec<BackendDiagnostic>) {
    let term = internal_term(definition, source);
    let (result, diagnostics) = diagnostic::collect(|| {
        unstopped::simplify(definition, &term, SimplificationOptions::default())
    });
    (
        result
            .expect("isValidJson simplifies without an error")
            .term,
        diagnostics,
    )
}

fn boolean(value: bool) -> String {
    format!(r#"\dv{{SortBool{{}}}}("{value}")"#)
}

/// Each pair differs only in the cause of the second's `false`: a trailing comma (t838 (5)), a
/// leading zero (t838 (6)), `NaN` (t475 (4)), a word after the value (t838 (2)). Their KORE
/// literals hold no escape.
const CASES: [(&str, &str); 4] = [
    ("[1, 2]", "[1, 2,]"),
    ("[10]", "[010]"),
    ("[true]", "[NaN]"),
    ("null", "null x"),
];

#[test]
fn json_is_valid_evaluates_in_every_mode_with_no_reading() {
    let definition = definition();
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        for (good, bad) in CASES {
            for (text, value) in [(good, true), (bad, false)] {
                let source = format!(r#"LblisValidJson{{}}(\dv{{SortString{{}}}}("{text}"))"#);
                let scope = ReadingScope::enter(ReadingMode::Strict);
                let (term, diagnostics) =
                    with_evaluation(mode, || simplified(&definition, &source));
                assert_eq!(
                    term,
                    internal_term(&definition, &boolean(value)),
                    "{mode:?} {text:?}"
                );
                assert!(diagnostics.is_empty(), "{mode:?} {text:?}: {diagnostics:?}");
                assert!(scope.readings().is_empty(), "{mode:?} {text:?}");
                assert_eq!(scope.opened(), None, "{mode:?} {text:?}");
            }
        }
    }
}

#[test]
fn json_is_valid_of_a_variable_stays_unevaluated() {
    let definition = definition();
    let source = "LblisValidJson{}(VarS:SortString{})";
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, source));
        assert_eq!(term, internal_term(&definition, source), "{mode:?}");
        assert!(diagnostics.is_empty(), "{mode:?}: {diagnostics:?}");
    }
}
