//! The load refuses a KORE text that names no theory, whichever module holds the violation
//! (`k_rust_kore::kore::validity`), and refuses a valid text's hooked plain symbol as unsupported.

use k_rust_backend::definition::{BackendDefinition, DefinitionError};
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::validity::Condition;

fn load(text: &str, module: &str) -> Result<BackendDefinition, DefinitionError> {
    BackendDefinition::internalize(&parse_definition(text).unwrap(), module)
}

/// kk:t412-ill-sorted-application's own text: its symbols are plain, which the backend loads, so
/// the load's own sort check reads the selected module and refuses the ill-sorted application,
/// naming the condition and its entry. The text-wide check gives the same condition at the same
/// sentence.
#[test]
fn t412s_text_is_refused_as_invalid_naming_its_entry() {
    let text = include_str!(
        "../../../../krs/semantics/kore/texts/t412-ill-sorted-application/t412-ill-sorted-application.kore"
    );
    let loaded = load(text, "T412-ILL-SORTED-APPLICATION");
    let Err(DefinitionError::Verification(error)) = loaded else {
        panic!(
            "t412's text is refused by the load's sort check: {:?}",
            loaded.err()
        );
    };
    assert_eq!(error.condition, Some(Condition::ArgumentSort));
    let message = error.to_string();
    assert!(
        message.contains("kk:t412-ill-sorted-application")
            && message.contains("Expecting sort SortA{} but got SortC{}"),
        "{message}"
    );
    let violation = k_rust_kore::kore::validity::first_violation(&parse_definition(text).unwrap())
        .expect("the text breaks a condition of validity");
    assert_eq!(violation.condition, Condition::ArgumentSort);
    let invalid = DefinitionError::Invalid(Box::new(violation)).to_string();
    assert!(
        invalid.contains("module 'T412-ILL-SORTED-APPLICATION', sentence 6"),
        "{invalid}"
    );
}

/// The selected module C and the module it imports are valid; B, which no one imports,
/// declares a symbol over a sort it does not import. The text names no theory, and the load
/// refuses it.
#[test]
fn an_invalid_module_outside_the_selected_ones_refuses_the_text() {
    let text = r#"[]
module A
  sort SortA{} []
  symbol a{}() : SortA{} [constructor{}()]
endmodule []
module B
  sort SortB{} []
  symbol b{}(SortA{}) : SortB{} [constructor{}()]
endmodule []
module C
  import A []
  sort SortC{} []
  symbol c{}(SortA{}) : SortC{} [constructor{}()]
endmodule []
"#;
    let result = load(text, "C");
    let Err(DefinitionError::Invalid(violation)) = result else {
        panic!("the text is refused: {:?}", result.err());
    };
    // B's declaration of `b` names SortA, which B does not import: definition 2b.
    assert_eq!(violation.condition, Condition::DeclarationSortNotInScope);
    assert_eq!(violation.condition.entry(), "kk:t416-undeclared-in-scope");
    assert_eq!(violation.module, "B");
}

/// A symbol with neither `constructor` nor `function` in a valid text is valid KORE the backend
/// loads, as a plain symbol. The contrast differs only in a hook: a plain symbol carrying a hook
/// is refused as unsupported, naming the symbol and the ticket.
#[test]
fn a_plain_symbol_of_a_valid_text_loads_and_a_hooked_one_is_unsupported() {
    let text = "[] module M sort SortA{} [] symbol plain{}() : SortA{} [] endmodule []";
    let loaded = load(text, "M").expect("the plain symbol loads");
    assert!(loaded.symbols()["plain"].attributes.is_plain());
    let hooked = r#"[] module M sort SortA{} [] hooked-symbol plain{}() : SortA{} [hook{}("INT.abs")] endmodule []"#;
    let Err(error @ DefinitionError::HookedSymbolWithoutFunctionRole(_)) = load(hooked, "M") else {
        panic!("the hooked plain symbol is refused");
    };
    let message = error.to_string();
    assert!(
        message.starts_with("unsupported: symbol 'plain'")
            && message.contains("hooked-symbol-without-function-role"),
        "{message}"
    );
}
