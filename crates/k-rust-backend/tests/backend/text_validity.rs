//! The load refuses a KORE text that names no theory, whichever module holds the violation
//! (`k_rust_kore::kore::validity`), and refuses a valid text's hooked plain symbol as unsupported.

use k_rust_backend::definition::{BackendDefinition, DefinitionError};
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::validity::Condition;

fn load(text: &str, module: &str) -> Result<BackendDefinition, DefinitionError> {
    BackendDefinition::internalize(&parse_definition(text).unwrap(), module)
}

/// kk:t412-ill-sorted-application's own text: its symbols are plain, which the backend loads, so
/// the load's own sort check reads the selected module and fails on the ill-sorted application.
/// On that error the load consults validity first, so the refusal is the text-wide check's
/// violation, the condition and its entry at the sentence, not the sort check's message.
#[test]
fn t412s_text_is_refused_as_invalid_naming_its_entry() {
    let text = include_str!(
        "../../../../krs/semantics/kore/texts/t412-ill-sorted-application/t412-ill-sorted-application.kore"
    );
    let loaded = load(text, "T412-ILL-SORTED-APPLICATION");
    let Err(DefinitionError::Invalid(violation)) = loaded else {
        panic!("t412's text is refused as invalid: {:?}", loaded.err());
    };
    assert_eq!(
        Some(&*violation),
        k_rust_kore::kore::validity::first_violation(&parse_definition(text).unwrap()).as_ref()
    );
    assert_eq!(violation.condition, Condition::ArgumentSort);
    let invalid = DefinitionError::Invalid(violation).to_string();
    assert!(
        invalid.contains("kk:t412-ill-sorted-application")
            && invalid.contains("module 'T412-ILL-SORTED-APPLICATION', sentence 6"),
        "{invalid}"
    );
}

/// A valid text whose load fails keeps the load's own error: validity consulted on the error
/// finds no violation. Here the load reads an `\or` axiom without `constructor{}()` and of no
/// no-junk shape (a `\top` operand, `rule::no_junk_shaped`) as no axiom it supports: a theory
/// sentence it neither runs nor reads as a constraint, refused as unsupported at its sentence,
/// never as an invalid axiom.
///
/// (Moved by NOJUNKFORM: the text wrote `\or(a, \bottom)`, which states no junk whatever its
/// attributes, so the load now sets it aside for the whole text to read or refuse.)
#[test]
fn a_valid_text_whose_load_fails_keeps_the_loads_error() {
    let text = r"[] module M
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}()]
  axiom{} \or{SortS{}}(a{}(), \top{SortS{}}()) []
endmodule []";
    assert_eq!(
        k_rust_kore::kore::validity::first_violation(&parse_definition(text).unwrap()),
        None
    );
    let loaded = load(text, "M");
    let Err(DefinitionError::Axiom(k_rust_backend::rule::AxiomError::TheorySentence(unread))) =
        &loaded
    else {
        panic!("{:?}", loaded.err());
    };
    assert_eq!(unread.form, "an \\or");
    assert_eq!(unread.sentence, Some(("M".into(), 2)));
    let message = loaded.err().unwrap().to_string();
    assert!(
        message.starts_with("unsupported: the axiom at sentence 2 of module M, an \\or, ")
            && message.contains("krust-theory-sentence-unread")
            && !message.contains("Invalid"),
        "{message}"
    );
}

/// Sentence shapes that no arm of the load reads, each valid KORE beside a text that loads
/// without it: from the native controls c4931, c4982 and c4983, `\exists Y. z \in Q(..)`, a bare
/// `\equals` of two applications and an `\equals` of a constant and an application; an `\or`
/// with no attributes and of no no-junk shape (a `\top` operand, written for this test); and a
/// `\not` of no fact form (`f(X)` against `X`; c4986's `\not(\and(q(X0), g()))` is the apart
/// form, read as a fact). Each is a sentence of the theory the load neither runs nor reads as a
/// constraint, so it is refused as unsupported at its sentence, never as an invalid axiom. The
/// contrasts: c4986's attribute-less `\or(g(), \bottom)` has the no-junk shape
/// (`rule::no_junk_shaped`), so the load sets it aside for the whole text to read or refuse and
/// the text loads; a `simplification` attribute whose priority is no numeral, a malformed
/// attribute, stays an invalid axiom.
///
/// (Moved by NOJUNKFORM: `\or(g(), \bottom)` was the unread `\or`. An axiom holds where its
/// pattern denotes the whole carrier and `\bottom` is the unit of `\or`, so it states that every
/// element of the sort is `g()` whatever its attributes, and the load now sets it aside as it
/// does every no-junk sentence.)
#[test]
fn an_unread_theory_sentence_is_unsupported_and_a_malformed_axiom_invalid() {
    let text = |sentence: &str| {
        format!(
            r"[] module M
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol f{{}}(SortS{{}}) : SortS{{}} [functional{{}}()]
  symbol g{{}}() : SortS{{}} []
  {sentence}
endmodule []"
        )
    };
    load(&text(""), "M").expect("the text without the sentence loads");
    load(
        &text(r"axiom{} \or{SortS{}}(g{}(), \bottom{SortS{}}()) []"),
        "M",
    )
    .expect("a no-junk-shaped axiom is set aside, whatever its attributes");
    for (sentence, form) in [
        (
            r"axiom{R} \exists{R}(Y:SortS{}, \in{SortS{}, R}(a{}(), f{}(Y:SortS{}))) []",
            "an \\exists",
        ),
        (
            r"axiom{R} \equals{SortS{}, R}(f{}(a{}()), b{}()) []",
            "an \\equals",
        ),
        (
            r"axiom{R} \equals{SortS{}, R}(g{}(), f{}(a{}())) []",
            "an \\equals",
        ),
        (
            r"axiom{} \or{SortS{}}(g{}(), \top{SortS{}}()) []",
            "an \\or",
        ),
        (
            r"axiom{} \not{SortS{}}(\and{SortS{}}(f{}(X:SortS{}), X:SortS{})) []",
            "a \\not",
        ),
    ] {
        let text = text(sentence);
        assert_eq!(
            k_rust_kore::kore::validity::first_violation(&parse_definition(&text).unwrap()),
            None,
            "{sentence}"
        );
        let Err(error) = load(&text, "M") else {
            panic!("{sentence} loads");
        };
        let DefinitionError::Axiom(axiom) = &error else {
            panic!("{sentence}: {error:?}");
        };
        assert!(axiom.is_unsupported(), "{sentence}: {error}");
        let message = error.to_string();
        assert!(
            message.starts_with(&format!(
                "unsupported: the axiom at sentence 5 of module M, {form}, "
            )) && message.ends_with("the text is valid KORE"),
            "{sentence}: {message}"
        );
    }
    let malformed = text(
        r#"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(f{}(X:SortS{}), \and{SortS{}}(X:SortS{}, \top{SortS{}}()))) [simplification{}("x")]"#,
    );
    let Err(error) = load(&malformed, "M") else {
        panic!("a malformed priority loads");
    };
    let DefinitionError::Axiom(axiom) = &error else {
        panic!("{error:?}");
    };
    assert!(!axiom.is_unsupported(), "{error}");
    assert!(error.to_string().starts_with("Invalid axiom: "), "{error}");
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
