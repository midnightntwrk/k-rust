//! The facts a text's written sentences state of its symbols, read by their form at load
//! (`k_rust_kore::kore::stated_facts`): every symbol holds its own, and a sentence read as a
//! fact is classified as nothing else.

use k_rust_backend::{
    definition::{BackendDefinition, DefinitionError},
    rule::AxiomError,
};
use k_rust_kore::kore::parser::parse_definition;

/// Two constructors of one argument, `c` and `d`, and a constant `a`, with `axioms` written
/// after them, every axiom carrying no attribute.
fn text(axioms: &str) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol c{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        symbol d{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
        {axioms}
    endmodule []"#
    )
}

fn internalize(source: &str) -> Result<BackendDefinition, DefinitionError> {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
}

const APART: &str = r"axiom{} \not{SortS{}}(\and{SortS{}}(c{}(X:SortS{}), d{}(Y:SortS{}))) []";
const ONE_VALUE: &str =
    r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(c{}(X:SortS{}), V:SortS{})) []";
const ONE_WAY: &str = r"axiom{} \implies{SortS{}}(
            \and{SortS{}}(d{}(X:SortS{}), d{}(Y:SortS{})),
            d{}(\and{SortS{}}(Y:SortS{}, X:SortS{}))) []";

/// Each form, written with no sentence attribute, is read as its fact of the symbols it names,
/// and the text loads: the sentences are laws, no rule. A symbol of no argument is one way with
/// no sentence; a symbol of one argument is one way only by a sentence.
#[test]
fn each_written_fact_form_is_read_into_its_symbols() {
    let definition = internalize(&text(&[APART, ONE_VALUE, ONE_WAY].join("\n        ")))
        .expect("a text whose axioms are fact sentences should load");
    let facts = |name: &str| definition.symbols()[name].attributes.stated_facts().clone();
    assert!(facts("c").apart_from("d") && facts("d").apart_from("c"));
    assert!(!facts("c").apart_from("a"));
    assert!(facts("c").one_value() && !facts("d").one_value());
    assert!(facts("d").one_way() && !facts("c").one_way());
    assert!(facts("a").one_way());
}

/// A sentence of no form is classified as before: `\not(\and(c(X), d(X)))` separates the two
/// images only at equal arguments, a weaker sentence than apartness, so it is no fact and stays
/// an axiom the backend does not read. The contrast differs only in the shared variable: with
/// two variables it is the apart form, read, and the text loads.
#[test]
fn a_sentence_outside_the_forms_is_not_read_as_a_fact() {
    let shared = r"axiom{} \not{SortS{}}(\and{SortS{}}(c{}(X:SortS{}), d{}(X:SortS{}))) []";
    assert!(matches!(
        internalize(&text(shared)),
        Err(DefinitionError::Axiom(AxiomError::Unexpected))
    ));
    let loaded = internalize(&text(APART)).expect("the apart form is read");
    assert!(
        loaded.symbols()["c"]
            .attributes
            .stated_facts()
            .apart_from("d")
    );
}
