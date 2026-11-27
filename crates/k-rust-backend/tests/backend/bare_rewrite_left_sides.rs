//! A rewrite axiom whose left side is a bare term `L` is the axiom whose left side is
//! `\and{S}(L, \top{S}())`: the two denote one pattern (`rule::classify_axiom`). The load gives
//! the two spellings one theory, a run reaches the same finals under both, and a bare left side
//! that is no term is still refused.

use k_rust_backend::{
    definition::{BackendDefinition, DefinitionError},
    rewrite::{ExecutionOptions, ExecutionResult, HaltReason, Pattern, execute},
    rule::{AxiomError, RulePatternError},
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

fn load(rewrites: &str) -> Result<BackendDefinition, DefinitionError> {
    let source = format!(
        r#"[]
module M
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  {rewrites}
endmodule []"#
    );
    BackendDefinition::internalize(&parse_definition(&source).expect("the text parses"), "M")
}

fn run(definition: &BackendDefinition, start: &str) -> ExecutionResult {
    execute(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: Vec::new(),
        },
        ExecutionOptions::default(),
    )
}

/// The finals of a run that ends with every leaf stuck, each as its term.
fn finals(result: &ExecutionResult) -> Vec<String> {
    result
        .leaves
        .iter()
        .map(|leaf| {
            assert_eq!(leaf.halt_reason, HaltReason::Stuck, "{result:?}");
            assert!(leaf.pattern.constraints.is_empty(), "{result:?}");
            format!("{:?}", leaf.pattern.term)
        })
        .collect()
}

/// Two rules, `g(X) => X` and `a => b`, written once with bare left sides and once with each
/// left side conjoined with `\top`: the internalized rewrite theories are equal, and so are the
/// runs from `g(g(a))`, which take three steps to `b`.
#[test]
fn bare_and_top_conjoined_left_sides_give_one_theory() {
    let bare = load(
        r#"axiom{} \rewrites{SortS{}} (Lblg{}(X:SortS{}), X:SortS{}) [label{}("unwrap")]
  axiom{} \rewrites{SortS{}} (Lbla{}(), Lblb{}()) [label{}("step")]"#,
    )
    .expect("the bare left sides load");
    let wrapped = load(
        r#"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblg{}(X:SortS{}), \top{SortS{}} ()), X:SortS{}) [label{}("unwrap")]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}} ()), Lblb{}()) [label{}("step")]"#,
    )
    .expect("the conjoined left sides load");

    assert_eq!(bare.classified_axioms(), wrapped.classified_axioms());
    assert_eq!(bare.rewrite_theory(), wrapped.rewrite_theory());

    let start = "Lblg{}(Lblg{}(Lbla{}()))";
    let from_bare = run(&bare, start);
    let from_wrapped = run(&wrapped, start);
    assert_eq!(from_bare, from_wrapped);
    assert_eq!(
        finals(&from_bare),
        vec![format!("{:?}", internal_term(&bare, "Lblb{}()"))]
    );
    let [leaf] = from_bare.leaves.as_slice() else {
        panic!("one final: {from_bare:?}");
    };
    assert_eq!(leaf.depth, 3);
}

/// The text of the native control `c4-t424-alone` (krs/semantics/kore/native/controls), with
/// one change: its symbols carry `constructor{}()` and `functional{}()`, and its sentences that
/// state what those attributes state (each constant denotes one element; the two share none)
/// carry `functional{}()` and `constructor{}()`, since the backend does not read a plain symbol
/// (ticket backend-plain-symbol). Its rewrite axiom is written as the control writes it, with a
/// bare left side. The run from `a` ends at the control's stated end, `{b}` (end.toml).
#[test]
fn a_native_control_with_a_bare_left_side_runs_to_its_finals() {
    let source = r#"[]
module C4-T424-ALONE
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  // each constant denotes exactly one element
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbla{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) [functional{}()]
  // no two constants denote one element
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblb{}())) [constructor{}()]
  // r: a => b with owise{}() (200) and priority{}("40"), two numbers, alone at SortS{}
  axiom{} \rewrites{SortS{}} (Lbla{}(), Lblb{}()) [owise{}(), priority{}("40")]
endmodule []
"#;
    let definition = BackendDefinition::internalize(
        &parse_definition(source).expect("the text parses"),
        "C4-T424-ALONE",
    )
    .expect("the text loads");
    let result = run(&definition, "Lbla{}()");
    assert_eq!(
        finals(&result),
        vec![format!("{:?}", internal_term(&definition, "Lblb{}()"))]
    );
}

/// A bare left side that is no term is refused at load with today's error, naming the left
/// side's shape; the same text with a bare term left side loads, so the shape is the cause.
#[test]
fn a_bare_left_side_that_is_no_term_is_refused() {
    let Err(error) = load(r#"axiom{} \rewrites{SortS{}} (\top{SortS{}} (), Lblb{}()) []"#) else {
        panic!("a bare \\top left side is refused");
    };
    assert_eq!(error, DefinitionError::Axiom(AxiomError::MalformedRewrite));
    assert!(
        error
            .to_string()
            .contains(r"the left-hand side of the rewrite is not an \and pattern"),
        "{error}"
    );
    load(r#"axiom{} \rewrites{SortS{}} (Lbla{}(), Lblb{}()) []"#)
        .expect("the same text with a bare term left side loads");
}

/// A left side conjoining a negated configuration to its term is refused, naming the axiom's
/// sentence (index 5 of `M`) once: as all the axiom has when nothing calls it, and after its
/// label when it has one. Without the `\not` conjunct the same axiom loads, so the negation is
/// the cause.
#[test]
fn a_negated_configuration_names_its_sentence_once() {
    let rewrite = |left: &str, attributes: &str| {
        format!(r"axiom{{}} \rewrites{{SortS{{}}}} ({left}, X:SortS{{}}) [{attributes}]")
    };
    let negated = r"\and{SortS{}} (\not{SortS{}} (Lbla{}()), Lblg{}(X:SortS{}))";
    for (attributes, name, axiom) in [
        ("", None, "at sentence index 5 (zero-based) of module M"),
        (
            r#"label{}("rw")"#,
            Some("rw"),
            "rw at sentence index 5 (zero-based) of module M",
        ),
    ] {
        let Err(error) = load(&rewrite(negated, attributes)) else {
            panic!("the negated configuration is refused ({attributes})");
        };
        assert!(
            matches!(
                &error,
                DefinitionError::RulePattern(RulePatternError::NegatedConfiguration {
                    axiom: refused,
                    sentence,
                }) if refused.as_deref() == name && (&*sentence.0, sentence.1) == ("M", 5)
            ),
            "{error:?}"
        );
        let text = error.to_string();
        assert!(
            text.contains(&format!(
                "the left-hand side of the rewrite {axiom} negates (\\not)"
            )),
            "{text}"
        );
        assert_eq!(text.matches("sentence index").count(), 1, "{text}");
        assert_eq!(text.matches("module M").count(), 1, "{text}");

        load(&rewrite(
            r"\and{SortS{}} (Lblg{}(X:SortS{}), \top{SortS{}} ())",
            attributes,
        ))
        .expect("the same axiom without the negation loads");
    }
}
