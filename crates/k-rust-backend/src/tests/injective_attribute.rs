//! kk:t493-injective-attribute-alone's default `injectivity-unless-equated` (ruling a8,
//! 2026-11-29): `injective{}()` at a symbol of the row's scope states the symbol's no confusion
//! with itself unless an equation of the theory has the symbol's application as its left side
//! (`SymbolAttributes::one_way_rests_on_injective_attribute`); the unifier decomposes and
//! refutes by it where one side is defined, and asks the reading there.

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::definition::BackendDefinition;
use crate::open_point::{INJECTIVITY_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope};
use crate::substitution::Substitution;
use crate::term::Term;
use crate::unification::{UnificationResult, unify_term_pairs};

/// `k : Nat -> S` declared with `attributes`, a written one-value sentence of it (form F1, so
/// its applications are defined), and `sentences`. `p : Nat, Nat -> S` is injective with no
/// sentence, `g : Nat -> S` a total function and `c : S` a constructor.
fn definition(attributes: &str, sentences: &str) -> BackendDefinition {
    let text = format!(
        r#"[]
module MAIN
  sort SortNat{{}} []
  sort SortS{{}} []
  symbol z{{}}() : SortNat{{}} [constructor{{}}()]
  symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}()]
  symbol c{{}}() : SortS{{}} [constructor{{}}()]
  symbol k{{}}(SortNat{{}}) : SortS{{}} [{attributes}]
  symbol p{{}}(SortNat{{}}, SortNat{{}}) : SortS{{}} [injective{{}}()]
  symbol g{{}}(SortNat{{}}) : SortS{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, k{{}}(K0:SortNat{{}}))) []
{sentences}endmodule []"#
    );
    let parsed = parse_definition(&text).unwrap_or_else(|error| panic!("{error}\n{text}"));
    BackendDefinition::internalize(&parsed, "MAIN")
        .unwrap_or_else(|error| panic!("{error}\n{text}"))
}

/// The simplification `left = right`, which counts as an equation headed by `left`'s symbol.
fn simplification(left: &str, right: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortS{{}}, R}}({left}, \\and{{SortS{{}}}}({right}, \\top{{SortS{{}}}}()))) [simplification{{}}()]\n"
    )
}

fn one_way(definition: &BackendDefinition, symbol: &str) -> bool {
    definition.symbols()[symbol]
        .attributes
        .one_way_rests_on_injective_attribute()
}

fn term(definition: &BackendDefinition, source: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(source).expect("the term parses"), &[])
        .expect("the term internalizes")
}

fn unify(definition: &BackendDefinition, left: &str, right: &str) -> UnificationResult {
    unify_term_pairs(
        definition,
        Substitution::default(),
        [(term(definition, left), term(definition, right))],
    )
}

const K_X: &str = r"k{}(X:SortNat{})";
const K_Z: &str = r"k{}(z{}())";
const K_SZ: &str = r"k{}(s{}(z{}()))";

/// An injective symbol of the row's scope that no equation heads is one way, with or without
/// `anywhere{}()`; a function written without `anywhere{}()` is outside the row's scope.
#[test]
fn an_injective_symbol_no_equation_heads_is_one_way() {
    assert!(one_way(&definition("injective{}()", ""), "k"));
    assert!(one_way(&definition("anywhere{}(), injective{}()", ""), "k"));
    assert!(one_way(&definition("injective{}()", ""), "p"));
    assert!(!one_way(
        &definition("function{}(), injective{}()", ""),
        "k"
    ));
    assert!(!one_way(
        &definition("constructor{}(), injective{}()", ""),
        "k"
    ));
}

/// An equation headed by the symbol narrows it, whether it collapses two arguments
/// (`k(z) = k(s(z))`, and t330's plusExp shape `p(X, Y) = c`, at which `p(0, 3)` and `p(1, 2)` are
/// one value) or identifies none (`k(z) = c`): krust's syntactic test is the row's, and counts
/// simplifications too, so that a symbol some equation heads is never read as injective. An
/// equation that has the symbol only on its right side (`g(X) = k(X)`), as a functional sentence
/// does, narrows nothing.
#[test]
fn an_equation_headed_by_the_symbol_narrows_it_and_a_right_side_does_not() {
    let collapsing = definition("injective{}()", &simplification(K_Z, K_SZ));
    assert!(!one_way(&collapsing, "k"));
    let non_collapsing = definition("injective{}()", &simplification(K_Z, r"c{}()"));
    assert!(!one_way(&non_collapsing, "k"));
    let plus_exp = definition(
        "injective{}()",
        &simplification(r"p{}(X:SortNat{}, Y:SortNat{})", r"c{}()"),
    );
    assert!(!one_way(&plus_exp, "p"));
    assert!(one_way(&plus_exp, "k"));
    let right_side = definition("injective{}()", &simplification(r"g{}(X:SortNat{})", K_X));
    assert!(one_way(&right_side, "k"));
}

/// Where the symbol is one way and its applications are defined, a default-mode unification
/// decomposes `k(X) = k(s(z))` into `X = s(z)` and refutes `k(z) = k(s(z))`, recording the
/// reading; a strict one stops at the row and keeps the equation.
#[test]
fn the_unifier_decomposes_and_refutes_at_a_one_way_injective_symbol() {
    let definition = definition("injective{}()", "");
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let UnificationResult::Unified(unified) = unify(&definition, K_X, K_SZ) else {
            panic!("k(X) = k(s(z)) unifies");
        };
        assert!(unified.constraints.is_empty(), "{unified:#?}");
        assert_eq!(unified.substitution.len(), 1, "{unified:#?}");
        assert!(
            matches!(unify(&definition, K_Z, K_SZ), UnificationResult::Bottom(_)),
            "k(z) = k(s(z)) is refuted"
        );
        assert_eq!(scope.opened(), None);
        // The binding `X := s(z)` reads `s(z)` as one element, kk:t400's `one-value`, beside.
        assert!(
            scope.readings().contains(&INJECTIVITY_UNLESS_EQUATED),
            "{:?}",
            scope.readings()
        );
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let UnificationResult::Unified(unified) = unify(&definition, K_X, K_SZ) else {
            panic!("k(X) = k(s(z)) is kept");
        };
        assert_eq!(unified.constraints.len(), 1, "{unified:#?}");
        assert_eq!(scope.opened(), Some(OpenPoint::INJECTIVE_ATTRIBUTE_MEANING));
        assert_eq!(scope.readings(), []);
    }
}

/// Where an equation heads the symbol, collapsing or not, the unifier keeps `k(z) = k(s(z))`
/// as it did before the ruling, and takes no reading of the row.
#[test]
fn the_unifier_keeps_the_equation_at_a_narrowed_symbol() {
    for narrowed in [
        definition("injective{}()", &simplification(K_Z, K_SZ)),
        definition("injective{}()", &simplification(K_Z, r"c{}()")),
    ] {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let UnificationResult::Unified(unified) = unify(&narrowed, K_Z, K_SZ) else {
            panic!("k(z) = k(s(z)) is kept");
        };
        assert_eq!(unified.constraints.len(), 1, "{unified:#?}");
        assert_eq!(scope.readings(), []);
    }
}
