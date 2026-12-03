//! kk:t493-injective-attribute-alone's default `injectivity-unless-equated` (ruling a8,
//! 2026-11-29): `injective{}()` at a symbol of the row's scope states the symbol's no confusion
//! with itself unless an equation of the theory has the symbol's application as its left side
//! (`SymbolAttributes::one_way_rests_on_injective_attribute`); the unifier decomposes and
//! refutes by it where one side is defined, and asks the reading there.

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::definition::BackendDefinition;
use crate::open_point::{INJECTIVITY_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope};
use crate::substitution::Substitution;
use crate::term::{HeadRole, Term};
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

/// The axiom `left = right` at `SortS` in kompile's spelling, under a requires clause and beside
/// an ensures clause, carrying `attributes`.
fn axiom(premise: &str, left: &str, right: &str, attributes: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}}({premise}, \\equals{{SortS{{}}, R}}({left}, \\and{{SortS{{}}}}({right}, \\top{{SortS{{}}}}()))) [{attributes}]\n"
    )
}

/// The requires clause and argument binder of an equation whose left side is `f(X0)`.
const BINDS_X0: &str =
    r"\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, X:SortNat{}), \top{R}()))";

/// The equation `head(X0) = right`, an axiom that is no simplification (an anywhere equation,
/// or a function's where `attributes` is empty): it counts as an equation headed by `head`.
fn equation(head: &str, right: &str, attributes: &str) -> String {
    axiom(
        BINDS_X0,
        &format!("{head}{{}}(X0:SortNat{{}})"),
        right,
        attributes,
    )
}

/// The simplification `left = right`, a lemma outside the main semantics, which heads nothing.
fn simplification(left: &str, right: &str) -> String {
    axiom(r"\top{R}()", left, right, "simplification{}()")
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

/// The attributes of an injective `k` that may head an equation the load reads (an anywhere
/// symbol: the load refuses an equation that is no simplification at a symbol that is neither
/// a function nor `anywhere{}()`).
const ANYWHERE_INJECTIVE: &str = "anywhere{}(), injective{}()";

/// An equation headed by the symbol narrows it, whether it collapses two arguments
/// (`k(X) = k(s(z))`, the shape of t330's plusExp, at which `k(0)` and `k(1)` are one value) or
/// gives each application a value of another root (`k(X) = c`): krust's syntactic test is the
/// row's. An equation that has the symbol only on its right side (`g(X) = k(X)`), as a functional
/// sentence does, narrows nothing.
#[test]
fn an_equation_headed_by_the_symbol_narrows_it_and_a_right_side_does_not() {
    let collapsing = definition(ANYWHERE_INJECTIVE, &equation("k", K_SZ, "anywhere{}()"));
    assert!(!one_way(&collapsing, "k"));
    let non_collapsing = definition(ANYWHERE_INJECTIVE, &equation("k", r"c{}()", "anywhere{}()"));
    assert!(!one_way(&non_collapsing, "k"));
    assert!(one_way(&non_collapsing, "p"));
    let right_side = definition(ANYWHERE_INJECTIVE, &equation("g", r"k{}(X0:SortNat{})", ""));
    assert!(one_way(&right_side, "k"));
}

/// Only an equation the theory states marks its left side's symbol (ruling a8, 2026-11-29): a
/// simplification is a lemma outside the main semantics, and an `\equals` under `\exists` (the
/// functional sentence, spelled with `k` on the left) states no value of the symbol's terms, so
/// neither narrows `k`.
#[test]
fn a_simplification_or_an_equals_under_an_exists_narrows_nothing() {
    assert!(one_way(
        &definition("injective{}()", &simplification(K_Z, K_SZ)),
        "k"
    ));
    let functional = "  axiom{R} \\exists{R}(Y:SortS{}, \\equals{SortS{}, R}(k{}(K1:SortNat{}), Y:SortS{})) []\n";
    assert!(one_way(&definition("injective{}()", functional), "k"));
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
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::INJECTIVE_ATTRIBUTE_MEANING.into())
        );
        assert_eq!(scope.readings(), []);
    }
}

/// A request that is no run (`read_request`, the scope kink's relation decider unifies in,
/// `BackendRelations::relate`) at a `functional` injective symbol no equation heads, a head that
/// is neither plain nor a constructor: in default mode the refutation of `k(z) = k(s(z))` takes
/// `injectivity-unless-equated` and the answer hands it back with the value, a decided reading,
/// so a caller that answers under decided readings answers there and owes the reading to what it
/// reports. Outside every scope (work that must hold in every reading) the unifier takes no
/// reading and keeps the equation, the pair left unresolved.
#[test]
fn a_request_refuting_through_injectivity_hands_back_the_reading_and_no_scope_keeps_the_pair() {
    use crate::open_point::{RequestAnswer, read_request};
    let definition = definition("functional{}(), injective{}()", "");
    assert!(one_way(&definition, "k"));
    assert!(!definition.symbols()["k"].attributes.is_plain());
    let answer = read_request(ReadingMode::Default, &definition, &[], || {
        unify(&definition, K_Z, K_SZ)
    });
    let RequestAnswer::Answered { value, readings } = &answer else {
        panic!("a default-mode request answers");
    };
    assert!(
        matches!(value, UnificationResult::Bottom(_)),
        "k(z) = k(s(z)) is refuted"
    );
    assert!(
        readings.contains(&INJECTIVITY_UNLESS_EQUATED),
        "{readings:?}"
    );
    assert!(INJECTIVITY_UNLESS_EQUATED.is_decided());
    let Some((_, decided)) = answer.decided() else {
        panic!("every reading the request took is decided");
    };
    assert!(decided.contains(&INJECTIVITY_UNLESS_EQUATED), "{decided:?}");
    let UnificationResult::Unified(kept) = unify(&definition, K_Z, K_SZ) else {
        panic!("outside a scope k(z) = k(s(z)) is kept");
    };
    assert_eq!(kept.constraints.len(), 1, "{kept:#?}");
}

/// Where an equation heads the symbol, collapsing or not, the unifier keeps `k(z) = k(s(z))`
/// as it did before the ruling, and takes no reading of the row.
#[test]
fn the_unifier_keeps_the_equation_at_a_narrowed_symbol() {
    for narrowed in [
        definition(ANYWHERE_INJECTIVE, &equation("k", K_SZ, "anywhere{}()")),
        definition(ANYWHERE_INJECTIVE, &equation("k", r"c{}()", "anywhere{}()")),
    ] {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let UnificationResult::Unified(unified) = unify(&narrowed, K_Z, K_SZ) else {
            panic!("k(z) = k(s(z)) is kept");
        };
        assert_eq!(unified.constraints.len(), 1, "{unified:#?}");
        assert_eq!(scope.readings(), []);
    }
}

/// kk:t396-ctor-attribute-alone's default `constructors-unless-equated` (ruling a8, 2026-11-29),
/// by the same left-side test: a constructor that heads an equation of the theory is no free
/// constructor (`SymbolAttributes::constructor_equated`), so its role is that of an algebraic
/// constructor, by which no consumer decomposes, clashes or separates its applications; it takes
/// and records no reading, since every reading of the row states at least what the default
/// does. (The load refuses an equation at a constructor that is no simplification and carries
/// no algebraic or overload attribute, `verify::verify_function_head`, so a loaded text reaches
/// the flag through an overload axiom only.) A simplification headed by the constructor `d`
/// narrows nothing: it stays free, and `d(z)` still clashes with the constructor `c`, recording
/// nothing of the row.
#[test]
fn a_constructor_that_heads_an_equation_is_no_free_constructor() {
    let mut attributes = crate::term::SymbolAttributes::constructor();
    assert_eq!(attributes.head_role(), HeadRole::FreeConstructor);
    attributes.constructor_equated = true;
    assert_eq!(attributes.head_role(), HeadRole::Uninterpreted);

    let lemma = definition(
        "injective{}()",
        &format!(
            "  symbol d{{}}(SortNat{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]\n{}",
            simplification(r"d{}(z{}())", r"c{}()")
        ),
    );
    let d = &lemma.symbols()["d"].attributes;
    assert!(!d.constructor_equated());
    assert_eq!(d.head_role(), HeadRole::FreeConstructor);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        assert!(
            matches!(
                unify(&lemma, r"d{}(z{}())", r"c{}()"),
                UnificationResult::Bottom(_)
            ),
            "{mode:?}: an unequated d(z) clashes with c"
        );
        assert_eq!(scope.opened(), None, "{mode:?}");
        assert!(
            !scope
                .readings()
                .iter()
                .any(|reading| reading.parameter == "constructor-attribute-meaning"),
            "{mode:?}: {:?}",
            scope.readings()
        );
    }
}

/// A survey, run by hand: for each kompiled `definition.kore` of `KRUST_EQUATED_SURVEY`
/// (paths separated by `:`), loaded with its last module as the main one, the constructors the
/// left-side test withholds (`constructor_equated`), the injective symbols of kk:t493's scope it
/// narrows, and the role of `kseq` and `dotk`. It asserts nothing.
#[test]
#[ignore = "a survey over kompiled definitions named by KRUST_EQUATED_SURVEY"]
fn survey_the_symbols_the_left_side_test_withholds() {
    let Ok(paths) = std::env::var("KRUST_EQUATED_SURVEY") else {
        return;
    };
    for path in paths.split(':') {
        let text = std::fs::read_to_string(path).unwrap_or_else(|error| panic!("{path}: {error}"));
        let parsed = parse_definition(&text).unwrap_or_else(|error| panic!("{path}: {error}"));
        let main = parsed.modules.last().expect("a module").name.clone();
        let loaded = BackendDefinition::internalize(&parsed, &main)
            .unwrap_or_else(|error| panic!("{path}: {error}"));
        let mut withheld_constructors = Vec::new();
        let mut narrowed_injective = Vec::new();
        let mut one_way_injective = Vec::new();
        for (name, symbol) in loaded.symbols() {
            let attributes = &symbol.attributes;
            if attributes.constructor_equated() {
                withheld_constructors.push(name.to_string());
            }
            if attributes.injective_in_attribute_row_scope() {
                if attributes.injective_unequated {
                    if attributes.one_way_rests_on_injective_attribute() {
                        one_way_injective.push(name.to_string());
                    }
                } else {
                    narrowed_injective.push(name.to_string());
                }
            }
        }
        let role = |name: &str| loaded.symbols().get(name).map(|s| s.attributes.head_role());
        println!(
            "{path} (main {main}):\n  withheld constructors ({}): {withheld_constructors:?}\n  \
             narrowed injective of t493's scope ({}): {narrowed_injective:?}\n  \
             one way by t493's default ({}): {one_way_injective:?}\n  kseq {:?}, dotk {:?}",
            withheld_constructors.len(),
            narrowed_injective.len(),
            one_way_injective.len(),
            role("kseq"),
            role("dotk"),
        );
    }
}
