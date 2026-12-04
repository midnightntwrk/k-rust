//! kk:t406-ctor-algebraic-attribute [ruling.kore] (5): at a symbol `c : S, S -> S` whose
//! declaration carries `assoc{}()`, `comm{}()` or `idem{}()`, a convention keyed on the attribute
//! alone adds the law to the theory, whatever axioms the text writes: `c(c(K1, K2), K3) =
//! c(K1, c(K2, K3))`, `c(K1, K2) = c(K2, K1)`, and `\ceil(c(K, K)) -> c(K, K) = K`. So no
//! step may read such a symbol as a free constructor: no decomposition of two of its
//! applications, no refutation of two of them by their arguments, and no match that binds its
//! arguments as written as if that were every match.

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::definition::BackendDefinition;
use crate::matching::{MatchMode, MatchResult, match_terms_in_definition};
use crate::open_point::{ReadingMode, ReadingScope};
use crate::substitution::Substitution;
use crate::term::Term;
use crate::unification::{UnificationResult, unify_term_pairs};

/// `a`, `b` free constructors of `S` and `c : S, S -> S` declared with `attributes`, no axiom.
fn source(attributes: &str) -> String {
    format!(
        r"[]
module MAIN
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [{attributes}]
endmodule []"
    )
}

fn load(attributes: &str) -> Result<BackendDefinition, crate::definition::DefinitionError> {
    let syntax = parse_definition(&source(attributes)).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN")
}

fn term(definition: &BackendDefinition, text: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(text).expect("term parses"), &[])
        .expect("term internalizes")
}

const A: &str = "a{}()";
const AB: &str = "c{}(a{}(), b{}())";
const BA: &str = "c{}(b{}(), a{}())";
const AA: &str = "c{}(a{}(), a{}())";
const LEFT: &str = "c{}(c{}(a{}(), b{}()), a{}())";
const RIGHT: &str = "c{}(a{}(), c{}(b{}(), a{}()))";
const XY: &str = "c{}(X:SortS{}, Y:SortS{})";

/// The pairs each law makes one element in every model, which no step may refute.
fn equal_by_law(law: &str) -> &'static [(&'static str, &'static str)] {
    match law {
        "comm" => &[(AB, BA), (BA, AB)],
        "assoc" => &[(LEFT, RIGHT), (RIGHT, LEFT)],
        "idem" => &[(AA, A), (A, AA)],
        _ => unreachable!(),
    }
}

/// Every match of `pattern` against `subject` in both modes and every match mode, and the
/// unification of the pair: none is a refutation, and none is a success that binds `c`'s
/// arguments as written.
fn assert_never_free(definition: &BackendDefinition, law: &str, context: &str) {
    for (left_text, right_text) in equal_by_law(law) {
        let (left, right) = (term(definition, left_text), term(definition, right_text));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            for match_mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
                let scope = ReadingScope::enter(mode);
                let result = match_terms_in_definition(match_mode, definition, &left, &right);
                drop(scope);
                assert!(
                    !matches!(result, MatchResult::Failed(_)),
                    "{context}: {law} {match_mode:?} {mode:?} refutes {left_text} against {right_text}: {result:?}"
                );
            }
            let scope = ReadingScope::enter(mode);
            let result = unify_term_pairs(
                definition,
                Substitution::new(),
                [(left.clone(), right.clone())],
            );
            drop(scope);
            assert!(
                !matches!(result, UnificationResult::Bottom(_)),
                "{context}: {law} {mode:?} unifies {left_text} with {right_text} to bottom"
            );
        }
    }
    // `c(X, Y)` against `c(a, b)`: at `comm` the match `X = b, Y = a` is one too, and at `assoc`
    // and `idem` other instances of the pattern denote the subject's element; a step's successors
    // are the union over all matches, so binding the arguments as written alone is no answer.
    let (pattern, subject) = (term(definition, XY), term(definition, AB));
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        for match_mode in [MatchMode::Rewrite, MatchMode::Evaluate] {
            let scope = ReadingScope::enter(mode);
            let result = match_terms_in_definition(match_mode, definition, &pattern, &subject);
            drop(scope);
            assert!(
                !matches!(result, MatchResult::Success(_) | MatchResult::Failed(_)),
                "{context}: {law} {match_mode:?} {mode:?} decides c(X, Y) against c(a, b): {result:?}"
            );
        }
        let scope = ReadingScope::enter(mode);
        let result = unify_term_pairs(
            definition,
            Substitution::new(),
            [(pattern.clone(), subject.clone())],
        );
        drop(scope);
        // The unifier keeps the equation (its roots decide nothing): no binding, the pair kept
        // as a constraint, exactly where the input holds.
        let kept = match &result {
            UnificationResult::Unified(unified) => {
                unified.substitution.is_empty() && !unified.constraints.is_empty()
            }
            UnificationResult::Unsupported { .. } => true,
            UnificationResult::Bottom(_) => false,
        };
        assert!(
            kept,
            "{context}: {law} {mode:?} decides the unification of c(X, Y) with c(a, b): {result:?}"
        );
    }
}

/// The probe at a symbol without `constructor{}()`, as kompile writes such productions
/// (t406 [ruling.kore] (1), (4)): the role is not a free constructor's, and no step reads it as
/// one.
#[test]
fn a_symbol_with_an_algebraic_attribute_is_never_read_as_free() {
    for law in ["comm", "assoc", "idem"] {
        let definition = load(&format!("functional{{}}(), {law}{{}}()"))
            .unwrap_or_else(|error| panic!("{law}: the definition loads: {error}"));
        assert_never_free(&definition, law, "functional");
    }
}

/// The same symbol declared `constructor{}()` beside the attribute, which only hand-written KORE
/// does (kompile drops `constructor{}()` at such productions, t406 [ruling.kore] (1)). The load
/// refused it before t406 (5); it now loads, and the convention's law heads the symbol, so
/// kk:t396's default `constructors-unless-equated` states no no confusion of it: it is no free
/// constructor, and its clash with the free constructor `a` rests on what the default states
/// nothing of (`ConstructorGround::DefaultStatesNothing`). At `idem`, `c(a, a)` is `a` in every
/// model (t406 (2)); at `assoc` and `comm` the readings of kk:t396 part on `c(a, b)` against
/// `a`, and the default states nothing. Neither is refuted, and a default run records nothing
/// (k-rust-a8's ruling Q-O4: an undecided answer records no reading). The contrast is the same
/// text without the attribute: `c` is a free constructor no sentence equates, and `c(a, b)`
/// against `c(b, a)` or `a` is refuted in every reading, asking nothing.
#[test]
fn a_constructor_with_an_algebraic_attribute_loads_and_is_never_read_as_free() {
    use crate::term::head::ConstructorGround;
    for law in ["comm", "assoc", "idem"] {
        let definition = load(&format!("constructor{{}}(), functional{{}}(), {law}{{}}()"))
            .unwrap_or_else(|error| panic!("{law}: the definition loads: {error}"));
        assert_never_free(&definition, law, "constructor");
        let (ab, a) = (term(&definition, AB), term(&definition, A));
        assert_eq!(
            ConstructorGround::of_differing_roots(&ab, &a),
            Some(ConstructorGround::DefaultStatesNothing),
            "{law}"
        );
        // The set-element and map-key route: no pair the law equates is read as two values.
        for (left, right) in equal_by_law(law) {
            assert!(
                !term(&definition, left)
                    .structurally_distinct_after_normalization(&term(&definition, right)),
                "{law}: {left} {right}"
            );
        }
        // Item 2's shape at `idem` in both modes: every model-keeping reading leaves `c(a, b)`
        // against `a` undecided, so neither mode asks. At `assoc` and `comm` the readings part
        // (stated-laws-only keeps them apart), and a strict run's answer there is not pinned.
        let modes: &[ReadingMode] = if law == "idem" {
            &[ReadingMode::Default, ReadingMode::Strict]
        } else {
            &[ReadingMode::Default]
        };
        for (match_mode, mode) in [MatchMode::Rewrite, MatchMode::Evaluate]
            .into_iter()
            .flat_map(|match_mode| modes.iter().map(move |mode| (match_mode, *mode)))
        {
            let scope = ReadingScope::enter(mode);
            let result = match_terms_in_definition(match_mode, &definition, &a, &ab);
            let recorded = (scope.readings(), scope.opened());
            drop(scope);
            assert!(
                !matches!(result, MatchResult::Failed(_)),
                "{law} {match_mode:?} {mode:?}: {result:?}"
            );
            assert_eq!(
                recorded,
                (Vec::new(), None),
                "{law} {match_mode:?} {mode:?}"
            );
        }
    }
    let free = load("constructor{}(), functional{}()").expect("the definition loads");
    let (ab, ba, a) = (term(&free, AB), term(&free, BA), term(&free, A));
    assert_eq!(
        ConstructorGround::of_differing_roots(&ab, &a),
        Some(ConstructorGround::ReadingFree)
    );
    assert!(ab.structurally_distinct_after_normalization(&ba));
    for (pattern, subject) in [(&a, &ab), (&ba, &ab)] {
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result = match_terms_in_definition(MatchMode::Rewrite, &free, pattern, subject);
            let recorded = (scope.readings(), scope.opened());
            drop(scope);
            assert!(
                matches!(result, MatchResult::Failed(_)),
                "{mode:?}: {result:?}"
            );
            assert_eq!(recorded, (Vec::new(), None), "{mode:?}");
        }
    }
}
