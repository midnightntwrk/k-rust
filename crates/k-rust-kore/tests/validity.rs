//! kore-syntax.md's validity conditions, read from the written text (`kore::validity`).

use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::validity::{Condition, first_violation, violations};

fn first(text: &str) -> Option<(Condition, String, Option<usize>)> {
    let definition = parse_definition(text).unwrap();
    first_violation(&definition)
        .map(|violation| (violation.condition, violation.module, violation.sentence))
}

/// kk:t412-ill-sorted-application's text: `f(c())` where `f` asks for `SortA` and `c()` is of
/// `SortC`, in its one axiom (sentence 6 of the module). It names no theory.
#[test]
fn t412s_text_breaks_pattern_condition_1b_at_its_axiom() {
    let text = include_str!(
        "../../../krs/semantics/kore/texts/t412-ill-sorted-application/t412-ill-sorted-application.kore"
    );
    let definition = parse_definition(text).unwrap();
    let violation = first_violation(&definition).expect("t412's text is invalid");
    assert_eq!(violation.condition, Condition::ArgumentSort);
    assert_eq!(
        violation.condition.entry(),
        Some("kk:t412-ill-sorted-application")
    );
    assert_eq!(violation.sentence, Some(6), "{violation:?}");
    assert!(violation.message.contains("Lblf"), "{violation:?}");
}

/// kk:t413-inj-no-subsort-pair's text applies `inj{SortA, SortB}` with no subsort pair: a valid
/// text, which the validity conditions must not refuse.
#[test]
fn t413s_text_is_valid() {
    let text = include_str!(
        "../../../krs/semantics/kore/texts/t413-inj-no-subsort-pair/t413-inj-no-subsort-pair.kore"
    );
    assert_eq!(violations(&parse_definition(text).unwrap()), []);
}

/// Each condition of t412, as the backend's load also refuses it: an argument of another sort
/// (1b), another number of arguments (1b), another number of sort arguments (1a), a sort with
/// another number of arguments (pattern 2), and a connective's operand of another sort (4).
#[test]
fn each_ill_sorted_variant_is_refused_with_its_condition() {
    let cases = [
        (
            include_str!("fixtures/validity/ctor.kore"),
            Condition::ArgumentSort,
        ),
        (
            include_str!("fixtures/validity/ctor-arity.kore"),
            Condition::ArgumentCount,
        ),
        (
            include_str!("fixtures/validity/ctor-params.kore"),
            Condition::SortArgumentCount,
        ),
        (
            include_str!("fixtures/validity/ctor-sortparam.kore"),
            Condition::SortArity,
        ),
        (
            include_str!("fixtures/validity/ctor-connective.kore"),
            Condition::OperandSort,
        ),
    ];
    for (text, condition) in cases {
        let found = first(text).expect("invalid");
        assert_eq!(found.0, condition, "{text}");
    }
}

/// Every module is checked in its own scope: B applies `a`, which A declares, without importing
/// A, so `a` is undeclared there, though C, which imports A, applies it validly. A text whose
/// selected module is valid is invalid all the same.
#[test]
fn every_module_is_checked_in_its_own_scope() {
    let definition = parse_definition(include_str!("fixtures/validity/scopes.kore")).unwrap();
    let found = violations(&definition);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].condition, Condition::UndeclaredHead);
    assert_eq!(
        (found[0].module.as_str(), found[0].sentence),
        ("B", Some(2))
    );
    assert_eq!(found[0].condition.entry(), None);
}

/// A name declared twice (definition condition 3) is kk:t414-duplicate-declaration's, at the
/// second declaration.
#[test]
fn a_name_declared_twice_is_refused_at_its_second_declaration() {
    let found = first(include_str!("fixtures/validity/duplicate.kore")).expect("invalid");
    assert_eq!(found, (Condition::DuplicateName, "D".to_owned(), Some(2)));
    assert_eq!(
        Condition::DuplicateName.entry(),
        Some("kk:t414-duplicate-declaration")
    );
}

/// The walk keeps its own stack: a pattern far deeper than the thread's stack would allow a
/// recursive walk is checked, and its one violation, at the bottom, is found.
#[test]
fn a_deep_pattern_is_checked_on_the_callers_stack() {
    let depth = 200_000;
    let pattern = format!(
        "{}c{{}}(){}",
        "\\not{SortA{}}(".repeat(depth),
        ")".repeat(depth)
    );
    let text = format!(
        "[] module M sort SortA{{}} [] sort SortC{{}} [] symbol c{{}}() : SortC{{}} [] axiom{{}} {pattern} [] endmodule []"
    );
    let definition = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || parse_definition(&text).unwrap())
        .unwrap()
        .join()
        .unwrap();
    let found = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let found = first_violation(&definition);
            std::mem::forget(definition);
            found
        })
        .unwrap()
        .join()
        .unwrap()
        .expect("invalid");
    assert_eq!(found.condition, Condition::OperandSort);
}
