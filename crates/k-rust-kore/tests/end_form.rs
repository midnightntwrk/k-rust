//! `kore::end_form`: the normal form of a conditioned end and the shape of one (SCHEMA.md 2.3,
//! "The normal form of a conditioned end", k-rust-a8's CONDNF). Each law has a case it rewrites
//! and a case it leaves alone; every pattern a test normalises is also checked to be a fixed
//! point of the form (nf ∘ nf = nf), and so is a generated set. A written end is checked to be
//! in normal form up to the names of its bound variables (`is_normal_end`: nf(written) is
//! alpha(written), each final's binders renamed, its free variables the start's and kept, and no
//! law), never to be literally its normal form.
//!
//! Patterns are KORE text written here and read with the crate's own parser; the collection laws
//! are those of `fixtures/canonical-collections.kore`.

use k_rust_kore::kore::ast::{Pattern, Sort, Symbol, Variable, VariableKind};
use k_rust_kore::kore::canonical::CollectionLaws;
use k_rust_kore::kore::end_form::{
    ShapeViolation, ShapeViolationKind, end_shape_violation, is_normal_end, normalize_end,
    normalize_end_pattern,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

fn parsed(text: &str) -> Pattern {
    parse_pattern(text).unwrap_or_else(|error| panic!("{text}: {error}"))
}

fn sort(name: &str) -> Sort {
    Sort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    }
}

fn no_laws() -> CollectionLaws {
    CollectionLaws::default()
}

fn collection_laws() -> CollectionLaws {
    let definition = parse_definition(include_str!("fixtures/canonical-collections.kore")).unwrap();
    CollectionLaws::of(&definition)
}

/// `pattern`'s normal form under `laws`, after checking that the normal form is its own.
fn nf_with(laws: &CollectionLaws, pattern: &Pattern) -> Pattern {
    let normal = normalize_end_pattern(pattern, laws);
    assert_eq!(
        normalize_end_pattern(&normal, laws),
        normal,
        "the normal form of {pattern:?} is no fixed point"
    );
    normal
}

fn nf(text: &str) -> Pattern {
    nf_with(&no_laws(), &parsed(text))
}

/// `input`'s normal form is `expected`, which is its own normal form.
fn rewrites(input: &str, expected: &str) {
    assert_eq!(nf(input), parsed(expected), "{input}");
    assert_eq!(nf(expected), parsed(expected), "{expected}");
    assert_ne!(
        parsed(input),
        parsed(expected),
        "{input} is already its normal form"
    );
}

/// `input` is its own normal form.
fn stays(input: &str) {
    assert_eq!(nf(input), parsed(input), "{input}");
}

// A1, associativity.

#[test]
fn a1_flattens_a_nest_of_one_connective_at_its_sort() {
    rewrites(
        r"\and{SortS{}}(\and{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}())), \not{SortS{}}(Lblc{}()))",
        r"\and{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}()), \not{SortS{}}(Lblc{}()))",
    );
    rewrites(
        r"\or{SortS{}}(Lbla{}(), \or{SortS{}}(Lblb{}(), Lblc{}()))",
        r"\or{SortS{}}(Lbla{}(), Lblb{}(), Lblc{}())",
    );
}

#[test]
fn a1_does_not_flatten_a_connective_of_another_sort() {
    stays(r"\and{SortS{}}(Lbla{}(), \and{SortT{}}(Lblb{}(), Lblc{}()))");
    stays(r"\or{SortS{}}(Lbla{}(), \and{SortS{}}(Lblb{}(), Lblc{}()))");
}

// N1, negation.

#[test]
fn n1_removes_a_double_negation_and_negates_top_and_bottom() {
    rewrites(
        r"\not{SortS{}}(\not{SortS{}}(\not{SortS{}}(Lbld{}())))",
        r"\not{SortS{}}(Lbld{}())",
    );
    rewrites(r"\not{SortS{}}(\top{SortS{}}())", r"\bottom{SortS{}}()");
    rewrites(r"\not{SortS{}}(\bottom{SortS{}}())", r"\top{SortS{}}()");
}

#[test]
fn n1_needs_one_sort_and_states_no_de_morgan() {
    stays(r"\not{SortS{}}(\not{SortT{}}(Lbld{}()))");
    stays(r"\not{SortS{}}(\top{SortT{}}())");
    stays(r"\not{SortS{}}(\and{SortS{}}(Lbla{}(), Lblb{}()))");
    stays(r"\not{SortS{}}(\or{SortS{}}(Lbla{}(), Lblb{}()))");
    // `\not` of a term stays as written.
    stays(r"\not{SortS{}}(Lbld{}())");
}

// E1, equality.

#[test]
fn e1_orders_the_sides_and_makes_a_reflexive_equality_top() {
    rewrites(
        r"\equals{SortS{}, SortS{}}(Lblb{}(), Lbla{}())",
        r"\equals{SortS{}, SortS{}}(Lbla{}(), Lblb{}())",
    );
    rewrites(
        r"\equals{SortS{}, SortT{}}(Lbla{}(), Lbla{}())",
        r"\top{SortT{}}()",
    );
    // c42's first final's condition with its sides swapped (CONDNF-PROPOSAL.md section 10).
    rewrites(
        r#"\equals{SortBool{}, SortGeneratedTopCell{}}(\dv{SortBool{}}("true"), Lbleven{}(\dv{SortInt{}}("3")))"#,
        r#"\equals{SortBool{}, SortGeneratedTopCell{}}(Lbleven{}(\dv{SortInt{}}("3")), \dv{SortBool{}}("true"))"#,
    );
}

#[test]
fn e1_keeps_sides_apart_that_differ_and_reads_no_ceil_for_equals() {
    stays(r"\equals{SortS{}, SortS{}}(Lbla{}(), Lblb{}())");
    // `X` and `Y` are free, so the start's: names, ordered by them, and `P(X)` against `P(Y)`
    // is no reflexivity.
    rewrites(
        r"\equals{SortS{}, SortS{}}(Lblp{}(Y:SortS{}), Lblp{}(X:SortS{}))",
        r"\equals{SortS{}, SortS{}}(Lblp{}(X:SortS{}), Lblp{}(Y:SortS{}))",
    );
    // Sides that differ only in the names of their bound variables have one key and keep the
    // written order.
    stays(
        r"\equals{SortS{}, SortS{}}(\exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{})), \exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})))",
    );
    stays(
        r"\equals{SortS{}, SortS{}}(\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})), \exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{})))",
    );
    // `\ceil(t)` and `\equals(t, t)` stay apart: no `\ceil` is made `\top`.
    stays(r"\ceil{SortS{}, SortS{}}(Lbla{}())");
}

// A2, unit, and A3, annihilator.

#[test]
fn a2_drops_units_at_the_connectives_sort() {
    rewrites(
        r"\and{SortS{}}(Lbla{}(), \top{SortS{}}(), \not{SortS{}}(Lblb{}()))",
        r"\and{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}()))",
    );
    rewrites(r"\or{SortS{}}(\bottom{SortS{}}(), Lbla{}())", "Lbla{}()");
}

#[test]
fn a2_keeps_a_unit_of_another_sort() {
    stays(r"\and{SortS{}}(Lbla{}(), \top{SortT{}}())");
    stays(r"\or{SortS{}}(Lbla{}(), \bottom{SortT{}}())");
    // `\bottom` is no unit of `\and`, nor `\top` of `\or`: they annihilate (A3).
}

#[test]
fn a3_annihilates_at_the_connectives_sort() {
    rewrites(
        r"\and{SortS{}}(Lbla{}(), \bottom{SortS{}}())",
        r"\bottom{SortS{}}()",
    );
    rewrites(
        r"\or{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}()), \top{SortS{}}())",
        r"\top{SortS{}}()",
    );
}

#[test]
fn a3_does_not_annihilate_at_another_sort() {
    stays(r"\and{SortS{}}(Lbla{}(), \bottom{SortT{}}())");
    stays(r"\or{SortS{}}(Lbla{}(), \top{SortT{}}())");
}

// Absorption.

#[test]
fn absorption_drops_the_ceil_of_a_subterm_of_the_state() {
    // Depth 0: the state itself.
    rewrites(
        r"\and{SortS{}}(Lblf{}(Lblc{}()), \ceil{SortS{}, SortS{}}(Lblf{}(Lblc{}())))",
        "Lblf{}(Lblc{}())",
    );
    // Below depth 0, through applications alone.
    rewrites(
        r"\and{SortS{}}(Lblg{}(Lblf{}(Lblc{}()), Lbla{}()), \ceil{SortS{}, SortS{}}(Lblc{}()), \not{SortS{}}(Lbld{}()))",
        r"\and{SortS{}}(Lblg{}(Lblf{}(Lblc{}()), Lbla{}()), \not{SortS{}}(Lbld{}()))",
    );
    // c11's end, shortened (CONDNF-PROPOSAL.md section 10): absorption was ruled in, so the
    // residual's written definedness goes and the end is its bare state.
    rewrites(
        r#"\and{SortGeneratedTopCell{}}(Lbltop{}(Lblb{}(Lblhalf{}(\dv{SortInt{}}("3")))), \ceil{SortInt{}, SortGeneratedTopCell{}}(Lblhalf{}(\dv{SortInt{}}("3"))))"#,
        r#"Lbltop{}(Lblb{}(Lblhalf{}(\dv{SortInt{}}("3"))))"#,
    );
}

#[test]
fn absorption_reads_only_the_ceil_of_a_subterm_under_applications() {
    // Not a subterm of the state.
    stays(r"\and{SortS{}}(Lblg{}(Lblc{}()), \ceil{SortS{}, SortS{}}(Lbld{}()))");
    // `\not` of the `\ceil` is not read.
    stays(r"\and{SortS{}}(Lblg{}(Lblc{}()), \not{SortS{}}(\ceil{SortS{}, SortS{}}(Lblc{}())))");
    // A `\ceil` of a pattern that contains the state.
    stays(r"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(Lblg{}(Lblc{}())))");
    // t found under a connective: the operand is no term.
    stays(
        r"\and{SortS{}}(Lblg{}(\or{SortS{}}(Lblc{}(), Lbld{}())), \ceil{SortS{}, SortS{}}(Lblc{}()))",
    );
    // A `\ceil` whose result sort is not the `\and`'s.
    stays(r"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortT{}}(Lblc{}()))");
}

#[test]
fn absorption_leaves_the_assoc_notation_out() {
    // a8, 2026-11-28: `\left-assoc` and `\right-assoc` are not applications for absorption.
    // The `\ceil` operand is the notation itself, at depth 0 and below it.
    // (An associative application ranks after every connective, so by A4 that state is last.)
    stays(
        r"\and{SortS{}}(\ceil{SortS{}, SortS{}}(\left-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}()))), \left-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}())))",
    );
    stays(
        r"\and{SortS{}}(Lblf{}(\right-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}()))), \ceil{SortS{}, SortS{}}(\right-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}()))))",
    );
    // A written-out `\ceil` operand reached only through the notation.
    stays(
        r"\and{SortS{}}(\ceil{SortS{}, SortS{}}(Lblc{}()), \left-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}())))",
    );
    // The notation elsewhere in the state does not stop a written-out path.
    rewrites(
        r"\and{SortS{}}(Lblh{}(Lblc{}(), \left-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}()))), \ceil{SortS{}, SortS{}}(Lblc{}()))",
        r"Lblh{}(Lblc{}(), \left-assoc{}(Lblg{}(Lbla{}(), Lblb{}(), Lblc{}())))",
    );
}

// A4, order.

#[test]
fn a4_orders_operands_state_first_then_not_ceil_equals_and_a_dv_last() {
    rewrites(
        r"\and{SortS{}}(\not{SortS{}}(Lbld{}()), Lblf{}(Lblc{}()))",
        r"\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(Lbld{}()))",
    );
    rewrites(
        r#"\and{SortInt{}}(\equals{SortS{}, SortInt{}}(Lbla{}(), Lblb{}()), \dv{SortInt{}}("1"), \ceil{SortS{}, SortInt{}}(Lblc{}()), \not{SortInt{}}(Lbld{}()))"#,
        r#"\and{SortInt{}}(\not{SortInt{}}(Lbld{}()), \ceil{SortS{}, SortInt{}}(Lblc{}()), \equals{SortS{}, SortInt{}}(Lbla{}(), Lblb{}()), \dv{SortInt{}}("1"))"#,
    );
}

#[test]
fn a4_keys_on_bound_variables_renamed_by_first_occurrence() {
    // By name `g(X, b)` sorts first; renamed, the keys are `∃V0. g(V0, a)` and `∃V0. g(V0, b)`.
    rewrites(
        r"\or{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblg{}(X:SortS{}, Lblb{}())), \exists{SortS{}}(Y:SortS{}, Lblg{}(Y:SortS{}, Lbla{}())))",
        r"\or{SortS{}}(\exists{SortS{}}(Y:SortS{}, Lblg{}(Y:SortS{}, Lbla{}())), \exists{SortS{}}(X:SortS{}, Lblg{}(X:SortS{}, Lblb{}())))",
    );
    // One key: the written order stays, either way round.
    stays(
        r"\or{SortS{}}(\exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{})), \exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})))",
    );
    stays(
        r"\or{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})), \exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{})))",
    );
}

#[test]
fn a4_keys_on_free_variables_by_name() {
    // A free variable is the start's, a name (a8, 2026-11-30): `g(Y, a)` and `g(X, b)` are
    // ordered by `X` and `Y`, whatever follows them.
    rewrites(
        r"\or{SortS{}}(Lblg{}(Y:SortS{}, Lbla{}()), Lblg{}(X:SortS{}, Lblb{}()))",
        r"\or{SortS{}}(Lblg{}(X:SortS{}, Lblb{}()), Lblg{}(Y:SortS{}, Lbla{}()))",
    );
    rewrites(
        r"\or{SortS{}}(Lblp{}(Y:SortS{}), Lblp{}(X:SortS{}))",
        r"\or{SortS{}}(Lblp{}(X:SortS{}), Lblp{}(Y:SortS{}))",
    );
}

// A5, idempotence.

#[test]
fn a5_drops_an_exact_repeat_of_an_earlier_operand() {
    rewrites(
        r"\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(Lbld{}()), \not{SortS{}}(Lbld{}()))",
        r"\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(Lbld{}()))",
    );
    // Not adjacent: `∃X. P(X)` and `∃Y. P(Y)` share a key and keep their order.
    rewrites(
        r"\or{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})), \exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{})), \exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})))",
        r"\or{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})), \exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{})))",
    );
    // Free, the start's: ordered by name, so the repeat is adjacent.
    rewrites(
        r"\or{SortS{}}(Lblp{}(X:SortS{}), Lblp{}(Y:SortS{}), Lblp{}(X:SortS{}))",
        r"\or{SortS{}}(Lblp{}(X:SortS{}), Lblp{}(Y:SortS{}))",
    );
}

#[test]
fn a5_keeps_operands_that_differ_in_variable_names() {
    stays(r"\and{SortS{}}(Lblp{}(X:SortS{}), Lblp{}(Y:SortS{}))");
}

#[test]
fn a5_never_merges_collection_operands() {
    let laws = collection_laws();
    let item = r#"LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))"#;
    let twice = parsed(&format!("Lbl'Unds'Set'Unds'{{}}({item}, {item})"));
    assert_eq!(nf_with(&laws, &twice), twice);
}

// A6, arity.

#[test]
fn a6_collapses_empty_and_single_connectives() {
    rewrites(r"\and{SortS{}}()", r"\top{SortS{}}()");
    rewrites(r"\or{SortS{}}()", r"\bottom{SortS{}}()");
    rewrites(r"\and{SortS{}}(Lbla{}())", "Lbla{}()");
    rewrites(
        r"\or{SortS{}}(\not{SortS{}}(Lbla{}()))",
        r"\not{SortS{}}(Lbla{}())",
    );
    // A connective emptied by A2 is its unit.
    rewrites(
        r"\and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())",
        r"\top{SortS{}}()",
    );
}

#[test]
fn a6_keeps_connectives_of_two_operands() {
    stays(r"\and{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}()))");
}

// C, the collection laws, read before every other law.

fn set_item(n: u32) -> String {
    format!(r#"LblSetItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{n}")))"#)
}

fn set(first: u32, second: u32) -> String {
    format!(
        "Lbl'Unds'Set'Unds'{{}}({}, {})",
        set_item(first),
        set_item(second)
    )
}

#[test]
fn c_orders_a_set_and_the_other_laws_read_its_form() {
    let laws = collection_laws();
    let nf = |text: &str| nf_with(&laws, &parsed(text));
    assert_eq!(nf(&set(2, 1)), nf(&set(1, 2)));
    assert_eq!(nf(&set(1, 2)), parsed(&set(1, 2)));
    // Without the definition's hooks the concatenation is a plain symbol, and has no law.
    let no_set = no_laws();
    assert_eq!(nf_with(&no_set, &parsed(&set(2, 1))), parsed(&set(2, 1)));
    // E1 on two spellings of one set.
    assert_eq!(
        nf(&format!(
            r"\equals{{SortSet{{}}, SortS{{}}}}({}, {})",
            set(2, 1),
            set(1, 2)
        )),
        parsed(r"\top{SortS{}}()")
    );
    // Absorption of a `\ceil` of the state, spelled in another order.
    assert_eq!(
        nf(&format!(
            r"\and{{SortSet{{}}}}({}, \ceil{{SortSet{{}}, SortSet{{}}}}({}))",
            set(2, 1),
            set(1, 2)
        )),
        parsed(&set(1, 2))
    );
    // A5 merges two spellings of one set as operands of `\and`.
    assert_eq!(
        nf(&format!(
            r"\and{{SortSet{{}}}}({}, {})",
            set(2, 1),
            set(1, 2)
        )),
        parsed(&set(1, 2))
    );
    // A nest exposed by A6 is flattened and ordered with the nest around it.
    let exposed = format!(
        r"Lbl'Unds'Set'Unds'{{}}(\and{{SortSet{{}}}}({}), {})",
        set(3, 2),
        set_item(1)
    );
    let expected = format!("Lbl'Unds'Set'Unds'{{}}({}, {})", set_item(1), set(2, 3));
    assert_eq!(nf(&exposed), parsed(&expected));
}

// The examples of SCHEMA.md 2.3 and CONDNF-PROPOSAL.md section 10.

const T423_FIRST: &str = r"\and{SortS{}}(Lblb{}(), \not{SortS{}}(Lbla{}()))";
const T423_SECOND: &str =
    r"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lbla{}(), Lblb{}())))";
const C13: &str = r"\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(Lbld{}()))";

/// A start whose free variables are those of `finals`, so that each final's free variable is a
/// start variable (an end's finals have no other free variable): their conjunction at `SortS`.
fn start_holding(finals: &[Pattern]) -> Pattern {
    Pattern::And {
        sort: sort("SortS"),
        arguments: finals.to_vec(),
    }
}

/// Whether the written end `texts` at `SortS`, of a start holding its free variables, is in
/// normal form up to the names of its bound variables.
fn normal_end(texts: &[&str]) -> bool {
    let finals: Vec<Pattern> = texts.iter().map(|text| parsed(text)).collect();
    is_normal_end(&sort("SortS"), &finals, &start_holding(&finals), &no_laws()).unwrap()
}

#[test]
fn the_written_ends_are_fixed_points() {
    for end in [T423_FIRST, T423_SECOND, C13] {
        stays(end);
        assert!(normal_end(&[end]), "{end}");
    }
    assert!(normal_end(&[T423_FIRST, T423_SECOND]));
    // The list's written order does not count.
    assert!(normal_end(&[T423_SECOND, T423_FIRST]));
    let finals = [parsed(T423_FIRST), parsed(T423_SECOND)];
    assert_eq!(end_shape_violation(&sort("SortS"), &finals), None);
}

#[test]
fn a_w1_end_written_with_x_is_a_fixed_point_up_to_names() {
    // Its normal form names the bound variable `VarAlpha0`, so it is not literally its own
    // normal form; it is up to the names of its variables, with no law to apply.
    let finals = [parsed(W1_X)];
    assert_ne!(
        normalize_end(&sort("SortS"), &finals, &start_holding(&finals), &no_laws()).unwrap(),
        finals
    );
    assert!(normal_end(&[W1_X]));
    assert!(normal_end(&[W1_Y]));
    // So is a final with a free variable of the start, and two finals that both say the start's
    // `X`.
    assert!(normal_end(&["Lblp{}(X:SortS{})", "Lblq{}(X:SortS{})"]));
}

#[test]
fn a_written_end_a_law_or_the_list_rewrites_is_no_fixed_point() {
    // An `\or` final at the end's sort: the list splits it.
    assert!(!normal_end(&[r"\or{SortS{}}(Lblp{}(), Lblq{}())"]));
    // A `\bottom` final at the end's sort: the list drops it, alone or beside another.
    assert!(!normal_end(&[r"\bottom{SortS{}}()"]));
    assert!(!normal_end(&["Lblp{}()", r"\bottom{SortS{}}()"]));
    // A final written twice: the list merges it, also up to names.
    assert!(!normal_end(&["Lblp{}()", "Lblp{}()"]));
    assert!(!normal_end(&[
        r"\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{}))",
        r"\exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{}))"
    ]));
    // Two start variables `X` and `Y` are two finals, which nothing merges.
    assert!(normal_end(&["Lblp{}(X:SortS{})", "Lblp{}(Y:SortS{})"]));
    // A law left unapplied: A2's `\top` operand, and A4's order with a variable in it.
    assert!(!normal_end(&[r"\and{SortS{}}(Lblp{}(), \top{SortS{}}())"]));
    assert!(!normal_end(&[
        r"\and{SortS{}}(\not{SortS{}}(Lbla{}()), Lblp{}(X:SortS{}))"
    ]));
}

#[test]
fn spellings_the_laws_identify() {
    // t423's second final with its inner `\and` in the other order (A4 inside `\ceil`).
    rewrites(
        r"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblb{}(), Lbla{}())))",
        T423_SECOND,
    );
    rewrites(
        r"\and{SortS{}}(\and{SortS{}}(Lblf{}(Lblc{}()), \top{SortS{}}()), \not{SortS{}}(Lbld{}()))",
        C13,
    );
    rewrites(
        r"\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(\not{SortS{}}(\not{SortS{}}(Lbld{}()))))",
        C13,
    );
    rewrites(
        r"\and{SortS{}}(Lblb{}(), \equals{SortS{}, SortS{}}(Lbla{}(), Lbla{}()))",
        "Lblb{}()",
    );
}

#[test]
fn spellings_that_stay_apart() {
    // Equal only under t423's one-element axioms.
    assert_ne!(
        nf(r"\and{SortS{}}(Lblc{}(), \equals{SortS{}, SortS{}}(Lbla{}(), Lblb{}()))"),
        nf(T423_SECOND)
    );
    // Equal only where f(c) has at most one element and d exactly one.
    assert_ne!(
        nf(
            r"\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(\equals{SortS{}, SortS{}}(Lblf{}(Lblc{}()), Lbld{}())))"
        ),
        nf(C13)
    );
    // No distribution of a condition over `\or`.
    stays(
        r"\and{SortS{}}(Lblt{}(), \or{SortS{}}(\ceil{SortS{}, SortS{}}(Lbla{}()), \ceil{SortS{}, SortS{}}(Lblb{}())))",
    );
}

// kk:t691-assoc-chain (1)(e): an associative application of one operand is that operand.

#[test]
fn a_one_operand_associative_application_is_its_operand() {
    // `r(\left-assoc(cat(el(b))))` and `r(el(b))` are one end, under either notation, and a list
    // holding both spellings has one final. A written end that keeps the notation has a law left
    // unapplied.
    let operand = r"Lblr{}(Lblel{}(Lblb{}()))";
    for written in [
        r"Lblr{}(\left-assoc{}(Lblcat{}(Lblel{}(Lblb{}()))))",
        r"Lblr{}(\right-assoc{}(Lblcat{}(Lblel{}(Lblb{}()))))",
    ] {
        rewrites(written, operand);
        assert_eq!(end(&[written]), end(&[operand]), "{written}");
        assert_eq!(end(&[written, operand]), end(&[operand]), "{written}");
        assert!(!normal_end(&[written]), "{written}");
    }
    assert!(normal_end(&[operand]));
    // Nested ones collapse whole.
    rewrites(
        r"\left-assoc{}(Lblcat{}(\right-assoc{}(Lblg{}(Lblel{}(Lblb{}())))))",
        r"Lblel{}(Lblb{}())",
    );
    // Two operands are kept, and so is none ((1)(f): no pattern, which validity refuses).
    stays(r"Lblr{}(\left-assoc{}(Lblcat{}(Lblel{}(Lblb{}()), Lblel{}(Lblc{}()))))");
    stays(r"Lblr{}(\left-assoc{}(Lblcat{}()))");

    // The law is taken before the others, which read the operand it exposes. A1:
    rewrites(
        r"\and{SortS{}}(\left-assoc{}(Lblg{}(\and{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}())))), \not{SortS{}}(Lblc{}()))",
        r"\and{SortS{}}(Lbla{}(), \not{SortS{}}(Lblb{}()), \not{SortS{}}(Lblc{}()))",
    );
    // E1, then A2:
    rewrites(
        r"\and{SortS{}}(Lblb{}(), \equals{SortS{}, SortS{}}(\left-assoc{}(Lblg{}(Lbla{}())), Lbla{}()))",
        "Lblb{}()",
    );
    // The list stage splits an `\or` final the law exposes:
    assert_eq!(
        end(&[r"\right-assoc{}(Lblg{}(\or{SortS{}}(Lblp{}(), Lblq{}())))"]),
        end(&["Lblp{}()", "Lblq{}()"])
    );
    // C flattens and orders a nest the law exposes with the nest around it:
    let laws = collection_laws();
    let exposed = format!(
        r"Lbl'Unds'Set'Unds'{{}}(\left-assoc{{}}(Lbl'Unds'Set'Unds'{{}}({})), {})",
        set(3, 2),
        set_item(1)
    );
    let expected = format!("Lbl'Unds'Set'Unds'{{}}({}, {})", set_item(1), set(2, 3));
    assert_eq!(nf_with(&laws, &parsed(&exposed)), parsed(&expected));
}

// The list stage.

fn end(texts: &[&str]) -> Vec<Pattern> {
    let finals: Vec<Pattern> = texts.iter().map(|text| parsed(text)).collect();
    let start = start_holding(&finals);
    let normal = normalize_end(&sort("SortS"), &finals, &start, &no_laws()).unwrap();
    assert_eq!(
        normalize_end(&sort("SortS"), &normal, &start, &no_laws()).unwrap(),
        normal,
        "the normal form of {texts:?} is no fixed point"
    );
    assert!(
        is_normal_end(&sort("SortS"), &normal, &start, &no_laws()).unwrap(),
        "the normal form of {texts:?} is no normal end"
    );
    normal
}

#[test]
fn the_list_splits_a_disjunction_into_finals() {
    assert_eq!(
        end(&[r"\or{SortS{}}(Lblp{}(), Lblq{}())"]),
        end(&["Lblp{}()", "Lblq{}()"])
    );
    // An `\or` at another sort is not split.
    assert_eq!(end(&[r"\or{SortT{}}(Lblp{}(), Lblq{}())"]).len(), 1);
}

#[test]
fn the_list_drops_bottom_and_merges_duplicates() {
    assert_eq!(
        end(&["Lblp{}()", r"\bottom{SortS{}}()"]),
        end(&["Lblp{}()"])
    );
    assert_eq!(end(&["Lblp{}()", "Lblp{}()"]), end(&["Lblp{}()"]));
    // Duplicates after their normal form.
    assert_eq!(
        end(&[
            C13,
            r"\and{SortS{}}(\not{SortS{}}(Lbld{}()), Lblf{}(Lblc{}()))"
        ]),
        end(&[C13])
    );
    // A `\bottom` of another sort is kept.
    assert_eq!(end(&["Lblp{}()", r"\bottom{SortT{}}()"]).len(), 2);
    assert_eq!(end(&[r"\bottom{SortS{}}()"]), Vec::<Pattern>::new());
}

#[test]
fn the_list_order_does_not_count() {
    assert_eq!(
        end(&["Lblq{}()", "Lblp{}()"]),
        end(&["Lblp{}()", "Lblq{}()"])
    );
    assert_eq!(
        end(&["Lblp{}(Y:SortS{})", "Lblp{}(X:SortS{})"]),
        end(&["Lblp{}(X:SortS{})", "Lblp{}(Y:SortS{})"])
    );
}

// The shape check.

fn shape(texts: &[&str]) -> Option<ShapeViolation> {
    let finals: Vec<Pattern> = texts.iter().map(|text| parsed(text)).collect();
    end_shape_violation(&sort("SortS"), &finals)
}

fn kind(texts: &[&str]) -> Option<ShapeViolationKind> {
    shape(texts).map(|violation| violation.kind)
}

#[test]
fn shapes_that_hold() {
    assert_eq!(
        kind(&["Lblp{}()", "X:SortS{}", r#"\dv{SortS{}}("1")"#]),
        None
    );
    assert_eq!(kind(&[T423_FIRST, T423_SECOND, C13]), None);
    // A `\dv` state after its conditions: classified by kind, not position.
    assert_eq!(
        kind(&[r#"\and{SortS{}}(\not{SortS{}}(Lbld{}()), \dv{SortS{}}("1"))"#]),
        None
    );
    // An `\or` of predicates is a condition.
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblt{}(), \or{SortS{}}(\ceil{SortS{}, SortS{}}(Lbla{}()), \not{SortS{}}(\equals{SortS{}, SortS{}}(Lbla{}(), Lblb{}()))))"
        ]),
        None
    );
    // W1 with variables: `\not{S}` of `\exists` binders over a term is a condition (a8's
    // amendment of 2026-11-28), with one binder or a run of them.
    assert_eq!(kind(&[W1_X]), None);
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, \exists{SortS{}}(Y:SortS{}, Lblg{}(X:SortS{}, Y:SortS{})))))"
        ]),
        None
    );
}

// The renaming of the list stage (a8's question 4: exactness is after the canonical form's
// alpha-normalisation and order of adjacent `\exists`).

const W1_X: &str =
    r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{}))))";
const W1_Y: &str =
    r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(Y:SortS{}, Lblf{}(Y:SortS{}))))";

#[test]
fn two_w1_finals_differing_in_the_bound_name_are_one_end() {
    assert_ne!(parsed(W1_X), parsed(W1_Y));
    assert_eq!(end(&[W1_X]), end(&[W1_Y]));
    assert_eq!(end(&[W1_X, W1_Y]).len(), 1);
    // The per-final laws keep the written names; only the list stage renames.
    stays(W1_X);
}

#[test]
fn the_renaming_follows_the_order_the_laws_give() {
    // Two untaken rules, their conditions written in either order and with other bound names:
    // the names follow A4's order, not the written one.
    let one = r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{}))), \not{SortS{}}(\exists{SortS{}}(Y:SortS{}, Lblg{}(Y:SortS{}))))";
    let other = r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(Z:SortS{}, Lblg{}(Z:SortS{}))), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{}))))";
    assert_eq!(end(&[one]), end(&[other]));
    // Adjacent `\exists` binders in either order.
    let xy = r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, \exists{SortS{}}(Y:SortS{}, Lblg{}(Y:SortS{}, X:SortS{})))))";
    let yx = r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(Y:SortS{}, \exists{SortS{}}(X:SortS{}, Lblg{}(Y:SortS{}, X:SortS{})))))";
    assert_eq!(end(&[xy]), end(&[yx]));
}

#[test]
fn adjacent_exists_are_ordered_before_a4_reads_its_keys() {
    // The first condition's run in its two binder orders. A4's key reads it as
    // `\exists V0 . \exists V1 . g(V1, V0)` written one way and `... g(V0, V1)` the other, which
    // order against the second condition apart; ordered inside the pass, both are the second.
    let second = r"\not{SortS{}}(\exists{SortS{}}(X:SortS{}, \exists{SortS{}}(Y:SortS{}, Lblg{}(X:SortS{}, Lblb{}()))))";
    let xy = format!(
        r"\and{{SortS{{}}}}(Lblp{{}}(), \not{{SortS{{}}}}(\exists{{SortS{{}}}}(X:SortS{{}}, \exists{{SortS{{}}}}(Y:SortS{{}}, Lblg{{}}(Y:SortS{{}}, X:SortS{{}})))), {second})"
    );
    let yx = format!(
        r"\and{{SortS{{}}}}(Lblp{{}}(), \not{{SortS{{}}}}(\exists{{SortS{{}}}}(Y:SortS{{}}, \exists{{SortS{{}}}}(X:SortS{{}}, Lblg{{}}(Y:SortS{{}}, X:SortS{{}})))), {second})"
    );
    assert_eq!(nf(&xy), nf(&yx));
    assert_eq!(end(&[&xy]), end(&[&yx]));
}

#[test]
fn a_bound_name_reused_across_conditions_stays_apart() {
    // The limit of the canonical form's renaming, reused unchanged: it renames by kind, name and
    // sort over the whole final, not per binder, so one name bound twice is one new name and two
    // names are two. These two spellings of one set normalise apart.
    let reused = r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{}))), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblg{}(X:SortS{}))))";
    let distinct = r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{}))), \not{SortS{}}(\exists{SortS{}}(Y:SortS{}, Lblg{}(Y:SortS{}))))";
    assert_ne!(end(&[reused]), end(&[distinct]));
}

#[test]
fn the_renaming_reads_each_final_on_its_own() {
    // A free variable is the start's, one variable across every final (a8, 2026-11-30): it keeps
    // its name, so two finals over two start variables stay two, and a start variable shared by
    // two finals is not read as two.
    assert_eq!(
        end(&["Lblp{}(X:SortS{})", "Lblp{}(Y:SortS{})"]),
        vec![parsed("Lblp{}(X:SortS{})"), parsed("Lblp{}(Y:SortS{})")]
    );
    assert_ne!(
        end(&["Lblp{}(X:SortS{})", "Lblq{}(X:SortS{})"]),
        end(&["Lblp{}(X:SortS{})", "Lblq{}(Y:SortS{})"])
    );
    // A bound variable is local to its final and renamed there alone, so two finals that differ
    // by a renaming of their binders are one.
    assert_eq!(
        end(&[
            r"\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{}))",
            r"\exists{SortS{}}(Y:SortS{}, Lblp{}(Y:SortS{}))"
        ]),
        end(&[r"\exists{SortS{}}(Z:SortS{}, Lblp{}(Z:SortS{}))"])
    );
    // A disjunct of a split `\or` is a final of its own.
    assert_eq!(
        end(&[r"\or{SortS{}}(Lblp{}(X:SortS{}), Lblq{}(Y:SortS{}))"]),
        end(&["Lblp{}(X:SortS{})", "Lblq{}(Y:SortS{})"])
    );
}

#[test]
fn shapes_that_fail() {
    assert_eq!(
        shape(&["Lblp{}()", r"\bottom{SortS{}}()"]),
        Some(ShapeViolation {
            index: 1,
            kind: ShapeViolationKind::Bottom
        })
    );
    assert_eq!(
        kind(&[r"\or{SortS{}}(Lblp{}(), Lblq{}())"]),
        Some(ShapeViolationKind::Disjunction)
    );
    // An `\exists` over a pattern with no term is no final: the shape under the binders is the
    // shape of a final (a8, 2026-12-12, ENDFIX).
    assert_eq!(
        kind(&[r"\exists{SortS{}}(X:SortS{}, \ceil{SortS{}, SortS{}}(Lblf{}(X:SortS{})))"]),
        Some(ShapeViolationKind::NotTermOrConjunction)
    );
    assert_eq!(
        kind(&[r"\ceil{SortS{}, SortS{}}(Lbla{}())"]),
        Some(ShapeViolationKind::NotTermOrConjunction)
    );
    assert_eq!(
        kind(&[r"\and{SortT{}}(Lblp{}(), \not{SortT{}}(Lbla{}()))"]),
        Some(ShapeViolationKind::ConjunctionSort {
            found: sort("SortT")
        })
    );
    assert_eq!(
        kind(&[r"\and{SortS{}}(\not{SortS{}}(Lbla{}()), \ceil{SortS{}, SortS{}}(Lblb{}()))"]),
        Some(ShapeViolationKind::NoState)
    );
    assert_eq!(
        kind(&[r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(Lbla{}()), Lblq{}())"]),
        Some(ShapeViolationKind::SeveralStates {
            first: 0,
            operand: 2
        })
    );
    // An `\or` that holds a term, where the state would stand.
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \or{SortS{}}(Lblq{}(), \ceil{SortS{}, SortS{}}(Lbla{}())))"
        ]),
        Some(ShapeViolationKind::NotCondition { operand: 1 })
    );
    // `\not` of a pattern that is neither a term nor a predicate.
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\and{SortS{}}(Lbla{}(), \ceil{SortS{}, SortS{}}(Lblb{}()))))"
        ]),
        Some(ShapeViolationKind::NotCondition { operand: 1 })
    );
    // A mixed `\or` of a predicate and `\not` of a term is no condition: `\not` of a term is one
    // only as the operand itself (a8, 2026-11-28), with or without `\exists` binders.
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \or{SortS{}}(\ceil{SortS{}, SortS{}}(Lbla{}()), \not{SortS{}}(Lblb{}())))"
        ]),
        Some(ShapeViolationKind::NotCondition { operand: 1 })
    );
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \or{SortS{}}(\ceil{SortS{}, SortS{}}(Lbla{}()), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{})))))"
        ]),
        Some(ShapeViolationKind::NotCondition { operand: 1 })
    );
    // `\exists` binders over no term under the `\not`.
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, \and{SortS{}}(Lblf{}(X:SortS{}), \ceil{SortS{}, SortS{}}(Lbla{}())))))"
        ]),
        Some(ShapeViolationKind::NotCondition { operand: 1 })
    );
    // An `\exists` under the `\not` at another sort.
    assert_eq!(
        kind(&[
            r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\exists{SortT{}}(X:SortS{}, Lblf{}(X:SortS{}))))"
        ]),
        Some(ShapeViolationKind::ConditionSort { operand: 1 })
    );
    // Ill-sorted conditions.
    assert_eq!(
        kind(&[r"\and{SortS{}}(Lblp{}(), \ceil{SortS{}, SortT{}}(Lbla{}()))"]),
        Some(ShapeViolationKind::ConditionSort { operand: 1 })
    );
    assert_eq!(
        kind(&[r"\and{SortS{}}(Lblp{}(), \not{SortT{}}(Lbla{}()))"]),
        Some(ShapeViolationKind::ConditionSort { operand: 1 })
    );
    assert_eq!(
        kind(&[r"\and{SortS{}}(Lblp{}(), \not{SortS{}}(\ceil{SortS{}, SortT{}}(Lbla{}())))"]),
        Some(ShapeViolationKind::ConditionSort { operand: 1 })
    );
}

// nf ∘ nf = nf over a generated set.

/// A pattern of depth at most `depth` drawn from `seed`, over the sorts S and T, the constants
/// a and b, the unary g, the variables X and Y, every connective the laws read, and `\exists`.
fn generated(seed: &mut u64, depth: u32) -> Pattern {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    let pick = (*seed >> 33) % if depth == 0 { 6 } else { 15 };
    let other = (*seed >> 20).is_multiple_of(5);
    let s = || {
        if other { sort("SortT") } else { sort("SortS") }
    };
    let constant = |name: &str| Pattern::Application {
        symbol: Symbol {
            name: name.to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments: Vec::new(),
    };
    let variable = |name: &str| {
        Pattern::Variable(Variable {
            kind: VariableKind::Element,
            name: name.to_owned(),
            sort: sort("SortS"),
        })
    };
    match pick {
        0 => constant("Lbla"),
        1 => constant("Lblb"),
        2 => variable("X"),
        3 => variable("Y"),
        4 => Pattern::Top { sort: s() },
        5 => Pattern::Bottom { sort: s() },
        6 => Pattern::Application {
            symbol: Symbol {
                name: "Lblg".to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: vec![generated(seed, depth - 1)],
        },
        7..=10 => {
            let sort = s();
            let count = (*seed >> 40) % 4;
            let arguments = (0..count).map(|_| generated(seed, depth - 1)).collect();
            if pick % 2 == 1 {
                Pattern::And { sort, arguments }
            } else {
                Pattern::Or { sort, arguments }
            }
        }
        11 => Pattern::Not {
            sort: s(),
            argument: Box::new(generated(seed, depth - 1)),
        },
        12 => Pattern::Ceil {
            operand_sort: Box::new(sort("SortS")),
            result_sort: s(),
            argument: Box::new(generated(seed, depth - 1)),
        },
        13 => {
            let bound = Variable {
                kind: VariableKind::Element,
                name: if other { "Y" } else { "X" }.to_owned(),
                sort: sort("SortS"),
            };
            Pattern::Exists {
                sort: s(),
                variable: Box::new(bound),
                body: Box::new(generated(seed, depth - 1)),
            }
        }
        _ => Pattern::Equals {
            operand_sort: Box::new(sort("SortS")),
            result_sort: s(),
            left: Box::new(generated(seed, depth - 1)),
            right: Box::new(generated(seed, depth - 1)),
        },
    }
}

#[test]
fn the_normal_form_is_a_fixed_point_of_generated_patterns() {
    let laws = no_laws();
    let mut seed = 0x00c0_ffee;
    let mut finals = Vec::new();
    for _ in 0..4000 {
        let pattern = generated(&mut seed, 4);
        nf_with(&laws, &pattern);
        finals.push(pattern);
    }
    for chunk in finals.chunks(5) {
        let start = start_holding(chunk);
        let normal = normalize_end(&sort("SortS"), chunk, &start, &laws).unwrap();
        assert_eq!(
            normalize_end(&sort("SortS"), &normal, &start, &laws).unwrap(),
            normal
        );
        assert!(is_normal_end(&sort("SortS"), &normal, &start, &laws).unwrap());
    }
}

// Finals bound by `\exists` (a8, 2026-12-12, ENDFIX): `\exists{S}(x1, ... \exists{S}(xn, F))`, F
// of the shape of a final and each xi occurring in F, denotes the union over the xi's valuations.

/// c5520's final: the rule's variable X read by the state e(X) and by the condition.
const BOUND_STATE: &str = r#"\exists{SortS{}}(X:SortN{}, \and{SortS{}}(Lble{}(X:SortN{}), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblc{}(X:SortN{}), Lblc{}(\dv{SortN{}}("1"))))))"#;

#[test]
fn a_final_bound_by_exists_has_the_shape() {
    assert_eq!(kind(&[r"\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{}))"]), None);
    assert_eq!(kind(&[BOUND_STATE]), None);
    // Nested binders, each occurring in the pattern under it.
    assert_eq!(
        kind(&[
            r"\exists{SortS{}}(X:SortN{}, \exists{SortS{}}(Y:SortN{}, \and{SortS{}}(Lblp{}(X:SortN{}), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblc{}(X:SortN{}), Lblc{}(Y:SortN{}))))))"
        ]),
        None
    );
    // Beside closed finals and W1's cut.
    assert_eq!(
        kind(&[
            "Lbld{}()",
            BOUND_STATE,
            r"\exists{SortS{}}(X:SortN{}, \and{SortS{}}(Lblp{}(X:SortN{}), \not{SortS{}}(\exists{SortS{}}(Y:SortN{}, Lblc{}(Y:SortN{})))))"
        ]),
        None
    );
    // The normal form keeps the prefix, and the written final is a fixed point up to the names of
    // its binders.
    assert!(normal_end(&[BOUND_STATE]));
    assert_eq!(
        end(&[BOUND_STATE]),
        end(&[
            r#"\exists{SortS{}}(Z:SortN{}, \and{SortS{}}(\ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblc{}(\dv{SortN{}}("1")), Lblc{}(Z:SortN{}))), Lble{}(Z:SortN{})))"#
        ])
    );
}

#[test]
fn a_binder_not_in_its_body_or_at_another_sort_fails_the_shape() {
    assert_eq!(
        kind(&[r"\exists{SortS{}}(X:SortS{}, Lblp{}())"]),
        Some(ShapeViolationKind::VacuousBinder {
            variable: "X".to_owned()
        })
    );
    assert_eq!(
        kind(&[r"\exists{SortS{}}(X:SortS{}, \exists{SortS{}}(Y:SortS{}, Lblp{}(X:SortS{})))"]),
        Some(ShapeViolationKind::VacuousBinder {
            variable: "Y".to_owned()
        })
    );
    // A binder its own name shadows below occurs nowhere free under it.
    assert_eq!(
        kind(&[r"\exists{SortS{}}(X:SortS{}, \exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})))"]),
        Some(ShapeViolationKind::VacuousBinder {
            variable: "X".to_owned()
        })
    );
    // Nor does one a condition binds again.
    assert_eq!(
        kind(&[
            r"\exists{SortS{}}(X:SortS{}, \and{SortS{}}(Lblp{}(), \ceil{SortS{}, SortS{}}(\exists{SortS{}}(X:SortS{}, Lblf{}(X:SortS{})))))"
        ]),
        Some(ShapeViolationKind::VacuousBinder {
            variable: "X".to_owned()
        })
    );
    // A variable of the same name at another sort is another variable.
    assert_eq!(
        kind(&[r"\exists{SortS{}}(X:SortS{}, Lblp{}(X:SortT{}))"]),
        Some(ShapeViolationKind::VacuousBinder {
            variable: "X".to_owned()
        })
    );
    assert_eq!(
        kind(&[r"\exists{SortT{}}(X:SortS{}, Lblp{}(X:SortS{}))"]),
        Some(ShapeViolationKind::BinderSort {
            found: sort("SortT")
        })
    );
    // The body is held to the shape of a final.
    assert_eq!(
        kind(&[r"\exists{SortS{}}(X:SortS{}, \or{SortS{}}(Lblp{}(X:SortS{}), Lblq{}(X:SortS{})))"]),
        Some(ShapeViolationKind::Disjunction)
    );
    assert_eq!(
        kind(&[
            r"\exists{SortS{}}(X:SortS{}, \and{SortS{}}(Lblp{}(X:SortS{}), Lblq{}(X:SortS{})))"
        ]),
        Some(ShapeViolationKind::SeveralStates {
            first: 0,
            operand: 1
        })
    );
}

/// c6301's final, k(h(concat(elem(X), F))) => e(F) at the start s: F is read by the state, X by
/// the condition alone. Its spellings, the binder of X written outermost (in either order with
/// F's), as an operand around the `\ceil`, and inside the `\ceil`.
const C6301_OUTERMOST: &str = r"\exists{SortS{}}(X:SortN{}, \exists{SortS{}}(F:SortT{}, \and{SortS{}}(Lble{}(F:SortT{}), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblk{}(Lblh{}(Lblconcat{}(Lblelem{}(X:SortN{}), F:SortT{}))), Lbls{}())))))";
const C6301_OUTERMOST_SWAPPED: &str = r"\exists{SortS{}}(F:SortT{}, \exists{SortS{}}(X:SortN{}, \and{SortS{}}(Lble{}(F:SortT{}), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblk{}(Lblh{}(Lblconcat{}(Lblelem{}(X:SortN{}), F:SortT{}))), Lbls{}())))))";
const C6301_AROUND_CEIL: &str = r"\exists{SortS{}}(F:SortT{}, \and{SortS{}}(Lble{}(F:SortT{}), \exists{SortS{}}(X:SortN{}, \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblk{}(Lblh{}(Lblconcat{}(Lblelem{}(X:SortN{}), F:SortT{}))), Lbls{}())))))";
const C6301_INSIDE_CEIL: &str = r"\exists{SortS{}}(F:SortT{}, \and{SortS{}}(Lble{}(F:SortT{}), \ceil{SortS{}, SortS{}}(\exists{SortS{}}(X:SortN{}, \and{SortS{}}(Lblk{}(Lblh{}(Lblconcat{}(Lblelem{}(X:SortN{}), F:SortT{}))), Lbls{}())))))";

#[test]
fn a_variable_a_condition_alone_reads_is_bound_outermost() {
    // One spelling is admitted (a8, 2026-12-12): the binder outermost, in either order, which
    // the normal form makes one.
    assert_eq!(kind(&[C6301_OUTERMOST]), None);
    assert_eq!(kind(&[C6301_OUTERMOST_SWAPPED]), None);
    assert_eq!(end(&[C6301_OUTERMOST]), end(&[C6301_OUTERMOST_SWAPPED]));
    // The other two denote the same in every model, and the normal form keeps them apart from
    // it, so the shape refuses them: an `\exists` operand is no condition, and under a prefix
    // a `\ceil` of an `\exists` is refused.
    assert_eq!(
        kind(&[C6301_AROUND_CEIL]),
        Some(ShapeViolationKind::NotCondition { operand: 1 })
    );
    assert_eq!(
        kind(&[C6301_INSIDE_CEIL]),
        Some(ShapeViolationKind::InnerBinder { operand: 1 })
    );
    assert_ne!(end(&[C6301_OUTERMOST]), end(&[C6301_INSIDE_CEIL]));
    // Under `\not` the binder cannot stand outermost, so a `\not` of a `\ceil` of an
    // `\exists` stays a condition under a prefix.
    assert_eq!(
        kind(&[
            r"\exists{SortS{}}(F:SortT{}, \and{SortS{}}(Lble{}(F:SortT{}), \not{SortS{}}(\ceil{SortS{}, SortS{}}(\exists{SortS{}}(X:SortN{}, Lblc{}(X:SortN{}))))))"
        ]),
        None
    );
}

/// The open residue (reported to a8): at a closed state, a predicate binding its own variable
/// inside the `\ceil` (W2's spelling at c5621) and the same variable bound in a prefix are both
/// admitted, and the normal form keeps them apart.
#[test]
fn a_closed_state_admits_the_binder_inside_the_ceil_and_in_a_prefix() {
    let inside = r#"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\exists{SortS{}}(X:SortN{}, \and{SortS{}}(Lblgo{}(X:SortN{}), Lblgo{}(\dv{SortN{}}("1"))))))"#;
    let prefix = r#"\exists{SortS{}}(X:SortN{}, \and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblgo{}(X:SortN{}), Lblgo{}(\dv{SortN{}}("1"))))))"#;
    assert_eq!(kind(&[inside]), None);
    assert_eq!(kind(&[prefix]), None);
    assert_ne!(end(&[inside]), end(&[prefix]));
}
