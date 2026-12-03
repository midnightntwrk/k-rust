//! Two equations of one function guarded by `a >Int b` and by `a ==Int b`, with `a` and `b`
//! applications of total Int functions whose one value the definition states in a written F1
//! sentence: the shape of `worseEv`'s rank rule beside its one-rank rules
//! (krs/semantics/kore/native/kore.k, `evRank(E1) >Int evRank(E2)` beside
//! `evRank(E1) ==Int evRank(E2)`). Both comparisons are required true, so each holds of every
//! element of its operands, and `>Int` and `==Int` are never true together: the conjunction holds
//! on no instance, whatever number of elements `a` and `b` denote.
//!
//! The simplifier rewrites `a ==Int b` required true into the ML `\equals(a, b)`, equality of the
//! sets `a` and `b` denote, and the integer readers read a positive `\equals` as one valuation
//! only over terms of one element (KEQUAL-6), or as the linear arithmetic's lone witness
//! (KEQUAL-9, a8 2026-12-03): the one such conjunct over terms of several elements, its sides
//! naming no subterm of several elements twice between them, beside conjuncts that hold of every
//! element. Over an argument holding the constructor `mk`, whose at most one value rests on
//! kk:t400-ctor-functional's `one-value` (a written F1 of `mk` states its at-least part alone),
//! the critical-pair check withholds that reading; before KEQUAL-9 the pair was left open
//! (EVRANK), and it is now refuted asking nothing. These tests pin that, with the causes.

use super::{encoding, head_free, int, int_equation_requiring, pairs, term};
use crate::{
    confluence::{CheckScope, UnjoinedReason},
    definition::BackendDefinition,
    rule::Predicate,
};

/// `eqInt`, the total Int functions `r` and `s` with their written F1 sentences, the total
/// `rk : S -> Int` with its F1, and, where `constructor_f1`, the F1 of the constructor `mk`.
fn ranks(constructor_f1: bool, equations: &str) -> BackendDefinition {
    let mk_f1 = if constructor_f1 {
        r"axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, mk{}(K0:SortInt{}))) [functional{}()]"
    } else {
        ""
    };
    head_free(&format!(
        r#"hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
            [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
        hooked-symbol addInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
            [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
        symbol r{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
        symbol s{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
        symbol rk{{}}(SortS{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
        axiom{{R}} \exists{{R}}(V:SortInt{{}}, \equals{{SortInt{{}}, R}}(V:SortInt{{}}, r{{}}(K0:SortInt{{}}))) [functional{{}}()]
        axiom{{R}} \exists{{R}}(V:SortInt{{}}, \equals{{SortInt{{}}, R}}(V:SortInt{{}}, s{{}}(K0:SortInt{{}}))) [functional{{}}()]
        axiom{{R}} \exists{{R}}(V:SortInt{{}}, \equals{{SortInt{{}}, R}}(V:SortInt{{}}, rk{{}}(K0:SortS{{}}))) [functional{{}}()]
        {mk_f1}
        {equations}"#
    ))
}

/// The two equations of `f` guarded by `left >Int right` and by `left ==Int right`.
fn rank_pair(left: &str, right: &str) -> String {
    format!(
        "{} {}",
        int_equation_requiring(
            "f",
            &encoding(&format!("gtInt{{}}({left}, {right})")),
            &int(1),
            "rank"
        ),
        int_equation_requiring(
            "f",
            &encoding(&format!("eqInt{{}}({left}, {right})")),
            &int(2),
            "one-rank"
        ),
    )
}

/// Whether `predicate` holds, at any depth of its conjunctions, a positive ML `\equals` of two
/// Int terms (the simplifier's rewrite of `==Int` required true).
fn holds_int_equals(definition: &BackendDefinition, predicate: &Predicate) -> bool {
    let int = term(definition, "s{}(X:SortInt{})").sort();
    match predicate {
        Predicate::Equals(left, right) => left.sort() == int && right.sort() == int,
        Predicate::And(items) => items.iter().any(|item| holds_int_equals(definition, item)),
        _ => false,
    }
}

/// The verdict of the one pair of `definition` in the full check: refuted, or the reason it is
/// not joined, with whether its conditions hold the rewritten `\equals`.
fn verdict(definition: &BackendDefinition) -> Result<(), (UnjoinedReason, bool)> {
    let all = definition.value_claims_in_scope(CheckScope::All);
    let counts = all.counts();
    assert_eq!(counts.pairs, 1, "{counts:?}");
    if counts.refuted == 1 {
        return Ok(());
    }
    let found = pairs(&all);
    assert_eq!(found.len(), 1, "{:?}", all.unjoined());
    let rewritten = found[0]
        .conditions
        .as_ref()
        .is_some_and(|conditions| holds_int_equals(definition, conditions));
    Err((found[0].reason.clone(), rewritten))
}

/// Over applications to a variable, every term is one element asking nothing: refuted.
#[test]
fn rank_comparisons_over_total_functions_of_a_variable_are_refuted() {
    let definition = ranks(false, &rank_pair("r{}(X0:SortInt{})", "s{}(X0:SortInt{})"));
    assert_eq!(verdict(&definition), Ok(()));
}

/// Over an argument holding `mk`, with or without `mk`'s F1, on one side or both, the pair is
/// refuted: the rewritten `\equals` is the lone witness (KEQUAL-9; EVRANK pinned it open).
#[test]
fn rank_comparisons_over_a_constructor_argument_are_refuted() {
    for (constructor_f1, left, right) in [
        (false, "rk{}(mk{}(X0:SortInt{}))", "s{}(X0:SortInt{})"),
        (true, "rk{}(mk{}(X0:SortInt{}))", "s{}(X0:SortInt{})"),
        (
            true,
            "rk{}(mk{}(X0:SortInt{}))",
            "rk{}(mk{}(r{}(X0:SortInt{})))",
        ),
    ] {
        let definition = ranks(constructor_f1, &rank_pair(left, right));
        assert_eq!(
            verdict(&definition),
            Ok(()),
            "{constructor_f1} {left} {right}"
        );
    }
}

/// The cause at the conditions: in the check's withholding scope, the guards in their Bool form
/// (`\equals(gtInt(a, b), true)` beside `\equals(eqInt(a, b), true)`) and the rewritten form
/// (`\equals(a, b)` for the second) are both refuted reading nothing, and so is the rewritten
/// form in a default-mode scope: the lone witness asks no `one-value`. The contrast differing in
/// the cause: `a` naming the constructor's argument subterm once more on the other side
/// (`\equals(rk(mk(X)), rk(mk(X)) +Int s(X))`, `rk(mk(X))` twice) is not read as a lone witness,
/// so the check leaves it open and a default scope refutes it taking `one-value`.
#[test]
fn the_rewritten_equality_is_a_lone_witness_asking_nothing() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let d = ranks(true, "");
    let a = "rk{}(mk{}(X:SortInt{}))";
    let b = "s{}(X:SortInt{})";
    let t = |source: &str| term(&d, source);
    let truth = || t(r#"\dv{SortBool{}}("true")"#);
    let greater = Predicate::Equals(t(&format!("gtInt{{}}({a}, {b})")), truth());
    let bool_form = [
        greater.clone(),
        Predicate::Equals(t(&format!("eqInt{{}}({a}, {b})")), truth()),
    ];
    let rewritten = [greater, Predicate::Equals(t(a), t(b))];
    // Holds at `a` all of Int and `b` = {1}; of one valuation, `b` = 0 and `b` > 0.
    let named_twice = [
        Predicate::Equals(t(a), t(&format!("addInt{{}}({a}, {b})"))),
        Predicate::Equals(
            t(&format!(r#"gtInt{{}}({b}, \dv{{SortInt{{}}}}("0"))"#)),
            truth(),
        ),
    ];
    let refuted = |conjuncts: &[Predicate]| super::super::conditions::contradictory(&d, conjuncts);
    {
        let check = ReadingScope::withholding_outside_runs();
        assert!(refuted(&bool_form), "the check, the Bool form");
        assert!(refuted(&rewritten), "the check, the rewritten form");
        assert!(!refuted(&named_twice), "the check, named twice");
        assert!(check.readings().is_empty());
        assert_eq!(check.opened(), None);
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(refuted(&rewritten), "default, the rewritten form");
        assert!(scope.readings().is_empty(), "{:?}", scope.readings());
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(refuted(&named_twice), "default, named twice");
    // t400's `one-value` with t397's `functional-axiom`, the readings the rewritten form took
    // in a default scope before KEQUAL-9.
    assert_eq!(
        scope.readings(),
        [
            crate::open_point::ONE_VALUE,
            crate::open_point::FUNCTIONAL_AXIOM
        ]
    );
}
