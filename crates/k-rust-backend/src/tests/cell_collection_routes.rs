//! The registry row `cell-below-its-collection` (kk:t260-cell-collection-subsort, decided
//! `one-cell-collection`) makes `inj{C, Y}(c)` the collection of the one instance `c`. Where the
//! definition builds that collection the two forms never coexist; where it does not (here a Map
//! collection with no key equation, so `acct(ida(), bal())` keeps its injection), the routes that
//! compare two injections by the sort order alone (`match_injection_equality`: simplify, KEQUAL,
//! definedness, the unifier) must not refute an instance's injection against its collection's.
//! Each route is shown leaving that pair undecided, with the contrast that it still separates the
//! instance's injection from an injection of a sort that shares no value with the collection. A
//! ground kept injection is not constructor-like, so the context-free truth of an equation
//! (`rewrite::predicates::predicate_truth`) leaves it undecided against its collection too.

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    definedness::terms_apart,
    definition::BackendDefinition,
    matching::{InjectionEquality, match_injection_equality},
    rewrite::{Truth, predicates_truth},
    rule::Predicate,
    simplify::{SimplificationOptions, simplify_predicate_with_solver},
    smt::NoSolver,
    term::{Term, TermKind},
};

/// A `Map` cell collection `<accts>` of `<acct>` instances keyed by `IdCell`, with no key
/// equation, beside `Int`, all below `KItem`.
const SOURCE: &str = r#"[]
module MAIN
  sort SortKItem{} []
  sort SortIdCell{} []
  sort SortBalCell{} []
  sort SortAcctCell{} []
  sort SortAcctsCell{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol ida{}() : SortIdCell{} [constructor{}(), functional{}()]
  symbol bal{}() : SortBalCell{} [constructor{}(), functional{}()]
  symbol acct{}(SortIdCell{}, SortBalCell{}) : SortAcctCell{}
    [constructor{}(), functional{}(), injective{}(), cell{}()]
  symbol accts{}(SortAcctCellMap{}) : SortAcctsCell{}
    [constructor{}(), functional{}(), injective{}(), cell{}()]
  hooked-sort SortAcctCellMap{}
    [hook{}("MAP.Map"), unit{}(acctMapUnit{}()), element{}(acctMapItem{}()),
     concat{}(acctMapConcat{}())]
  hooked-symbol acctMapUnit{}() : SortAcctCellMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol acctMapItem{}(SortIdCell{}, SortAcctCell{}) : SortAcctCellMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol acctMapConcat{}(SortAcctCellMap{}, SortAcctCellMap{}) : SortAcctCellMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  axiom{R} \exists{R}(Value:SortAcctCellMap{},
      \equals{SortAcctCellMap{}, R}(Value:SortAcctCellMap{}, inj{SortAcctCell{}, SortAcctCellMap{}}(From:SortAcctCell{})))
      [subsort{SortAcctCell{}, SortAcctCellMap{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortAcctCell{}, SortKItem{}}(From:SortAcctCell{})))
      [subsort{SortAcctCell{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortAcctCellMap{}, SortKItem{}}(From:SortAcctCellMap{})))
      [subsort{SortAcctCellMap{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
endmodule []
"#;

fn term(definition: &BackendDefinition, source: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(source).expect("the term parses"), &[])
        .expect("the term internalizes")
}

/// The definition, the kept instance injection `inj{AcctCell, KItem}(acct(ida(), bal()))`, its
/// one-instance map's injection, and `inj{Int, KItem}(1)`.
fn fixture() -> (BackendDefinition, Term, Term, Term) {
    let definition = BackendDefinition::internalize(
        &parse_definition(SOURCE).expect("the definition parses"),
        "MAIN",
    )
    .expect("the definition loads");
    let kept = term(
        &definition,
        "inj{SortAcctCell{}, SortKItem{}}(acct{}(ida{}(), bal{}()))",
    );
    assert!(
        matches!(kept.kind(), TermKind::Injection { .. }),
        "no key equation: the injection is kept, {kept:?}"
    );
    let map = term(
        &definition,
        "inj{SortAcctCellMap{}, SortKItem{}}(acctMapItem{}(ida{}(), acct{}(ida{}(), bal{}())))",
    );
    let int = term(
        &definition,
        r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))"#,
    );
    (definition, kept, map, int)
}

/// The shared comparison of two injections withholds at the instance and its collection, which
/// KEQUAL reads as no value (`builtin::kequal`) and the unifier as a kept equation; contrast:
/// against `Int`, which shares no value with the collection, it separates them.
#[test]
fn the_injection_comparison_withholds_at_a_cell_and_its_collection() {
    let (definition, kept, map, int) = fixture();
    let sorts = Some(definition.sort_graph());
    assert_eq!(
        match_injection_equality(sorts, &kept, &map),
        Some(InjectionEquality::Withheld)
    );
    assert_eq!(
        match_injection_equality(sorts, &map, &kept),
        Some(InjectionEquality::Withheld)
    );
    assert_eq!(
        match_injection_equality(sorts, &kept, &int),
        Some(InjectionEquality::Distinct)
    );
}

/// Definedness apartness (A) finds no witness that the kept injection and its one-instance map's
/// differ; contrast: it finds one against `inj{Int, KItem}(1)`.
#[test]
fn definedness_apartness_does_not_separate_a_cell_from_its_collection() {
    let (definition, kept, map, int) = fixture();
    let sorts = Some(definition.sort_graph());
    assert!(terms_apart(sorts, &kept, &map).is_none());
    assert!(terms_apart(sorts, &map, &kept).is_none());
    assert!(terms_apart(sorts, &kept, &int).is_some());
}

/// The simplification of `left = right` with no assumption.
fn simplified(definition: &BackendDefinition, left: &Term, right: &Term) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        &Predicate::Equals(left.clone(), right.clone()),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("no stop is armed")
    .expect("the simplification succeeds")
}

/// The simplifier does not refute the equation of a kept injection, `inj{AcctCell, KItem}(A)`,
/// and the one-instance map's injection; contrast: the equation with `inj{Int, KItem}(1)` is
/// false. The ground kept injection is
/// [`the_truth_of_a_ground_kept_injection_against_its_collection_is_withheld`]'s.
#[test]
fn the_simplifier_does_not_refute_a_cell_equal_to_its_collection() {
    let (definition, _, map, int) = fixture();
    let kept = term(
        &definition,
        "inj{SortAcctCell{}, SortKItem{}}(A:SortAcctCell{})",
    );
    assert_ne!(simplified(&definition, &kept, &map), Predicate::False);
    assert_eq!(simplified(&definition, &kept, &int), Predicate::False);
}

/// A ground kept injection, `inj{AcctCell, KItem}(acct(ida(), bal()))` (no key equation, so the
/// definition builds no map of it), is not constructor-like: it is the map `ida() |-> acct(..)`
/// written in a form that is not a normal form. So the context-free truth of an equation
/// (`rewrite::predicates::predicate_truth`, which every path condition's reader and the
/// simplifier's normalization `predicate_root_truth` use) withholds on it against its one-instance
/// map, at `KItem`, at the collection's own sort, and nested below a free constructor, and so
/// does the simplifier. Contrast: two different maps are still unequal, by both.
#[test]
fn the_truth_of_a_ground_kept_injection_against_its_collection_is_withheld() {
    let (definition, kept, map, _) = fixture();
    assert!(!kept.attributes().constructor_like, "{kept:?}");
    let other_map = term(
        &definition,
        "inj{SortAcctCellMap{}, SortKItem{}}(acctMapUnit{}())",
    );
    assert!(map.attributes().constructor_like && other_map.attributes().constructor_like);
    let nested_kept = term(
        &definition,
        "accts{}(inj{SortAcctCell{}, SortAcctCellMap{}}(acct{}(ida{}(), bal{}())))",
    );
    let nested_map = term(
        &definition,
        "accts{}(acctMapItem{}(ida{}(), acct{}(ida{}(), bal{}())))",
    );
    let nested_other = term(&definition, "accts{}(acctMapUnit{}())");
    assert!(
        !nested_kept.attributes().constructor_like,
        "the injection at the collection's own sort is kept too: {nested_kept:?}"
    );
    let truth = |left: &Term, right: &Term| {
        predicates_truth(&[Predicate::Equals(left.clone(), right.clone())])
    };
    for (left, right) in [(&kept, &map), (&nested_kept, &nested_map)] {
        assert_eq!(truth(left, right), Truth::Unknown, "{left:?} = {right:?}");
        assert_eq!(truth(right, left), Truth::Unknown, "{right:?} = {left:?}");
        // Undecided: neither refuted nor, with no stated key, established.
        for simplified in [
            simplified(&definition, left, right),
            simplified(&definition, right, left),
        ] {
            assert!(
                !matches!(simplified, Predicate::False | Predicate::True),
                "{simplified:?}"
            );
        }
    }
    for (left, right) in [(&map, &other_map), (&nested_map, &nested_other)] {
        assert_eq!(truth(left, right), Truth::False, "{left:?} = {right:?}");
        assert_eq!(simplified(&definition, left, right), Predicate::False);
    }
}
