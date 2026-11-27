//! The registry row `cell-below-its-collection` (kk:t260-cell-collection-subsort, decided
//! `one-cell-collection`) makes `inj{C, Y}(c)` the collection of the one instance `c`. Where the
//! definition builds that collection the two forms never coexist; where it does not (here a Map
//! collection with no key equation, so `acct(ida(), bal())` keeps its injection), the routes that
//! compare two injections by the sort order alone (`match_injection_equality`: simplify, KEQUAL,
//! definedness, the unifier) must not refute an instance's injection against its collection's.
//! Each route is shown leaving that pair undecided, with the contrast that it still separates the
//! instance's injection from an injection of a sort that shares no value with the collection.

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    definedness::terms_apart,
    definition::BackendDefinition,
    matching::{InjectionEquality, match_injection_equality},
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

/// The simplifier does not refute the equation of a kept injection, `inj{AcctCell, KItem}(A)`,
/// and the one-instance map's injection; contrast: the equation with `inj{Int, KItem}(1)` is
/// false. (A ground kept injection, as `inj{AcctCell, KItem}(acct(ida(), bal()))` here, is
/// constructor-like, and `rewrite::predicates::predicate_root_truth` still reads two different
/// constructor-like terms as unequal: that route is not yet routed through the row.)
#[test]
fn the_simplifier_does_not_refute_a_cell_equal_to_its_collection() {
    let (definition, _, map, int) = fixture();
    let kept = term(
        &definition,
        "inj{SortAcctCell{}, SortKItem{}}(A:SortAcctCell{})",
    );
    let decide = |left: &Term, right: &Term| {
        simplify_predicate_with_solver(
            &definition,
            &Predicate::Equals(left.clone(), right.clone()),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("no stop is armed")
        .expect("the simplification succeeds")
    };
    assert_ne!(decide(&kept, &map), Predicate::False);
    assert_eq!(decide(&kept, &int), Predicate::False);
}
