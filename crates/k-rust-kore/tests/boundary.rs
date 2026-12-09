//! The boundary checker's first slice (`kore::boundary`): each fact written, stated by its
//! attribute's default and missing; each registered repair; an unread axiom; the import scope;
//! and a real multi-module kompile output.

use k_rust_kore::kore::ast::Definition;
use k_rust_kore::kore::boundary::{
    BoundaryReading, Clause, Fact, Reason, Repair, Verdict, boundary_reading, kompile_boundary,
};
use k_rust_kore::kore::errata::Erratum;
use k_rust_kore::kore::parser::parse_definition;

fn parse(text: &str) -> Definition {
    parse_definition(text).unwrap_or_else(|error| panic!("fixture parses: {error}\n{text}"))
}

/// A one-module text `M` declaring `SortS{}`, then `body`.
fn module(body: &str) -> Definition {
    parse(&format!(
        "[]\nmodule M\n  sort SortS{{}} []\n{body}\nendmodule []\n"
    ))
}

fn reading(body: &str) -> BoundaryReading {
    boundary_reading(&module(body), "M")
}

/// The verdict on `body` with its no-junk reasons left out: these cases are about the one-value,
/// one-way and apart facts and the axioms' forms; no junk is tested on its own below.
fn verdict(body: &str) -> Verdict {
    let mut reading = reading(body);
    reading
        .unjudged
        .retain(|reason| reason.clause != Clause::NoJunkUnstated);
    reading.verdict()
}

fn clauses(reasons: &[Reason]) -> Vec<(Option<usize>, Clause, Vec<String>)> {
    reasons
        .iter()
        .map(|reason| {
            (
                reason.sentence,
                reason.clause.clone(),
                reason.symbols.clone(),
            )
        })
        .collect()
}

fn names(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

// One value: F1 written, functional{}() (t397), neither.

const ONE_VALUE_WRITTEN: &str = "\
  symbol c{}() : SortS{} []
  axiom{R} \\exists{R}(V:SortS{}, \\equals{SortS{}, R}(V:SortS{}, c{}())) []";

#[test]
fn one_value_written_is_inside() {
    assert_eq!(verdict(ONE_VALUE_WRITTEN), Verdict::Inside);
}

#[test]
fn one_value_by_the_functional_attribute_is_inside() {
    assert_eq!(
        verdict("  symbol c{}() : SortS{} [functional{}()]"),
        Verdict::Inside
    );
}

#[test]
fn one_value_missing_is_outside() {
    let Verdict::Outside(reasons) = verdict("  symbol c{}() : SortS{} []") else {
        panic!("outside");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(Some(1), Clause::UnstatedFact(Fact::OneValue), names(&["c"]))]
    );
    assert_eq!(reasons[0].module, "M");
}

#[test]
fn the_constructor_attribute_alone_states_no_one_value() {
    // t396 states no confusion, not the upper bound of the value count.
    let Verdict::Outside(reasons) = verdict("  symbol c{}() : SortS{} [constructor{}()]") else {
        panic!("outside");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(Some(1), Clause::UnstatedFact(Fact::OneValue), names(&["c"]))]
    );
}

// One way: F3 written, injective{}() (t493) or constructor{}() (t396), neither.

#[test]
fn one_way_written_is_inside() {
    let body = "\
  symbol f{}(SortS{}) : SortS{} [functional{}()]
  axiom{} \\implies{SortS{}}(\\and{SortS{}}(f{}(X:SortS{}), f{}(Y:SortS{})), f{}(\\and{SortS{}}(X:SortS{}, Y:SortS{}))) []";
    assert_eq!(verdict(body), Verdict::Inside);
}

#[test]
fn one_way_by_the_injective_attribute_is_inside() {
    assert_eq!(
        verdict("  symbol f{}(SortS{}) : SortS{} [functional{}(), injective{}()]"),
        Verdict::Inside
    );
}

#[test]
fn one_way_by_the_constructor_attribute_is_inside() {
    assert_eq!(
        verdict("  symbol f{}(SortS{}) : SortS{} [constructor{}(), functional{}()]"),
        Verdict::Inside
    );
}

#[test]
fn one_way_missing_is_outside() {
    let Verdict::Outside(reasons) = verdict("  symbol f{}(SortS{}) : SortS{} [functional{}()]")
    else {
        panic!("outside");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(Some(1), Clause::UnstatedFact(Fact::OneWay), names(&["f"]))]
    );
}

#[test]
fn a_symbol_of_no_argument_is_one_way_with_no_sentence() {
    assert_eq!(
        verdict("  symbol c{}() : SortS{} [functional{}()]"),
        Verdict::Inside
    );
}

// Apart: F2 written, constructor{}() on both (t396), neither.

#[test]
fn apart_written_is_inside() {
    let body = "\
  symbol a{}() : SortS{} [functional{}()]
  symbol b{}() : SortS{} [functional{}()]
  axiom{} \\not{SortS{}}(\\and{SortS{}}(a{}(), b{}())) []";
    assert_eq!(verdict(body), Verdict::Inside);
}

#[test]
fn apart_by_the_constructor_attribute_on_both_is_inside() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]";
    assert_eq!(verdict(body), Verdict::Inside);
}

#[test]
fn apart_missing_is_outside_also_when_one_side_is_a_constructor() {
    for a_marks in ["", "constructor{}(), "] {
        let body = format!(
            "  symbol a{{}}() : SortS{{}} [{a_marks}functional{{}}()]\n  symbol b{{}}() : SortS{{}} [functional{{}}()]"
        );
        let Verdict::Outside(reasons) = verdict(&body) else {
            panic!("outside with a marked {a_marks:?}");
        };
        assert_eq!(
            clauses(&reasons),
            vec![(
                Some(1),
                Clause::UnstatedFact(Fact::Apart),
                names(&["a", "b"])
            )]
        );
    }
}

#[test]
fn symbols_of_different_sorts_need_not_be_apart() {
    let body = "\
  sort SortT{} []
  symbol a{}() : SortS{} [functional{}()]
  symbol b{}() : SortT{} [functional{}()]";
    assert_eq!(verdict(body), Verdict::Inside);
}

// What is not constructor-like.

#[test]
fn an_unmarked_symbol_at_a_hooked_sort_is_inside() {
    let body = "\
  hooked-sort SortInt{} [hook{}(\"INT.Int\")]
  symbol z{}() : SortInt{} []
  symbol y{}() : SortInt{} []";
    assert_eq!(verdict(body), Verdict::Inside);
}

#[test]
fn functions_and_their_equations_are_inside() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \\implies{R}(\\top{R}(), \\and{R}(\\equals{SortS{}, R}(f{}(X:SortS{}), a{}()), \\top{R}())) []";
    assert_eq!(verdict(body), Verdict::Inside);
}

#[test]
fn an_equation_headed_by_an_unmarked_symbol_is_unread_and_owes_its_facts() {
    // Whether the text evaluates g or equates two of its constructor terms is not read: the
    // equation is unread, and g's facts, which it applies, are unjudged, not exempt.
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol g{}(SortS{}) : SortS{} []
  axiom{R} \\equals{SortS{}, R}(g{}(X:SortS{}), a{}()) []";
    let reading = reading(body);
    assert!(reading.outside.is_empty(), "{:#?}", reading.outside);
    assert_eq!(
        clauses(&reading.unjudged),
        vec![
            (
                Some(1),
                Clause::FactInUnreadAxiom(Fact::Apart),
                names(&["a", "g", "M#3"])
            ),
            (Some(1), Clause::NoJunkUnstated, names(&["SortS{}", "g"])),
            (
                Some(2),
                Clause::FactInUnreadAxiom(Fact::OneValue),
                names(&["g", "M#3"])
            ),
            (
                Some(2),
                Clause::FactInUnreadAxiom(Fact::OneWay),
                names(&["g", "M#3"])
            ),
            (
                Some(3),
                Clause::UnreadAxiom {
                    form: "unmarked-equation".to_owned()
                },
                vec![]
            ),
        ]
    );
}

#[test]
fn rewrite_rules_are_read() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \\rewrites{SortS{}}(a{}(), b{}()) []";
    assert_eq!(verdict(body), Verdict::Inside);
}

#[test]
fn a_simplification_is_a_claim_and_passed() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \\or{SortS{}}(a{}(), \\bottom{SortS{}}()) [simplification{}()]";
    assert_eq!(verdict(body), Verdict::Inside);
}

// Contradictions.

#[test]
fn an_equated_constructor_is_outside() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  axiom{R} \\equals{SortS{}, R}(a{}(), b{}()) []";
    let Verdict::Outside(reasons) = verdict(body) else {
        panic!("outside");
    };
    assert_eq!(
        clauses(&reasons),
        vec![
            (Some(3), Clause::EquatedConstructor, names(&["a"])),
            (Some(3), Clause::EquatedConstructor, names(&["b"])),
        ]
    );
}

const OVERLOAD: &str = "\
  symbol f{}(SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(K0:SortS{}), g{}(K0:SortS{})) [symbol-overload{}(f{}(), g{}())]";

#[test]
fn an_overload_equation_beside_written_no_confusion_is_outside() {
    let body = format!(
        "{OVERLOAD}\n  axiom{{}} \\not{{SortS{{}}}}(\\and{{SortS{{}}}}(f{{}}(X:SortS{{}}), g{{}}(Y:SortS{{}}))) []"
    );
    let reading = reading(&body);
    assert_eq!(
        clauses(&reading.outside),
        vec![(Some(3), Clause::OverloadVsNoConfusion, names(&["f", "g"]))]
    );
    assert_eq!(
        Clause::OverloadVsNoConfusion.name(),
        k_rust_kore::kore::form_rewrites::OVERLOAD_VS_NO_CONFUSION
    );
}

#[test]
fn an_overload_equation_is_a_written_fact() {
    // f and g are linked by the overload, so not required apart; the equation is read.
    assert_eq!(verdict(OVERLOAD), Verdict::Inside);
}

#[test]
fn an_overload_axiom_of_another_pattern_is_unjudged() {
    let body = "\
  symbol f{}(SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(K0:SortS{}), K0:SortS{}) [symbol-overload{}(f{}(), g{}())]";
    let Verdict::Unjudged(reasons) = verdict(body) else {
        panic!("unjudged");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(
            Some(3),
            Clause::UnreadAxiom {
                form: "overload".to_owned()
            },
            vec![]
        )]
    );
}

#[test]
fn an_overload_axiom_that_is_a_claim_is_passed() {
    let body = "\
  sort SortT{} []
  symbol f{}(SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  symbol g{}(SortS{}) : SortT{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(K0:SortS{}), g{}(K0:SortS{})) [simplification{}(), symbol-overload{}(f{}(), g{}())]";
    assert_eq!(verdict(body), Verdict::Inside);
}

// Unread axioms are a limit of the checker, never outside.

#[test]
fn an_unread_axiom_is_unjudged() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \\not{SortS{}}(\\and{SortS{}}(a{}(), \\top{SortS{}}())) []";
    let Verdict::Unjudged(reasons) = verdict(body) else {
        panic!("unjudged");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(
            Some(3),
            Clause::UnreadAxiom {
                form: "not".to_owned()
            },
            vec![]
        )]
    );
}

#[test]
fn a_missing_fact_of_a_symbol_an_unread_axiom_applies_is_unjudged() {
    let body = "\
  symbol c{}() : SortS{} []
  axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(), \\top{SortS{}}())) []";
    let Verdict::Unjudged(reasons) = verdict(body) else {
        panic!("unjudged");
    };
    assert_eq!(
        clauses(&reasons),
        vec![
            (
                Some(1),
                Clause::FactInUnreadAxiom(Fact::OneValue),
                names(&["c", "M#2"])
            ),
            (
                Some(2),
                Clause::UnreadAxiom {
                    form: "not".to_owned()
                },
                vec![]
            ),
        ]
    );
}

#[test]
fn an_anywhere_equation_evaluates_its_head() {
    // f heads an anywhere equation, so it is evaluated: it owes no constructor facts, and the
    // equation is no repair (its right side is headed by another symbol).
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(a{}()), a{}()) []";
    let reading = reading(body);
    assert_eq!(reading.verdict(), Verdict::Inside);
    assert!(reading.repairs.is_empty());
}

#[test]
fn a_same_head_anywhere_equation_is_a_repair() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(X:SortS{}, f{}(Y:SortS{}, Z:SortS{})), f{}(f{}(X:SortS{}, Y:SortS{}), Z:SortS{})) []";
    let reading = reading(body);
    assert_eq!(
        reading.repairs,
        vec![("M".to_owned(), 3, Repair::SameHeadAnywhereInjective)]
    );
    assert_eq!(reading.verdict(), Verdict::Inside);
    assert_eq!(
        Repair::SameHeadAnywhereInjective.id(),
        "t493-same-head-anywhere"
    );
}

// Parametric injectivity: F3 written at a sort-parametric symbol.

#[test]
fn one_way_written_at_a_sort_parametric_symbol_is_read() {
    let body = "\
  symbol amb{S}(S, S) : S [functional{}()]
  axiom{S} \\implies{S}(\\and{S}(amb{S}(X0:S, X1:S), amb{S}(Y0:S, Y1:S)), amb{S}(\\and{S}(X0:S, Y0:S), \\and{S}(X1:S, Y1:S))) []";
    assert_eq!(verdict(body), Verdict::Inside);
    let without = "  symbol amb{S}(S, S) : S [functional{}()]";
    let Verdict::Outside(reasons) = verdict(without) else {
        panic!("outside");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(Some(1), Clause::UnstatedFact(Fact::OneWay), names(&["amb"]))]
    );
}

// No junk: written, stated by constructor{}() on every symbol, neither.

#[test]
fn no_junk_written_is_inside() {
    let body = "\
  sort SortT{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol a{}() : SortS{} [functional{}()]
  symbol f{}(SortS{}) : SortS{} [functional{}(), injective{}()]
  axiom{} \\not{SortS{}}(\\and{SortS{}}(a{}(), f{}(X:SortS{}))) []
  axiom{} \\or{SortS{}}(a{}(), \\exists{SortS{}}(X0:SortS{}, f{}(X0:SortS{})), \\exists{SortS{}}(Val:SortT{}, inj{SortT{}, SortS{}}(Val:SortT{})), \\bottom{SortS{}}()) []";
    assert_eq!(reading(body).verdict(), Verdict::Inside);
}

#[test]
fn no_junk_by_the_constructor_attribute_on_every_symbol_is_inside() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]";
    assert_eq!(reading(body).verdict(), Verdict::Inside);
}

#[test]
fn no_junk_unstated_is_unjudged_never_outside() {
    for body in [
        "  symbol a{}() : SortS{} [functional{}()]",
        // A `\top` disjunct states nothing.
        "  symbol a{}() : SortS{} [functional{}()]\n  axiom{} \\or{SortS{}}(\\top{SortS{}}(), \\bottom{SortS{}}()) []",
        // One symbol of the sort without the mark.
        "  symbol a{}() : SortS{} [constructor{}(), functional{}()]\n  symbol b{}() : SortS{} [functional{}()]\n  axiom{} \\not{SortS{}}(\\and{SortS{}}(a{}(), b{}())) []",
    ] {
        let reading = reading(body);
        assert!(reading.outside.is_empty(), "{body}: {:#?}", reading.outside);
        let Verdict::Unjudged(reasons) = reading.verdict() else {
            panic!("unjudged: {body}");
        };
        assert_eq!(reasons.len(), 1, "{body}: {reasons:#?}");
        assert_eq!(reasons[0].clause, Clause::NoJunkUnstated, "{body}");
        assert_eq!(reasons[0].symbols[0], "SortS{}");
    }
}

#[test]
fn a_written_no_junk_omitting_a_marked_constructor_is_unjudged() {
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \\or{SortS{}}(a{}(), \\bottom{SortS{}}()) []";
    let Verdict::Unjudged(reasons) = reading(body).verdict() else {
        panic!("unjudged");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(Some(3), Clause::NoJunkOmitsConstructor, names(&["b"]))]
    );
}

// The registered repairs: each set aside, none read as a fact or a contradiction.

#[test]
fn t35_set_idempotency_is_a_repair() {
    let text = "[]
module M
  sort SortKItem{} []
  hooked-sort SortSet{} [concat{}(Lbl'Unds'Set'Unds'{}()), element{}(LblSetItem{}()), hook{}(\"SET.Set\"), unit{}(Lbl'Stop'Set{}())]
  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), hook{}(\"SET.unit\")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}(), hook{}(\"SET.element\")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [element{}(LblSetItem{}()), function{}(), hook{}(\"SET.concat\"), idem{}(), unit{}(Lbl'Stop'Set{}())]
  axiom{R} \\equals{SortSet{}, R}(Lbl'Unds'Set'Unds'{}(K:SortSet{}, K:SortSet{}), K:SortSet{}) []
endmodule []
";
    let reading = boundary_reading(&parse(text), "M");
    assert_eq!(
        reading.repairs,
        vec![("M".to_owned(), 5, Repair::Erratum(Erratum::T35))]
    );
    assert_eq!(reading.verdict(), Verdict::Inside);
}

#[test]
fn t100_unit_no_confusion_is_a_repair_and_the_unit_constructor_needs_only_its_value() {
    let text = "[]
module M
  sort SortS{} []
  symbol e{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol c{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}(), unit{}(e{}())]
  axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X:SortS{}, Y:SortS{}), e{}())) []
  axiom{} \\implies{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), c{}(Y1:SortS{}, Y2:SortS{})), c{}(\\and{SortS{}}(X1:SortS{}, Y1:SortS{}), \\and{SortS{}}(X2:SortS{}, Y2:SortS{}))) []
endmodule []
";
    let reading = boundary_reading(&parse(text), "M");
    assert_eq!(
        reading.repairs,
        vec![
            ("M".to_owned(), 3, Repair::Erratum(Erratum::T100)),
            ("M".to_owned(), 4, Repair::Erratum(Erratum::T100))
        ]
    );
    assert_eq!(reading.verdict(), Verdict::Inside);
}

#[test]
fn t446_cell_collection_no_junk_is_a_repair() {
    let text = "[]
module M
  symbol inj{From, To}(From) : To [sortInjection{}()]
  sort SortCmd{} []
  sort SortXCell{} []
  sort SortXsCell{} []
  hooked-sort SortXCellSet{} [concat{}(Lbl'Unds'XCellSet'Unds'{}()), element{}(LblXCellSetItem{}()), hook{}(\"SET.Set\"), unit{}(Lbl'Stop'XCellSet{}())]
  hooked-symbol Lbl'Stop'XCellSet{}() : SortXCellSet{} [function{}(), hook{}(\"SET.unit\")]
  hooked-symbol LblXCellSetItem{}(SortXCell{}) : SortXCellSet{} [function{}(), hook{}(\"SET.element\")]
  hooked-symbol Lbl'Unds'XCellSet'Unds'{}(SortXCellSet{}, SortXCellSet{}) : SortXCellSet{} [function{}(), hook{}(\"SET.concat\")]
  symbol Lbl'-LT-'x'-GT-'{}(SortCmd{}) : SortXCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'xs'-GT-'{}(SortXCellSet{}) : SortXsCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
  axiom{} \\or{SortXCellSet{}}(\\exists{SortXCellSet{}}(Val:SortXCell{}, inj{SortXCell{}, SortXCellSet{}}(Val:SortXCell{})), \\bottom{SortXCellSet{}}()) [constructor{}()]
endmodule []
";
    let reading = boundary_reading(&parse(text), "M");
    assert_eq!(
        reading.repairs,
        vec![("M".to_owned(), 10, Repair::Erratum(Erratum::T446))]
    );
    assert_eq!(reading.verdict(), Verdict::Inside);
}

// The import scope.

const SCOPED: &str = "[]
module A
  sort SortS{} []
  symbol u{}() : SortS{} []
endmodule []
module B
  import A []
  axiom{R} \\exists{R}(V:SortS{}, \\equals{SortS{}, R}(V:SortS{}, u{}())) []
  axiom{} \\or{SortS{}}(u{}(), \\bottom{SortS{}}()) []
endmodule []
module C
  import A []
  axiom{} \\not{SortS{}}(\\and{SortS{}}(u{}(), \\top{SortS{}}())) []
endmodule []
module MAIN
  import A []
endmodule []
";

#[test]
fn a_sentence_of_a_module_not_imported_is_ignored() {
    let definition = parse(SCOPED);
    let reading = boundary_reading(&definition, "MAIN");
    assert_eq!(reading.scope, names(&["A", "MAIN"]));
    // B's one-value sentence is not in the scope, nor C's unread axiom.
    let Verdict::Outside(reasons) = reading.verdict() else {
        panic!("outside");
    };
    assert_eq!(reasons[0].module, "A");
    assert_eq!(
        clauses(&reasons),
        vec![(Some(1), Clause::UnstatedFact(Fact::OneValue), names(&["u"]))]
    );
    // Only u's sort's no junk, which nothing in the scope states.
    assert_eq!(
        reading
            .unjudged
            .iter()
            .map(|reason| reason.clause.clone())
            .collect::<Vec<_>>(),
        vec![Clause::NoJunkUnstated]
    );
}

#[test]
fn a_fact_written_in_an_imported_module_counts() {
    assert_eq!(kompile_boundary(&parse(SCOPED), "B"), Verdict::Inside);
}

#[test]
fn an_unread_axiom_of_the_scope_counts() {
    let Verdict::Unjudged(reasons) = kompile_boundary(&parse(SCOPED), "C") else {
        panic!("unjudged");
    };
    assert_eq!(
        reasons
            .iter()
            .map(|reason| (reason.module.as_str(), reason.clause.name()))
            .collect::<Vec<_>>(),
        vec![
            ("A", "fact-in-unread-axiom"),
            ("A", "no-junk-unstated"),
            ("C", "unread-axiom")
        ]
    );
}

#[test]
fn an_absent_main_module_is_unjudged() {
    let Verdict::Unjudged(reasons) = kompile_boundary(&parse(SCOPED), "ABSENT") else {
        panic!("unjudged");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(None, Clause::MainModuleAbsent, vec![])]
    );
}

// A real kompile output of five modules (K's Haskell-backend definition.kore of peano.k).

#[test]
fn the_peano_kompile_output() {
    let definition = parse(include_str!(
        "../../../k2lean/tests/fixtures/peano/definition.kore"
    ));
    assert_eq!(definition.modules.len(), 5);
    let reading = boundary_reading(&definition, "PEANO");
    assert_eq!(reading.scope.len(), 5, "PEANO imports every other module");
    assert!(
        reading.outside.is_empty(),
        "no boundary clause fails on real output: {:#?}",
        reading.outside
    );
    // What the checker does not read yet: the projection functions' domain axioms,
    // `\implies(\top, \equals(\ceil(project(K)), …))`. The no-junk axioms are read.
    let clauses: std::collections::BTreeSet<(&str, Option<&str>)> = reading
        .unjudged
        .iter()
        .map(|reason| (reason.clause.name(), reason.clause.form()))
        .collect();
    assert_eq!(
        clauses,
        std::collections::BTreeSet::from([("unread-axiom", Some("implies>equals(ceil)"))])
    );
    assert!(matches!(reading.verdict(), Verdict::Unjudged(_)));
}
