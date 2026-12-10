//! The boundary checker (`kore::boundary`): each fact written, stated by its attribute's
//! default and missing; each registered repair; an unread axiom; the import scope; the
//! injection facts and where their conventions stop; evaluated symbols' facts; and a real
//! multi-module kompile output.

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
    // equation is no repair (its right side is headed by another symbol). At the arguments its
    // equation leaves (f(b)), its application is a value: its one value (functional{}()) and
    // one way (injective{}()) are stated, its being apart from a and b is not (t401 leaves
    // anywhere productions out, and constructor{}() is not on f), which a run may never need.
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(a{}()), a{}()) []";
    let reading = reading(body);
    assert!(reading.outside.is_empty());
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(
            Some(3),
            Clause::EvaluatedFactUnstated(Fact::Apart),
            names(&["f", "a", "b"])
        )]
    );
    assert!(reading.repairs.is_empty());
    // Written apart, every fact of f is stated.
    let written = format!(
        "{body}
  axiom{{}} \\not{{SortS{{}}}}(\\and{{SortS{{}}}}(f{{}}(X:SortS{{}}), a{{}}())) []
  axiom{{}} \\not{{SortS{{}}}}(\\and{{SortS{{}}}}(f{{}}(X:SortS{{}}), b{{}}())) []"
    );
    assert_eq!(
        boundary_reading(&module(&written), "M").verdict(),
        Verdict::Inside
    );
}

#[test]
fn a_nullary_anywhere_symbol_evaluated_everywhere_owes_no_facts() {
    // e's one equation holds at every argument (it has none, and its premise is \top), so its
    // application is never a value.
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol e{}() : SortS{} [anywhere{}()]
  axiom{R} \\implies{R}(\\top{R}(), \\and{R}(\\equals{SortS{}, R}(e{}(), a{}()), \\top{R}())) []";
    assert_eq!(reading(body).verdict(), Verdict::Inside);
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
    // The repair withholds injective{}()'s one way, so where the equation leaves f's
    // application a value, nothing states its one way; nor its being apart from a.
    assert!(reading.outside.is_empty());
    assert_eq!(
        clauses(&reading.unjudged),
        vec![
            (
                Some(2),
                Clause::EvaluatedFactUnstated(Fact::OneWay),
                names(&["f"])
            ),
            (
                Some(2),
                Clause::EvaluatedFactUnstated(Fact::Apart),
                names(&["f", "a"])
            ),
        ]
    );
    assert_eq!(
        Repair::SameHeadAnywhereInjective.id(),
        "t493-same-head-anywhere"
    );
}

// kk:t818-kore-anywhere-apart, decided congruence-apart: an evaluated anywhere symbol heading an
// equation that carries the axiom attribute anywhere{}() is apart from each constructor of its
// sort, and each injected subsort, outside its root class; and where every anywhere equation is
// built from the scope's symbols alone, the congruence rules its one way and its root class too.

/// f is an anywhere symbol whose one equation, `f(a) = c`, carries `axiom_attributes`; a, b
/// and c are constructors of SortS. f's root class is {f, c}.
fn t818_body(axiom_attributes: &str) -> String {
    format!(
        "\
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol f{{}}(SortS{{}}) : SortS{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \\equals{{SortS{{}}, R}}(f{{}}(a{{}}()), c{{}}()) [{axiom_attributes}]"
    )
}

/// kk:t818-kore-anywhere-apart's own text, in the form kompile writes: skip and brk, and seq
/// re-associated by an anywhere equation whose axiom carries `axiom_attributes`.
fn t818_seq(axiom_attributes: &str) -> String {
    format!(
        "\
  symbol skip{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol brk{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol seq{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}(\\in{{SortS{{}}, R}}(X0:SortS{{}}, seq{{}}(S1:SortS{{}}, S2:SortS{{}})), \\and{{R}}(\\in{{SortS{{}}, R}}(X1:SortS{{}}, S3:SortS{{}}), \\top{{R}}()))), \\and{{R}}(\\equals{{SortS{{}}, R}}(seq{{}}(X0:SortS{{}}, X1:SortS{{}}), \\and{{SortS{{}}}}(seq{{}}(S1:SortS{{}}, seq{{}}(S2:SortS{{}}, S3:SortS{{}})), \\top{{SortS{{}}}}())), \\top{{R}}())) [{axiom_attributes}]"
    )
}

#[test]
fn t818_own_text_is_inside() {
    // seq's one way (withheld from injective{}() by the same-head repair) and its apartness
    // from skip and brk are stated by congruence-apart: skip and brk are outside seq's root
    // class {seq}, and the equation is built from seq and variables alone.
    let body = t818_seq("anywhere{}()");
    assert_eq!(verdict(&body), Verdict::Inside);
    let reading = super_reading(&body);
    assert_eq!(reading.t818.apart_by_class, 2);
    assert_eq!(reading.t818.one_way, 1);
    // With no anywhere{}() on the axiom, nothing states them.
    let reading = super_reading(&t818_seq(""));
    assert_eq!(
        clauses(&reading.unjudged)
            .into_iter()
            .filter(|(_, clause, _)| *clause != Clause::NoJunkUnstated)
            .collect::<Vec<_>>(),
        vec![
            (
                Some(3),
                Clause::EvaluatedFactUnstated(Fact::OneWay),
                names(&["seq"])
            ),
            (
                Some(3),
                Clause::EvaluatedFactUnstated(Fact::Apart),
                names(&["seq", "skip", "brk"])
            ),
        ]
    );
    assert_eq!(reading.t818, Default::default());
}

/// [`reading`], for a test that binds its result to the name `reading`.
fn super_reading(body: &str) -> BoundaryReading {
    reading(body)
}

#[test]
fn t818_rules_a_root_class_pair_by_the_congruence() {
    // f's root class is {f, c}; the one equation is built from f, a and c alone, so the
    // congruence rules f's terms against c's too: f(a) is c's element, f(b) is apart from it.
    let reading = reading(&t818_body("anywhere{}()"));
    assert!(reading.outside.is_empty());
    assert!(reading.unjudged.is_empty(), "{:?}", reading.unjudged);
    assert_eq!(reading.t818.apart_by_class, 2);
    assert_eq!(reading.t818.apart_by_congruence, 1);
}

#[test]
fn t818_states_nothing_without_the_axiom_attribute() {
    // The same equation with no anywhere{}() on the axiom: t818's convention is keyed on that
    // attribute, so f's apartness from a, b and c is unstated.
    let reading = reading(&t818_body(""));
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(
            Some(4),
            Clause::EvaluatedFactUnstated(Fact::Apart),
            names(&["f", "a", "b", "c"])
        )]
    );
    assert_eq!(reading.t818, Default::default());
}

#[test]
fn t818_below_a_root_a_function_leaves_the_root_class_unruled() {
    // f(a) = c(g(a)), g a function: which terms of f and c the congruence relates is what g's
    // equations decide, so the pair (f, c) is not ruled; a and b stay apart by root class.
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol c{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol g{}(SortS{}) : SortS{} [function{}(), functional{}()]
  symbol f{}(SortS{}) : SortS{} [anywhere{}(), functional{}(), injective{}()]
  axiom{R} \\equals{SortS{}, R}(f{}(a{}()), c{}(g{}(a{}()))) [anywhere{}()]";
    let reading = reading(body);
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(
            Some(5),
            Clause::EvaluatedFactUnstated(Fact::Apart),
            names(&["f", "c"])
        )]
    );
    assert_eq!(reading.t818.apart_by_class, 2);
    assert_eq!(reading.t818.apart_by_congruence, 0);
    // Same-head, with the function below the root: one way is not ruled either.
    let same_head = t818_seq("anywhere{}()").replace(
        "seq{}(S2:SortS{}, S3:SortS{})), \\top",
        "seq{}(S2:SortS{}, h{}(S3:SortS{}))), \\top",
    ) + "\n  symbol h{}(SortS{}) : SortS{} [function{}(), functional{}()]";
    let reading = super_reading(&same_head);
    assert_eq!(reading.t818.one_way, 0);
    assert_eq!(reading.t818.apart_by_class, 2);
    assert!(
        reading
            .unjudged
            .iter()
            .any(|reason| reason.clause == Clause::EvaluatedFactUnstated(Fact::OneWay))
    );
}

#[test]
fn t818_states_nothing_at_a_marked_constructor_or_an_unbounded_side() {
    // f carrying constructor{}() is out of t818's scope.
    let marked = t818_body("anywhere{}()").replace(
        "[anywhere{}(), functional{}(), injective{}()]",
        "[anywhere{}(), constructor{}(), functional{}(), injective{}()]",
    );
    assert_eq!(reading(&marked).t818, Default::default());
    // A side that may be any term (a function's application at the root) leaves every root
    // class unbounded, and the congruence unruled.
    let body = format!(
        "{}
  symbol g{{}}(SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \\equals{{SortS{{}}, R}}(f{{}}(b{{}}()), g{{}}(a{{}}())) [anywhere{{}}()]",
        t818_body("anywhere{}()")
    );
    let reading = super_reading(&body);
    assert_eq!(reading.t818, Default::default());
    assert!(reading.unjudged.iter().any(|reason| reason.clause
        == Clause::EvaluatedFactUnstated(Fact::Apart)
        && reason.symbols == names(&["f", "a", "b", "c"])));
    // A variable side leaves every root class unbounded, but the equation is built from the
    // scope's symbols and variables: the congruence rules every pair.
    let body = format!(
        "{}
  axiom{{R}} \\equals{{SortS{{}}, R}}(f{{}}(X:SortS{{}}), X:SortS{{}}) [anywhere{{}}()]",
        t818_body("anywhere{}()")
    );
    let reading = super_reading(&body);
    assert_eq!(reading.t818.apart_by_class, 0);
    assert_eq!(reading.t818.apart_by_congruence, 3);
}

#[test]
fn t818_states_an_anywhere_symbol_apart_from_an_injected_subsort() {
    let body = with_subsort(&t818_body("anywhere{}()"));
    let reading = super_reading(&body);
    // inj{SortT, SortS} is outside f's root class: apart, beside a and b.
    assert_eq!(reading.t818.apart_by_class, 3);
    assert!(
        !reading
            .unjudged
            .iter()
            .any(|reason| { reason.symbols.iter().any(|name| name.starts_with("inj{")) })
    );
}

#[test]
fn t818_is_read_beside_an_unrelated_overload_equation() {
    // An overload equation joins the root classes; its symbols, overloaded, are no anywhere
    // side's, so they leave f's class bounded and f's facts stated.
    let body = format!(
        "{}\n{}",
        t818_body("anywhere{}()"),
        OVERLOAD.replace("f{}", "p{}").replace("g{}", "q{}")
    );
    let reading = super_reading(&body);
    assert_eq!(reading.t818.apart_by_class, 2, "{:?}", reading.unjudged);
    assert_eq!(reading.t818.apart_by_congruence, 1);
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
  axiom{R} \\exists{R}(Val:SortS{}, \\equals{SortS{}, R}(Val:SortS{}, inj{SortT{}, SortS{}}(From:SortT{}))) [subsort{SortT{}, SortS{}}()]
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

/// The t100 text above with `alias`'s declarations after the symbols and `axiom` in place of the
/// (4)(a) sentence, at position 4; the (4)(b) sentence follows at 5.
fn t100_with_alias(alias: &str, axiom: &str) -> String {
    format!(
        "[]
module M
  sort SortS{{}} []
  symbol e{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol c{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}(), unit{{}}(e{{}}())]
{alias}
  {axiom}
  axiom{{}} \\implies{{SortS{{}}}}(\\and{{SortS{{}}}}(c{{}}(X1:SortS{{}}, X2:SortS{{}}), c{{}}(Y1:SortS{{}}, Y2:SortS{{}})), c{{}}(\\and{{SortS{{}}}}(X1:SortS{{}}, Y1:SortS{{}}), \\and{{SortS{{}}}}(X2:SortS{{}}, Y2:SortS{{}}))) []
endmodule []
"
    )
}

#[test]
fn t100_an_erratum_spelled_with_an_alias_is_a_repair() {
    // kk:t100-ctor-unit (4) as the owner's ruling of 2026-12-01 states it: al(e()) denotes e(),
    // so the axiom expands to (4)(a)'s form, though as written al's argument is no variable.
    let text = t100_with_alias(
        "  alias al{}(SortS{}) : SortS{} where al{}(Y:SortS{}) := e{}() []",
        "axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X:SortS{}, Z:SortS{}), al{}(e{}()))) []",
    );
    let reading = boundary_reading(&parse(&text), "M");
    assert_eq!(
        reading.repairs,
        vec![
            ("M".to_owned(), 4, Repair::Erratum(Erratum::T100)),
            ("M".to_owned(), 5, Repair::Erratum(Erratum::T100))
        ]
    );
    assert_eq!(reading.verdict(), Verdict::Inside);
}

#[test]
fn t100_an_alias_that_spells_the_form_but_expands_to_another_is_no_repair() {
    // As written the axiom is (4)(a)'s form, al applied at the variable Z; al(Z) denotes
    // c(e(), e()), an application at no variable, so the sentence expanded is of no form and stays.
    let text = t100_with_alias(
        "  alias al{}(SortS{}) : SortS{} where al{}(Y:SortS{}) := c{}(e{}(), e{}()) []",
        "axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), al{}(Z:SortS{}))) []",
    );
    let reading = boundary_reading(&parse(&text), "M");
    assert_eq!(
        reading.repairs,
        vec![("M".to_owned(), 5, Repair::Erratum(Erratum::T100))]
    );
    assert_ne!(reading.verdict(), Verdict::Inside);
}

#[test]
fn an_alias_argument_free_in_a_binder_of_its_right_side_is_not_captured() {
    // al(W) := \exists X. c(X, W): at W = X the right side's binder is renamed, so the expansion
    // keeps the argument X free, and it is no erratum's form either way.
    let text = t100_with_alias(
        "  alias al{}(SortS{}) : SortS{} where al{}(W:SortS{}) := \\exists{SortS{}}(X:SortS{}, c{}(X:SortS{}, W:SortS{})) []",
        "axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), al{}(X:SortS{}))) []",
    );
    let reading = boundary_reading(&parse(&text), "M");
    assert_eq!(
        reading.repairs,
        vec![("M".to_owned(), 5, Repair::Erratum(Erratum::T100))]
    );
}

#[test]
fn an_axiom_applying_a_recursive_alias_is_outside_and_matched_as_written() {
    // rec's right side applies rec: its expansion does not end (kk:t481-recursive-alias), so the
    // axiom is matched as written, a (4)(a) form at the variable Z, and the text is outside.
    let text = t100_with_alias(
        "  alias rec{}(SortS{}) : SortS{} where rec{}(Y:SortS{}) := rec{}(Y:SortS{}) []",
        "axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), rec{}(Z:SortS{}))) []",
    );
    let reading = boundary_reading(&parse(&text), "M");
    assert_eq!(
        clauses(&reading.outside),
        vec![(Some(4), Clause::RecursiveAliasApplied, names(&["rec"]))]
    );
    assert_eq!(
        reading.repairs,
        vec![
            ("M".to_owned(), 4, Repair::Erratum(Erratum::T100)),
            ("M".to_owned(), 5, Repair::Erratum(Erratum::T100))
        ]
    );
    assert!(matches!(reading.verdict(), Verdict::Outside(_)));
}

#[test]
fn a_recursive_alias_no_axiom_applies_does_not_bear() {
    let text = t100_with_alias(
        "  alias rec{}(SortS{}) : SortS{} where rec{}(Y:SortS{}) := rec{}(Y:SortS{}) []",
        "axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X:SortS{}, Y:SortS{}), e{}())) []",
    );
    let reading = boundary_reading(&parse(&text), "M");
    assert!(reading.outside.is_empty());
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

// Injection facts (t399, t401, t831), read from the subsort attributes and the one
// sortInjection symbol.

/// `SortT{}` below `SortS{}` by a written subsort axiom, with the injection, then `extra`.
fn with_subsort(extra: &str) -> String {
    format!(
        "\
  sort SortT{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \\exists{{R}}(Val:SortS{{}}, \\equals{{SortS{{}}, R}}(Val:SortS{{}}, inj{{SortT{{}}, SortS{{}}}}(From:SortT{{}}))) [subsort{{SortT{{}}, SortS{{}}}}()]
{extra}"
    )
}

#[test]
fn a_constructor_is_apart_from_an_injection_by_t401() {
    let body = with_subsort(
        "  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol t{}() : SortT{} [constructor{}(), functional{}()]
  axiom{R} \\rewrites{SortS{}}(a{}(), inj{SortT{}, SortS{}}(t{}())) []",
    );
    assert_eq!(reading(&body).verdict(), Verdict::Inside);
}

#[test]
fn an_injection_off_the_written_relation_is_unjudged() {
    // inj{SortS, SortT} is applied, and no subsort axiom puts SortS below SortT (t413).
    let body = with_subsort(
        "  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol t{}() : SortT{} [constructor{}(), functional{}()]
  axiom{R} \\rewrites{SortT{}}(t{}(), inj{SortS{}, SortT{}}(a{}())) []",
    );
    let reading = reading(&body);
    assert!(reading.outside.is_empty());
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(
            Some(6),
            Clause::InjectionOffRelation,
            names(&["inj", "SortS{}", "SortT{}"])
        )]
    );
}

#[test]
fn an_injection_in_a_claim_is_not_judged() {
    // The prelude's composition axiom is a simplification: a claim (t399 [ruling] (2)).
    let body = with_subsort(
        "  axiom{S1, S2, S3, R} \\equals{S3, R}(inj{S2, S3}(inj{S1, S2}(T:S1)), inj{S1, S3}(T:S1)) [simplification{}()]
  axiom{R} \\equals{SortS{}, R}(inj{SortS{}, SortS{}}(X:SortS{}), X:SortS{}) [simplification{}()]",
    );
    assert_eq!(reading(&body).verdict(), Verdict::Inside);
}

#[test]
fn a_subsort_axiom_that_is_not_the_injection_one_value_is_unjudged() {
    let body = "\
  sort SortT{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \\top{R}() [subsort{SortT{}, SortS{}}()]";
    let reading = reading(body);
    assert_eq!(
        clauses(&reading.unjudged),
        vec![
            (
                Some(3),
                Clause::UnreadAxiom {
                    form: "top".to_owned()
                },
                vec![]
            ),
            (
                Some(3),
                Clause::SubsortAxiomNotInjection,
                names(&["SortT{}", "SortS{}"])
            ),
        ]
    );
}

#[test]
fn several_injections_are_unjudged() {
    let body = with_subsort("  symbol inj2{From, To}(From) : To [sortInjection{}()]");
    let reading = reading(&body);
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(Some(4), Clause::InjectionNotUnique, names(&["inj", "inj2"]))]
    );
}

#[test]
fn a_subsort_cycle_is_unjudged() {
    // t401 states nothing along a cycle; a's apartness from inj{SortT, SortS} is the cycle's
    // matter, reported once, as the cycle, not as a missing fact of a.
    let body = with_subsort(
        "  axiom{R} \\exists{R}(Val:SortT{}, \\equals{SortT{}, R}(Val:SortT{}, inj{SortS{}, SortT{}}(From:SortS{}))) [subsort{SortS{}, SortT{}}()]
  symbol a{}() : SortS{} [constructor{}(), functional{}()]",
    );
    let reading = reading(&body);
    assert!(reading.outside.is_empty());
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(
            Some(3),
            Clause::SubsortCycle,
            names(&["SortS{}", "SortT{}"])
        )]
    );
}

#[test]
fn a_constructor_t401_leaves_out_owes_apartness_from_the_injection() {
    // An anywhere symbol heading no anywhere equation is constructor-like, and t401's scope
    // leaves anywhere productions out: nothing states it apart from inj{SortT, SortS}.
    let body =
        with_subsort("  symbol a{}() : SortS{} [anywhere{}(), constructor{}(), functional{}()]");
    let Verdict::Outside(reasons) = reading(&body).verdict() else {
        panic!("outside");
    };
    assert_eq!(
        clauses(&reasons),
        vec![(
            Some(4),
            Clause::UnstatedFact(Fact::Apart),
            names(&["a", "inj{SortT{}, SortS{}}"])
        )]
    );
}

#[test]
fn an_unread_axiom_applying_the_injection_downgrades_its_apartness() {
    let body = with_subsort(
        "  symbol a{}() : SortS{} [anywhere{}(), constructor{}(), functional{}()]
  axiom{R} \\not{SortS{}}(inj{SortT{}, SortS{}}(From:SortT{})) []",
    );
    let reading = reading(&body);
    assert!(reading.outside.is_empty());
    assert!(reading.unjudged.iter().any(|reason| reason.clause
        == Clause::FactInUnreadAxiom(Fact::Apart)
        && reason.symbols == names(&["a", "inj{SortT{}, SortS{}}", "M#5"])));
}

#[test]
fn a_written_no_junk_omitting_a_subsort_is_unjudged() {
    let body = with_subsort(
        "  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \\or{SortS{}}(a{}(), \\bottom{SortS{}}()) []",
    );
    let reading = reading(&body);
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(
            Some(5),
            Clause::NoJunkOmitsSubsort,
            names(&["SortS{}", "SortT{}"])
        )]
    );
}

#[test]
fn injections_meeting_at_elements_t401_does_not_build_are_unjudged() {
    // SortI and SortJ are below SortS with SortD below both. Both are hooked, so each has
    // elements no constructor builds, and whether inj{SortI, SortS} and inj{SortJ, SortS} meet
    // there is t831 (2)'s unruled point. With SortJ an ordinary sort of no symbol, every element
    // of SortJ outside SortD is built in t401's scope (none is), and t831 (1) rules the pair.
    let sub = |a: &str, b: &str| {
        format!(
            "  axiom{{R}} \\exists{{R}}(Val:{b}, \\equals{{{b}, R}}(Val:{b}, inj{{{a}, {b}}}(From:{a}))) [subsort{{{a}, {b}}}()]\n"
        )
    };
    let text = |j: &str| {
        format!(
            "  sort SortD{{}} []\n  hooked-sort SortI{{}} [hook{{}}(\"INT.Int\")]\n{j}\n  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]\n{}{}{}{}",
            sub("SortI{}", "SortS{}"),
            sub("SortJ{}", "SortS{}"),
            sub("SortD{}", "SortI{}"),
            sub("SortD{}", "SortJ{}"),
        )
    };
    let reading_hooked = reading(&text("  hooked-sort SortJ{} [hook{}(\"INT.Int\")]"));
    assert_eq!(
        clauses(&reading_hooked.unjudged),
        vec![(
            Some(5),
            Clause::InjectionsMeetUnruled,
            names(&["SortS{}", "SortI{}", "SortJ{}"])
        )]
    );
    assert_eq!(
        reading(&text("  sort SortJ{} []")).verdict(),
        Verdict::Inside
    );
}

// Evaluated symbols: a function's equations.

#[test]
fn a_many_valued_right_side_of_a_function_equation_is_unjudged() {
    // function{}() bounds f to one value (t244); a right side `a \or b` gives two where a and
    // b are different, which is not read.
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \\implies{R}(\\top{R}(), \\and{R}(\\equals{SortS{}, R}(f{}(X:SortS{}), \\or{SortS{}}(a{}(), b{}())), \\top{R}())) []";
    let reading = reading(body);
    assert!(reading.outside.is_empty());
    assert_eq!(
        clauses(&reading.unjudged),
        vec![(Some(4), Clause::ManyValuedRightSide, names(&["f", "or"]))]
    );
}

#[test]
fn a_conditional_right_side_is_one_valued() {
    // A lowered `#if`: the branches are guarded by one condition equal to true and to false,
    // so at most one of them is not empty.
    let body = "\
  hooked-sort SortBool{} [hook{}(\"BOOL.Bool\")]
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol p{}(SortS{}) : SortBool{} [function{}()]
  symbol f{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \\implies{R}(\\top{R}(), \\and{R}(\\equals{SortS{}, R}(f{}(X:SortS{}), \\or{SortS{}}(\\and{SortS{}}(\\equals{SortBool{}, SortS{}}(\\dv{SortBool{}}(\"true\"), p{}(X:SortS{})), a{}()), \\and{SortS{}}(\\equals{SortBool{}, SortS{}}(\\dv{SortBool{}}(\"false\"), p{}(X:SortS{})), b{}()))), \\top{R}())) []";
    assert_eq!(reading(body).verdict(), Verdict::Inside);
}

#[test]
fn a_partial_function_owes_no_value_where_no_equation_applies() {
    // f has no functional axiom and no total{}(): at a, where no equation applies, its value
    // is t13's decided default's, not a fact the text leaves unstated.
    let body = "\
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \\implies{R}(\\and{R}(\\top{R}(), \\and{R}(\\in{SortS{}, R}(X0:SortS{}, b{}()), \\top{R}())), \\and{R}(\\equals{SortS{}, R}(f{}(X0:SortS{}), \\and{SortS{}}(a{}(), \\top{SortS{}}())), \\top{R}())) []";
    assert_eq!(reading(body).verdict(), Verdict::Inside);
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
