//! Plain symbols (no `constructor{}()`, no `function{}()`, no `functional{}()`): no attribute
//! states that their applications are free, so no algorithm reads one as a value of its own
//! sort distinct from the others.

use k_rust_backend::{
    definition::BackendDefinition,
    fresh::FreshCounter,
    matching::{FailReason, MatchMode, MatchResult, match_terms_in_definition},
    open_point::{ParameterReading, ReadingMode, ReadingScope},
    rewrite::{Pattern, RewriteResult},
    rule::Predicate,
    simplify::SimplificationOptions,
    smt::NoSolver,
    substitution::Substitution,
    term::HeadRole,
    unification::{UnificationResult, unify_term_pairs},
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{
    internal_term,
    unstopped::{rewrite_step, simplify, simplify_predicate_with_solver},
};

const MODES: [MatchMode; 3] = [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies];

/// The reading `overload-uncovered-arguments#overload-equal` (kk:t407-overload-uncovered).
const UNCOVERED_OVERLOAD_EQUAL: ParameterReading = ParameterReading {
    parameter: "overload-uncovered-arguments",
    reading: "overload-equal",
};

/// `Int < Exp`, both below `KItem`; the constant `one` of `Int`; the free constructor `lam` of
/// `Exp`; and three plain constants of `Exp`: `pick` with no attribute, `pickTotal` with
/// `total{}()` alone and `pickInjective` with `injective{}()` alone.
fn subsort_definition() -> BackendDefinition {
    let subsort = |sub: &str, sup: &str| {
        format!(
            r#"
            axiom{{R}} \exists{{R}}(Val:Sort{sup}{{}},
              \equals{{Sort{sup}{{}}, R}}(Val:Sort{sup}{{}},
                inj{{Sort{sub}{{}}, Sort{sup}{{}}}}(From:Sort{sub}{{}})))
              [subsort{{Sort{sub}{{}}, Sort{sup}{{}}}}()]"#
        )
    };
    let source = [
        r#"[]
        module MAIN
            sort SortKItem{} []
            sort SortInt{} []
            sort SortExp{} []
            symbol inj{From, To}(From) : To [sortInjection{}()]
            symbol one{}() : SortInt{} [constructor{}(), total{}()]
            symbol lam{}() : SortExp{} [constructor{}(), total{}()]
            symbol pick{}() : SortExp{} []
            symbol pickTotal{}() : SortExp{} [total{}()]
            symbol pickInjective{}() : SortExp{} [injective{}()]"#
            .to_owned(),
        subsort("Int", "Exp"),
        subsort("Int", "KItem"),
        subsort("Exp", "KItem"),
        "\nendmodule []".to_owned(),
    ]
    .concat();
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should load")
}

const PLAIN: [&str; 3] = ["pick", "pickTotal", "pickInjective"];

fn is_different_sorts(result: &MatchResult) -> bool {
    matches!(result, MatchResult::Failed(FailReason::DifferentSorts(..)))
}

/// Neither deferred nor undecided is a refutation: the pair is left open.
fn is_open(result: &MatchResult) -> bool {
    matches!(
        result,
        MatchResult::Indeterminate { .. } | MatchResult::Undecided(_)
    )
}

/// A plain application of `Exp` may denote the injection of an `Int`: no attribute of its head
/// states otherwise. So `inj{Int, KItem}(I)` against `inj{Exp, KItem}(pick())` is left open in
/// every mode, as is the mirrored pair and the bare variable `I:Int` against `pick()`. The
/// contrast is the free constructor `lam` of `Exp`, which builds a value of `Exp` distinct from
/// every injection into it: each pair is refuted by its sorts.
#[test]
fn a_plain_application_may_be_the_injection_of_a_subsort_value() {
    let definition = subsort_definition();
    for head in PLAIN {
        assert_eq!(
            definition.symbols()[head].attributes.head_role(),
            HeadRole::Plain,
            "{head}"
        );
    }
    let injected_variable = internal_term(&definition, "inj{SortInt{}, SortKItem{}}(I:SortInt{})");
    let injected_one = internal_term(&definition, "inj{SortInt{}, SortKItem{}}(one{}())");
    let bare_variable = internal_term(&definition, "I:SortInt{}");
    for mode in MODES {
        for head in PLAIN.into_iter().chain(["lam"]) {
            let free = head == "lam";
            let application = internal_term(&definition, &format!("{head}{{}}()"));
            let lifted = internal_term(
                &definition,
                &format!("inj{{SortExp{{}}, SortKItem{{}}}}({head}{{}}())"),
            );
            let pairs = [
                ("subsort pattern", &injected_variable, &lifted),
                ("subsort subject", &lifted, &injected_one),
                ("bare variable", &bare_variable, &application),
            ];
            for (arm, pattern, subject) in pairs {
                let result = match_terms_in_definition(mode, &definition, pattern, subject);
                if free {
                    assert!(
                        is_different_sorts(&result),
                        "{mode:?} {arm} {head}: {result:?}"
                    );
                } else {
                    assert!(is_open(&result), "{mode:?} {arm} {head}: {result:?}");
                }
            }
        }
    }
}

/// The constructors `a`, `b`, `c`, `d`, `done` and `g` of `SortW`; the rule `rule_left => done`;
/// `f`, `functional` and `anywhere` (an equation head with rigid normal forms), with the anywhere
/// equation `f(c) = b`; and `w` declared with `w_attributes`. With `anywhere` among them, `w`
/// carries the anywhere equation `w(d) = b`, so no equation applies at `w(a)` or `w(c)`.
fn anywhere_definition(w_attributes: &str, rule_left: &str) -> BackendDefinition {
    let anywhere_equation = |head: &str, argument: &str, label: &str| {
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortW{{}}, R}}(X0:SortW{{}}, {argument}{{}}()), \top{{R}}())),
                \equals{{SortW{{}}, R}}({head}{{}}(X0:SortW{{}}), \and{{SortW{{}}}}(b{{}}(), \top{{SortW{{}}}}()))
            ) [label{{}}("{label}"), anywhere{{}}()]"#
        )
    };
    let w_equation = if w_attributes.contains("anywhere") {
        anywhere_equation("w", "d", "w-d")
    } else {
        String::new()
    };
    let f_equation = anywhere_equation("f", "c", "f-c");
    let source = format!(
        r#"[]
        module MAIN
            sort SortW{{}} []
            symbol a{{}}() : SortW{{}} [constructor{{}}(), functional{{}}()]
            symbol b{{}}() : SortW{{}} [constructor{{}}(), functional{{}}()]
            symbol c{{}}() : SortW{{}} [constructor{{}}(), functional{{}}()]
            symbol d{{}}() : SortW{{}} [constructor{{}}(), functional{{}}()]
            symbol done{{}}() : SortW{{}} [constructor{{}}(), functional{{}}()]
            symbol g{{}}(SortW{{}}) : SortW{{}} [constructor{{}}(), functional{{}}()]
            symbol f{{}}(SortW{{}}) : SortW{{}} [functional{{}}(), anywhere{{}}()]
            symbol w{{}}(SortW{{}}) : SortW{{}} [{w_attributes}]
            axiom{{}} \rewrites{{SortW{{}}}}(
                \and{{SortW{{}}}}(\top{{SortW{{}}}}(), {rule_left}),
                \and{{SortW{{}}}}(\top{{SortW{{}}}}(), done{{}}())) []{w_equation}{f_equation}
        endmodule []"#
    );
    // Kompile's F2/F3 for the free constructors: the contrast `w` a free constructor (FREE) is
    // then apart from `b` by a written sentence, kk:t396 not being these tests' subject. A plain
    // `w` is no constructor, so no sentence separates its applications from `b` (kk:t490).
    let syntax = super::support::with_constructor_axioms(
        parse_definition(&source).expect("definition should parse"),
    );
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should load")
}

/// `Cons < Val < Exp`, all below `KItem`; the constant `c` of `Cons`; and the overloaded pair
/// `listExp` of `Exp`, declared `list_exp`, over the free constructor `listVal` of `Val`, related
/// by the axiom `listExp() = inj{Val, Exp}(listVal())` that K generates for an overload. That
/// axiom has `listExp` on its left, so `listExp` is equated (a8's left-side test, overload
/// axioms counted): declared `constructor{}()` it is no free constructor (rel53's
/// `constructors-unless-equated`), and kompile declares it `anywhere{}(), functional{}(),
/// injective{}()` ([`KOMPILED_LIST_EXP`]), its overload axiom one of its equations.
fn overload_definition(list_exp: &str) -> BackendDefinition {
    let subsort = |sub: &str, sup: &str| {
        format!(
            r#"
            axiom{{R}} \exists{{R}}(Val:Sort{sup}{{}},
              \equals{{Sort{sup}{{}}, R}}(Val:Sort{sup}{{}},
                inj{{Sort{sub}{{}}, Sort{sup}{{}}}}(From:Sort{sub}{{}})))
              [subsort{{Sort{sub}{{}}, Sort{sup}{{}}}}()]"#
        )
    };
    let source = [
        r#"[]
        module MAIN
            sort SortKItem{} []
            sort SortCons{} []
            sort SortVal{} []
            sort SortExp{} []
            symbol inj{From, To}(From) : To [sortInjection{}()]
            symbol c{}() : SortCons{} [constructor{}(), total{}()]
            symbol listExp{}() : SortExp{} ["#
            .to_owned(),
        list_exp.to_owned(),
        r#"]
            symbol listVal{}() : SortVal{} [constructor{}(), total{}()]
            axiom{R} \equals{SortExp{}, R}(listExp{}(), inj{SortVal{}, SortExp{}}(listVal{}()))
              [symbol-overload{}(listExp{}(), listVal{}())]"#
            .to_owned(),
        subsort("Cons", "Val"),
        subsort("Cons", "Exp"),
        subsort("Cons", "KItem"),
        subsort("Val", "Exp"),
        subsort("Val", "KItem"),
        subsort("Exp", "KItem"),
        "\nendmodule []".to_owned(),
    ]
    .concat();
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should load")
}

/// The rule `g(b) => done`.
const RULE_G_OF_B: &str = "g{}(b{}())";

/// The plain `anywhere` readings of `w`: `anywhere{}()` alone, with `total{}()`, and with
/// `injective{}()`. None of the three attributes states a fact of the symbol (`kk:t490`).
const PLAIN_ANYWHERE: [&str; 3] = [
    "anywhere{}()",
    "anywhere{}(), total{}()",
    "anywhere{}(), injective{}()",
];
/// The contrast: `w` a free constructor, with no equation.
const FREE: &str = "constructor{}(), functional{}()";

/// A plain `anywhere` head keeps the equation-head role, so its equation still fires
/// (`g(w(d))` simplifies to `g(b)`), but its normal forms are not rigid: `anywhere{}()` adds no
/// sentence (`kk:t490`), so no attribute states that two of them are different values. The
/// contrast: `f`, with `functional{}()` beside `anywhere{}()`, has rigid normal forms.
#[test]
fn a_plain_anywhere_head_fires_its_equations_but_is_not_rigid() {
    // The rigid contrast head's rigidity rests on `functional{}()` alone: outside a run it
    // withholds (krust-load-claims-carry-readings); a default run takes `functional-axiom`.
    let _run = crate::support::default_run_taking_functional_axiom();
    for attributes in PLAIN_ANYWHERE {
        let definition = anywhere_definition(attributes, RULE_G_OF_B);
        let w = &definition.symbols()["w"].attributes;
        assert_eq!(w.head_role(), HeadRole::EquationHead, "{attributes}");
        assert!(w.is_plain() && w.is_computed(), "{attributes}");
        assert!(!w.has_rigid_normal_forms(), "{attributes}");
        let f = &definition.symbols()["f"].attributes;
        assert_eq!(f.head_role(), HeadRole::EquationHead);
        assert!(f.has_rigid_normal_forms());
        let simplified = simplify(
            &definition,
            &internal_term(&definition, "g{}(w{}(d{}()))"),
            SimplificationOptions::default(),
        )
        .expect("the term simplifies")
        .term;
        assert_eq!(
            simplified,
            internal_term(&definition, "g{}(b{}())"),
            "{attributes}"
        );
    }
}

fn step(w_attributes: &str, rule_left: &str, subject: &str) -> RewriteResult {
    let definition = anywhere_definition(w_attributes, rule_left);
    let subject = Pattern {
        term: internal_term(&definition, subject),
        constraints: Vec::new(),
    };
    rewrite_step(&definition, &subject, &mut FreshCounter::default())
}

/// The step from `g(w(a))`, where no equation applies at `w(a)`: the rule `g(b) => done` is not
/// refuted by the root of `w(a)`, whose value no attribute separates from `b` (`kk:t490`), so the
/// step is not stuck. The contrast, `w` a free constructor, refutes the rule and the step is
/// stuck.
#[test]
fn a_plain_anywhere_application_does_not_refute_a_rule_by_its_root() {
    for attributes in PLAIN_ANYWHERE {
        let plain = step(attributes, RULE_G_OF_B, "g{}(w{}(a{}()))");
        assert!(
            matches!(plain, RewriteResult::Indeterminate { .. }),
            "{attributes}: {plain:#?}"
        );
    }
    let free = step(FREE, RULE_G_OF_B, "g{}(w{}(a{}()))");
    assert!(matches!(free, RewriteResult::Stuck(_)), "{free:#?}");
}

/// The rule `g(w(X)) => done` on `g(b)`: a pattern headed by a plain `anywhere` symbol is not
/// apart from `b` either, and here the fixture's own equation `w(d) = b` makes `g(b)` an instance
/// of it, so the step is not stuck. The contrast, `w` a free constructor, refutes the rule by the
/// roots `w` and `b`, and the step is stuck.
#[test]
fn a_plain_anywhere_pattern_does_not_refute_a_rule_by_its_root() {
    let rule_left = "g{}(w{}(X:SortW{}))";
    for attributes in PLAIN_ANYWHERE {
        let plain = step(attributes, rule_left, "g{}(b{}())");
        assert!(
            !matches!(plain, RewriteResult::Stuck(_)),
            "{attributes}: {plain:#?}"
        );
    }
    let free = step(FREE, rule_left, "g{}(b{}())");
    assert!(matches!(free, RewriteResult::Stuck(_)), "{free:#?}");
}

fn equality(w_attributes: &str, left: &str, right: &str) -> Predicate {
    let definition = anywhere_definition(w_attributes, RULE_G_OF_B);
    simplify_predicate_with_solver(
        &definition,
        &Predicate::Equals(
            internal_term(&definition, left),
            internal_term(&definition, right),
        ),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the equality simplifies")
}

/// `\equals(w(a), b)` is not simplified to false at a plain `anywhere` head, whose application
/// no attribute separates from `b` (`kk:t490`). The contrast, `w` a free constructor, is false.
#[test]
fn a_plain_anywhere_application_is_not_apart_from_a_constructor() {
    for attributes in PLAIN_ANYWHERE {
        let plain = equality(attributes, "w{}(a{}())", "b{}()");
        assert_ne!(plain, Predicate::False, "{attributes}");
        assert_ne!(plain, Predicate::True, "{attributes}");
    }
    assert_eq!(equality(FREE, "w{}(a{}())", "b{}()"), Predicate::False);
}

/// `\equals(f(w(a)), b)`, where `f` has rigid normal forms and the equation `f(c) = b`: `w(a)`
/// may denote `c` (`kk:t490`), so `f(w(a))` is not a normal form apart from `b`, and the equality
/// is not false. The contrast, `w` a free constructor, makes `f(w(a))` a normal form that no
/// equation reaches, apart from `b`: false.
#[test]
fn a_rigid_head_over_a_plain_anywhere_argument_is_not_apart() {
    // As in `a_plain_anywhere_head_fires_its_equations_but_is_not_rigid`.
    let _run = crate::support::default_run_taking_functional_axiom();
    for attributes in PLAIN_ANYWHERE {
        let plain = equality(attributes, "f{}(w{}(a{}()))", "b{}()");
        assert_ne!(plain, Predicate::False, "{attributes}");
    }
    assert_eq!(equality(FREE, "f{}(w{}(a{}()))", "b{}()"), Predicate::False);
}

/// `w(a) = w(c)` at a plain `anywhere` head is not decomposed into `a = c` and refuted: the
/// head's applications may be equal at different arguments (`kk:t490`). The contrast, `w` a free
/// constructor, is refuted.
#[test]
fn a_plain_anywhere_equation_is_not_decomposed_into_a_refutation() {
    let unified = |w_attributes: &str| {
        let definition = anywhere_definition(w_attributes, RULE_G_OF_B);
        let pair = (
            internal_term(&definition, "w{}(a{}())"),
            internal_term(&definition, "w{}(c{}())"),
        );
        unify_term_pairs(&definition, Substitution::new(), [pair])
    };
    for attributes in PLAIN_ANYWHERE {
        let plain = unified(attributes);
        assert!(
            !matches!(plain, UnificationResult::Bottom(_)),
            "{attributes}: {plain:?}"
        );
    }
    let free = unified(FREE);
    assert!(matches!(free, UnificationResult::Bottom(_)), "{free:?}");
}

/// An overloaded free constructor is the injection of a value of a lower sort only through a
/// lesser overload whose sort is at or below that sort. `listVal` is only the lesser side of its
/// overload, so it is no injection at all: in every mode and every subsort arm it is refuted by
/// its sorts against a `Cons` value. The contrast is `listExp` against a `Val` value, which its
/// overload axiom may make equal, so no arm refutes the pair by its sorts.
///
/// `listExp` heads its overload axiom, so it is equated, declared a constructor or as kompile
/// writes it (a8's left-side test counts overload axioms): it states nothing beyond that
/// equation, which the matcher does not evaluate, so no arm refutes it by its sorts against a
/// `Cons` value either. (Re-expected from refuted, which read the declared constructor as free
/// and so as an injection from nothing below `Val`.)
///
/// This is FUN's `fun [] [] -> []`: matching the overload axiom of application, whose function
/// position is `inj{Cons, Exp}(K)`, against the list value `inj{Val, Exp}([...])`, left the
/// lesser list constructor open, so the `anywhere` rule desugaring the case never fired.
///
/// Refuting a list constructor as an injection from a sort no lesser overload reaches is its
/// distinctness at the arguments no lesser production covers, overload-equal of
/// overload-uncovered-arguments (kk:t407-overload-uncovered): the refutations are made in a
/// default-mode scope, as a run's, which records the reading; outside every scope they withhold.
/// The step that uses it is kk:t407-overload-uncovered (5): `listVal`, the family's least
/// member, is at uncovered arguments everywhere, so kk:t401-inj-ctor-distinct (3) (settled, no
/// reading to record) applies to it under the reading (k-rust-a8's ruling Q57 of 2026-12-04: no
/// written overload step makes the separation reading-free). NOT YET MET (k-rust-a8's ruling Q59
/// of 2026-12-04): the refutation rests on `listVal`'s no confusion, kk:t396-ctor-attribute-alone's
/// `constructors-unless-equated` (an overload axiom narrows the general symbol on its left, not
/// the lesser constructor on its right), so the record must hold t396's reading beside t407's;
/// the ruled branch of the matcher's `may_be_injected_from` asks only the overload row.
#[test]
fn an_overloaded_constructor_is_an_injection_only_from_its_lesser_overloads_sorts() {
    for list_exp in [CONSTRUCTOR_LIST_EXP, KOMPILED_LIST_EXP] {
        an_overloaded_constructor_is_an_injection_only_from_its_lesser_overloads_sorts_at(list_exp);
    }
}

/// `listExp` declared a constructor, which its overload axiom equates (class A of a8's ruling).
const CONSTRUCTOR_LIST_EXP: &str = "constructor{}(), total{}()";
/// `listExp` as kompile writes an overload-greater production.
const KOMPILED_LIST_EXP: &str = "anywhere{}(), functional{}(), injective{}()";

fn an_overloaded_constructor_is_an_injection_only_from_its_lesser_overloads_sorts_at(
    list_exp: &str,
) {
    let definition = overload_definition(list_exp);
    assert!(definition.overloads().is_overloaded(&"listVal".into()));
    let term = |source: &str| internal_term(&definition, source);
    let lifted = |sort: &str, head: &str| {
        term(&format!(
            "inj{{Sort{sort}{{}}, SortKItem{{}}}}({head}{{}}())"
        ))
    };
    for mode in MODES {
        let refuted = [
            (
                "subsort pattern, lesser only",
                term("inj{SortCons{}, SortKItem{}}(K:SortCons{})"),
                lifted("Val", "listVal"),
            ),
            (
                "subsort subject, lesser only",
                lifted("Val", "listVal"),
                lifted("Cons", "c"),
            ),
            (
                "bare variable, lesser only",
                term("K:SortCons{}"),
                term("listVal{}()"),
            ),
        ];
        for (arm, pattern, subject) in refuted {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let result = match_terms_in_definition(mode, &definition, &pattern, &subject);
            assert!(
                is_different_sorts(&result),
                "{list_exp} {mode:?} {arm}: {result:?}"
            );
            assert_eq!(
                scope.readings(),
                [UNCOVERED_OVERLOAD_EQUAL],
                "{list_exp} {mode:?} {arm}"
            );
        }
        let kept = [
            (
                "subsort pattern",
                term("inj{SortVal{}, SortKItem{}}(V:SortVal{})"),
                lifted("Exp", "listExp"),
            ),
            (
                "subsort subject",
                lifted("Exp", "listExp"),
                lifted("Val", "listVal"),
            ),
            ("bare variable", term("V:SortVal{}"), term("listExp{}()")),
            // The equated `listExp` against a `Cons` value: re-expected from refuted, which
            // rested on `listExp`'s freeness as a constructor.
            (
                "subsort pattern, equated greater",
                term("inj{SortCons{}, SortKItem{}}(K:SortCons{})"),
                lifted("Exp", "listExp"),
            ),
            (
                "subsort subject, equated greater",
                lifted("Exp", "listExp"),
                lifted("Cons", "c"),
            ),
            (
                "bare variable, equated greater",
                term("K:SortCons{}"),
                term("listExp{}()"),
            ),
        ];
        for (arm, pattern, subject) in kept {
            let result = match_terms_in_definition(mode, &definition, &pattern, &subject);
            assert!(
                !is_different_sorts(&result),
                "{list_exp} {mode:?} {arm}: {result:?}"
            );
            // Rewrite mode compares a rule's pattern as written with an operand whose root is
            // fixed (`matcher_root_policy`), so there the enqueued pair may still clash by head.
            if mode != MatchMode::Rewrite {
                assert!(
                    !matches!(result, MatchResult::Failed(_)),
                    "{list_exp} {mode:?} {arm}: {result:?}"
                );
            }
        }
    }
}
