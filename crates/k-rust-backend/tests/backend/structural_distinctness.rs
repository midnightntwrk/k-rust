//! Structural distinctness of ground terms (`Term::structurally_distinct_after_normalization`)
//! and the callers that refute through it: predicate simplification of `\equals` and the pairwise
//! disequalities `ceil_term` emits for set elements.
//!
//! A ground term whose heads are constructors or `anywhere` productions is not thereby a normal
//! form: with the anywhere equation `wrap(s(X)) = wrap(X)`, the ground `wrap(s(z))` equals
//! `wrap(z)`. Only an `anywhere` application the simplifier certified as a fixed point (its
//! `evaluated` bit) may decide an equality; constructor-only terms decide it as before.

use k_rust_backend::{
    definedness::ceil_term,
    definition::BackendDefinition,
    rule::Predicate,
    simplify::SimplificationOptions,
    smt::{NoSolver, SmtError, SmtSolver, Validity},
    stop::Stoppable,
    substitution::Substitution,
    term::Term,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{
    internal_term,
    unstopped::{simplify, simplify_predicate_with_solver},
    with_constructor_axioms,
};

/// `z`, `s`, `addr`, `sub`, `cell`, `spare` and `item` are constructors; `wrap` and `tag` are
/// `anywhere` productions (`wrap` with the `injective` attribute kompile emits, `tag` without
/// it); `wrap` carries the anywhere equation `wrap(s(X)) = wrap(X)`, with the requires clause
/// `condition() = true` when `guarded`; `tag` has no equation. `SortSub` is a subsort of
/// `SortAddress`; `SortNat` and `SortAddress` share no subsort.
fn definition(guarded: bool) -> BackendDefinition {
    definition_with(guarded, "")
}

/// [`definition`] with `attribute` (a KORE attribute such as `concrete{}()`, or empty) added to
/// the `unwrap` equation, and an anywhere production `pick` of sort `SortNat` without equations.
fn definition_with(guarded: bool, attribute: &str) -> BackendDefinition {
    internalized(&definition_source(guarded, attribute))
}

fn internalized(source: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// [`internalized`] with kompile's no-confusion and injectivity sentences for the constructors
/// (`support::with_constructor_axioms`): two constructor roots are apart, and a constructor is
/// decomposed, by a written sentence, for a test whose subject is not
/// kk:t396-ctor-attribute-alone.
fn kompiled(source: &str) -> BackendDefinition {
    let syntax =
        with_constructor_axioms(parse_definition(source).expect("definition should parse"));
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// The source of [`definition_with`].
fn definition_source(guarded: bool, attribute: &str) -> String {
    let attribute = if attribute.is_empty() {
        String::new()
    } else {
        format!(", {attribute}")
    };
    let requires = if guarded {
        r#"\equals{SortBool{}, R}(condition{}(), \dv{SortBool{}}("true"))"#
    } else {
        r#"\top{R}()"#
    };
    format!(
        r#"[]
            module MAIN
                sort SortNat{{}} []
                sort SortAddress{{}} []
                sort SortCell{{}} []
                sort SortSub{{}} []
                sort SortKItem{{}} []
                symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
                axiom{{R}} \exists{{R}}(
                    Value:SortAddress{{}},
                    \equals{{SortAddress{{}}, R}}(
                        Value:SortAddress{{}},
                        inj{{SortSub{{}}, SortAddress{{}}}}(From:SortSub{{}})
                    )
                ) [subsort{{SortSub{{}}, SortAddress{{}}}}()]
                axiom{{R}} \exists{{R}}(
                    Value:SortKItem{{}},
                    \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortSub{{}}, SortKItem{{}}}}(From:SortSub{{}}))
                ) [subsort{{SortSub{{}}, SortKItem{{}}}}()]
                axiom{{R}} \exists{{R}}(
                    Value:SortKItem{{}},
                    \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortNat{{}}, SortKItem{{}}}}(From:SortNat{{}}))
                ) [subsort{{SortNat{{}}, SortKItem{{}}}}()]
                axiom{{R}} \exists{{R}}(
                    Value:SortKItem{{}},
                    \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortAddress{{}}, SortKItem{{}}}}(From:SortAddress{{}}))
                ) [subsort{{SortAddress{{}}, SortKItem{{}}}}()]
                axiom{{R}} \exists{{R}}(
                    Value:SortKItem{{}},
                    \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortCell{{}}, SortKItem{{}}}}(From:SortCell{{}}))
                ) [subsort{{SortCell{{}}, SortKItem{{}}}}()]
                symbol sub{{}}() : SortSub{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol item{{}}(SortKItem{{}}) : SortCell{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortCellSet{{}}
                    [hook{{}}("SET.Set"), unit{{}}(setUnit{{}}()), element{{}}(setItem{{}}()),
                     concat{{}}(setConcat{{}}())]
                symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol s{{}}(SortNat{{}}) : SortNat{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol wrap{{}}(SortNat{{}}) : SortAddress{{}}
                    [anywhere{{}}(), functional{{}}(), injective{{}}()]
                symbol tag{{}}(SortNat{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}()]
                symbol pick{{}}(SortNat{{}}) : SortNat{{}} [anywhere{{}}(), functional{{}}()]
                symbol addr{{}}(SortNat{{}}) : SortAddress{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol cell{{}}(SortAddress{{}}) : SortCell{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol spare{{}}(SortAddress{{}}) : SortCell{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol condition{{}}() : SortBool{{}} [function{{}}(), total{{}}(), no-evaluators{{}}()]
                hooked-symbol setUnit{{}}() : SortCellSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
                hooked-symbol setItem{{}}(SortKItem{{}}) : SortCellSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.element")]
                hooked-symbol setConcat{{}}(SortCellSet{{}}, SortCellSet{{}}) : SortCellSet{{}}
                    [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}(), idem{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        {requires},
                        \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, s{{}}(X:SortNat{{}})), \top{{R}}())
                    ),
                    \equals{{SortAddress{{}}, R}}(
                        wrap{{}}(X0:SortNat{{}}),
                        \and{{SortAddress{{}}}}(wrap{{}}(X:SortNat{{}}), \top{{SortAddress{{}}}}())
                    )
                ) [label{{}}("unwrap"), anywhere{{}}(){attribute}]
            endmodule []"#
    )
}

/// A solver that answers every validity query with the same verdict.
struct FixedValiditySolver(Validity);

impl SmtSolver for FixedValiditySolver {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<k_rust_backend::smt::Satisfiability, SmtError>> {
        unreachable!()
    }

    fn check_predicates(
        &self,
        _known: &[Predicate],
        _substitution: &Substitution,
        _checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(Ok(self.0.clone()))
    }
}

fn simplified(definition: &BackendDefinition, source: &str) -> Term {
    simplify(
        definition,
        &internal_term(definition, source),
        SimplificationOptions::default(),
    )
    .expect("the term should simplify")
    .term
}

fn simplify_equality(
    definition: &BackendDefinition,
    left: &str,
    right: &str,
    solver: &dyn SmtSolver,
) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        &Predicate::Equals(
            internal_term(definition, left),
            internal_term(definition, right),
        ),
        &[],
        SimplificationOptions::default(),
        solver,
    )
    .expect("the equality should simplify")
}

/// A `SortCell` element of `SortCellSet`, the library Set of the fixture (its element declared
/// at `KItem`, where an overlap has no value): its injection into `KItem`.
const CELL_ITEM: &str = "inj{SortCell{}, SortKItem{}}";

fn set_of_cells(definition: &BackendDefinition, left: &str, right: &str) -> Term {
    internal_term(
        definition,
        &format!(
            "setConcat{{}}(setItem{{}}({CELL_ITEM}(cell{{}}({left}))), setItem{{}}({CELL_ITEM}(cell{{}}({right}))))"
        ),
    )
}

fn set_of_elements(definition: &BackendDefinition, left: &str, right: &str) -> Term {
    internal_term(
        definition,
        &format!(
            "setConcat{{}}(setItem{{}}({CELL_ITEM}({left})), setItem{{}}({CELL_ITEM}({right})))"
        ),
    )
}

fn has_disequality(predicates: &[Predicate]) -> bool {
    predicates
        .iter()
        .any(|predicate| matches!(predicate, Predicate::Not(inner) if matches!(**inner, Predicate::Equals(..))))
}

const REDEX: &str = "wrap{}(s{}(z{}()))";
const NORMAL: &str = "wrap{}(z{}())";

/// The roots compared are constructors whose distinctness and injectivity kompile writes: the
/// subject is the set's separation by roots, not kk:t396-ctor-attribute-alone (whose
/// attribute-only route `deferred_definedness` pins), so the fixture holds those sentences.
#[test]
fn set_definedness_separates_symbolic_elements_whose_roots_differ() {
    let definition = kompiled(&definition_source(false, ""));
    for (left, right, needs_disequality) in [
        (
            "cell{}(addr{}(X:SortNat{}))",
            "spare{}(addr{}(Y:SortNat{}))",
            false,
        ),
        (
            "cell{}(addr{}(s{}(X:SortNat{})))",
            "cell{}(addr{}(z{}()))",
            false,
        ),
        (
            "cell{}(addr{}(X:SortNat{}))",
            "cell{}(addr{}(Y:SortNat{}))",
            true,
        ),
        (
            "cell{}(wrap{}(s{}(X:SortNat{})))",
            "cell{}(wrap{}(z{}()))",
            true,
        ),
    ] {
        let set = set_of_elements(&definition, left, right);
        assert_eq!(
            has_disequality(&ceil_term(&definition, &set).unwrap()),
            needs_disequality,
            "{left}, {right}"
        );
    }
}

#[test]
fn predicate_simplification_refutes_apart_symbolic_terms() {
    let definition = definition(false);
    for (left, right) in [
        (
            "cell{}(addr{}(X:SortNat{}))",
            "spare{}(addr{}(Y:SortNat{}))",
        ),
        ("cell{}(addr{}(s{}(X:SortNat{})))", "cell{}(addr{}(z{}()))"),
    ] {
        assert_eq!(
            simplify_equality(&definition, left, right, &NoSolver),
            Predicate::False,
            "{left}, {right}"
        );
    }
}

#[test]
fn an_unnormalized_ground_anywhere_redex_is_not_structurally_distinct() {
    let definition = definition(false);
    let redex = internal_term(&definition, REDEX);
    let normal = internal_term(&definition, NORMAL);
    assert!(redex.concrete_after_normalization());

    assert!(!redex.structurally_distinct_after_normalization(&normal));
    assert!(
        !internal_term(&definition, &format!("cell{{}}({REDEX})"))
            .structurally_distinct_after_normalization(&internal_term(
                &definition,
                &format!("cell{{}}({NORMAL})")
            ))
    );
}

#[test]
fn constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct() {
    // `tag`'s rigid normal forms rest on `functional{}()` alone: outside a run they withhold
    // (krust-load-claims-carry-readings); a default run takes `functional-axiom` and records it.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = definition(false);
    let distinct =
        |left: &Term, right: &Term| left.structurally_distinct_after_normalization(right);
    let term = |source: &str| internal_term(&definition, source);

    assert!(distinct(&term("s{}(z{}())"), &term("z{}()")));
    assert!(distinct(
        &term("addr{}(s{}(z{}()))"),
        &term("addr{}(z{}())")
    ));
    // Distinct constructor heads decide whatever lies below them.
    assert!(distinct(
        &term(&format!("cell{{}}({REDEX})")),
        &term(&format!("spare{{}}({REDEX})"))
    ));
    // An uncertified anywhere application may normalize to any head of its sort.
    assert!(!distinct(&term(REDEX), &term("addr{}(z{}())")));
    // `tag` has no equation, so the simplifier certifies its applications as normal forms, and
    // two normal forms with different arguments are different values without `injective`.
    let tag_one = simplified(&definition, "tag{}(s{}(z{}()))");
    let tag_zero = simplified(&definition, "tag{}(z{}())");
    assert!(tag_one.attributes().evaluated);
    assert!(distinct(&tag_one, &tag_zero));
    assert!(!distinct(&term("tag{}(s{}(z{}()))"), &term("tag{}(z{}())")));
    let wrapped = simplified(&definition, NORMAL);
    assert!(wrapped.attributes().evaluated);
    assert!(distinct(&wrapped, &tag_zero));
}

#[test]
fn predicate_simplification_does_not_refute_an_anywhere_redex_equality() {
    // The equation normalizes both sides to `wrap(z)`.
    assert_eq!(
        simplify_equality(&definition(false), REDEX, NORMAL, &NoSolver),
        Predicate::True
    );

    // With an undecided requires clause the simplifier leaves `wrap(s(z))` as it is, a fixed
    // point that is not a normal form: `wrap(s(z)) = wrap(z)` holds when `condition()` does.
    let guarded = definition(true);
    let result = simplify_equality(
        &guarded,
        REDEX,
        NORMAL,
        &FixedValiditySolver(Validity::Contingent),
    );
    assert_ne!(result, Predicate::False);
    assert!(!matches!(result, Predicate::True));
}

#[test]
fn predicate_simplification_still_refutes_constructor_and_normal_form_equalities() {
    // As in `constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = definition(true);
    let solver = FixedValiditySolver(Validity::Contingent);
    assert_eq!(
        simplify_equality(&definition, "s{}(z{}())", "z{}()", &solver),
        Predicate::False
    );
    assert_eq!(
        simplify_equality(&definition, "tag{}(s{}(z{}()))", "tag{}(z{}())", &solver),
        Predicate::False
    );
    assert_eq!(
        simplify_equality(
            &definition,
            "cell{}(tag{}(z{}()))",
            "cell{}(wrap{}(z{}()))",
            &solver
        ),
        Predicate::False
    );
}

#[test]
fn set_definedness_keeps_the_disequality_of_an_anywhere_redex_and_its_normal_form() {
    let definition = definition(false);
    let set = set_of_cells(&definition, REDEX, NORMAL);

    assert!(has_disequality(&ceil_term(&definition, &set).unwrap()));

    // The same elements after normalization: `wrap(s(z))` becomes `wrap(z)`, so the set holds
    // one element twice. Set concatenation is nilpotent, so it is `\bottom`.
    let simplified = simplify_predicate_with_solver(
        &definition,
        &Predicate::Ceil(set),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the set definedness predicate should simplify");
    assert_eq!(simplified, Predicate::False);
}

#[test]
fn set_definedness_still_separates_constructor_and_certified_elements() {
    // As in `constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = definition(false);
    let constructors = set_of_cells(&definition, "addr{}(s{}(z{}()))", "addr{}(z{}())");
    assert!(!has_disequality(
        &ceil_term(&definition, &constructors).unwrap()
    ));

    // Before simplification the `tag` applications carry no normal-form certificate; after it,
    // they and `wrap(z)` are certified normal forms, separated without a residual disequality.
    let fresh = set_of_cells(&definition, "tag{}(s{}(z{}()))", "tag{}(z{}())");
    assert!(has_disequality(&ceil_term(&definition, &fresh).unwrap()));
    for (left, right) in [
        ("tag{}(s{}(z{}()))", "tag{}(z{}())"),
        (NORMAL, "tag{}(z{}())"),
    ] {
        let set = simplify(
            &definition,
            &set_of_cells(&definition, left, right),
            SimplificationOptions::default(),
        )
        .expect("the set should simplify")
        .term;
        assert!(
            !has_disequality(&ceil_term(&definition, &set).unwrap()),
            "{left}, {right}"
        );
    }
}

/// An injection pair with different sources is decided through the sort graph where that needs
/// no normal form; an anywhere-headed operand against an injection is not decided, certified
/// or not.
#[test]
fn injections_are_separated_by_sorts_only() {
    // As in `constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let solver = FixedValiditySolver(Validity::Contingent);
    let guarded = definition(true);
    // `SortNat` and `SortAddress` share no subsort: no value of one is a value of the other,
    // whatever `wrap(s(z))` normalizes to.
    assert_eq!(
        simplify_equality(
            &guarded,
            "item{}(inj{SortNat{}, SortKItem{}}(z{}()))",
            &format!("item{{}}(inj{{SortAddress{{}}, SortKItem{{}}}}({REDEX}))"),
            &solver,
        ),
        Predicate::False
    );
    // `SortSub` is a subsort of `SortAddress`: the pair is `inj{SortSub, SortAddress}(sub())`
    // against `wrap(s(z))`, which an anywhere equation may rewrite to that injection.
    let sub = "item{}(inj{SortSub{}, SortKItem{}}(sub{}()))";
    let wrapped = format!("item{{}}(inj{{SortAddress{{}}, SortKItem{{}}}}({REDEX}))");
    let undecided = simplify_equality(&guarded, sub, &wrapped, &solver);
    assert_ne!(undecided, Predicate::False);
    assert!(has_disequality(
        &ceil_term(
            &guarded,
            &internal_term(
                &guarded,
                &format!(
                    "setConcat{{}}(setItem{{}}({CELL_ITEM}({sub})), setItem{{}}({CELL_ITEM}({wrapped})))"
                ),
            ),
        )
        .unwrap()
    ));
    // Even once `wrap(s(z))` is normalized to the certified `wrap(z)`, a normal form headed by
    // an anywhere production is not apart from an injection: `anywhere{}()` puts `wrap` outside
    // kk:t401-inj-ctor-distinct's scope, and no sentence states the pair apart.
    // Moved: `\bottom` before (cause: APARTSTEP, ruling a8).
    assert_ne!(
        simplify_equality(&definition(false), sub, &wrapped, &NoSolver),
        Predicate::False
    );
}

/// Moved (cause: APARTSTEP, ruling a8): the certified `wrap(z)` was apart from the injection
/// before; an `anywhere` head is outside kk:t401-inj-ctor-distinct's scope, certified or not.
/// The contrast `addr(z)`, a constructor in the convention's scope at `SortSub` (one
/// `sortInjection{}()` symbol), is still apart.
#[test]
fn a_constructor_application_is_not_an_injection_but_an_anywhere_one_may_be() {
    // As in `constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = definition(false);
    let injected = internal_term(&definition, "inj{SortSub{}, SortAddress{}}(sub{}())");
    assert!(
        internal_term(&definition, "addr{}(z{}())")
            .structurally_distinct_after_normalization(&injected)
    );
    assert!(
        !internal_term(&definition, NORMAL).structurally_distinct_after_normalization(&injected)
    );
    assert!(!simplified(&definition, NORMAL).structurally_distinct_after_normalization(&injected));
}

/// `concrete` and `symbolic` choose when the evaluator uses an equation; the equation still
/// holds. Under `wrap(s(X)) = wrap(X) [symbolic]` the ground `wrap(s(z))` equals `wrap(z)` although
/// the evaluator does not rewrite it, and under `[concrete]` (which the evaluator reads as
/// "bound to a constructor-like term") `wrap(s(pick(z)))` equals `wrap(pick(z))`. Neither
/// subject may be certified as a normal form, so neither equality is refuted.
#[test]
fn an_equation_set_aside_by_concrete_or_symbolic_withholds_the_normal_form_certificate() {
    for (attribute, subject, equal) in [
        ("symbolic{}()", REDEX, NORMAL),
        (
            "concrete{}()",
            "wrap{}(s{}(pick{}(z{}())))",
            "wrap{}(pick{}(z{}()))",
        ),
    ] {
        let definition = definition_with(false, attribute);
        let left = simplified(&definition, subject);
        let right = simplified(&definition, equal);
        assert!(
            !left.attributes().evaluated,
            "{attribute}: {subject} must not be certified"
        );
        assert!(
            !left.structurally_distinct_after_normalization(&right),
            "{attribute}: {subject} and {equal} are equal under the equation"
        );
        let equality = simplify_equality(&definition, subject, equal, &NoSolver);
        assert_ne!(
            equality,
            Predicate::False,
            "{attribute}: {subject} = {equal} holds under the equation"
        );
    }
}

/// Without the attribute the evaluator applies the equation to both subjects. Its result
/// `wrap(z)` is certified as a normal form: `z` against the equation's `s(X)` is refuted by the
/// written F2 (kompile's sentences, kk:t396 not being this test's subject). Its result
/// `wrap(pick(z))` is not: `pick(z)` against `s(X)` is a constructor against an `anywhere{}()`
/// symbol no equation decides, ruling a8's case (d). `pick` heads no equation carrying the axiom
/// attribute `anywhere{}()` (only `wrap` does), so it is outside kk:t818-kore-anywhere-apart's
/// scope (its (7)) and the pair is withheld as KK-KRUST-L3-UNSTATED-APARTNESS: whether `unwrap`
/// applies again is withheld and nothing certifies the term.
#[test]
fn the_same_equation_without_the_attribute_is_applied_and_certifies_its_result() {
    // As in `constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = kompiled(&definition_source(false, ""));
    for (subject, result, certified) in [
        (REDEX, NORMAL, true),
        ("wrap{}(s{}(pick{}(z{}())))", "wrap{}(pick{}(z{}()))", false),
    ] {
        let left = simplified(&definition, subject);
        let right = simplified(&definition, result);
        assert_eq!(left, right, "{subject}");
        assert_eq!(left.attributes().evaluated, certified, "{subject}");
        assert_eq!(
            simplify_equality(&definition, subject, result, &NoSolver),
            Predicate::True,
            "{subject}"
        );
    }
}

/// A simplification whose left-hand side is a conjunction of term patterns is filed in the
/// predicate theory, so the term simplifier never tries it on an application, although it states
/// an equation between terms. Here the simplification `\and(tag(s(X)), tag(s(X))) = tag(X)` (hand-written
/// KORE; kompile never emits this shape) makes `tag(s(z))` equal to `tag(z)`. `tag` has no other
/// equation, so every offered scan fails. A definition holding such an equation certifies no
/// application, so `tag(s(z)) = tag(z)` is not refuted.
#[test]
fn a_conjunctive_left_hand_side_the_index_files_apart_withholds_every_certificate() {
    // As in `constructor_terms_and_certified_anywhere_normal_forms_stay_structurally_distinct`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let lemma = r#"
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortAddress{}, R}(
                        \and{SortAddress{}}(tag{}(s{}(X:SortNat{})), tag{}(s{}(X:SortNat{}))),
                        \and{SortAddress{}}(tag{}(X:SortNat{}), \top{SortAddress{}}())
                    )
                ) [simplification{}()]
            endmodule []"#;
    let source = definition_source(false, "").replace("\n            endmodule []", lemma);
    assert!(source.contains("simplification{}()"));
    let definition = internalized(&source);
    for subject in ["tag{}(s{}(z{}()))", "tag{}(z{}())", REDEX] {
        assert!(
            !simplified(&definition, subject).attributes().evaluated,
            "{subject} must not be certified"
        );
    }
    assert_ne!(
        simplify_equality(&definition, "tag{}(s{}(z{}()))", "tag{}(z{}())", &NoSolver),
        Predicate::False
    );
    // Without the lemma the same applications are certified and the equality is refuted.
    let plain = definition_with(false, "");
    assert!(
        simplified(&plain, "tag{}(s{}(z{}()))")
            .attributes()
            .evaluated
    );
    assert_eq!(
        simplify_equality(&plain, "tag{}(s{}(z{}()))", "tag{}(z{}())", &NoSolver),
        Predicate::False
    );
}

/// These concatenations combine disjoint bindings/elements and have no idempotence axiom.
/// A collision denotes bottom, so both strict wrappers denote bottom and their equality is top.
const DISJOINT_COLLECTIONS: &str = r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
  hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
  sort SortKItem{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  sort SortR{} []
  hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(mapUnit{}())]
  hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), unit{}(setUnit{}())]
  symbol cMap{}(SortMap{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol dMap{}(SortMap{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol cSet{}(SortSet{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol dSet{}(SortSet{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol ok{}() : SortR{} [constructor{}(), functional{}(), injective{}()]
endmodule []"#;

fn disjoint_collection_cases() -> [(&'static str, &'static str, &'static str, &'static str); 3] {
    [
        // The library Map (its key and value declared at `KItem`), where a shared key has no
        // value; at a Map sort of the text's own the value of a concatenation, and of an item,
        // would rest on the reading `hook-carries` of hook-at-declared-sort
        // (kk:t207-hook-result-sort (6), (7)), which these collisions are not about.
        (
            "map equal values",
            "Map",
            r#"mapConcat{}(mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))))"#,
            r#"mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))"#,
        ),
        (
            "map different values",
            "Map",
            r#"mapConcat{}(mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))))"#,
            r#"mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))"#,
        ),
        // The library Set (its element declared at `KItem`), where an overlap has no value.
        (
            "disjoint set",
            "Set",
            r#"setConcat{}(setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))))"#,
            r#"setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))"#,
        ),
    ]
}

#[test]
fn collision_wrappers_are_not_structurally_distinct() {
    let definition = internalized(DISJOINT_COLLECTIONS);
    for (name, kind, collision, singleton) in disjoint_collection_cases() {
        let left = internal_term(&definition, &format!("c{kind}{{}}({collision})"));
        let right = internal_term(&definition, &format!("d{kind}{{}}({collision})"));
        assert!(
            !left.structurally_distinct_after_normalization(&right),
            "{name}: strict wrappers of bottom are equal patterns"
        );
        assert_eq!(
            simplify_equality(
                &definition,
                &format!("c{kind}{{}}({collision})"),
                &format!("d{kind}{{}}({collision})"),
                &NoSolver,
            ),
            Predicate::True,
            "{name}"
        );
        assert!(
            internal_term(&definition, &format!("c{kind}{{}}({singleton})"))
                .structurally_distinct_after_normalization(&internal_term(
                    &definition,
                    &format!("d{kind}{{}}({singleton})"),
                )),
            "{name}: defined singleton wrappers stay distinct"
        );
    }
}

fn check_collision_implications(definition: &BackendDefinition, solver: &dyn SmtSolver) {
    use std::collections::BTreeSet;

    use k_rust_backend::implication::{
        ImplicationStatus, check_implication_with_existentials_complete,
    };
    use k_rust_kore::kore::parser::parse_pattern;

    let pattern = |source: &str| {
        let syntax = parse_pattern(source).expect("pattern should parse");
        definition
            .admit_unverified(&syntax, &[])
            .internalize_pattern()
            .expect("pattern should internalize")
    };
    for (name, kind, collision, singleton) in disjoint_collection_cases() {
        let consequent = pattern(&format!("c{kind}{{}}({}Unit{{}}())", kind.to_lowercase()));
        let antecedent = |collection: &str| {
            pattern(&format!(
                r"\and{{SortR{{}}}}(ok{{}}(), \equals{{SortR{{}}, SortR{{}}}}(c{kind}{{}}({collection}), d{kind}{{}}({collection})))"
            ))
        };
        let check = |antecedent| {
            check_implication_with_existentials_complete(
                definition,
                &antecedent,
                &BTreeSet::new(),
                &consequent,
                &BTreeSet::new(),
                solver,
            )
            .expect("the check should not stop")
            .expect("the implication should be checked")
        };
        let raw = check(antecedent(collision));
        assert_ne!(raw.status(), ImplicationStatus::Valid, "{name}: {raw:#?}");
        let normalized = check(pattern(r"\and{SortR{}}(ok{}(), \top{SortR{}}())"));
        assert_eq!(
            normalized.status(),
            ImplicationStatus::Invalid,
            "{name}: {normalized:#?}"
        );
        let vacuous = check(antecedent(singleton));
        assert_eq!(
            vacuous.status(),
            ImplicationStatus::Valid,
            "{name}: {vacuous:#?}"
        );
    }
}

#[test]
fn collision_implications_are_not_valid_without_a_solver() {
    check_collision_implications(&kompiled(DISJOINT_COLLECTIONS), &NoSolver);
}

#[cfg(feature = "z3")]
#[test]
fn collision_implications_are_not_valid_with_z3() {
    let definition = kompiled(DISJOINT_COLLECTIONS);
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
    check_collision_implications(&definition, &solver);
}

/// Library Map, Set and List sorts over `KItem`, the library `Int` (a map's keys of two different
/// integer literals share one header), the constructors `z` and `s`, and `tag`, an
/// `anywhere` production declared `functional{}()` with no equation and no one-value sentence:
/// its one value rests on that attribute alone (kk:t397-functional-attribute-alone), so its
/// applications owe definedness, which the reading `functional-axiom` states. Each collection
/// sort has two constructors `cX` and `dX` into `SortR`, so `cX(t)` and `dX(t)` are apart by
/// their roots and are different values exactly where `t` is defined (R-eq).
const FUNCTIONAL_ALONE_COLLECTIONS: &str = r#"[]
module MAIN
  sort SortNat{} []
  sort SortKItem{} []
  sort SortR{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
  hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
  hooked-sort SortList{} [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortNat{}, SortKItem{}}(From:SortNat{})))
      [subsort{SortNat{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
  symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
  symbol tag{}(SortNat{}) : SortNat{} [anywhere{}(), functional{}()]
  hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(mapUnit{}())]
  hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), unit{}(setUnit{}())]
  hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol listItem{}(SortKItem{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
  hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), total{}(), hook{}("LIST.concat"), assoc{}(), unit{}(listUnit{}())]
  symbol cMap{}(SortMap{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol dMap{}(SortMap{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol cSet{}(SortSet{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol dSet{}(SortSet{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol cList{}(SortList{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
  symbol dList{}(SortList{}) : SortR{} [constructor{}(), functional{}(), injective{}()]
endmodule []"#;

/// `n` as an item of the fixture's collections.
fn kitem(n: &str) -> String {
    format!("inj{{SortNat{{}}, SortKItem{{}}}}({n})")
}

fn tag(n: &str) -> String {
    format!("tag{{}}({n})")
}

/// Collections of [`FUNCTIONAL_ALONE_COLLECTIONS`] with the wrapper suffix of their sort, built
/// of `item`'s applications: [`tag`] for the functional-alone cases, the identity for the
/// functional-free controls. In each the collection's own condition holds without the reading:
/// a list owes nothing of its own, a map whose keys are the integers `0` and `1` has keys of one
/// header that differ at a literal, so apart in every reading and decided by the stored
/// `ceil_free` itself, and a map or set of one key has no pair.
fn defined_collections(item: impl Fn(&str) -> String) -> Vec<(&'static str, String)> {
    let item = |n: &str| kitem(&item(n));
    let int = |n: &str| format!("inj{{SortInt{{}}, SortKItem{{}}}}(\\dv{{SortInt{{}}}}(\"{n}\"))");
    vec![
        (
            "Map",
            format!("mapItem{{}}({}, {})", kitem("z{}()"), item("z{}()")),
        ),
        (
            "Map",
            format!(
                "mapConcat{{}}(mapItem{{}}({}, {}), mapItem{{}}({}, {}))",
                int("0"),
                item("z{}()"),
                int("1"),
                item("s{}(z{}())"),
            ),
        ),
        (
            "Map",
            format!("mapItem{{}}({}, {})", item("z{}()"), kitem("z{}()")),
        ),
        ("Set", format!("setItem{{}}({})", item("z{}()"))),
        (
            "List",
            format!(
                "listConcat{{}}(listItem{{}}({}), listItem{{}}({}))",
                item("z{}()"),
                item("z{}()")
            ),
        ),
    ]
}

/// Whether `cX(collection)` and `dX(collection)` are read as different values.
fn wrappers_distinct(definition: &BackendDefinition, kind: &str, collection: &str) -> bool {
    internal_term(definition, &format!("c{kind}{{}}({collection})"))
        .structurally_distinct_after_normalization(&internal_term(
            definition,
            &format!("d{kind}{{}}({collection})"),
        ))
}

/// A collection whose only obligations are one values resting on `functional{}()` alone, and
/// whose own condition holds without the reading, is defined under `functional-axiom`: each such
/// application denotes exactly one element there, a list of defined items is defined, and a map
/// or set of defined keys and values is defined where no two keys denote one element. So two
/// wrappers apart by their roots are different values in a default run, which takes the reading
/// and records it on that answer.
#[test]
fn a_functional_alone_side_under_a_collection_is_defined_in_a_default_run_by_the_reading() {
    let definition = internalized(FUNCTIONAL_ALONE_COLLECTIONS);
    for (kind, collection) in defined_collections(tag) {
        let run = crate::support::default_run();
        assert!(
            wrappers_distinct(&definition, kind, &collection),
            "{collection}"
        );
        assert_eq!(
            run.readings(),
            [crate::support::FUNCTIONAL_AXIOM],
            "{collection}"
        );
    }
}

/// The same refutations in a strict run stop at the reading, taking none
/// (`open(functional-attribute-meaning)`); outside every run, and in a withholding scope inside
/// a default run (work that must hold in every reading), they withhold: under the row's other
/// reading `stated-laws-only` `tag(z)` may denote nothing, and so may the collection.
#[test]
fn a_functional_alone_side_under_a_collection_halts_in_strict_mode_and_withholds_outside_runs() {
    use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let definition = internalized(FUNCTIONAL_ALONE_COLLECTIONS);
    for (kind, collection) in defined_collections(tag) {
        {
            let strict = ReadingScope::enter(ReadingMode::Strict);
            assert!(
                !wrappers_distinct(&definition, kind, &collection),
                "{collection}"
            );
            assert_eq!(
                strict.opened(),
                Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into()),
                "{collection}"
            );
            assert!(strict.readings().is_empty(), "{collection}");
        }
        assert!(
            !wrappers_distinct(&definition, kind, &collection),
            "{collection}"
        );
        let run = crate::support::default_run();
        {
            let withholding = ReadingScope::withholding();
            assert!(
                !wrappers_distinct(&definition, kind, &collection),
                "{collection}"
            );
            assert!(withholding.readings().is_empty(), "{collection}");
        }
        assert!(run.readings().is_empty(), "{collection}");
    }
}

/// Controls. The same collections built without `tag` are defined by construction: every scope
/// reads the wrappers as different values and no run records a reading or stops. Where the
/// other side is defined by construction the answer rests on no reading either. And a map or a
/// set with two keys (elements) under `tag` owes the distinctness of those keys, which the
/// reading does not state (it gives each application one value, not different ones): the
/// wrappers stay undecided in a default run, which records nothing.
#[test]
fn a_functional_free_collection_or_an_undecided_key_distinctness_reads_nothing() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let definition = internalized(FUNCTIONAL_ALONE_COLLECTIONS);
    for (kind, collection) in defined_collections(str::to_owned) {
        assert!(
            wrappers_distinct(&definition, kind, &collection),
            "{collection}"
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            assert!(
                wrappers_distinct(&definition, kind, &collection),
                "{collection}"
            );
            assert!(run.readings().is_empty(), "{collection}");
            assert_eq!(run.opened(), None, "{collection}");
        }
    }
    let one_side_free = {
        let run = crate::support::default_run();
        let left = internal_term(
            &definition,
            &format!("cSet{{}}(setItem{{}}({}))", kitem(&tag("z{}()"))),
        );
        let right = internal_term(
            &definition,
            &format!("dSet{{}}(setItem{{}}({}))", kitem("z{}()")),
        );
        (
            left.structurally_distinct_after_normalization(&right),
            run.readings(),
        )
    };
    assert_eq!(one_side_free, (true, Vec::new()));
    for (kind, collection) in [
        (
            "Set",
            format!(
                "setConcat{{}}(setItem{{}}({}), setItem{{}}({}))",
                kitem(&tag("z{}()")),
                kitem(&tag("s{}(z{}())"))
            ),
        ),
        (
            "Map",
            format!(
                "mapConcat{{}}(mapItem{{}}({}, {}), mapItem{{}}({}, {}))",
                kitem(&tag("z{}()")),
                kitem("z{}()"),
                kitem(&tag("s{}(z{}())")),
                kitem("z{}()")
            ),
        ),
    ] {
        let run = crate::support::default_run();
        assert!(
            !wrappers_distinct(&definition, kind, &collection),
            "{collection}"
        );
        assert!(run.readings().is_empty(), "{collection}");
    }
}
