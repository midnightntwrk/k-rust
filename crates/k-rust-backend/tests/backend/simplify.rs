//! Public contracts of `k_rust_backend::simplify`.

use k_rust_backend::{
    builtin::{BuiltinEffect, UnsupportedHookReason},
    definition::{BackendDefinition, DefinitionError, UnstatedDefinedness},
    diagnostic::{self, BackendDiagnostic},
    rewrite::Pattern,
    rule::Predicate,
    simplify::*,
    smt::{NoSolver, SmtError, SmtSolver, TranslationError, Validity},
    stop::Stoppable,
    substitution::Substitution,
    term::{Sort, Term, TermKind, Variable},
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::measure::{Counter, snapshot};
use std::sync::Arc;

// Explicit imports shadow the glob: these tests arm no stop and assert on the failure layer.
use crate::support::{
    first_origin, ground_cell_set_definition, ground_overload_definition,
    unstopped::{
        simplify, simplify_and_decide_predicate_with_solver, simplify_pattern_with_solver,
        simplify_predicate_with_solver, simplify_predicates_with_solver, simplify_with_solver,
    },
};

/// `SortS` carries a hook the backend does not know (`BOX.Box`): the tests read its literals of
/// different texts as different values and each as one element, which a hookless sort's literals
/// are only under a reading of kk:t440-hookless-token-dv. They are generic tokens, not strings, so
/// no `STRING` hook applies to them and the solver sees each as an opaque constant.
fn definition(axioms: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                hooked-sort SortS{{}} [hook{{}}("BOX.Box"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                symbol wrap{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}(), no-evaluators{{}}()]
                symbol budgetPair{{}}(SortS{{}}, SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}(), no-evaluators{{}}()]
                symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                hooked-symbol missingHook{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), hook{{}}("TEST.missing")]
                {axioms}
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn term(definition: &BackendDefinition, source: &str) -> Term {
    let syntax = parse_pattern(source).expect("term should parse");
    definition
        .admit_unverified(&syntax, &[])
        .internalize_term()
        .expect("term should internalize")
}

fn apart_terms_definition() -> BackendDefinition {
    definition(
        r#"
            sort SortE{} []
            sort SortOther{} []
            sort SortK{} []
            symbol a{}(SortS{}) : SortE{} [constructor{}(), functional{}(), injective{}()]
            symbol b{}(SortS{}) : SortE{} [constructor{}(), functional{}(), injective{}()]
            symbol g{}(SortOther{}) : SortOther{} [function{}()]
            symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
            axiom{R} \exists{R}(
                Value:SortK{},
                \equals{SortK{}, R}(Value:SortK{}, inj{SortS{}, SortK{}}(From:SortS{}))
            ) [subsort{SortS{}, SortK{}}()]
            axiom{R} \exists{R}(
                Value:SortK{},
                \equals{SortK{}, R}(Value:SortK{}, inj{SortOther{}, SortK{}}(From:SortOther{}))
            ) [subsort{SortOther{}, SortK{}}()]
        "#,
    )
}

fn free_application_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}(SortS{}) : SortS{} [constructor{}()]
                symbol p{}(SortS{}, SortS{}) : SortS{} [constructor{}()]
                symbol f{}(SortS{}) : SortS{} [function{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

#[test]
fn free_application_equality_decomposes_symbolic_unary_arguments() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "a{}(X:SortS{})"),
        term(&definition, "a{}(Y:SortS{})"),
    );
    assert_eq!(
        simplify_predicate(&definition, &predicate),
        Predicate::Equals(
            term(&definition, "X:SortS{}"),
            term(&definition, "Y:SortS{}"),
        ),
    );
}

#[test]
fn free_application_equality_keeps_the_residual_equality_when_the_budget_is_spent() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "a{}(a{}(a{}(a{}(a{}(X:SortS{})))))"),
        term(&definition, "a{}(a{}(a{}(a{}(a{}(Y:SortS{})))))"),
    );

    let leaf_equality = Predicate::Equals(
        term(&definition, "X:SortS{}"),
        term(&definition, "Y:SortS{}"),
    );
    for (max_iterations, expected) in [(0, predicate.clone()), (1, leaf_equality)] {
        let result = simplify_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions {
                max_iterations,
                budget: BudgetPolicy::Fail,
            },
            &NoSolver,
        );
        assert_eq!(
            result.expect("equivalent decomposition should keep an exact equality"),
            expected,
        );
    }
}

#[test]
fn free_application_equality_keeps_nested_possibly_empty_binary_images() {
    let definition = free_application_definition();
    let left = "p{}(f{}(X:SortS{}), Z:SortS{})";
    let right = "p{}(f{}(Y:SortS{}), W:SortS{})";
    let predicate = Predicate::Equals(
        term(&definition, &format!("a{{}}({left})")),
        term(&definition, &format!("a{{}}({right})")),
    );
    assert_eq!(
        simplify_predicate(&definition, &predicate),
        Predicate::Equals(term(&definition, left), term(&definition, right),),
    );
}

#[test]
fn free_application_equality_refutes_disequal_arguments() {
    let definition = free_application_definition();
    let predicate = Predicate::And(
        vec![
            Predicate::Equals(
                term(&definition, "a{}(X:SortS{})"),
                term(&definition, "a{}(Y:SortS{})"),
            ),
            Predicate::Not(Arc::new(Predicate::Equals(
                term(&definition, "X:SortS{}"),
                term(&definition, "Y:SortS{}"),
            ))),
        ]
        .into(),
    );
    assert_eq!(
        simplify_predicate(&definition, &predicate),
        Predicate::False
    );
}

#[test]
fn free_application_equality_decomposes_defined_binary_arguments() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "p{}(X:SortS{}, Z:SortS{})"),
        term(&definition, "p{}(Y:SortS{}, Z:SortS{})"),
    );
    assert_eq!(
        simplify_predicate(&definition, &predicate),
        Predicate::Equals(
            term(&definition, "X:SortS{}"),
            term(&definition, "Y:SortS{}"),
        ),
    );
}

#[test]
fn free_application_equality_decomposes_multiple_argument_pairs() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "p{}(X:SortS{}, Z:SortS{})"),
        term(&definition, "p{}(Y:SortS{}, W:SortS{})"),
    );
    let expected = Predicate::And(
        vec![
            Predicate::Equals(
                term(&definition, "X:SortS{}"),
                term(&definition, "Y:SortS{}"),
            ),
            Predicate::Equals(
                term(&definition, "Z:SortS{}"),
                term(&definition, "W:SortS{}"),
            ),
        ]
        .into(),
    );
    assert_eq!(simplify_predicate(&definition, &predicate), expected,);
}

#[test]
fn free_application_equality_flattens_a_deep_defined_binary_spine() {
    let definition = free_application_definition();
    let depth = 100;
    let spine = |prefix| {
        let mut source = "End:SortS{}".to_owned();
        for index in (0..depth).rev() {
            source = format!("p{{}}({prefix}{index}:SortS{{}}, {source})");
        }
        term(&definition, &source)
    };
    let predicate = Predicate::Equals(spine('A'), spine('B'));
    let expected = Predicate::And(
        (0..depth)
            .map(|index| {
                Predicate::Equals(
                    term(&definition, &format!("A{index}:SortS{{}}")),
                    term(&definition, &format!("B{index}:SortS{{}}")),
                )
            })
            .collect(),
    );
    let before = snapshot();
    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("a defined constructor spine should flatten within the default budget");
    let work = snapshot().delta(&before);
    assert_eq!(result, expected);
    eprintln!(
        "deep spine: {} simplify rounds",
        work.get(Counter::SimplifyRounds)
    );
    // Two source-term rounds, then one round for each side of each leaf equality.
    assert_eq!(work.get(Counter::SimplifyRounds), 2 * (depth as u64 + 1));
}

#[test]
fn free_application_equality_flattens_with_only_one_defined_side() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "p{}(X:SortS{}, p{}(Z:SortS{}, U:SortS{}))"),
        term(
            &definition,
            "p{}(f{}(Y:SortS{}), p{}(f{}(W:SortS{}), f{}(V:SortS{})))",
        ),
    );
    let expected = Predicate::And(
        vec![
            Predicate::Equals(
                term(&definition, "X:SortS{}"),
                term(&definition, "f{}(Y:SortS{})"),
            ),
            Predicate::Equals(
                term(&definition, "Z:SortS{}"),
                term(&definition, "f{}(W:SortS{})"),
            ),
            Predicate::Equals(
                term(&definition, "U:SortS{}"),
                term(&definition, "f{}(V:SortS{})"),
            ),
        ]
        .into(),
    );
    assert_eq!(simplify_predicate(&definition, &predicate), expected);
    let Predicate::Equals(left, right) = predicate else {
        unreachable!()
    };
    assert_eq!(
        simplify_predicate(&definition, &Predicate::Equals(right, left)),
        Predicate::And(
            vec![
                Predicate::Equals(
                    term(&definition, "f{}(Y:SortS{})"),
                    term(&definition, "X:SortS{}")
                ),
                Predicate::Equals(
                    term(&definition, "f{}(W:SortS{})"),
                    term(&definition, "Z:SortS{}")
                ),
                Predicate::Equals(
                    term(&definition, "f{}(V:SortS{})"),
                    term(&definition, "U:SortS{}")
                ),
            ]
            .into()
        )
    );
}

#[test]
fn free_application_equality_preserves_possibly_empty_binary_images() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "p{}(f{}(X:SortS{}), Z:SortS{})"),
        term(&definition, "p{}(f{}(Y:SortS{}), W:SortS{})"),
    );
    assert_eq!(simplify_predicate(&definition, &predicate), predicate);
}

#[test]
fn free_application_equality_decomposes_possibly_empty_unary_images() {
    let definition = free_application_definition();
    let predicate = Predicate::Equals(
        term(&definition, "a{}(f{}(X:SortS{}))"),
        term(&definition, "a{}(f{}(Y:SortS{}))"),
    );
    assert_eq!(
        simplify_predicate(&definition, &predicate),
        Predicate::Equals(
            term(&definition, "f{}(X:SortS{})"),
            term(&definition, "f{}(Y:SortS{})"),
        ),
    );
}

#[test]
fn predicate_simplification_preserves_definedness_for_apart_partial_terms() {
    let definition = apart_terms_definition();
    let simplify_equality = |left: &str, right: &str| {
        simplify_predicate_with_solver(
            &definition,
            &Predicate::Equals(term(&definition, left), term(&definition, right)),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the apart equality should simplify")
    };

    // Disjoint constructor images are equal exactly where both partial arguments are empty.
    assert_eq!(
        simplify_equality("a{}(f{}(X:SortS{}))", "b{}(f{}(Y:SortS{}))"),
        Predicate::And(
            vec![
                Predicate::Not(Arc::new(Predicate::Ceil(term(
                    &definition,
                    "f{}(X:SortS{})",
                )))),
                Predicate::Not(Arc::new(Predicate::Ceil(term(
                    &definition,
                    "f{}(Y:SortS{})",
                )))),
            ]
            .into()
        )
    );
    // An element variable denotes a value, so the left constructor image cannot be empty.
    assert_eq!(
        simplify_equality("a{}(X:SortS{})", "b{}(f{}(Y:SortS{}))"),
        Predicate::False
    );
}

#[test]
fn separated_injection_equality_preserves_partial_definedness() {
    let definition = apart_terms_definition();
    let result = simplify_predicate_with_solver(
        &definition,
        &Predicate::Equals(
            term(&definition, "inj{SortS{}, SortK{}}(f{}(X:SortS{}))"),
            term(&definition, "inj{SortOther{}, SortK{}}(g{}(Y:SortOther{}))"),
        ),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the separated injection equality should simplify");

    // Separated source sorts forbid a common value but permit both denotations to be empty.
    assert_ne!(result, Predicate::False);
}

/// `SortS` carries a hook the backend does not know: the equations write its literals as values.
fn anywhere_cache_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol cached{}(SortBool{}) : SortS{}
                    [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
                symbol guarded{}() : SortS{}
                    [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
                symbol condition{}() : SortBool{}
                    [function{}(), total{}(), no-evaluators{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortBool{}, R}(
                                B:SortBool{},
                                \dv{SortBool{}}("true")
                            ),
                            \top{R}()
                        )
                    ),
                    \equals{SortS{}, R}(
                        cached{}(B:SortBool{}),
                        \and{SortS{}}(
                            \dv{SortS{}}("result"),
                            \top{SortS{}}()
                        )
                    )
                ) [label{}("cached-true"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortBool{}, R}(
                            condition{}(),
                            \dv{SortBool{}}("true")
                        ),
                        \top{R}()
                    ),
                    \equals{SortS{}, R}(
                        guarded{}(),
                        \and{SortS{}}(
                            \dv{SortS{}}("guarded-result"),
                            \top{SortS{}}()
                        )
                    )
                ) [label{}("guarded"), anywhere{}()]
            endmodule []"#,
    )
    .expect("anywhere cache definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("anywhere cache definition should internalize")
}

fn overload_cache_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortSub{} []
                sort SortTop{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol topValue{}() : SortTop{} [constructor{}()]
                symbol lesser{}(SortSub{}) : SortSub{} [constructor{}()]
                symbol greater{}(SortTop{}) : SortTop{}
                    [functional{}(), injective{}(), no-evaluators{}()]
                axiom{R} \exists{R}(
                    Value:SortTop{},
                    \equals{SortTop{}, R}(
                        Value:SortTop{},
                        inj{SortSub{}, SortTop{}}(From:SortSub{})
                    )
                ) [subsort{SortSub{}, SortTop{}}()]
                axiom{} \equals{SortTop{}, SortTop{}}(
                    greater{}(inj{SortSub{}, SortTop{}}(X:SortSub{})),
                    inj{SortSub{}, SortTop{}}(lesser{}(X:SortSub{}))
                ) [symbol-overload{}(greater{}(), lesser{}())]
            endmodule []"#,
    )
    .expect("overload cache definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("overload cache definition should internalize")
}

#[test]
fn fresh_anywhere_application_runs_its_equation_before_caching() {
    let definition = anywhere_cache_definition();
    let input = term(&definition, r#"cached{}(\dv{SortBool{}}("true"))"#);
    assert!(!input.attributes().evaluated);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the fresh anywhere equation should simplify");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("result")"#));
    assert_eq!(result.applied_rules, ["cached-true"]);
}

#[test]
fn closed_anywhere_application_caches_an_inapplicable_equation_scan() {
    let definition = anywhere_cache_definition();
    let input = term(&definition, r#"cached{}(\dv{SortBool{}}("false"))"#);

    let first = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the incompatible equation should reach a fixed point");
    assert_eq!(first.term, input);
    assert!(first.term.attributes().evaluated);

    let second = simplify(&definition, &first.term, SimplificationOptions::default())
        .expect("the cached fixed point should stay simplified");
    assert!(second.term.attributes().evaluated);
    assert!(second.applied_rules.is_empty());
}

#[test]
fn closed_overloaded_application_caches_an_inapplicable_equation_scan() {
    let definition = overload_cache_definition();
    let input = term(&definition, "greater{}(topValue{}())");
    assert!(!input.attributes().evaluated);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the normalized overloaded head should reach a fixed point");

    // t493 + a8 option 3: no refutation under a non-free head; BLOCKED5 row 1's overload policy
    // (meet-closed-family) may restore it. `greater(inj(X))` against `greater(topValue())` would
    // be refuted only by `inj(X)` against `topValue()` under `greater`, which no sentence states
    // injective, so the equation is undecided there: the term is left as it is, and the scan is
    // not cached as a normal form, so a second simplification scans again and is still undecided.
    assert_eq!(result.term, input);
    assert!(!result.term.attributes().evaluated);
    assert!(result.applied_rules.is_empty());

    let second = simplify(&definition, &result.term, SimplificationOptions::default())
        .expect("the uncached application should simplify again");
    assert_eq!(second.term, input);
    assert!(!second.term.attributes().evaluated);
    assert!(second.applied_rules.is_empty());
}

fn instance_equation_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortS{}) : SortS{}
                    [function{}(), functional{}(), injective{}(), no-evaluators{}()]
                symbol h{}(SortS{}) : SortS{} [functional{}(), injective{}()]
                symbol k{}(SortS{}) : SortS{} [functional{}(), injective{}()]
                symbol g{}(SortS{}) : SortS{} [function{}(), functional{}(), no-evaluators{}()]
                axiom{R} \implies{R}(\top{R}(),
                    \equals{SortS{}, R}(f{}(X:SortS{}), \and{SortS{}}(g{}(X:SortS{}), \top{SortS{}}())))
                    [label{}("f-instance"), simplification{}()]
                axiom{R} \implies{R}(\top{R}(),
                    \equals{SortS{}, R}(h{}(X:SortS{}), \and{SortS{}}(g{}(X:SortS{}), \top{SortS{}}())))
                    [label{}("h-instance"), simplification{}()]
                axiom{R} \implies{R}(\top{R}(),
                    \equals{SortS{}, R}(k{}(a{}()), \and{SortS{}}(a{}(), \top{SortS{}}())))
                    [label{}("k-at-a"), simplification{}()]
            endmodule []"#,
    )
    .expect("instance equation definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("instance equation definition should internalize")
}

/// An equation holds at every instance of its left-hand side, so binding `X = b` applies
/// `f(X) = g(X)` to `f(b)` whatever `f` is: no injectivity is needed. Cause: `h`, declared
/// `functional` and `injective` without `function` (as kompile declares an overload
/// production), is an uninterpreted head (kk:t493 unique-output), and its equation applies by
/// that instance as `f`'s does. Contrast: `f`, a declared function, was compared by its
/// arguments already.
#[test]
fn an_equation_applies_by_one_instance_at_a_non_free_head() {
    let definition = instance_equation_definition();
    for (head, label) in [("f", "f-instance"), ("h", "h-instance")] {
        let input = term(&definition, &format!("{head}{{}}(b{{}}())"));
        let result = simplify(&definition, &input, SimplificationOptions::default())
            .expect("the instance should apply");
        assert_eq!(result.term, term(&definition, "g{}(b{}())"), "{head}");
        assert_eq!(result.applied_rules, [label], "{head}");
    }
}

/// `k(a)` against `k(b)` is never refuted at the uninterpreted head `k`: equal applications of
/// `k` need not have equal arguments (kk:t493 unique-output), so the clash of `a` with `b`
/// under the instance binds nothing and refutes nothing. The equation `k(a) = a` is left
/// undecided at `k(b)`, so the scan is not cached as inapplicable. Contrast: before kk:t493
/// unique-output read `injective{}()` as injectivity, the same clash at an overload production
/// was a refutation (`closed_overloaded_application_caches_an_inapplicable_equation_scan`).
#[test]
fn an_equation_at_a_non_free_head_is_not_refuted_by_an_argument_clash() {
    let definition = instance_equation_definition();
    let input = term(&definition, "k{}(b{}())");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the undecided equation should leave the subject");
    assert_eq!(result.term, input);
    assert!(!result.term.attributes().evaluated);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn symbolic_anywhere_application_remains_unevaluated() {
    let definition = anywhere_cache_definition();
    let input = term(&definition, "cached{}(B:SortBool{})");

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the symbolic anywhere application should remain valid");

    assert_eq!(result.term, input);
    assert!(!result.term.attributes().evaluated);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn relevant_path_replacement_bypasses_the_anywhere_cache() {
    let definition = anywhere_cache_definition();
    let false_value = term(&definition, r#"\dv{SortBool{}}("false")"#);
    let true_value = term(&definition, r#"\dv{SortBool{}}("true")"#);
    let input = term(&definition, r#"cached{}(\dv{SortBool{}}("false"))"#);
    let cached = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the incompatible equation should reach a fixed point")
        .term;
    assert!(cached.attributes().evaluated);

    let result = simplify_with_solver(
        &definition,
        &cached,
        &[Predicate::Equals(true_value, false_value)],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the replacement should invalidate the cached fixed point");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("result")"#));
    assert_eq!(result.applied_rules, ["cached-true"]);
}

#[test]
fn indeterminate_anywhere_equation_scan_remains_unevaluated() {
    let definition = anywhere_cache_definition();
    let input = term(&definition, "guarded{}()");

    let result = simplify_with_solver(
        &definition,
        &input,
        &[],
        SimplificationOptions::default(),
        &FixedValiditySolver(Validity::Contingent),
    )
    .expect("an indeterminate equation should leave the subject unchanged");

    assert_eq!(result.term, input);
    assert!(!result.term.attributes().evaluated);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn path_refuted_anywhere_equation_is_rechecked_under_opposing_assumptions() {
    let definition = anywhere_cache_definition();
    let input = term(&definition, "guarded{}()");
    let requires = Predicate::Equals(
        term(&definition, "condition{}()"),
        term(&definition, r#"\dv{SortBool{}}("true")"#),
    );
    let refuting_assumptions = [Predicate::Not(Arc::new(requires.clone()))];

    let refuted = simplify_with_solver(
        &definition,
        &input,
        &refuting_assumptions,
        SimplificationOptions::default(),
        &FixedValiditySolver(Validity::Refuted),
    )
    .expect("the refuted equation should leave the subject unchanged");
    assert_eq!(refuted.term, input);
    assert!(!refuted.term.attributes().evaluated);
    assert!(refuted.applied_rules.is_empty());

    let discharged = simplify_with_solver(
        &definition,
        &refuted.term,
        &[requires],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the equation should be reconsidered under the opposing assumptions");
    assert_eq!(
        discharged.term,
        term(&definition, r#"\dv{SortS{}}("guarded-result")"#)
    );
    assert_eq!(discharged.applied_rules, ["guarded"]);
}

#[test]
fn ceil_of_distinct_normalized_ground_cells_in_a_set_is_true() {
    // The cells' values rest on `functional{}()` alone: outside a run the claims withhold
    // (krust-load-claims-carry-readings); a default run keeps them and records `functional-axiom`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = ground_cell_set_definition();
    let set = term(
        &definition,
        r#"setConcat{}(
            setItem{}(cell{}(f{}(\dv{SortValue{}}("a")))),
            setItem{}(cell{}(g{}(\dv{SortValue{}}("a"))))
        )"#,
    );

    let simplified = simplify_predicate_with_solver(
        &definition,
        &Predicate::Ceil(set),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the set definedness predicate should simplify");

    assert_eq!(simplified, Predicate::True);
}

#[test]
fn structural_equality_keeps_ordinary_ground_functions_symbolic() {
    let definition = ground_cell_set_definition();
    let equality = Predicate::Equals(
        term(&definition, r#"f{}(h{}(\dv{SortValue{}}("a")))"#),
        term(&definition, r#"g{}(h{}(\dv{SortValue{}}("a")))"#),
    );

    let simplified = simplify_predicate_with_solver(
        &definition,
        &equality,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the symbolic equality should simplify without being decided");

    assert_eq!(simplified, equality);
}

#[test]
fn structural_equality_keeps_variable_bearing_anywhere_terms_symbolic() {
    let definition = ground_cell_set_definition();
    let equality = Predicate::Equals(
        term(&definition, "f{}(X:SortValue{})"),
        term(&definition, r#"g{}(\dv{SortValue{}}("a"))"#),
    );

    let simplified = simplify_predicate_with_solver(
        &definition,
        &equality,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the symbolic equality should simplify without being decided");

    assert_eq!(simplified, equality);
}

#[test]
fn structural_equality_runs_after_anywhere_normalization() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol value{}() : SortS{} [constructor{}()]
                symbol box{}(SortS{}) : SortS{}
                    [anywhere{}(), functional{}(), injective{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortS{}, R}(X:SortS{}, value{}()),
                            \top{R}()
                        )
                    ),
                    \equals{SortS{}, R}(
                        box{}(X:SortS{}),
                        \and{SortS{}}(value{}(), \top{SortS{}}())
                    )
                ) [anywhere{}()]
            endmodule []"#,
    )
    .expect("anywhere definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("anywhere definition should internalize");
    let equality = Predicate::Equals(
        term(&definition, "box{}(value{}())"),
        term(&definition, "value{}()"),
    );

    let simplified = simplify_predicate_with_solver(
        &definition,
        &equality,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the anywhere equality should simplify");

    assert_eq!(simplified, Predicate::True);
}

#[test]
fn is_k_result_decides_ground_overloads_and_preserves_symbolic_cases() {
    // As in `ceil_of_distinct_normalized_ground_cells_in_a_set_is_true`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let definition = ground_overload_definition();
    let true_term = term(&definition, r#"\dv{SortBool{}}("true")"#);
    let false_term = term(&definition, r#"\dv{SortBool{}}("false")"#);
    let cases = [
        (
            "exps{}(inj{SortVal{}, SortExp{}}(val{}()), inj{SortVals{}, SortExps{}}(dotVals{}()))",
            Some(&true_term),
        ),
        (
            "exps{}(fun{}(), inj{SortVals{}, SortExps{}}(dotVals{}()))",
            Some(&false_term),
        ),
        (
            "exps{}(E:SortExp{}, inj{SortVals{}, SortExps{}}(dotVals{}()))",
            None,
        ),
        (
            "exps{}(ordinary{}(fun{}()), inj{SortVals{}, SortExps{}}(dotVals{}()))",
            None,
        ),
    ];

    // Deciding the ground cases lowers `exps` to `vals` through its overload equation
    // (overload-covered-arguments) or refutes the lowering by its distinctness at uncovered
    // arguments (overload-uncovered-arguments): the simplification runs in a default-mode scope,
    // as a run's, which takes and records those readings.
    for (list, expected) in cases {
        let input = term(
            &definition,
            &format!(
                "isKResult{{}}(kseq{{}}(inj{{SortExps{{}}, SortKItem{{}}}}({list}), dotk{{}}()))"
            ),
        );
        let scope = k_rust_backend::open_point::ReadingScope::enter(
            k_rust_backend::open_point::ReadingMode::Default,
        );
        let result = simplify(&definition, &input, SimplificationOptions::default())
            .expect("isKResult should simplify");
        assert_eq!(
            result.term,
            expected.unwrap_or(&input).clone(),
            "{list}: {:?}",
            scope.readings()
        );
    }
}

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

/// A solver whose encoding cannot pose any query.
struct UntranslatableSolver(TranslationError);

impl UntranslatableSolver {
    fn non_boolean_and(definition: &BackendDefinition) -> Self {
        Self(TranslationError::MayDenoteSeveral(term(
            definition,
            r"\and{SortS{}}(Y:SortS{}, Z:SortS{})",
        )))
    }
}

impl SmtSolver for UntranslatableSolver {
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
        Ok(Err(SmtError::Translation(self.0.clone())))
    }
}

/// A partial pure hook with no evaluator and no equation, on constructor-like arguments, is a
/// term whose value and definedness the backend does not compute: simplification leaves it as
/// written, with the diagnostic naming the hook and `NotImplemented`, and no error, since no
/// step depends on it here.
///
/// (Moved: it was the unsupported-hook error at once; only an execution step that depends on it
/// is now refused, `unimplemented_partial_hooks`.)
#[test]
fn unimplemented_partial_hook_on_constructor_like_arguments_stays_unevaluated() {
    let definition = definition("");
    let input = term(&definition, r#"missingHook{}(\dv{SortS{}}("value"))"#);

    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));

    assert_eq!(result.expect("no error").term, input);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UnsupportedHookUnevaluated {
            hook: "TEST.missing".to_owned(),
            reason: UnsupportedHookReason::NotImplemented,
        }]
    );
}

/// A `total` hook whose value the definition does not give on its arguments, such as
/// `2.0 ^Float 0.5` (no sentence of K's text and no decided row states it: kk:t535-float-pow-exact
/// rules exact powers only), is not an unsupported hook: `function{}()` beside `total{}()` states
/// exactly one value, which no sentence names (kk:t296-total-silent-hook), so the application
/// denotes that value and stays as it is, defined, reading nothing and warned of nowhere (a value
/// left open by design), and a context that does not depend on the value still simplifies
/// (`false andBool _` is `false`).
///
/// (Moved: the source was `substrString("hello", 3, 1)`, now the open point
/// substr-start-after-end, whose remaining readings all give a value at a `total` symbol, so it
/// is left unevaluated by design and warned of no more. Moved again: `chrChar` of a surrogate is
/// now the open point string-surrogate-code-points (kk:t802, whose readings kk:t712's are;
/// before CHRROWS t712's own row), where outside a run's scope the application at a `total`
/// symbol is left unevaluated, defined at defined arguments and naming the point, so it is
/// warned of no more either. Moved by LP7FIX: where the readings taken give no value beside
/// `total{}()`'s one value, the withholding was warned of again. Moved by REACH: the source was
/// that `chrChar(55296)` at a `total` symbol, whose decided no value under
/// `scalar-values-only` meets the declaration's one value, so the text has no model there
/// under the registry's defaults (a default-mode run records the contradiction, a strict run
/// stops; `builtin::string`'s and `hook_open_points`' pins). That is no value the definition
/// leaves open, so this pin's source is now an application no reading reaches.)
#[test]
fn an_unspecified_hook_value_stays_unevaluated_without_an_error() {
    let definition = definition(
        r#"
            hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
            hooked-symbol pow{}(SortFloat{}, SortFloat{}) : SortFloat{}
                [function{}(), total{}(), hook{}("FLOAT.pow")]
            hooked-symbol eqFloat{}(SortFloat{}, SortFloat{}) : SortBool{}
                [function{}(), total{}(), hook{}("FLOAT.eq")]
            hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            "#,
    );
    let unspecified = r#"pow{}(\dv{SortFloat{}}("2.0"), \dv{SortFloat{}}("0.5"))"#;
    let input = term(&definition, unspecified);

    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));

    assert_eq!(
        result.expect("an unspecified value is not an error").term,
        input
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let guarded = term(
        &definition,
        &format!(
            r#"andBool{{}}(\dv{{SortBool{{}}}}("false"), eqFloat{{}}({unspecified}, \dv{{SortFloat{{}}}}("1.0")))"#
        ),
    );
    let (result, _) =
        diagnostic::collect(|| simplify(&definition, &guarded, SimplificationOptions::default()));
    assert_eq!(
        result.expect("an unspecified value is not an error").term,
        term(&definition, r#"\dv{SortBool{}}("false")"#)
    );
}

/// `chrChar(55296)` at a symbol declared `function{}()` and `total{}()`, simplified outside every
/// run (no reading scope), stays as written, defined, with no warning and no reading taken.
///
/// Whether a String holds a surrogate code point is string-surrogate-code-points' point
/// (kk:t802-string-surrogate-characters), whose decided default `scalar-values-only` gives the
/// application no value. Inside a run that no value meets the one value the declaration states,
/// and the text has no model there under the defaults (ruling REACH: a default-mode run records
/// the hook's contradiction of the declaration, a strict run stops at the point;
/// `builtin::string`'s and `hook_open_points`' pins). Work in no scope takes no reading, so
/// what it holds of the application is only what every model of the text gives it: `total{}()`
/// states that it has exactly one value at defined arguments, so it is defined. Its value is
/// named by no sentence, so it is left as written. A defined application at an open point is
/// a value left open by design and is warned of nowhere, and discarded by `false andBool _` it
/// leaves no definedness obligation. Contrast, differing in `total{}()` alone: the same
/// application at a symbol declared `function{}()` only has a definedness no reading taken here
/// decides, so it is warned of, naming the point, and discarded it leaves its `\ceil`.
#[test]
fn a_surrogate_chr_at_a_total_symbol_outside_a_run_stays_defined_unwarned_and_reads_nothing() {
    let definition = definition(
        r#"
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol chr{}(SortInt{}) : SortString{}
                [function{}(), total{}(), hook{}("STRING.chr")]
            hooked-symbol partialChr{}(SortInt{}) : SortString{}
                [function{}(), hook{}("STRING.chr")]
            hooked-symbol eqString{}(SortString{}, SortString{}) : SortBool{}
                [function{}(), total{}(), hook{}("STRING.eq")]
            hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            "#,
    );
    // U+D800, the first surrogate code point.
    let application = |symbol: &str| format!(r#"{symbol}{{}}(\dv{{SortInt{{}}}}("55296"))"#);
    let discarded = |symbol: &str| {
        term(
            &definition,
            &format!(
                r#"andBool{{}}(\dv{{SortBool{{}}}}("false"), eqString{{}}({}, \dv{{SortString{{}}}}("x")))"#,
                application(symbol)
            ),
        )
    };

    let total = term(&definition, &application("chr"));
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &total, SimplificationOptions::default()));
    let result = result.expect("no error");
    assert_eq!(result.term, total);
    assert_eq!(result.constraints(), []);
    assert_eq!(result.readings(), []);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (result, _) = diagnostic::collect(|| {
        simplify(
            &definition,
            &discarded("chr"),
            SimplificationOptions::default(),
        )
    });
    let result = result.expect("no error");
    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortBool{}}("false")"#)
    );
    assert_eq!(result.constraints(), []);

    let partial = term(&definition, &application("partialChr"));
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &partial, SimplificationOptions::default()));
    let result = result.expect("no error");
    assert_eq!(result.term, partial);
    assert_eq!(result.readings(), []);
    let printed = format!("{diagnostics:?}");
    assert!(
        diagnostics.len() == 1
            && printed.contains("STRING.chr")
            && printed.contains("string-surrogate-code-points"),
        "{printed}"
    );
    let (result, _) = diagnostic::collect(|| {
        simplify(
            &definition,
            &discarded("partialChr"),
            SimplificationOptions::default(),
        )
    });
    let result = result.expect("no error");
    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortBool{}}("false")"#)
    );
    assert_eq!(result.constraints(), [Predicate::Ceil(partial)]);
}

/// A `total` hook without an evaluator or equations denotes a value whatever its arguments, which
/// this backend does not compute: on constructor-like arguments the application stays
/// unevaluated with the diagnostic, and a context that does not depend on it simplifies
/// (`false andBool _` is `false`). So does a partial pure hook without an evaluator or equations
/// (`missingHook`), whose definedness the backend does not compute either: the discarded
/// application leaves its `\ceil` as the result's obligation, never taken to hold. An effect is
/// the error at once, so that later steps never run before it: a symbol declared `impure`, and an
/// `IO` hook whatever its declaration.
///
/// (Moved: `missingHook` was the error at once too, which failed a context that never consults
/// its value; an execution step that depends on it is now where it is refused,
/// `unimplemented_partial_hooks`.)
#[test]
fn a_total_pure_hook_without_an_evaluator_stays_unevaluated_and_an_effect_does_not() {
    let definition = definition(
        r#"
            hooked-symbol totalMissing{}(SortS{}) : SortS{}
                [function{}(), total{}(), hook{}("TEST.totalMissing")]
            hooked-symbol impureMissing{}(SortS{}) : SortS{}
                [function{}(), total{}(), impure{}(), hook{}("TEST.impureMissing")]
            hooked-symbol ioMissing{}(SortS{}) : SortS{}
                [function{}(), total{}(), hook{}("IO.time")]
            hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            symbol isS{}(SortS{}) : SortBool{} [function{}(), total{}()]
        "#,
    );
    let application = |symbol: &str| format!(r#"{symbol}{{}}(\dv{{SortS{{}}}}("value"))"#);
    let total = term(&definition, &application("totalMissing"));
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &total, SimplificationOptions::default()));
    assert_eq!(result.expect("no error").term, total);
    assert!(
        matches!(
            diagnostics.as_slice(),
            [BackendDiagnostic::UnsupportedHookUnevaluated {
                hook,
                reason: UnsupportedHookReason::NotImplemented,
            }] if hook == "TEST.totalMissing"
        ),
        "{diagnostics:?}"
    );
    let discarded = term(
        &definition,
        &format!(
            r#"andBool{{}}(\dv{{SortBool{{}}}}("false"), isS{{}}({}))"#,
            application("totalMissing")
        ),
    );
    let (result, _) =
        diagnostic::collect(|| simplify(&definition, &discarded, SimplificationOptions::default()));
    assert_eq!(
        result.expect("no error").term,
        term(&definition, r#"\dv{SortBool{}}("false")"#)
    );

    let partial = term(&definition, &application("missingHook"));
    let discarded = term(
        &definition,
        &format!(
            r#"andBool{{}}(\dv{{SortBool{{}}}}("false"), isS{{}}({}))"#,
            application("missingHook")
        ),
    );
    let (result, _) =
        diagnostic::collect(|| simplify(&definition, &discarded, SimplificationOptions::default()));
    let result = result.expect("no error");
    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortBool{}}("false")"#)
    );
    assert_eq!(result.constraints(), [Predicate::Ceil(partial)]);

    for (symbol, hook) in [
        ("impureMissing", "TEST.impureMissing"),
        ("ioMissing", "IO.time"),
    ] {
        let input = term(
            &definition,
            &format!(
                r#"andBool{{}}(\dv{{SortBool{{}}}}("false"), isS{{}}({}))"#,
                application(symbol)
            ),
        );
        let error = simplify(&definition, &input, SimplificationOptions::default())
            .expect_err("the application is the unsupported-hook error");
        let message = format!("{error:?}");
        assert!(message.contains("UnsupportedHook"), "{message}");
        assert!(message.contains(hook), "{message}");
    }
}

/// An `Unspecified` verdict comes from the builtin documentation alone; a function equation of
/// the definition being run is an axiom about the symbol, and where one applies the application
/// has the value it states.
#[test]
fn a_definition_equation_gives_an_unspecified_hook_application_its_value() {
    let definition = definition(
        r#"
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol substr{}(SortString{}, SortInt{}, SortInt{}) : SortString{}
                [function{}(), total{}(), hook{}("STRING.substr")]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortString{}, R}(S:SortString{}, \dv{SortString{}}("hello")),
                        \and{R}(
                            \in{SortInt{}, R}(I:SortInt{}, \dv{SortInt{}}("3")),
                            \and{R}(
                                \in{SortInt{}, R}(J:SortInt{}, \dv{SortInt{}}("1")),
                                \top{R}()
                            )
                        )
                    )
                ),
                \equals{SortString{}, R}(
                    substr{}(S:SortString{}, I:SortInt{}, J:SortInt{}),
                    \and{SortString{}}(\dv{SortString{}}(""), \top{SortString{}}())
                )
            ) [label{}("substr-reversed")]
        "#,
    );
    let input = term(
        &definition,
        r#"substr{}(\dv{SortString{}}("hello"), \dv{SortInt{}}("3"), \dv{SortInt{}}("1"))"#,
    );

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the equation gives the application a value");

    assert_eq!(result.term, term(&definition, r#"\dv{SortString{}}("")"#));
}

/// Where the definition's equations give an `Unspecified` application no value by evaluation,
/// because evaluating the equation needs the value of the same application again (`domains.md`'s
/// `countAllOccurrences(S, "") = 1 +Int countAllOccurrences(S, "")`), the application stays
/// unevaluated, as where the definition has no equation, instead of recurring until the stack
/// runs out. A needle the hook counts is counted without the equations.
///
/// (Moved: the application was warned of with an `Unspecified` diagnostic. The empty needle is
/// now the open point count-empty-needle, whose outcome is defined wherever the arguments are, a
/// value left open by design, which is warned of nowhere (385c38172d); no diagnostic is the
/// outcome without the equation too.)
#[test]
fn an_unspecified_application_whose_equation_needs_its_own_value_stays_unevaluated() {
    let bare = definition(
        r#"
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol count{}(SortString{}, SortString{}) : SortInt{}
                [function{}(), total{}(), hook{}("STRING.countAllOccurrences")]
        "#,
    );
    let definition = definition(
        r#"
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol count{}(SortString{}, SortString{}) : SortInt{}
                [function{}(), total{}(), hook{}("STRING.countAllOccurrences")]
            hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add")]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\top{R}(), \top{R}())),
                \equals{SortInt{}, R}(
                    count{}(S:SortString{}, N:SortString{}),
                    \and{SortInt{}}(
                        plusInt{}(
                            \dv{SortInt{}}("1"),
                            count{}(S:SortString{}, N:SortString{})
                        ),
                        \top{SortInt{}}()
                    )
                )
            ) [label{}("count-again")]
        "#,
    );
    let empty = r#"count{}(\dv{SortString{}}("ab"), \dv{SortString{}}(""))"#;
    let unevaluated = |source: &str| {
        let input = term(&definition, source);
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(result.expect("no error").term, input);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    };

    unevaluated(empty);
    unevaluated(&format!(r#"plusInt{{}}(\dv{{SortInt{{}}}}("2"), {empty})"#));
    // Without the equation: the same unevaluated application, and no diagnostic either.
    let input = term(&bare, empty);
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&bare, &input, SimplificationOptions::default()));
    assert_eq!(result.expect("no error").term, input);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let counted = term(
        &definition,
        r#"count{}(\dv{SortString{}}("abab"), \dv{SortString{}}("ab"))"#,
    );
    assert_eq!(
        simplify(&definition, &counted, SimplificationOptions::default())
            .expect("the hook counts a non-empty needle")
            .term,
        term(&definition, r#"\dv{SortInt{}}("2")"#)
    );
}

/// The equations of an `Unspecified` application are axioms, each on its own: an equation whose
/// evaluation needs the value of the same application again (in its `requires` or in the
/// lineage of its result) gives no value by evaluation, and that fails that equation only. Where
/// another equation applies, the application has the value that one states, whichever order the
/// definition lists them in. An equation that applies but recurs is not refuted, so it still
/// keeps a lower-priority equation from applying in its place.
#[test]
fn an_equation_that_needs_its_own_application_does_not_discard_another_equations_value() {
    let substr = |rhs: &str, condition: &str, attributes: &str| {
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    \top{{R}}(),
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}({condition}, \dv{{SortBool{{}}}}("true")),
                        \top{{R}}()
                    )
                ),
                \equals{{SortString{{}}, R}}(
                    substr{{}}(S:SortString{{}}, I:SortInt{{}}, J:SortInt{{}}),
                    \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}())
                )
            ) [{attributes}]"#
        )
    };
    let reversed = r#"ltInt{}(J:SortInt{}, I:SortInt{})"#;
    let own = r#"substr{}(S:SortString{}, I:SortInt{}, J:SortInt{})"#;
    // `"x"` where `I < J` and the application's own length is above 5: refuted on reversed
    // indices by its first conjunct, after its second has reached the application again.
    let long = substr(
        r#"\dv{SortString{}}("x")"#,
        &format!(
            r#"andBool{{}}(ltInt{{}}(I:SortInt{{}}, J:SortInt{{}}), gtInt{{}}(lengthString{{}}({own}), \dv{{SortInt{{}}}}("5")))"#
        ),
        r#"label{}("long")"#,
    );
    // The same guard with the conjuncts that hold on reversed indices: undecided, since the
    // length of the unevaluated application is not known.
    let undecided = substr(
        r#"\dv{SortString{}}("x")"#,
        &format!(
            r#"andBool{{}}({reversed}, gtInt{{}}(lengthString{{}}({own}), \dv{{SortInt{{}}}}("5")))"#
        ),
        r#"label{}("undecided")"#,
    );
    // A result whose lineage reaches the application again.
    let again = substr(
        &format!(r#"concatString{{}}({own}, \dv{{SortString{{}}}}(""))"#),
        reversed,
        r#"label{}("again")"#,
    );
    let empty = substr(r#"\dv{SortString{}}("")"#, reversed, r#"label{}("empty")"#);
    let owise = substr(
        r#"\dv{SortString{}}("owise")"#,
        r#"\dv{SortBool{}}("true")"#,
        r#"label{}("owise"), priority{}("200")"#,
    );
    let definition = |equations: &[&str]| {
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
                hooked-symbol concatString{{}}(SortString{{}}, SortString{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.concat")]
                hooked-symbol lengthString{{}}(SortString{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.length")]
                hooked-symbol ltInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.lt")]
                hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.gt")]
                hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BOOL.and")]
                {}
            endmodule []"#,
            equations.concat()
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    };
    let input = r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("2"), \dv{SortInt{}}("1"))"#;
    let simplified = |equations: &[&str]| {
        let definition = definition(equations);
        let input = term(&definition, input);
        let (result, _) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        let result = result.expect("no error").term;
        (definition, input, result)
    };

    for equations in [
        [long.as_str(), empty.as_str()],
        [empty.as_str(), long.as_str()],
        [undecided.as_str(), empty.as_str()],
        [empty.as_str(), undecided.as_str()],
        [again.as_str(), empty.as_str()],
        [empty.as_str(), again.as_str()],
    ] {
        let (definition, _, result) = simplified(&equations);
        assert_eq!(
            result,
            term(&definition, r#"\dv{SortString{}}("")"#),
            "{equations:?}"
        );
    }
    // The only equation that applies recurs: no value, and the lower-priority equation does not
    // apply in its place.
    for equations in [
        [again.as_str(), owise.as_str()],
        [owise.as_str(), again.as_str()],
    ] {
        let (_, input, result) = simplified(&equations);
        assert_eq!(result, input, "{equations:?}");
    }
}

/// A function equation of `substr`, whose hook leaves reversed indices `Unspecified`:
/// `substr(S, I, J) = rhs requires condition`, with `attributes`.
fn substr_equation(rhs: &str, condition: &str, attributes: &str) -> String {
    format!(
        r#"
        axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \top{{R}}(),
                \and{{R}}(
                    \equals{{SortBool{{}}, R}}({condition}, \dv{{SortBool{{}}}}("true")),
                    \top{{R}}()
                )
            ),
            \equals{{SortString{{}}, R}}(
                substr{{}}(S:SortString{{}}, I:SortInt{{}}, J:SortInt{{}}),
                \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}())
            )
        ) [{attributes}]"#
    )
}

/// A definition of `substr` (hooked `STRING.substr`) with `equations`, the hooks they use, and
/// `keep(X, Y) = Y`.
fn substr_definition(equations: &[String]) -> BackendDefinition {
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
            hooked-symbol concatString{{}}(SortString{{}}, SortString{{}}) : SortString{{}}
                [function{{}}(), total{{}}(), hook{{}}("STRING.concat")]
            hooked-symbol lengthString{{}}(SortString{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("STRING.length")]
            hooked-symbol ltInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.lt")]
            hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.gt")]
            hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
            hooked-symbol minusInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.sub")]
            hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("BOOL.and")]
            hooked-symbol orBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("BOOL.or")]
            symbol keep{{}}(SortString{{}}, SortString{{}}) : SortString{{}}
                [function{{}}(), total{{}}()]
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\top{{R}}(), \and{{R}}(\top{{R}}(), \top{{R}}())),
                \equals{{SortString{{}}, R}}(
                    keep{{}}(X:SortString{{}}, Y:SortString{{}}),
                    \and{{SortString{{}}}}(Y:SortString{{}}, \top{{SortString{{}}}}())
                )
            ) [label{{}}("keep")]
            {}
        endmodule []"#,
        equations.concat()
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// `substr("abc", I, J)` for the integers `i` and `j`.
fn substr_of_abc(i: i64, j: i64) -> String {
    format!(
        r#"substr{{}}(\dv{{SortString{{}}}}("abc"), \dv{{SortInt{{}}}}("{i}"), \dv{{SortInt{{}}}}("{j}"))"#
    )
}

/// An attempt that reaches an application whose own attempt encloses it fails for want of that
/// value, not the enclosing attempt: its application's other equations are still tried. With
/// `A = substr("abc", 2, 1)` and `C = substr("abc", 3, 1)`, the equations `A = C`, `C = A` and
/// `C = "c"` give both the value `"c"`, whichever order `C`'s equations are listed in and
/// whichever of the two is evaluated.
#[test]
fn an_attempt_that_needs_an_enclosing_application_does_not_discard_its_others() {
    let guard = |index: i64| {
        format!(
            r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}))"#
        )
    };
    let at = |index: i64| {
        format!(r#"substr{{}}(S:SortString{{}}, \dv{{SortInt{{}}}}("{index}"), J:SortInt{{}})"#)
    };
    let a_is_c = substr_equation(&at(3), &guard(2), r#"label{}("a-is-c")"#);
    let c_is_a = substr_equation(&at(2), &guard(3), r#"label{}("c-is-a")"#);
    let c_value = substr_equation(r#"\dv{SortString{}}("c")"#, &guard(3), r#"label{}("c")"#);
    for equations in [
        [a_is_c.clone(), c_is_a.clone(), c_value.clone()],
        [a_is_c.clone(), c_value.clone(), c_is_a.clone()],
        [c_is_a.clone(), c_value.clone(), a_is_c.clone()],
    ] {
        let definition = substr_definition(&equations);
        for (i, j) in [(2, 1), (3, 1)] {
            let input = term(&definition, &substr_of_abc(i, j));
            let (result, diagnostics) = diagnostic::collect(|| {
                simplify(&definition, &input, SimplificationOptions::default())
            });
            assert_eq!(
                result.expect("no error").term,
                term(&definition, r#"\dv{SortString{}}("c")"#),
                "substr(abc, {i}, {j}) under {equations:?}"
            );
            assert_eq!(diagnostics, [], "substr(abc, {i}, {j}) under {equations:?}");
        }
    }
}

/// An attempt fails only when its outcome still needs the application's value. A result that
/// drops the occurrence it reached (`A = keep(A, "v")`, `keep(X, Y) = Y`) and a `requires` that
/// holds with that occurrence as it is (`J < I orBool lengthString(A) > 5`) hold whatever the
/// application's value is, so the equation gives its value.
#[test]
fn an_attempt_that_reaches_its_application_without_needing_it_gives_its_value() {
    let own = r#"substr{}(S:SortString{}, I:SortInt{}, J:SortInt{})"#;
    let reversed = r#"ltInt{}(J:SortInt{}, I:SortInt{})"#;
    let dropped = substr_equation(
        &format!(r#"keep{{}}({own}, \dv{{SortString{{}}}}("v"))"#),
        reversed,
        r#"label{}("dropped")"#,
    );
    let holds = substr_equation(
        r#"\dv{SortString{}}("w")"#,
        &format!(
            r#"orBool{{}}({reversed}, gtInt{{}}(lengthString{{}}({own}), \dv{{SortInt{{}}}}("5")))"#
        ),
        r#"label{}("holds")"#,
    );
    for (equation, value) in [(dropped, "v"), (holds, "w")] {
        let definition = substr_definition(std::slice::from_ref(&equation));
        let input = term(&definition, &substr_of_abc(2, 1));
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(
            result.expect("no error").term,
            term(&definition, &format!(r#"\dv{{SortString{{}}}}("{value}")"#)),
            "{equation}"
        );
        assert_eq!(diagnostics, [], "{equation}");
    }
}

/// The equations `substr(S, I, J) = substr(S, I - 1, J) +String substr(S, I, J)` (which
/// evaluates the smaller application, then needs its own), `substr(S, I, J) = substr(S, I - 1,
/// J)` and `substr(S, I, J) = ""` at `J = I - 1`: each level tries the first, which fails, then
/// the second. The value the failed attempt computed for the smaller application is reused, so
/// the work grows linearly with the depth, not twofold per level.
#[test]
fn retrying_after_a_failed_attempt_reuses_the_values_it_computed() {
    let smaller =
        r#"substr{}(S:SortString{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")), J:SortInt{})"#;
    let own = r#"substr{}(S:SortString{}, I:SortInt{}, J:SortInt{})"#;
    let step = r#"ltInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#;
    let definition = substr_definition(&[
        substr_equation(
            &format!(r#"concatString{{}}({smaller}, {own})"#),
            step,
            r#"label{}("both")"#,
        ),
        substr_equation(smaller, step, r#"label{}("smaller")"#),
        substr_equation(
            r#"\dv{SortString{}}("")"#,
            r#"eqInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#,
            r#"label{}("base")"#,
        ),
    ]);
    let attempts = |depth: i64| {
        let input = term(&definition, &substr_of_abc(depth, 0));
        let before = snapshot();
        let result = simplify(&definition, &input, SimplificationOptions::default())
            .expect("the equations give a value");
        let attempts = snapshot()
            .delta(&before)
            .get(Counter::SimplifyEquationAttempts);
        assert_eq!(
            result.term,
            term(&definition, r#"\dv{SortString{}}("")"#),
            "depth {depth}"
        );
        attempts
    };
    let shallow = attempts(8);
    let deep = attempts(16);
    eprintln!("equation attempts: depth 8 {shallow}, depth 16 {deep}");
    assert!(
        deep <= 3 * shallow,
        "doubling the depth multiplied the equation attempts from {shallow} to {deep}"
    );
}

/// A chain of steps on `Unspecified` applications at the root (`substr(S, I, J) = substr(S,
/// I - 1, J)` down to `""`) is a loop of the lineage, as for any function, not a recursion: it
/// runs to its value at a depth far beyond what the native stack of the test thread holds for
/// nested evaluations.
#[test]
fn a_chain_of_unspecified_steps_at_the_root_runs_in_constant_stack() {
    let definition = substr_definition(&[
        substr_equation(
            r#"substr{}(S:SortString{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")), J:SortInt{})"#,
            r#"ltInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#,
            r#"label{}("step")"#,
        ),
        substr_equation(
            r#"\dv{SortString{}}("")"#,
            r#"eqInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#,
            r#"label{}("base")"#,
        ),
    ]);
    let input = term(&definition, &substr_of_abc(5_000, 0));
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the chain runs to its value");
    assert_eq!(result.term, term(&definition, r#"\dv{SortString{}}("")"#));
}

/// A ring of `Unspecified` applications with no value: `A_I = substr("abc", I, 0)` steps to
/// `A_{I-1}` by two equations with different guards, at the root of the lineage or, in the second
/// shape, under `concat("a", _)`, and `A_1` steps back to `A_TOP`. Every attempt fails, because
/// each outcome needs `A_TOP`, whose attempt is open. An application whose attempts failed is not
/// derived again while the attempts it needed stay open, so retrying an enclosing attempt with
/// its other equation does not redo the levels below it: the work grows linearly with the depth,
/// not twofold per level. Every shape ends with the application unevaluated.
#[test]
fn an_application_whose_attempts_failed_is_not_derived_again_while_what_they_needed_is_open() {
    let smaller =
        r#"substr{}(S:SortString{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")), J:SortInt{})"#;
    let step = r#"ltInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#;
    let other_step = format!(r#"andBool{{}}({step}, ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}))"#);
    let attempts = |depth: i64, child: bool| {
        let next = if child {
            format!(r#"concatString{{}}(\dv{{SortString{{}}}}("a"), {smaller})"#)
        } else {
            smaller.to_owned()
        };
        let definition = substr_definition(&[
            substr_equation(&next, step, r#"label{}("down")"#),
            substr_equation(&next, &other_step, r#"label{}("down-again")"#),
            substr_equation(
                &format!(
                    r#"substr{{}}(S:SortString{{}}, \dv{{SortInt{{}}}}("{depth}"), J:SortInt{{}})"#
                ),
                r#"eqInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#,
                r#"label{}("around")"#,
            ),
        ]);
        let input = term(&definition, &substr_of_abc(depth, 0));
        let before = snapshot();
        let (result, _) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        let attempts = snapshot()
            .delta(&before)
            .get(Counter::SimplifyEquationAttempts);
        assert_eq!(
            result.expect("no error").term,
            input,
            "depth {depth}, child {child}"
        );
        attempts
    };
    for child in [false, true] {
        let shallow = attempts(8, child);
        let deep = attempts(16, child);
        eprintln!("equation attempts (child {child}): depth 8 {shallow}, depth 16 {deep}");
        assert!(
            deep <= 3 * shallow,
            "child {child}: doubling the depth multiplied the equation attempts from {shallow} to {deep}"
        );
    }
}

/// An equation whose condition stays undecided only because it reached an application whose
/// attempt is open leaves its subject unevaluated for want of that value, so an outcome holding
/// the subject does not settle the attempt that produced it. With `A = substr("abc", 2, 1)`,
/// `C = substr("abc", 3, 1)`, `A = C`, `C = k(0)`, `C = "c"` and the ordinary function
/// `k(N) = "z" requires lengthString(A) = 7`, the definition gives both `"c"`: `C = k(0)` fails
/// and `C = "c"` gives the value, whichever order `C`'s equations are listed in and whichever of
/// the two is evaluated, with no diagnostic (`A` is never left unevaluated in a result).
#[test]
fn an_application_blocked_by_an_open_attempt_does_not_settle_the_attempt_it_ends() {
    let guard = |index: i64| {
        format!(
            r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}))"#
        )
    };
    let k = format!(
        r#"
        symbol k{{}}(SortInt{{}}) : SortString{{}} [function{{}}()]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \top{{R}}(),
                \and{{R}}(
                    \equals{{SortBool{{}}, R}}(
                        eqInt{{}}(lengthString{{}}({a}), \dv{{SortInt{{}}}}("7")),
                        \dv{{SortBool{{}}}}("true")
                    ),
                    \top{{R}}()
                )
            ),
            \equals{{SortString{{}}, R}}(
                k{{}}(N:SortInt{{}}),
                \and{{SortString{{}}}}(\dv{{SortString{{}}}}("z"), \top{{SortString{{}}}}())
            )
        ) [label{{}}("k")]"#,
        a = substr_of_abc(2, 1)
    );
    let a_is_c = substr_equation(
        r#"substr{}(S:SortString{}, \dv{SortInt{}}("3"), J:SortInt{})"#,
        &guard(2),
        r#"label{}("a-is-c")"#,
    );
    let c_is_k = substr_equation(
        r#"k{}(\dv{SortInt{}}("0"))"#,
        &guard(3),
        r#"label{}("c-is-k")"#,
    );
    let c_value = substr_equation(r#"\dv{SortString{}}("c")"#, &guard(3), r#"label{}("c")"#);
    for equations in [
        [k.clone(), a_is_c.clone(), c_is_k.clone(), c_value.clone()],
        [k.clone(), a_is_c.clone(), c_value.clone(), c_is_k.clone()],
    ] {
        let definition = substr_definition(&equations);
        for (i, j) in [(2, 1), (3, 1)] {
            let input = term(&definition, &substr_of_abc(i, j));
            let (result, diagnostics) = diagnostic::collect(|| {
                simplify(&definition, &input, SimplificationOptions::default())
            });
            assert_eq!(
                result.expect("no error").term,
                term(&definition, r#"\dv{SortString{}}("c")"#),
                "substr(abc, {i}, {j}) under {equations:?}"
            );
            assert_eq!(diagnostics, [], "substr(abc, {i}, {j}) under {equations:?}");
        }
    }
}

/// A failed attempt is undone with the iteration budget it spent, so the budget left to the
/// application's other equations does not depend on the order they are listed in. `A =
/// substr("abc", 2, 1)` has an equation whose result takes five counted steps (simplification
/// equations of `s`) before it needs `A` again, and one whose result takes five
/// counted steps to `"v"`. Under a budget of eight, `A` is `"v"` in either order.
#[test]
fn a_failed_attempt_returns_the_budget_it_spent_to_the_other_equations() {
    let s = r#"
        symbol s{}(SortInt{}, SortString{}) : SortString{} [function{}()]
        axiom{R} \implies{R}(
            \and{R}(
                \top{R}(),
                \and{R}(
                    \equals{SortBool{}, R}(
                        ltInt{}(\dv{SortInt{}}("0"), N:SortInt{}),
                        \dv{SortBool{}}("true")
                    ),
                    \top{R}()
                )
            ),
            \equals{SortString{}, R}(
                s{}(N:SortInt{}, X:SortString{}),
                \and{SortString{}}(
                    s{}(minusInt{}(N:SortInt{}, \dv{SortInt{}}("1")), X:SortString{}),
                    \top{SortString{}}()
                )
            )
        ) [label{}("s-down"), simplification{}()]
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortString{}, R}(
                s{}(\dv{SortInt{}}("0"), X:SortString{}),
                \and{SortString{}}(X:SortString{}, \top{SortString{}}())
            )
        ) [label{}("s-done"), simplification{}()]
        "#
    .to_owned();
    let reversed = r#"ltInt{}(J:SortInt{}, I:SortInt{})"#;
    let again = substr_equation(
        r#"s{}(\dv{SortInt{}}("4"), substr{}(S:SortString{}, I:SortInt{}, J:SortInt{}))"#,
        reversed,
        r#"label{}("again")"#,
    );
    let value = substr_equation(
        r#"s{}(\dv{SortInt{}}("4"), \dv{SortString{}}("v"))"#,
        reversed,
        r#"label{}("value")"#,
    );
    for equations in [
        [s.clone(), again.clone(), value.clone()],
        [s.clone(), value.clone(), again.clone()],
    ] {
        let definition = substr_definition(&equations);
        let input = term(&definition, &substr_of_abc(2, 1));
        let (result, _) = diagnostic::collect(|| {
            simplify(
                &definition,
                &input,
                SimplificationOptions {
                    max_iterations: 8,
                    ..SimplificationOptions::default()
                },
            )
        });
        assert_eq!(
            result
                .expect("the budget suffices for the equation that gives the value")
                .term,
            term(&definition, r#"\dv{SortString{}}("v")"#),
            "{equations:?}"
        );
    }
}

/// An application left unevaluated only for want of a value an open attempt is computing holds
/// that value's place and is not reported. With `A = substr("abc", 2, 1)`, `A = C` and `C = "c"
/// requires J < I orBool lengthString(A) > 5`, evaluating `C` meets `A` in the `requires`; `A`'s
/// equation needs `C`, whose attempt is open, so `A` stays unevaluated there, and the `requires`
/// holds whatever its value. Both are `"c"`, with no diagnostic.
#[test]
fn an_application_left_for_an_open_attempt_is_not_reported_unevaluated() {
    let a = substr_of_abc(2, 1);
    let definition = substr_definition(&[
        substr_equation(
            r#"substr{}(S:SortString{}, \dv{SortInt{}}("3"), J:SortInt{})"#,
            r#"andBool{}(eqInt{}(I:SortInt{}, \dv{SortInt{}}("2")), ltInt{}(J:SortInt{}, I:SortInt{}))"#,
            r#"label{}("a-is-c")"#,
        ),
        substr_equation(
            r#"\dv{SortString{}}("c")"#,
            &format!(
                r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("3")), orBool{{}}(ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}), gtInt{{}}(lengthString{{}}({a}), \dv{{SortInt{{}}}}("5"))))"#
            ),
            r#"label{}("c")"#,
        ),
    ]);
    for (i, j) in [(3, 1), (2, 1)] {
        let input = term(&definition, &substr_of_abc(i, j));
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(
            result.expect("no error").term,
            term(&definition, r#"\dv{SortString{}}("c")"#),
            "substr(abc, {i}, {j})"
        );
        assert_eq!(diagnostics, [], "substr(abc, {i}, {j})");
    }
}

/// An `ensures` that stays open becomes a condition of the equation's result. An attempt whose
/// `ensures` names the application itself states the application through itself there, so it
/// gives no value: `A = "v" ensures lengthString(A) = 1` leaves `A` unevaluated on its own, and
/// beside `A = "v"` the value comes without that condition, in either order.
#[test]
fn an_attempt_whose_ensures_needs_its_application_gives_no_value() {
    let ensured = r#"
        axiom{R} \implies{R}(
            \and{R}(
                \top{R}(),
                \and{R}(
                    \equals{SortBool{}, R}(
                        ltInt{}(J:SortInt{}, I:SortInt{}),
                        \dv{SortBool{}}("true")
                    ),
                    \top{R}()
                )
            ),
            \equals{SortString{}, R}(
                substr{}(S:SortString{}, I:SortInt{}, J:SortInt{}),
                \and{SortString{}}(
                    \dv{SortString{}}("v"),
                    \equals{SortBool{}, SortString{}}(
                        eqInt{}(
                            lengthString{}(substr{}(S:SortString{}, I:SortInt{}, J:SortInt{})),
                            \dv{SortInt{}}("1")
                        ),
                        \dv{SortBool{}}("true")
                    )
                )
            )
        ) [label{}("ensured")]"#
        .to_owned();
    let plain = substr_equation(
        r#"\dv{SortString{}}("v")"#,
        r#"ltInt{}(J:SortInt{}, I:SortInt{})"#,
        r#"label{}("plain")"#,
    );
    let simplified = |equations: &[String]| {
        let definition = substr_definition(equations);
        let input = term(&definition, &substr_of_abc(2, 1));
        let (result, _) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        (definition, input, result.expect("no error"))
    };
    let (_, input, alone) = simplified(std::slice::from_ref(&ensured));
    assert_eq!(alone.term, input);
    assert!(alone.constraints().is_empty(), "{:?}", alone.constraints());
    for equations in [
        [ensured.clone(), plain.clone()],
        [plain.clone(), ensured.clone()],
    ] {
        let (definition, _, result) = simplified(&equations);
        assert_eq!(
            result.term,
            term(&definition, r#"\dv{SortString{}}("v")"#),
            "{equations:?}"
        );
        assert!(
            result.constraints().is_empty(),
            "{equations:?}: {:?}",
            result.constraints()
        );
    }
}

/// An evaluation whose attempt ran out of iteration budget may have failed for want of budget,
/// not because the definition gives the application no value, so it is not recorded as failed.
/// Under a budget of eight kept partial, `Z = substr("abc", 5, 1)` first takes four counted steps
/// (`u`) to `keep(X, Z)`, in which `X = substr("abc", 3, 1) = v(6, X)` runs out of budget before
/// `v(0, _) = "x"` drops `X`, so that attempt fails; `Z`'s attempt needs `Z` and fails too. `Z =
/// X` then evaluates `X` with the whole budget again, which reaches `"x"`.
#[test]
fn an_evaluation_that_ran_out_of_budget_is_not_recorded_as_failed() {
    let counted = |symbol: &str, arguments: &str, smaller: &str, done_lhs: &str, done: &str| {
        format!(
            r#"
            axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    \top{{R}}(),
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}(
                            ltInt{{}}(\dv{{SortInt{{}}}}("0"), N:SortInt{{}}),
                            \dv{{SortBool{{}}}}("true")
                        ),
                        \top{{R}}()
                    )
                ),
                \equals{{SortString{{}}, R}}(
                    {symbol}{{}}({arguments}),
                    \and{{SortString{{}}}}({smaller}, \top{{SortString{{}}}}())
                )
            ) [label{{}}("{symbol}-down"), simplification{{}}()]
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{SortString{{}}, R}}(
                    {done_lhs},
                    \and{{SortString{{}}}}({done}, \top{{SortString{{}}}}())
                )
            ) [label{{}}("{symbol}-done"), simplification{{}}()]"#
        )
    };
    let guard = |index: i64| {
        format!(
            r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}))"#
        )
    };
    let x = substr_of_abc(3, 1);
    let z = substr_of_abc(5, 1);
    let definition = substr_definition(&[
        r#"
        symbol u{}(SortInt{}) : SortString{} [function{}()]
        symbol v{}(SortInt{}, SortString{}) : SortString{} [function{}()]"#
            .to_owned(),
        counted(
            "u",
            "N:SortInt{}",
            r#"u{}(minusInt{}(N:SortInt{}, \dv{SortInt{}}("1")))"#,
            r#"u{}(\dv{SortInt{}}("0"))"#,
            &format!(r#"keep{{}}({x}, {z})"#),
        ),
        counted(
            "v",
            "N:SortInt{}, Y:SortString{}",
            r#"v{}(minusInt{}(N:SortInt{}, \dv{SortInt{}}("1")), Y:SortString{})"#,
            r#"v{}(\dv{SortInt{}}("0"), Y:SortString{})"#,
            r#"\dv{SortString{}}("x")"#,
        ),
        substr_equation(
            r#"u{}(\dv{SortInt{}}("3"))"#,
            &guard(5),
            r#"label{}("z-counts")"#,
        ),
        substr_equation(
            r#"substr{}(S:SortString{}, \dv{SortInt{}}("3"), J:SortInt{})"#,
            &guard(5),
            r#"label{}("z-is-x")"#,
        ),
        substr_equation(
            r#"v{}(\dv{SortInt{}}("6"), substr{}(S:SortString{}, I:SortInt{}, J:SortInt{}))"#,
            &guard(3),
            r#"label{}("x-counts")"#,
        ),
    ]);
    let input = term(&definition, &z);
    let (result, _) = diagnostic::collect(|| {
        simplify(
            &definition,
            &input,
            SimplificationOptions {
                max_iterations: 8,
                budget: BudgetPolicy::KeepPartial,
            },
        )
    });
    assert_eq!(
        result.expect("no error").term,
        term(&definition, r#"\dv{SortString{}}("x")"#)
    );
}

/// A failed evaluation is reused only while the stack holds the attempts it reached. With `Z =
/// substr("abc", 5, 1)`, `A = substr("abc", 2, 1)` and `X = substr("abc", 3, 1)`: `Z = A
/// ensures lengthString(Z) = 1` evaluates `A = keep(X, A)`, in which `X = A` fails for want of
/// `A`, whose attempt is open; the `ensures` then fails `Z = A`. `Z = X` evaluates `X` again with
/// no attempt on `A` open: `X = A` now gives the unevaluated `A` (which needs only itself), so `Z`
/// is `A`. Serving `X`'s failure there would leave `Z` unevaluated.
#[test]
fn a_failed_evaluation_is_not_reused_once_the_attempts_it_reached_are_closed() {
    let at = |index: i64| {
        format!(r#"substr{{}}(S:SortString{{}}, \dv{{SortInt{{}}}}("{index}"), J:SortInt{{}})"#)
    };
    let guard = |index: i64| {
        format!(
            r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}))"#
        )
    };
    let z_is_a = format!(
        r#"
        axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \top{{R}}(),
                \and{{R}}(
                    \equals{{SortBool{{}}, R}}({guard}, \dv{{SortBool{{}}}}("true")),
                    \top{{R}}()
                )
            ),
            \equals{{SortString{{}}, R}}(
                substr{{}}(S:SortString{{}}, I:SortInt{{}}, J:SortInt{{}}),
                \and{{SortString{{}}}}(
                    {a},
                    \equals{{SortBool{{}}, SortString{{}}}}(
                        eqInt{{}}(
                            lengthString{{}}(substr{{}}(S:SortString{{}}, I:SortInt{{}}, J:SortInt{{}})),
                            \dv{{SortInt{{}}}}("1")
                        ),
                        \dv{{SortBool{{}}}}("true")
                    )
                )
            )
        ) [label{{}}("z-is-a")]"#,
        guard = guard(5),
        a = at(2)
    );
    let definition = substr_definition(&[
        z_is_a,
        substr_equation(&at(3), &guard(5), r#"label{}("z-is-x")"#),
        substr_equation(
            &format!(r#"keep{{}}({}, {})"#, at(3), at(2)),
            &guard(2),
            r#"label{}("a-again")"#,
        ),
        substr_equation(&at(2), &guard(3), r#"label{}("x-is-a")"#),
    ]);
    let input = term(&definition, &substr_of_abc(5, 1));
    let (result, _) =
        diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
    assert_eq!(
        result.expect("no error").term,
        term(&definition, &substr_of_abc(2, 1))
    );
}

/// `substr("abc", index, 1)`'s guard in an equation of `substr(S, I, J)`.
fn at_index(index: i64) -> String {
    format!(
        r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), eqInt{{}}(J:SortInt{{}}, \dv{{SortInt{{}}}}("1")))"#
    )
}

/// `substr(S, index, 1)` in an equation of `substr(S, I, J)`.
fn sibling(index: i64) -> String {
    format!(
        r#"substr{{}}(S:SortString{{}}, \dv{{SortInt{{}}}}("{index}"), \dv{{SortInt{{}}}}("1"))"#
    )
}

/// An equation whose result is the application itself (`A = A`) states it through itself and
/// gives no value, as `A = A ++ ""` does: it is a failed attempt, and the application's other
/// equations still give their value, in either order.
#[test]
fn an_equation_whose_result_is_its_application_gives_no_value() {
    let itself = substr_equation(&sibling(2), &at_index(2), r#"label{}("itself")"#);
    let value = substr_equation(r#"\dv{SortString{}}("v")"#, &at_index(2), r#"label{}("v")"#);
    for equations in [[itself.clone(), value.clone()], [value, itself]] {
        let definition = substr_definition(&equations);
        let input = term(&definition, &substr_of_abc(2, 1));
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(
            result.expect("no error").term,
            term(&definition, r#"\dv{SortString{}}("v")"#),
            "{equations:?}"
        );
        assert_eq!(diagnostics, [], "{equations:?}");
    }
}

/// A failed evaluation recorded for reuse is served only where an evaluation now would read
/// what it read: review 5's `ord1`/`hist`. `A = substr("abc", 2, 1) = A ++ X` gives no value;
/// `X = substr("abc", 3, 1)` is `substr(A, 0, 0)` or `""`, and the first fails for want of `A`
/// (inside `X`'s attempt, `A` needs `X`); `U = substr("abc", 5, 1)` first fails through
/// `keep(A, U)`, which records `A`'s evaluation with `X` not open, then is `X`. Inside `X`'s
/// attempt that record does not hold (its evaluation entered `X`), so `X`, and `U`, are `""`;
/// `T = substr("abc", 6, 1) = A ++ "|" ++ X` holds `A` and `"|"`.
#[test]
fn a_failed_evaluation_is_not_reused_where_an_application_it_evaluated_is_open() {
    let concat = |left: &str, right: &str| format!("concatString{{}}({left}, {right})");
    let definition = substr_definition(&[
        substr_equation(
            &format!("keep{{}}({}, {})", sibling(2), sibling(5)),
            &at_index(5),
            r#"label{}("u-again")"#,
        ),
        substr_equation(&sibling(3), &at_index(5), r#"label{}("u-is-x")"#),
        substr_equation(
            &concat(&sibling(2), &sibling(3)),
            &at_index(2),
            r#"label{}("a")"#,
        ),
        substr_equation(
            &format!(
                r#"substr{{}}({}, \dv{{SortInt{{}}}}("0"), \dv{{SortInt{{}}}}("0"))"#,
                sibling(2)
            ),
            &at_index(3),
            r#"label{}("x-through-a")"#,
        ),
        substr_equation(r#"\dv{SortString{}}("")"#, &at_index(3), r#"label{}("x")"#),
        substr_equation(
            &concat(
                &sibling(2),
                &concat(r#"\dv{SortString{}}("|")"#, &sibling(3)),
            ),
            &at_index(6),
            r#"label{}("t")"#,
        ),
    ]);
    let a = substr_of_abc(2, 1);
    for (index, expected) in [
        (5, r#"\dv{SortString{}}("")"#.to_owned()),
        (3, r#"\dv{SortString{}}("")"#.to_owned()),
        (6, concat(&a, r#"\dv{SortString{}}("|")"#)),
    ] {
        let input = term(&definition, &substr_of_abc(index, 1));
        let (result, _) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(
            result.expect("no error").term,
            term(&definition, &expected),
            "substr(abc, {index}, 1)"
        );
    }
}

/// Review 5 F2 (`wrap{T}`): a ring of `Unspecified` applications `A_I = substr("abc", I, 0) =
/// w(A_{I-1})` by two equations, with `w(S) = "a" ++ S requires lengthString(S) > 100`. Every
/// level's `requires` of `w` asks for `A_{I-1}`, which the lineage evaluated just before as
/// `w`'s argument; the evaluation of `A_{I-1}` never met that condition's key, so the records the
/// lineage made serve the condition too, and the work grows linearly with the depth.
#[test]
fn a_cycle_through_a_functions_condition_reuses_what_the_lineage_evaluated() {
    let w = r#"
        symbol w{}(SortString{}) : SortString{} [function{}()]
        axiom{R} \implies{R}(
            \and{R}(
                \top{R}(),
                \and{R}(
                    \equals{SortBool{}, R}(
                        gtInt{}(lengthString{}(X:SortString{}), \dv{SortInt{}}("100")),
                        \dv{SortBool{}}("true")
                    ),
                    \top{R}()
                )
            ),
            \equals{SortString{}, R}(
                w{}(X:SortString{}),
                \and{SortString{}}(
                    concatString{}(\dv{SortString{}}("a"), X:SortString{}),
                    \top{SortString{}}()
                )
            )
        ) [label{}("w")]
        "#
    .to_owned();
    let smaller = r#"w{}(substr{}(S:SortString{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")), J:SortInt{}))"#;
    let step = r#"ltInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#;
    let attempts = |depth: i64| {
        let definition = substr_definition(&[
            w.clone(),
            substr_equation(smaller, step, r#"label{}("down")"#),
            substr_equation(
                smaller,
                &format!(r#"andBool{{}}({step}, ltInt{{}}(J:SortInt{{}}, I:SortInt{{}}))"#),
                r#"label{}("down-again")"#,
            ),
            substr_equation(
                &format!(
                    r#"substr{{}}(S:SortString{{}}, \dv{{SortInt{{}}}}("{depth}"), J:SortInt{{}})"#
                ),
                r#"eqInt{}(J:SortInt{}, minusInt{}(I:SortInt{}, \dv{SortInt{}}("1")))"#,
                r#"label{}("around")"#,
            ),
        ]);
        let input = term(&definition, &substr_of_abc(depth, 0));
        let before = snapshot();
        let (result, _) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        let attempts = snapshot()
            .delta(&before)
            .get(Counter::SimplifyEquationAttempts);
        assert_eq!(result.expect("no error").term, input, "depth {depth}");
        attempts
    };
    let shallow = attempts(4);
    let deep = attempts(8);
    eprintln!("equation attempts: depth 4 {shallow}, depth 8 {deep}");
    assert!(
        deep <= 3 * shallow,
        "doubling the depth multiplied the equation attempts from {shallow} to {deep}"
    );
}

/// The result of `input` with and without the reuse of `Unspecified` evaluations, which must
/// agree.
fn with_and_without_reuse(definition: &BackendDefinition, input: &Term) -> (Term, Term) {
    let run = || {
        diagnostic::collect(|| simplify(definition, input, SimplificationOptions::default()))
            .0
            .expect("no error")
            .term
    };
    let reused = run();
    let fresh = without_unspecified_reuse(run);
    (reused, fresh)
}

/// A function `g` whose only equation asks for `X = substr("abc", 3, 1)`: `g(Z) = "v" requires
/// X ==String "v"`, and `X = g("") ++ ""` or `X = "v"`. Inside the condition of `g("")`, the
/// evaluation of `X` meets that condition again, which it leaves undecided, so there `X` is
/// `g("") ++ ""`; outside it, `g("")` waits for `X`, whose attempt is open, and `X` is `"v"`. A
/// recorded evaluation of `X` carries which of the two it read, and is reused only where the
/// condition is in the same state: `keep(g(""), X)` and `keep(X, g(""))` evaluate `X` in both
/// orders and give what they give without reuse.
#[test]
fn an_evaluation_reused_meets_the_rule_conditions_it_met() {
    let g = format!(
        r#"
        symbol g{{}}(SortString{{}}) : SortString{{}} [function{{}}(), total{{}}()]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \top{{R}}(),
                \and{{R}}(
                    \equals{{SortBool{{}}, R}}(
                        eqString{{}}({x}, \dv{{SortString{{}}}}("v")),
                        \dv{{SortBool{{}}}}("true")
                    ),
                    \top{{R}}()
                )
            ),
            \equals{{SortString{{}}, R}}(
                g{{}}(Z:SortString{{}}),
                \and{{SortString{{}}}}(\dv{{SortString{{}}}}("v"), \top{{SortString{{}}}}())
            )
        ) [label{{}}("g")]
        hooked-symbol eqString{{}}(SortString{{}}, SortString{{}}) : SortBool{{}}
            [function{{}}(), total{{}}(), hook{{}}("STRING.eq")]
        "#,
        x = substr_of_abc(3, 1)
    );
    let g_empty = r#"g{}(\dv{SortString{}}(""))"#;
    let definition = substr_definition(&[
        g,
        substr_equation(
            &format!(r#"concatString{{}}({g_empty}, \dv{{SortString{{}}}}(""))"#),
            &at_index(3),
            r#"label{}("x-through-g")"#,
        ),
        substr_equation(r#"\dv{SortString{}}("v")"#, &at_index(3), r#"label{}("x")"#),
        substr_equation(
            &format!("keep{{}}({g_empty}, {})", sibling(3)),
            &at_index(5),
            r#"label{}("t")"#,
        ),
        substr_equation(
            &format!("keep{{}}({}, {g_empty})", sibling(3)),
            &at_index(6),
            r#"label{}("t-swapped")"#,
        ),
    ]);
    for index in [5, 6] {
        let input = term(&definition, &substr_of_abc(index, 1));
        let (reused, fresh) = with_and_without_reuse(&definition, &input);
        assert_eq!(reused, fresh, "substr(abc, {index}, 1)");
    }
}

/// A value computed under an assumption is not reused where the assumption is not made. Inside
/// the condition of `k`, whose first conjunct states `lengthString(Y) = 1` for `Y = substr("abc",
/// 4, 1)`, `X = substr("abc", 3, 1) = "x" requires lengthString(Y) == 1` has its value; outside,
/// `Y` has none and `X` stays unevaluated: `T = keep(k(""), X)` is `X`.
#[test]
fn a_value_computed_under_an_assumption_is_not_reused_without_it() {
    let k = format!(
        r#"
        symbol k{{}}(SortString{{}}) : SortString{{}} [function{{}}(), total{{}}()]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \top{{R}}(),
                \and{{R}}(
                    \and{{R}}(
                        \equals{{SortInt{{}}, R}}(lengthString{{}}({y}), \dv{{SortInt{{}}}}("1")),
                        \equals{{SortBool{{}}, R}}(
                            eqString{{}}({x}, \dv{{SortString{{}}}}("x")),
                            \dv{{SortBool{{}}}}("true")
                        )
                    ),
                    \top{{R}}()
                )
            ),
            \equals{{SortString{{}}, R}}(
                k{{}}(Z:SortString{{}}),
                \and{{SortString{{}}}}(\dv{{SortString{{}}}}("z"), \top{{SortString{{}}}}())
            )
        ) [label{{}}("k")]
        hooked-symbol eqString{{}}(SortString{{}}, SortString{{}}) : SortBool{{}}
            [function{{}}(), total{{}}(), hook{{}}("STRING.eq")]
        "#,
        x = substr_of_abc(3, 1),
        y = substr_of_abc(4, 1)
    );
    let definition = substr_definition(&[
        k,
        substr_equation(
            r#"\dv{SortString{}}("x")"#,
            &format!(
                r#"andBool{{}}({}, eqInt{{}}(lengthString{{}}({}), \dv{{SortInt{{}}}}("1")))"#,
                at_index(3),
                sibling(4)
            ),
            r#"label{}("x")"#,
        ),
        substr_equation(
            &format!(
                r#"keep{{}}(k{{}}(\dv{{SortString{{}}}}("")), {})"#,
                sibling(3)
            ),
            &at_index(5),
            r#"label{}("t")"#,
        ),
    ]);
    let input = term(&definition, &substr_of_abc(5, 1));
    let (reused, fresh) = with_and_without_reuse(&definition, &input);
    assert_eq!(reused, term(&definition, &substr_of_abc(3, 1)));
    assert_eq!(reused, fresh);
}

/// A condition that is refuted with an open attempt's occurrence in it is refuted whatever that
/// attempt computes, so the application it leaves unevaluated is settled, not waiting for that
/// attempt (review 5 seed N10). `A = substr("abc", 2, 1) = C`, `C = substr("abc", 3, 1) =
/// k("")`, and `k`'s only equation requires `false andBool lengthString(A) == 7`, refuted after
/// reaching `A` inside `A`'s own attempt: `k("")` is a result, so `C` and `A` are `k("")`.
#[test]
fn an_application_whose_condition_was_refuted_after_reaching_an_open_attempt_is_settled() {
    let k = format!(
        r#"
        symbol k{{}}(SortString{{}}) : SortString{{}} [function{{}}(), total{{}}()]
        axiom{{R}} \implies{{R}}(
            \equals{{SortBool{{}}, R}}(
                andBool{{}}(
                    \dv{{SortBool{{}}}}("false"),
                    eqInt{{}}(lengthString{{}}({a}), \dv{{SortInt{{}}}}("7"))
                ),
                \dv{{SortBool{{}}}}("true")
            ),
            \equals{{SortString{{}}, R}}(
                k{{}}(X:SortString{{}}),
                \and{{SortString{{}}}}(\dv{{SortString{{}}}}("z"), \top{{SortString{{}}}}())
            )
        ) [label{{}}("k"), simplification{{}}()]
        "#,
        a = substr_of_abc(2, 1)
    );
    let definition = substr_definition(&[
        k,
        substr_equation(&sibling(3), &at_index(2), r#"label{}("a-is-c")"#),
        substr_equation(
            r#"k{}(\dv{SortString{}}(""))"#,
            &at_index(3),
            r#"label{}("c-is-k")"#,
        ),
    ]);
    for index in [2, 3] {
        let input = term(&definition, &substr_of_abc(index, 1));
        let (result, _) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(
            result.expect("no error").term,
            term(&definition, r#"k{}(\dv{SortString{}}(""))"#),
            "substr(abc, {index}, 1)"
        );
    }
}

/// A hook application whose result is defined but above the backend's result size bound is
/// not computed, and it is not an error either: the application still denotes its value, and the
/// simplifier reaches it bottom-up whether or not the value is used, so a context that does not
/// depend on it simplifies (`false andBool _` is `false`), and one that does keeps the
/// application with a diagnostic.
#[test]
fn a_result_above_the_size_bound_stays_unevaluated_without_an_error() {
    let definition = definition(
        r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), hook{}("INT.pow")]
            hooked-symbol shl{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), hook{}("INT.shl")]
            hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.gt")]
            hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            "#,
    );
    let beyond = 1u64 << 24;
    for (hook, too_large) in [
        (
            "INT.pow",
            format!(r#"pow{{}}(\dv{{SortInt{{}}}}("2"), \dv{{SortInt{{}}}}("{beyond}"))"#),
        ),
        (
            "INT.shl",
            format!(r#"shl{{}}(\dv{{SortInt{{}}}}("1"), \dv{{SortInt{{}}}}("{beyond}"))"#),
        ),
    ] {
        let input = term(&definition, &too_large);
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(
            result
                .expect("a result above the bound is not an error")
                .term,
            input,
            "{hook}"
        );
        assert!(
            matches!(
                diagnostics.as_slice(),
                [BackendDiagnostic::UnsupportedHookUnevaluated {
                    hook: reported,
                    reason: UnsupportedHookReason::ResultTooLarge { .. },
                }] if reported == hook
            ),
            "{diagnostics:?}"
        );

        let guarded = term(
            &definition,
            &format!(
                r#"andBool{{}}(\dv{{SortBool{{}}}}("false"), gtInt{{}}({too_large}, \dv{{SortInt{{}}}}("0")))"#
            ),
        );
        let (result, _) = diagnostic::collect(|| {
            simplify(&definition, &guarded, SimplificationOptions::default())
        });
        let result = result.expect("a result above the bound is not an error");
        assert_eq!(
            result.term,
            term(&definition, r#"\dv{SortBool{}}("false")"#),
            "{hook}"
        );
        // Term simplification keeps the dropped conjunct's definedness obligation: the
        // `\ceil` of the application, since both hooks are partial (`domains.md` declares
        // neither `total`: a negative exponent of a base other than 1 and -1, and a negative
        // shift amount, have no value).
        assert_eq!(
            result.constraints(),
            [Predicate::Ceil(input.clone())].as_slice(),
            "{hook}"
        );
        // The obligation holds: a result above the bound is reported only where the hook has
        // a value, so predicate simplification discharges the application's `\ceil`.
        assert_eq!(
            simplify_predicate_with_solver(
                &definition,
                &Predicate::Ceil(input),
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .expect("a result above the bound is not an error"),
            Predicate::True,
            "{hook}"
        );
    }
}

#[test]
fn unimplemented_hook_on_symbolic_arguments_stays_unevaluated() {
    let definition = definition("");
    let input = term(&definition, "missingHook{}(X:SortS{})");

    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));

    assert_eq!(
        result.expect("symbolic hook should remain valid").term,
        input
    );
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let message = format!("{:?}", diagnostics[0]);
    assert!(message.contains("UnsupportedHookUnevaluated"), "{message}");
    assert!(message.contains("TEST.missing"), "{message}");
}

#[test]
fn unimplemented_hook_with_equations_uses_the_equations() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    missingHook{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("missing-equation"), simplification{}()]
            "#,
    );
    let input = term(&definition, r#"missingHook{}(\dv{SortS{}}("value"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the definition equation should handle the hook");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("value")"#));
}

#[test]
fn hooked_symbol_whose_equations_do_not_apply_stays_unevaluated() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    missingHook{}(\dv{SortS{}}("other")),
                    \and{SortS{}}(
                        \dv{SortS{}}("result"),
                        \top{SortS{}}()
                    )
                )
            ) [label{}("missing-equation"), simplification{}()]
            "#,
    );
    let input = term(&definition, r#"missingHook{}(\dv{SortS{}}("value"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("an equation-backed hook may remain unevaluated");

    assert_eq!(result.term, input);
}

/// `SortS` carries a hook the backend does not know: the equation's literals are values, opaque
/// constants to the solver.
fn conditional_nullary_function() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                symbol f{}() : SortS{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")),
                        \top{R}()
                    ),
                    \equals{SortS{}, R}(
                        f{}(),
                        \and{SortS{}}(\dv{SortS{}}("result"), \top{SortS{}}())
                    )
                ) [label{}("conditional")]
            endmodule []"#,
    )
    .expect("conditional function definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("conditional function definition should internalize")
}

#[test]
fn equation_rhs_disjunction_with_two_live_alternatives_is_an_explicit_error() {
    let definition = definition(
        r#"
            symbol a{}() : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(
                        \or{SortS{}}(X:SortS{}, a{}()),
                        \top{SortS{}}()
                    )
                )
            ) [label{}("or-equation"), simplification{}()]
            "#,
    );
    let input = term(&definition, r#"f{}(\dv{SortS{}}("value"))"#);

    let error = simplify(&definition, &input, SimplificationOptions::default())
        .expect_err("an equation must not silently choose between live RHS alternatives");
    assert!(
        format!("{error:?}").contains("DisjunctiveResult"),
        "{error:?}"
    );
}

/// The function equation `guarded`, `f(X) = wrap(X)` under `requires` `condition`, whose
/// simplification fails on a ground instance.
fn guarded_equation_definition(declarations: &str, condition: &str) -> BackendDefinition {
    definition(&format!(
        r#"
            {declarations}
            axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    {condition},
                    \and{{R}}(\in{{SortS{{}}, R}}(X0:SortS{{}}, X:SortS{{}}), \top{{R}}())
                ),
                \equals{{SortS{{}}, R}}(
                    f{{}}(X0:SortS{{}}),
                    \and{{SortS{{}}}}(wrap{{}}(X:SortS{{}}), \top{{SortS{{}}}}())
                )
            ) [label{{}}("guarded")]
            "#
    ))
}

/// Simplify `f("value")` under `definition`, collecting the diagnostics.
fn simplify_guarded_application(
    definition: &BackendDefinition,
) -> (Term, Term, Vec<BackendDiagnostic>) {
    let input = term(definition, r#"f{}(\dv{SortS{}}("value"))"#);
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(definition, &input, SimplificationOptions::default()));
    let result = result.expect("a failed side condition is kept, not raised");
    (input, result.term, diagnostics)
}

/// A `requires` that calls a hook with no evaluator on constructor-like arguments cannot be
/// simplified; it is kept as it is, so the equation is not applied, and the result says that
/// the hook was left unevaluated, which an open condition would not.
#[test]
fn a_requires_on_an_unsupported_hook_leaves_the_equation_unapplied_with_its_hook_diagnosed() {
    let definition = guarded_equation_definition(
        r#"
            hooked-symbol missingPred{}(SortS{}) : SortBool{}
                [function{}(), total{}(), hook{}("TEST.missingPred")]
            "#,
        r#"\equals{SortBool{}, R}(missingPred{}(X:SortS{}), \dv{SortBool{}}("true"))"#,
    );

    let (input, result, diagnostics) = simplify_guarded_application(&definition);

    assert_eq!(result, input, "the guarded equation must stay unapplied");
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UnsupportedHookUnevaluated {
            hook: "TEST.missingPred".to_owned(),
            reason: UnsupportedHookReason::NotImplemented,
        }]
    );
}

/// A `requires` whose simplification meets an equation with two live right-hand-side
/// alternatives cannot be simplified; it is kept as it is, and the result names the rule whose
/// condition failed and the failure.
#[test]
fn a_requires_with_a_disjunctive_result_records_the_rule_condition_failure() {
    let definition = guarded_equation_definition(
        r#"
            symbol a{}() : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            symbol choice{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    choice{}(X:SortS{}),
                    \and{SortS{}}(\or{SortS{}}(X:SortS{}, a{}()), \top{SortS{}}())
                )
            ) [label{}("or-equation"), simplification{}()]
            "#,
        r#"\equals{SortS{}, R}(choice{}(X:SortS{}), \dv{SortS{}}("value"))"#,
    );

    let (input, result, diagnostics) = simplify_guarded_application(&definition);

    assert_eq!(result, input, "the guarded equation must stay unapplied");
    let failed = BackendDiagnostic::RuleConditionFailed {
        rule_id: "guarded".to_owned(),
        origin: first_origin(&definition, "guarded"),
        failure: SimplificationError::DisjunctiveResult {
            rule_id: "or-equation".to_owned(),
            alternatives: 2,
        },
    };
    assert_eq!(diagnostics, [failed]);
}

const TOP_RHS_EQUATION: &str = r#"
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortS{}, R}(
                f{}(X:SortS{}),
                \and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())
            )
        ) [label{}("erase-f"), simplification{}()]
    "#;

#[test]
fn drops_conjunction_operands_rewritten_to_top() {
    let definition = definition(TOP_RHS_EQUATION);
    let retained = term(&definition, r#"\dv{SortS{}}("retained")"#);
    let input = Term::and(
        retained.clone(),
        term(&definition, r#"f{}(\dv{SortS{}}("removed"))"#),
    );

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, retained);
    assert!(result.applied_rules.iter().any(|rule| rule == "erase-f"));
}

/// `\top /\ v = v` for either operand, so when a `\top` lemma applies to both operands of a
/// conjunction, the conjunction drops one and keeps the other, which equals `\top` there.
#[test]
fn a_conjunction_of_two_operands_rewritten_to_top_keeps_one() {
    let definition = definition(TOP_RHS_EQUATION);
    let left = term(&definition, r#"f{}(\dv{SortS{}}("left"))"#);
    let right = term(&definition, r#"f{}(\dv{SortS{}}("right"))"#);
    let input = Term::and(left.clone(), right.clone());

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert!(
        result.term == left || result.term == right,
        "{:?}",
        result.term
    );
    assert!(result.applied_rules.iter().any(|rule| rule == "erase-f"));
}

/// `f(X) = \top` gives `f(t)` no term to be rewritten to; only a conjunction can drop such an
/// operand. Elsewhere the equation is not used, which is sound: the subject is kept, equal to
/// itself.
#[test]
fn a_top_equation_outside_a_conjunction_keeps_its_subject() {
    let definition = definition(TOP_RHS_EQUATION);
    let input = term(&definition, r#"f{}(\dv{SortS{}}("removed"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, input);
    assert!(!result.applied_rules.iter().any(|rule| rule == "erase-f"));
}

#[test]
fn top_equations_carry_the_definedness_of_the_erased_operand() {
    // `u /\ f(t) = u /\ \ceil(t)` under `f(X) = \top`: the operand is strict in `t`, so an
    // open obligation becomes a constraint of the conjunction and a refuted one makes it
    // `\bottom`.
    let definition = definition(&format!(
        "symbol partial{{}}(SortS{{}}) : SortS{{}} [function{{}}()] {TOP_RHS_EQUATION}"
    ));
    let retained = term(&definition, r#"\dv{SortS{}}("retained")"#);
    let argument = term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#);
    let input = Term::and(
        retained.clone(),
        term(&definition, r#"f{}(partial{}(\dv{SortS{}}("v")))"#),
    );
    let simplify_with = |solver: &dyn SmtSolver| {
        simplify_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions::default(),
            solver,
        )
        .expect("the top equation should apply")
    };

    let open = simplify_with(&NoSolver);
    assert_eq!(open.term, retained);
    assert_eq!(open.constraints(), vec![Predicate::Ceil(argument.clone())]);
    assert_eq!(open.applied_rules, ["erase-f"]);

    let refuted = simplify_with(&FixedValiditySolver(Validity::Refuted));
    assert_eq!(refuted.term, retained);
    assert_eq!(refuted.constraints(), vec![Predicate::False]);
    assert_eq!(refuted.applied_rules, ["erase-f"]);

    // A path condition that carries the obligation discharges it.
    let discharged = simplify_with_solver(
        &definition,
        &input,
        &[Predicate::Ceil(argument)],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the top equation should apply");
    assert_eq!(discharged.term, retained);
    assert!(discharged.constraints().is_empty());

    // Negative control: an undecided `requires` still refuses, obligation or not.
    let guarded = self::definition(
        r#"
            symbol partial{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("expected")),
                    \top{R}()
                ),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())
                )
            ) [label{}("erase-guarded"), simplification{}()]
            "#,
    );
    let input = Term::and(
        term(&guarded, r#"\dv{SortS{}}("retained")"#),
        term(&guarded, r#"f{}(partial{}(\dv{SortS{}}("v")))"#),
    );
    let result = simplify(&guarded, &input, SimplificationOptions::default())
        .expect("an undecided top equation retains the conjunction");
    assert_eq!(result.term, input);
    assert!(result.constraints().is_empty());
    assert!(result.applied_rules.is_empty());
}

const IDENTITY: &str = r#"
        axiom{R} \implies{R}(
            \top{R}(),
            \equals{SortS{}, R}(
                f{}(X:SortS{}),
                \and{SortS{}}(X:SortS{}, \top{SortS{}}())
            )
        ) [label{}("identity"), simplification{}()]
    "#;

/// `discard` is a total function whose equation discards its argument; the ceil theory decides
/// `\ceil(f("undefined"))` as `\bottom` and `\ceil(f("defined"))` as `\top`, by two ceil axioms
/// (a `simplification` ceil claim at the unhooked `f` is withheld, kk:t217-simp-ens).
fn discard_definition() -> BackendDefinition {
    definition(
        r#"
            symbol discard{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                discard{}(X:SortS{}), \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
            )) [label{}("discard"), simplification{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
                \ceil{SortS{}, R}(f{}(\dv{SortS{}}("undefined"))), \and{R}(\bottom{R}(), \top{R}())
            )) []
            axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
                \ceil{SortS{}, R}(f{}(\dv{SortS{}}("defined"))), \and{R}(\top{R}(), \top{R}())
            )) []
            "#,
    )
}

#[test]
fn equations_carry_open_element_binding_definedness_as_constraints() {
    let definition = discard_definition();
    let done = term(&definition, r#"\dv{SortS{}}("done")"#);
    // A binding whose definedness is decided applies the equation outright. A refuted
    // obligation means the operand is empty, so the subject is empty too: the subject is
    // retained and `\bottom` is the only constraint. An open obligation applies the equation
    // and carries `\ceil` of the discarded operand as a constraint.
    let open = term(&definition, "f{}(X:SortS{})");
    for (operand, expected_term_is_done, constraints) in [
        (r#"\dv{SortS{}}("value")"#, true, Vec::new()),
        (r#"f{}(\dv{SortS{}}("defined"))"#, true, Vec::new()),
        (
            r#"f{}(\dv{SortS{}}("undefined"))"#,
            false,
            vec![Predicate::False],
        ),
        (
            r#"f{}(X:SortS{})"#,
            true,
            vec![Predicate::Ceil(open.clone())],
        ),
    ] {
        let input = term(&definition, &format!("discard{{}}({operand})"));
        let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
        let expected_term = if expected_term_is_done { &done } else { &input };
        assert_eq!(&result.term, expected_term, "{operand}");
        assert_eq!(result.constraints(), constraints, "{operand}");
        assert_eq!(result.applied_rules, ["discard"], "{operand}");
    }

    let operand = term(&definition, "f{}(X:SortS{})");
    let input = term(&definition, "discard{}(f{}(X:SortS{}))");
    let result = simplify_with_solver(
        &definition,
        &input,
        &[Predicate::Ceil(operand)],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(result.term, done);
    assert!(result.constraints().is_empty());
}

#[test]
fn a_refuted_element_binding_definedness_makes_the_subject_bottom() {
    let definition = discard_definition();
    let done = term(&definition, r#"\dv{SortS{}}("done")"#);
    let operand = term(&definition, "f{}(X:SortS{})");
    let input = term(&definition, "discard{}(f{}(X:SortS{}))");
    let obligation = Predicate::Ceil(operand);
    let simplify_with = |solver: &dyn SmtSolver| {
        diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                solver,
            )
            .expect("a decided obligation is never a simplification error")
        })
    };

    // The solver refutes `\ceil(f(X))`: `f(X)` is empty, so `discard(f(X))` is empty by
    // strictness, whichever equation is tried; the subject is retained under `\bottom`.
    let (refuted, diagnostics) = simplify_with(&FixedValiditySolver(Validity::Refuted));
    assert_eq!(refuted.term, input);
    assert_eq!(refuted.constraints(), vec![Predicate::False]);
    assert_eq!(refuted.applied_rules, ["discard"]);
    assert!(diagnostics.is_empty());

    // Negative controls: an open implication carries the obligation silently; an inconsistent
    // path condition carries it too and is reported, because the solver did not answer.
    let (open, diagnostics) = simplify_with(&FixedValiditySolver(Validity::Contingent));
    assert_eq!(open.term, done);
    assert_eq!(open.constraints(), vec![obligation.clone()]);
    assert!(diagnostics.is_empty());

    let (inconsistent, diagnostics) =
        simplify_with(&FixedValiditySolver(Validity::InconsistentGroundTruth));
    assert_eq!(inconsistent.term, done);
    assert_eq!(inconsistent.constraints(), vec![obligation.clone()]);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedCondition {
            rule_id: "discard".into(),
            origin: first_origin(&definition, "discard"),
            reason: ConditionIndeterminacy::InconsistentPathCondition,
            predicates: vec![obligation],
            rule_variables: Vec::new(),
        }]
    );

    // Pattern path: the syntactically refuted obligation of the inner `discard` makes the whole
    // pattern `\bottom`, the total context `wrap` notwithstanding.
    let pattern = Pattern {
        term: term(
            &definition,
            r#"wrap{}(discard{}(f{}(\dv{SortS{}}("undefined"))))"#,
        ),
        constraints: Vec::new(),
    };
    let result = simplify_pattern_with_solver(
        &definition,
        &pattern,
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the pattern should simplify");
    assert_eq!(result.constraints, vec![Predicate::False]);
}

#[test]
fn equation_set_variable_bindings_do_not_require_definedness() {
    let definition = definition(
        r#"
            symbol discard{}(SortS{}) : SortS{} [function{}(), total{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                discard{}(@X:SortS{}), \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
            )) [simplification{}()]
            "#,
    );
    let input = term(&definition, "discard{}(f{}(X:SortS{}))");
    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("done")"#));
    assert!(result.constraints().is_empty());
}

/// GAP K40: a hooked Bool with `notBool`, a constructor `mk` to hold a request's term, and a
/// lemma whose rule variable is a set variable, as KEVM's `andBool` lemmas are
/// (`@VarB1:SortBool`).
fn set_variable_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortFoo{} []
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                symbol mk{}(SortInt{}) : SortFoo{} [constructor{}()]
                symbol pair{}(SortInt{}, SortInt{}) : SortFoo{} [constructor{}()]
                symbol both{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}()]
                symbol half{}(SortInt{}) : SortInt{} [function{}()]
                axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(
                    both{}(@VarB1:SortBool{}, \dv{SortBool{}}("true")),
                    \and{SortBool{}}(@VarB1:SortBool{}, \top{SortBool{}}())
                )) [simplification{}()]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(notBool{}(@VarB1:SortBool{}), \dv{SortBool{}}("false")),
                    \equals{SortBool{}, R}(
                        both{}(@VarB1:SortBool{}, \dv{SortBool{}}("false")),
                        \and{SortBool{}}(@VarB1:SortBool{}, \top{SortBool{}}())
                    )
                ) [simplification{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// The set variable an admission refused, if it refused one.
fn refused_set_variable<T: std::fmt::Debug>(result: Result<T, DefinitionError>) -> Option<String> {
    match result {
        Err(DefinitionError::UnstatedDefinedness(UnstatedDefinedness::SetVariable(variable))) => {
            Some(variable)
        }
        other => {
            assert!(other.is_ok(), "{other:?}");
            None
        }
    }
}

/// GAP K40: a set variable denotes any set of elements, and every other term at most one. The
/// simplifier's rewrites and the solver's reading of a term as one value hold only for the
/// latter: with `P = Q = {true, false}`, `true = notBool(@P /\ @Q)` is false, and its rewrite
/// `\not(true = @P /\ @Q)` is true, so `kore-simplify` gave the wrong
/// `\not(... \not(true = @P /\ @Q))` for the predicate below, and a get-model of a pattern
/// holding it answered `Unsat` before the solver ran. So every internalization of a request
/// refuses a free set variable, naming it, and the same pattern over element variables is
/// admitted.
#[test]
fn a_request_holding_a_free_set_variable_is_refused_at_admission() {
    let definition = set_variable_definition();
    for (p, q, refused) in [("@P", "@Q", Some("@P".to_owned())), ("P", "Q", None)] {
        let c = format!(r#"\and{{SortBool{{}}}}({p}:SortBool{{}}, {q}:SortBool{{}})"#);
        let predicate = format!(
            r#"\not{{SortFoo{{}}}}(\equals{{SortBool{{}}, SortFoo{{}}}}(\dv{{SortBool{{}}}}("true"), notBool{{}}({c})))"#
        );
        let pattern = parse_pattern(&format!(
            r#"\and{{SortFoo{{}}}}(mk{{}}(X:SortInt{{}}), {predicate})"#
        ))
        .unwrap();
        let predicate = parse_pattern(&predicate).unwrap();
        let c = parse_pattern(&c).unwrap();
        let admit = |pattern| definition.admit_unverified(pattern, &[]);
        assert_eq!(refused_set_variable(admit(&c).internalize_term()), refused);
        assert_eq!(
            refused_set_variable(admit(&predicate).internalize_predicate()),
            refused
        );
        for pattern in [&predicate, &pattern] {
            assert_eq!(
                refused_set_variable(admit(pattern).internalize_pattern_or_predicate()),
                refused
            );
        }
        for result in [
            refused_set_variable(admit(&pattern).internalize_pattern()),
            refused_set_variable(admit(&pattern).internalize_model_predicate()),
            refused_set_variable(admit(&pattern).internalize_implication_pattern()),
            refused_set_variable(admit(&pattern).internalize_disjunction()),
            refused_set_variable(
                definition
                    .verify_standalone_pattern(&pattern, &[])
                    .unwrap()
                    .internalize_pattern(),
            ),
        ] {
            assert_eq!(result, refused);
        }
    }
}

/// GAP K40 (review fix): a match target's variables are read existentially, as a rule's
/// left-hand-side variables are: a state `s` matches when some valuation puts `s` in the target.
/// Every application, injection, collection and term conjunction denotes the pointwise union
/// over its arguments' elements, so for a set variable `@X` occurring once in the term and in
/// none of the constraints, `∃@X. s ∈ C[@X]` holds iff `∃e. s ∈ C[e]` for an element `e`: the
/// element reading, which matching computes, and the subterm the match binds is a witness. Such
/// a target is admitted (`Admitted::as_match_target`).
///
/// With two occurrences, or one also in a constraint, a set of several elements can do what no
/// element does, and matching's one element binding would answer a definite "no match": against
/// `pair(1, 2)`, `pair(@X, @X)` matches at `@X = {1, 2}`, and so does `pair(@X, 2) /\ \not(@X =
/// 1)` (`{1, 2} = {1}` is false), while no element binding matches either (both answered
/// `\bottom` before this fix). Those targets are refused, as are a set variable only the
/// constraints hold, and every set variable of the same pattern admitted as another request.
///
/// A constraint may hold it when the constraint holds at a set exactly where it holds at each
/// element: an equation `t[@X] = v` of total symbols, `@X` once in `t` and no set variable in
/// `v`. Each `t[e]` is one element, so `t[@X] = v` holds exactly when `@X` is not empty and
/// `t[e] = v` at each `e ∈ @X`, the element the match binds included: `mk(@X) /\ true =
/// gtInt(@X, 0)` is admitted (the search pattern compiler states `isK(@_) = true` beside each
/// `@_`). A partial symbol (`half(e)` may be `\bottom`), a second occurrence, or a set variable on
/// both sides breaks that, and is refused.
#[test]
fn a_match_target_admits_a_set_variable_its_term_holds_once_and_constraints_read_elementwise() {
    let definition = set_variable_definition();
    let not_one = |variable: &str| {
        format!(
            r#"\not{{SortFoo{{}}}}(\equals{{SortInt{{}}, SortFoo{{}}}}({variable}:SortInt{{}}, \dv{{SortInt{{}}}}("1")))"#
        )
    };
    for (pattern, refused) in [
        (r#"mk{}(@X:SortInt{})"#.to_owned(), None),
        (r#"pair{}(@X:SortInt{}, @Y:SortInt{})"#.to_owned(), None),
        (
            format!(
                r#"\and{{SortFoo{{}}}}(pair{{}}(@X:SortInt{{}}, Y:SortInt{{}}), {})"#,
                not_one("Y")
            ),
            None,
        ),
        // Two occurrences in the term.
        (
            r#"pair{}(@X:SortInt{}, @X:SortInt{})"#.to_owned(),
            Some("@X"),
        ),
        // One occurrence in the term, and one in a constraint.
        (
            format!(
                r#"\and{{SortFoo{{}}}}(pair{{}}(@X:SortInt{{}}, \dv{{SortInt{{}}}}("2")), {})"#,
                not_one("@X")
            ),
            Some("@X"),
        ),
        // An equation of total symbols holding it once, against a term holding none.
        (
            r#"\and{SortFoo{}}(mk{}(@X:SortInt{}), \equals{SortBool{}, SortFoo{}}(\dv{SortBool{}}("true"), gtInt{}(@X:SortInt{}, \dv{SortInt{}}("0"))))"#.to_owned(),
            None,
        ),
        // A constructor on the side holding it: each `mk(e)` has a value in every reading.
        (
            r#"\and{SortFoo{}}(pair{}(@X:SortInt{}, \dv{SortInt{}}("2")), \equals{SortFoo{}, SortFoo{}}(mk{}(@X:SortInt{}), Y:SortFoo{}))"#.to_owned(),
            None,
        ),
        // On the other side, `mk(1)` is at most one element only under kk:t400-ctor-functional's
        // `one-value` (`mk` has no one-value sentence), which the admission does not take.
        (
            r#"\and{SortFoo{}}(pair{}(@X:SortInt{}, \dv{SortInt{}}("2")), \equals{SortFoo{}, SortFoo{}}(mk{}(@X:SortInt{}), mk{}(\dv{SortInt{}}("1"))))"#.to_owned(),
            Some("@X"),
        ),
        // The same through a partial symbol, twice in the equation, or on both sides.
        (
            r#"\and{SortFoo{}}(mk{}(@X:SortInt{}), \equals{SortInt{}, SortFoo{}}(\dv{SortInt{}}("1"), half{}(@X:SortInt{})))"#.to_owned(),
            Some("@X"),
        ),
        (
            r#"\and{SortFoo{}}(mk{}(@X:SortInt{}), \equals{SortBool{}, SortFoo{}}(\dv{SortBool{}}("true"), gtInt{}(@X:SortInt{}, @X:SortInt{})))"#.to_owned(),
            Some("@X"),
        ),
        (
            r#"\and{SortFoo{}}(pair{}(@X:SortInt{}, @Y:SortInt{}), \equals{SortInt{}, SortFoo{}}(@X:SortInt{}, @Y:SortInt{}))"#.to_owned(),
            Some("@X"),
        ),
        // Only a constraint holds it.
        (
            r#"\and{SortFoo{}}(mk{}(X:SortInt{}), \not{SortFoo{}}(\equals{SortBool{}, SortFoo{}}(\dv{SortBool{}}("true"), notBool{}(\and{SortBool{}}(@P:SortBool{}, @Q:SortBool{})))))"#.to_owned(),
            Some("@P"),
        ),
    ] {
        // Every pattern here holds a set variable, which any other request refuses.
        assert!(pattern.contains('@'), "{pattern}");
        let pattern = parse_pattern(&pattern).unwrap();
        let target = || definition.admit_unverified(&pattern, &[]).as_match_target();
        assert_eq!(
            refused_set_variable(target().internalize_pattern()),
            refused.map(str::to_owned),
            "{pattern:?}"
        );
        assert_eq!(
            refused_set_variable(target().internalize_disjunction()),
            refused.map(str::to_owned),
            "{pattern:?}"
        );
        assert!(
            refused_set_variable(
                definition
                    .admit_unverified(&pattern, &[])
                    .internalize_pattern()
            )
            .is_some(),
            "{pattern:?}"
        );
    }
}

/// GAP K40: a set variable of a definition's lemma is a rule variable, instantiated by the
/// request's term it is matched against (`both(@VarB1, true) = @VarB1` at `@VarB1 :=
/// gtInt(X, 0)`), so refusing a request's free set variables leaves such lemmas applying.
#[test]
fn a_lemma_over_set_variables_still_applies_to_a_request() {
    let definition = set_variable_definition();
    let input = term(
        &definition,
        r#"both{}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true"))"#,
    );
    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert_eq!(
        result.term,
        term(&definition, r#"gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#)
    );
    assert_eq!(result.applied_rules.len(), 1, "{:?}", result.applied_rules);
}

/// GAP K40 (review nit): a lemma whose `requires` reads its set variable,
/// `both(@VarB1, false) = @VarB1 requires notBool(@VarB1) = false`, still applies to a request's
/// `both(gtInt(X, 0), false)` where the path makes `gtInt(X, 0)` true: the condition is
/// instantiated by the request's term before the solver reads it, so the solver's refusal of a
/// set variable is never reached. Without that path fact the condition is not valid, and the
/// lemma does not fire.
#[cfg(feature = "z3")]
#[test]
fn a_conditional_lemma_over_set_variables_is_decided_on_the_request_term() {
    let definition = set_variable_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should start");
    let positive = term(&definition, r#"gtInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#);
    let predicate = Predicate::Term(term(
        &definition,
        r#"both{}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("false"))"#,
    ));
    let decide = |known: &[Predicate]| {
        simplify_and_decide_predicate_with_solver(
            &definition,
            &predicate,
            known,
            SimplificationOptions::default(),
            &solver,
        )
        .unwrap()
    };
    assert_eq!(decide(&[Predicate::Term(positive)]), Predicate::True);
    assert_ne!(decide(&[]), Predicate::True);
}

/// The term `source`, internalized with element variables, with each of `names` replaced by the
/// set variable `@name` of the same sort: a library caller may build such a term, though no
/// rewrite rule may introduce one (it is refused at load) and no request may hold one (GAP K40).
fn with_set_variables(
    definition: &BackendDefinition,
    source: &str,
    names: &[(&str, &str)],
) -> Term {
    let substitution = names
        .iter()
        .map(|(name, sort)| {
            (
                Variable::new(*name, Sort::simple(*sort)),
                Term::variable(Variable::set(format!("@{name}"), Sort::simple(*sort))),
            )
        })
        .collect::<Substitution>();
    k_rust_backend::substitution::substitute(&term(definition, source), &substitution)
}

#[test]
fn element_variable_bindings_to_set_patterns_are_indeterminate() {
    // `f(I) = pair(I, I)` is an axiom for every element `I`; on `f(@Y)` it would give the union
    // over the elements `y` of `@Y` of `pair(y, y)`, not `pair(@Y, @Y)`. The attempt is
    // indeterminate and the function stays unevaluated: the subject is retained without an
    // error, and the owise equation, which binds its argument to an element variable as every
    // function equation does, does not fire in its place.
    let definition = definition(
        r#"
            symbol pair{}(SortS{}, SortS{}) : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, I:SortS{}), \top{R}())),
                \equals{SortS{}, R}(
                    f{}(X0:SortS{}),
                    \and{SortS{}}(pair{}(I:SortS{}, I:SortS{}), \top{SortS{}}())
                )
            ) [label{}("duplicate")]
            axiom{R} \implies{R}(
                \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, J:SortS{}), \top{R}())),
                \equals{SortS{}, R}(
                    f{}(X0:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("owise"), \top{SortS{}}())
                )
            ) [label{}("owise"), priority{}("200")]
            "#,
    );

    let input = with_set_variables(&definition, "f{}(Y:SortS{})", &[("Y", "SortS")]);
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("a non-functional binding is not an error");
    assert_eq!(result.term, input);
    assert!(result.constraints().is_empty());
    assert!(result.applied_rules.is_empty());

    // Positive control: an element variable is one element, so the equation applies.
    let input = term(&definition, "f{}(X:SortS{})");
    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert_eq!(
        result.term,
        term(&definition, "pair{}(X:SortS{}, X:SortS{})")
    );
    assert_eq!(result.applied_rules, ["duplicate"]);
}

#[test]
fn evaluates_overload_axioms_before_the_overloaded_function() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortGas{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                hooked-symbol intAdd{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add")]
                symbol gasAdd{}(SortGas{}, SortGas{}) : SortGas{}
                    [function{}(), total{}()]
                axiom{R} \exists{R}(Val:SortGas{},
                    \equals{SortGas{}, R}(Val:SortGas{},
                        inj{SortInt{}, SortGas{}}(From:SortInt{})))
                    [subsort{SortInt{}, SortGas{}}()]
                axiom{}
                    \equals{SortGas{}, SortGas{}}(
                        gasAdd{}(
                            inj{SortInt{}, SortGas{}}(K0:SortInt{}),
                            inj{SortInt{}, SortGas{}}(K1:SortInt{})
                        ),
                        inj{SortInt{}, SortGas{}}(intAdd{}(K0:SortInt{}, K1:SortInt{}))
                    )
                    [symbol-overload{}(gasAdd{}(), intAdd{}())]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let checked_term = |source: &str| {
        let syntax = parse_pattern(source).expect("term should parse");
        definition
            .admit_unverified(&syntax, &[])
            .internalize_term()
            .expect("checked term should internalize")
    };
    let input = checked_term(
        r#"gasAdd{}(
                inj{SortInt{}, SortGas{}}(\dv{SortInt{}}("2")),
                inj{SortInt{}, SortGas{}}(\dv{SortInt{}}("3"))
            )"#,
    );
    let expected = checked_term(r#"inj{SortInt{}, SortGas{}}(\dv{SortInt{}}("5"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("overloaded function should simplify");

    assert_eq!(result.term, expected);
    assert_eq!(result.applied_rules, ["UNKNOWN", "builtin:INT.add"]);
}

#[test]
fn simplifies_children_before_their_parent_to_a_fixed_point() {
    let definition = definition(IDENTITY);
    let input = term(&definition, r#"wrap{}(f{}(f{}(\dv{SortS{}}("value"))))"#);
    let expected = term(&definition, r#"wrap{}(\dv{SortS{}}("value"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert_eq!(result.term, expected);
    assert_eq!(result.applied_rules, vec!["identity", "identity"]);
    assert!(result.constraints().is_empty());
}

#[test]
fn does_not_apply_equations_to_evaluated_terms() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    X:SortS{},
                    \and{SortS{}}(f{}(X:SortS{}), \top{SortS{}}())
                )
            ) [label{}("expand-anything"), simplification{}()]
            "#,
    );
    let input = term(&definition, r#"\dv{SortS{}}("value")"#);

    let result = simplify(
        &definition,
        &input,
        SimplificationOptions {
            max_iterations: 1,
            ..SimplificationOptions::default()
        },
    )
    .expect("evaluated terms should already be at a fixed point");

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn accepts_an_evaluated_result_at_the_iteration_boundary() {
    let definition = definition(
        r#"
            symbol next{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(next{}(X:SortS{}), \top{SortS{}}())
                )
            ) [label{}("first"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    next{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("second"), simplification{}()]
            "#,
    );
    let input = term(&definition, r#"f{}(\dv{SortS{}}("value"))"#);
    let expected = term(&definition, r#"\dv{SortS{}}("value")"#);

    let result = simplify(
        &definition,
        &input,
        SimplificationOptions {
            max_iterations: 1,
            ..SimplificationOptions::default()
        },
    )
    .expect("an evaluated boundary result should not require another iteration");

    assert_eq!(result.term, expected);
    assert_eq!(result.applied_rules, ["first", "second"]);
}

#[test]
fn propagates_symbolic_path_equalities_into_terms() {
    let definition = definition("");
    let x = term(&definition, "X:SortS{}");
    let y = term(&definition, "Y:SortS{}");
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let input = term(&definition, "wrap{}(X:SortS{})");
    let known = [Predicate::And(
        vec![
            Predicate::Equals(x, y.clone()),
            Predicate::Equals(y, value.clone()),
        ]
        .into(),
    )];

    let result = simplify_with_solver(
        &definition,
        &input,
        &known,
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(
        result.term,
        term(&definition, r#"wrap{}(\dv{SortS{}}("value"))"#)
    );
}

#[test]
fn simplifies_conjuncts_under_sibling_assumptions() {
    let definition = definition("");
    let x = term(&definition, "X:SortS{}");
    let y = term(&definition, "Y:SortS{}");
    let wrap_x = term(&definition, "wrap{}(X:SortS{})");
    let wrap_y = term(&definition, "wrap{}(Y:SortS{})");
    let predicate = Predicate::And(
        vec![
            Predicate::Iff(Arc::new(Predicate::True), Arc::new(Predicate::Equals(x, y))),
            Predicate::Not(Arc::new(Predicate::Equals(wrap_x, wrap_y))),
        ]
        .into(),
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, Predicate::False);
}

#[test]
fn deduplicates_conjuncts_without_discharging_them() {
    let definition = definition("");
    let disequality = Predicate::Not(Arc::new(Predicate::Equals(
        term(&definition, "X:SortS{}"),
        term(&definition, "Y:SortS{}"),
    )));
    let predicate = Predicate::And(vec![disequality.clone(), disequality.clone()].into());

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, disequality);
}

#[test]
fn flattens_overlapping_conjunctions_before_using_sibling_assumptions() {
    let definition = definition("");
    let x = term(&definition, "X:SortS{}");
    let y = term(&definition, "Y:SortS{}");
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let defined = Predicate::Ceil(term(&definition, "f{}(X:SortS{})"));
    let first = Predicate::Not(Arc::new(Predicate::Equals(x.clone(), y)));
    let second = Predicate::Not(Arc::new(Predicate::Equals(x, value)));

    let result = simplify_predicates_with_solver(
        &definition,
        &[
            Predicate::And(vec![defined.clone(), first.clone()].into()),
            Predicate::And(vec![defined.clone(), second.clone()].into()),
        ],
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, [defined, first, second]);
}

/// A conjunct `\ceil(t)` beside a sibling equality `t = c`, `c` defined, is discharged through
/// it: the equality holds only where `t` denotes an element, so `\ceil(t) /\ t = c` is
/// `t = c`, and the conjunction simplifies to the equality alone. An equality among the known
/// predicates discharges it too.
///
/// fb8d4d58a kept the `\ceil` (it simplified a `\ceil` conjunct under the known equalities
/// only), because the solver then read `t = c` through `t`'s total reading, exact only where `t`
/// is defined. Since GAP K15 the solver reads the equality with `t`'s domain, so the residual
/// is decided as K does without the `\ceil`
/// (`a_ceil_conjunct_beside_a_sibling_equality_is_not_decided_valid`); GAP K18 removed the
/// rule.
#[test]
fn a_ceil_conjunct_is_discharged_through_a_sibling_equality() {
    let definition = definition(
        r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
           symbol p{}(SortInt{}) : SortInt{} [function{}()]"#,
    );
    let applied = term(&definition, "p{}(X:SortInt{})");
    let zero = term(&definition, r#"\dv{SortInt{}}("0")"#);
    let defined = Predicate::Ceil(applied.clone());
    let equality = Predicate::Equals(applied, zero);
    let simplified = |predicates: &[Predicate], known: &[Predicate]| {
        simplify_predicates_with_solver(
            &definition,
            predicates,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };

    let siblings = simplified(&[defined.clone(), equality.clone()], &[]);
    assert_eq!(siblings, std::slice::from_ref(&equality));
    assert!(
        simplified(&[defined], &[equality]).is_empty(),
        "a known equality discharges the ceil"
    );
}

/// GAP K15: the case fb8d4d58a fixed, decided by the solver. `\ceil(half(1)) /\ half(1) = 0` is
/// `\bottom` where `half(1)` is undefined, so it is not valid; the solver reads `half(1) = 0` with
/// `half(1)`'s domain, not as `div 1 2 = 0`, whatever the simplifier leaves beside it.
#[cfg(feature = "z3")]
#[test]
fn a_ceil_conjunct_beside_a_sibling_equality_is_not_decided_valid() {
    let definition = sibling_equality_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should start");
    let half = term(&definition, r#"half{}(\dv{SortInt{}}("1"))"#);
    let conjunction = Predicate::And(
        vec![
            Predicate::Ceil(half.clone()),
            Predicate::Equals(half, term(&definition, r#"\dv{SortInt{}}("0")"#)),
        ]
        .into(),
    );
    let decided = simplify_and_decide_predicate_with_solver(
        &definition,
        &conjunction,
        &[],
        SimplificationOptions::default(),
        &solver,
    )
    .unwrap();
    assert_ne!(decided, Predicate::True);
}

/// GAP K11: the partial symbols of the sibling-equality tests below. `p`, `half`, `gg` and `ff`
/// have no equations but `gg(0) = 0` and a ceil axiom stating `ff(0)` defined (an axiom: a
/// `simplification` ceil claim at the unhooked `ff` is withheld, kk:t217-simp-ens). `half`'s
/// `smt-hook` is SMT-LIB's `div`, which has a value at 1 where the definition leaves `half(1)`
/// open, and `gg`'s is `(* 0 #1)`, which is 0 wherever SMT-LIB gives its argument a value.
fn sibling_equality_definition() -> BackendDefinition {
    definition(
        r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
           symbol p{}(SortInt{}) : SortInt{} [function{}()]
           symbol half{}(SortInt{}) : SortInt{} [function{}(), smt-hook{}("(div #1 2)")]
           symbol gg{}(SortInt{}) : SortInt{} [function{}(), smt-hook{}("(* 0 #1)")]
           symbol ff{}(SortInt{}) : SortInt{} [function{}()]
           axiom{R} \implies{R}(
             \and{R}(\top{R}(), \and{R}(
               \in{SortInt{}, R}(X0:SortInt{}, \dv{SortInt{}}("0")), \top{R}())),
             \equals{SortInt{}, R}(
               gg{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())))
             [label{}("gg-zero")]
           axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
             \ceil{SortInt{}, Q}(ff{}(\dv{SortInt{}}("0"))), \and{Q}(\top{Q}(), \top{Q}())))
             []"#,
    )
}

/// GAP K11: fb8d4d58a's rule (a top-level `\ceil` conjunct not discharged through a sibling
/// equality, removed by GAP K18) held
/// for a `\ceil` whose expansion has members besides it, at each of its two places. The
/// expansion of `\ceil(ff(gg(p(X))))` beside `p(X) = 0` keeps `\ceil(gg(p(X)))` (the sibling
/// states `p(X)` defined, so `\ceil(p(X))` is dropped: the atom still states it), and the
/// atom's arm takes a further pass over the two. That pass received every assumption of the
/// arm as known predicates, the sibling `p(X) = 0` among them, rewrote both `\ceil`s through
/// it (to `\ceil(ff(0))` and `\ceil(0)` by `gg-zero`, which then hold), and left the
/// definedness of `p(X)` to the equality alone. And the arm itself held `\ceil(gg(p(X)))`
/// beside `gg(p(X)) = 0` because the sibling states `gg(p(X))` defined, with the same effect,
/// where `\ceil(p(X))` beside `p(X) = 0` (no further member) was kept. Siblings may still
/// discharge the members: the atom stays and states them.
///
/// GAP K15 re-pinned the residual: the solver now reads `p(X) = 0` with `p(X)`'s domain
/// (`smt::TranslationState::atom_with_domains`), so the definedness-explicit form need not
/// survive simplification, and both rewrites are restored. Each is an equivalence: the
/// sibling `t = c`, an equality with the defined side `c`, implies `\ceil` of `t` and of every
/// subterm of `t` (every application is strict), so `\ceil(s) /\ t = c` is `t = c` for `s` a
/// subterm of `t`. For a term `s` that contains `t` it is `\ceil(s[t := c]) /\ t = c` instead,
/// which is `t = c` only where the definition shows `s[t := c]` defined: here `gg-zero` and the
/// ceil equation of `ff(0)` do, so the residual is the equality alone. The solver test below
/// still shows that residual is not decided valid.
#[test]
fn a_ceil_atom_is_not_discharged_through_a_sibling_equality_by_its_expansion() {
    let definition = sibling_equality_definition();
    let zero = term(&definition, r#"\dv{SortInt{}}("0")"#);
    let simplified = |predicates: &[Predicate], known: &[Predicate]| {
        simplify_predicates_with_solver(
            &definition,
            predicates,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    let applied = term(&definition, "p{}(X:SortInt{})");
    let mut discharged = Vec::new();
    for (subject, left) in [
        ("ff{}(gg{}(p{}(X:SortInt{})))", applied.clone()),
        (
            "gg{}(p{}(X:SortInt{}))",
            term(&definition, "gg{}(p{}(X:SortInt{}))"),
        ),
    ] {
        let defined = Predicate::Ceil(term(&definition, subject));
        let equality = Predicate::Equals(left, zero.clone());
        let siblings = simplified(&[defined.clone(), equality.clone()], &[]);
        if siblings != [equality.clone()] {
            discharged.push(subject);
        }
        assert!(
            simplified(&[defined], &[equality]).is_empty(),
            "{subject}: a known equality discharges the ceil"
        );
    }
    assert!(
        discharged.is_empty(),
        "not discharged through the sibling: {discharged:?}"
    );
}

/// GAP K11: what the two rewrites above lost, decided by the solver. `half(1)` is open, so
/// `\ceil(ff(gg(half(1)))) ∧ half(1) = 0` is not valid: where `half(1)` is undefined it is
/// `\bottom`. Rewritten through the sibling inside the atom's further pass, it became
/// `\ceil(ff(gg(0))) ∧ \ceil(gg(0)) ∧ half(1) = 0`, `gg-zero` and `ff`'s ceil equation made it
/// `half(1) = 0`, and Z3, reading `half` as `div`, decided that valid. The same for
/// `\ceil(gg(half(1))) ∧ gg(half(1)) = 0`, held by the arm and left to `(* 0 ..)`.
#[cfg(feature = "z3")]
#[test]
fn a_ceil_atom_beside_a_sibling_equality_is_not_decided_valid_through_its_smt_reading() {
    let definition = sibling_equality_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should start");
    let zero = term(&definition, r#"\dv{SortInt{}}("0")"#);
    let half = r#"half{}(\dv{SortInt{}}("1"))"#;
    let mut valid = Vec::new();
    for (subject, left) in [
        (format!("ff{{}}(gg{{}}({half}))"), half.to_owned()),
        (format!("gg{{}}({half})"), format!("gg{{}}({half})")),
    ] {
        let conjunction = Predicate::And(
            vec![
                Predicate::Ceil(term(&definition, &subject)),
                Predicate::Equals(term(&definition, &left), zero.clone()),
            ]
            .into(),
        );
        let decided = simplify_and_decide_predicate_with_solver(
            &definition,
            &conjunction,
            &[],
            SimplificationOptions::default(),
            &solver,
        )
        .unwrap();
        if decided == Predicate::True {
            valid.push(subject);
        }
    }
    assert!(valid.is_empty(), "decided valid: {valid:?}");
}

/// GAP K12: a conditional ceil equation `\ceil(hh(Y)) = \top requires Y ==Int 0` on a partial
/// `hh`, and `half`, partial with `smt-hook` SMT-LIB's `div`, which has a value at 1 where the
/// definition leaves `half(1)` open; for K13 also a partial `zz` with the equation `zz(Y) = 0`.
/// The ceil equation is an axiom: a `simplification` ceil claim at the unhooked `hh` is withheld
/// (kk:t217-simp-ens), and these tests are about how a used ceil equation is applied.
fn conditional_ceil_definition() -> BackendDefinition {
    definition(
        r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
           hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
             [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
           symbol half{}(SortInt{}) : SortInt{} [function{}(), smt-hook{}("(div #1 2)")]
           symbol hh{}(SortInt{}) : SortInt{} [function{}()]
           axiom{R, Q} \implies{R}(
             \equals{SortBool{}, R}(
               eqInt{}(Y:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")),
             \equals{Q, R}(\ceil{SortInt{}, Q}(hh{}(Y:SortInt{})), \and{Q}(\top{Q}(), \top{Q}())))
             [label{}("ceil-hh")]
           symbol zz{}(SortInt{}) : SortInt{} [function{}()]
           axiom{R} \implies{R}(
             \and{R}(\top{R}(), \and{R}(
               \in{SortInt{}, R}(X0:SortInt{}, VarY:SortInt{}), \top{R}())),
             \equals{SortInt{}, R}(
               zz{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}())))
             [label{}("zz-zero")]"#,
    )
}

/// GAP K12: `\ceil(hh(half(1)))` beside `half(1) = 0`. The ceil equation applies: its condition
/// holds under the sibling, and that is sound, since the condition states nothing the subject
/// implies. Its instance at `Y := half(1)` is `\ceil(half(1))`, the obligation of the bound term,
/// which `\ceil(hh(half(1)))` implies. That obligation was decided under every assumption, the
/// sibling equality among them, so it went too, and the conjunction was left with `half(1) = 0`
/// alone. It is now decided under what stays stated (the kept predicates and the enclosing
/// definedness atoms): it stays beside the equality, and a known equality still discharges it.
///
/// GAP K15 re-pinned the residual to `half(1) = 0`: `\ceil(half(1)) /\ half(1) = 0` is
/// `half(1) = 0`, since an equality with the defined side `0` holds only where `half(1)` is
/// defined, and the solver now reads that equality with `half(1)`'s domain, so the obligation
/// may go (the next test still shows the residual is not decided valid).
#[test]
fn a_ceil_equation_keeps_its_bound_term_obligation_beside_a_sibling_equality() {
    let definition = conditional_ceil_definition();
    let half = term(&definition, r#"half{}(\dv{SortInt{}}("1"))"#);
    let defined = Predicate::Ceil(term(&definition, r#"hh{}(half{}(\dv{SortInt{}}("1")))"#));
    let equality = Predicate::Equals(half.clone(), term(&definition, r#"\dv{SortInt{}}("0")"#));
    let simplified = |predicates: &[Predicate], known: &[Predicate]| {
        simplify_predicates_with_solver(
            &definition,
            predicates,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    assert_eq!(
        simplified(&[defined.clone(), equality.clone()], &[]),
        std::slice::from_ref(&equality),
        "the obligation {half:?} goes beside the equality that implies it"
    );
    assert!(simplified(&[defined], &[equality]).is_empty());
}

/// GAP K12: what the discharged obligation lost, decided by the solver. Where `half(1)` is
/// undefined, `\ceil(hh(half(1))) ∧ half(1) = 0` is `\bottom`, so it is not valid; left with
/// `half(1) = 0` alone, Z3, reading `half` as `div`, decided it valid.
#[cfg(feature = "z3")]
#[test]
fn a_ceil_equation_beside_a_sibling_equality_is_not_decided_valid_through_its_smt_reading() {
    let definition = conditional_ceil_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should start");
    let conjunction = Predicate::And(
        vec![
            Predicate::Ceil(term(&definition, r#"hh{}(half{}(\dv{SortInt{}}("1")))"#)),
            Predicate::Equals(
                term(&definition, r#"half{}(\dv{SortInt{}}("1"))"#),
                term(&definition, r#"\dv{SortInt{}}("0")"#),
            ),
        ]
        .into(),
    );
    let decided = simplify_and_decide_predicate_with_solver(
        &definition,
        &conjunction,
        &[],
        SimplificationOptions::default(),
        &solver,
    )
    .unwrap();
    assert_ne!(decided, Predicate::True);
}

/// GAP K13 and K14: two more routes to a definedness atom beside `half(1) = 0`, in the K12
/// tests' definition. K13: `\ceil(hh(half(1)))` under a binder, a conjunct that is no
/// definedness atom itself, so its path condition held the sibling's equality. K14: the function
/// equation `zz-zero` (`zz(Y) = 0`) applied in the subject of `\ceil(zz(half(1)))`, whose
/// obligation `\ceil(half(1))` the term simplifier decides under every assumption.
#[cfg(feature = "z3")]
fn binder_route(definition: &BackendDefinition) -> Predicate {
    Predicate::Exists(
        Variable::new("Y", Sort::simple("SortInt")),
        Arc::new(Predicate::Ceil(term(
            definition,
            r#"hh{}(half{}(\dv{SortInt{}}("1")))"#,
        ))),
    )
}

fn function_equation_route(definition: &BackendDefinition) -> Predicate {
    Predicate::Ceil(term(definition, r#"zz{}(half{}(\dv{SortInt{}}("1")))"#))
}

fn beside_half_equality(definition: &BackendDefinition, atom: Predicate) -> Vec<Predicate> {
    vec![
        atom,
        Predicate::Equals(
            term(definition, r#"half{}(\dv{SortInt{}}("1"))"#),
            term(definition, r#"\dv{SortInt{}}("0")"#),
        ),
    ]
}

/// The conjunction simplified and decided by Z3: it must not be valid, since it is `\bottom`
/// where `half(1)` is undefined, which Z3, reading `half` as `div`, did not see. Since GAP K15
/// the simplified residual is the equality alone (it was pinned to keep a `\ceil` beside it):
/// `\ceil(s) /\ half(1) = 0` is `\ceil(s[half(1) := 0]) /\ half(1) = 0`, and each atom these
/// tests pass is over a term whose instance at 0 the definition shows defined (`hh(0)` by
/// `ceil-hh`, `zz(0)` by `zz-zero`). The solver reads that equality with `half(1)`'s domain.
#[cfg(feature = "z3")]
fn assert_keeps_half_definedness(definition: &BackendDefinition, atom: Predicate) {
    let conjunction = beside_half_equality(definition, atom);
    let simplified = simplify_predicates_with_solver(
        definition,
        &conjunction,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(simplified, [conjunction[1].clone()], "{simplified:?}");
    let solver = k_rust_backend::smt::Z3Solver::new(definition).expect("Z3 should start");
    let decided = simplify_and_decide_predicate_with_solver(
        definition,
        &Predicate::And(conjunction.into()),
        &[],
        SimplificationOptions::default(),
        &solver,
    )
    .unwrap();
    assert_ne!(decided, Predicate::True);
}

/// GAP K13: the `\ceil` under the binder was simplified under its conjunct's path condition,
/// which held the sibling `half(1) = 0`, became `\ceil(hh(0))`, which `ceil-hh` holds, and left
/// `half(1) = 0` alone, which Z3 decided valid. A definedness atom's subject is now simplified
/// under the kept path condition wherever the atom stands.
#[cfg(feature = "z3")]
#[test]
fn a_ceil_under_a_binder_is_not_rewritten_through_a_sibling_equality() {
    let definition = conditional_ceil_definition();
    assert_keeps_half_definedness(&definition, binder_route(&definition));
}

/// GAP K14: `zz(half(1))` was evaluated to 0 with its obligation `\ceil(half(1))` decided
/// under the sibling `half(1) = 0`, so the conjunction became `half(1) = 0` alone and Z3 decided
/// it valid. While a definedness atom's arm simplifies its subject, such obligations are decided
/// only under what stays stated, and the equations' conditions under every assumption
/// (`refutation_by_simplification_evaluates_functions_under_the_negated_obligation` keeps a
/// condition decided by a sibling).
#[cfg(feature = "z3")]
#[test]
fn a_function_equation_in_a_ceil_keeps_its_bound_term_obligation_beside_a_sibling_equality() {
    let definition = conditional_ceil_definition();
    assert_keeps_half_definedness(&definition, function_equation_route(&definition));
}

/// GAP K15: the refutations the K11-K14 withholdings lost in positions where a definedness atom
/// states nothing (review finding 3). `\not \ceil(t)` beside `t = c` is `\bottom`: the equality,
/// with the defined side `0`, holds only where `t` is defined. Rewritten through the sibling
/// `gg(p(X)) = 0`, `\ceil(gg(p(X)))` becomes `\ceil(0)`, which holds; `zz-zero` makes
/// `zz(half(1))` 0 with the obligation `\ceil(half(1))`, which the sibling `half(1) = 0`
/// discharges. At K10 both conjunctions were `\bottom`; under K11-K14 neither was, since each
/// rewrite was withheld wherever the arm stood. And a sibling that refutes
/// the obligation of a function equation's bound term refutes the `\ceil` (review Q4), in both
/// orders.
#[test]
fn a_negated_ceil_is_refuted_through_a_sibling_equality() {
    let simplified = |definition: &BackendDefinition, predicates: &[Predicate]| {
        simplify_predicates_with_solver(
            definition,
            predicates,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    let not = |predicate: Predicate| Predicate::Not(Arc::new(predicate));
    let sibling = sibling_equality_definition();
    let gg = term(&sibling, "gg{}(p{}(X:SortInt{}))");
    let zero = term(&sibling, r#"\dv{SortInt{}}("0")"#);
    assert_eq!(
        simplified(
            &sibling,
            &[
                not(Predicate::Ceil(gg.clone())),
                Predicate::Equals(gg, zero)
            ]
        ),
        [Predicate::False]
    );
    let conditional = conditional_ceil_definition();
    let half = term(&conditional, r#"half{}(\dv{SortInt{}}("1"))"#);
    let mut negated = beside_half_equality(&conditional, function_equation_route(&conditional));
    negated[0] = not(negated[0].clone());
    assert_eq!(simplified(&conditional, &negated), [Predicate::False]);
    for conjunction in [
        [
            function_equation_route(&conditional),
            not(Predicate::Ceil(half.clone())),
        ],
        [
            not(Predicate::Ceil(half.clone())),
            function_equation_route(&conditional),
        ],
    ] {
        assert_eq!(simplified(&conditional, &conjunction), [Predicate::False]);
    }
}

/// GAP K15: the K13 binder route with a sibling that mentions the bound variable (review nit 7):
/// the binder view sets that sibling aside, and the conjunction is still not decided valid.
#[cfg(feature = "z3")]
#[test]
fn a_ceil_under_a_shadowing_binder_beside_a_sibling_equality_is_not_decided_valid() {
    let definition = conditional_ceil_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should start");
    let mut conjunction = beside_half_equality(&definition, binder_route(&definition));
    conjunction.push(Predicate::Equals(
        term(&definition, "Y:SortInt{}"),
        term(&definition, r#"\dv{SortInt{}}("3")"#),
    ));
    let decided = simplify_and_decide_predicate_with_solver(
        &definition,
        &Predicate::And(conjunction.into()),
        &[],
        SimplificationOptions::default(),
        &solver,
    )
    .unwrap();
    assert_ne!(decided, Predicate::True);
}

/// GAP K15: the two routes the K11-K14 review found, at which the simplifier still leaves the
/// definedness of `half(1)` to an equality alone, which K15 closes at the solver instead. Route
/// 5: `pvalid` (`KRYPTO.bn128valid`) is defined wherever its argument is and `g1` is a
/// constructor, so `\ceil(pvalid(g1(half(1), 0)))` states exactly `\ceil(half(1))`, which the
/// sibling `half(1) = 0` implies: the arm returns `\top` and leaves `half(1) = 0`. Route 6:
/// `\ceil(0 /\ half(1))` is `\ceil(0) /\ 0 = half(1)`, an ML equivalence. Both are K
/// equivalences; neither form is valid, since each is `\bottom` where `half(1)` is undefined, and
/// Z3, reading `half` as `div` without its domain, decided both valid.
#[cfg(feature = "z3")]
fn review_route_definition() -> BackendDefinition {
    definition(
        r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
           sort SortG1Point{} []
           symbol half{}(SortInt{}) : SortInt{} [function{}(), smt-hook{}("(div #1 2)")]
           symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
           hooked-symbol pvalid{}(SortG1Point{}) : SortBool{}
             [function{}(), hook{}("KRYPTO.bn128valid")]"#,
    )
}

#[cfg(feature = "z3")]
#[test]
fn the_review_routes_to_an_equality_alone_are_not_decided_valid() {
    let definition = review_route_definition();
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should start");
    let half = r#"half{}(\dv{SortInt{}}("1"))"#;
    let zero = r#"\dv{SortInt{}}("0")"#;
    let mut valid = Vec::new();
    for predicate in [
        Predicate::And(
            vec![
                Predicate::Ceil(term(
                    &definition,
                    &format!("pvalid{{}}(g1{{}}({half}, {zero}))"),
                )),
                Predicate::Equals(term(&definition, half), term(&definition, zero)),
            ]
            .into(),
        ),
        Predicate::Ceil(term(
            &definition,
            &format!(r#"\and{{SortInt{{}}}}({zero}, {half})"#),
        )),
    ] {
        let decided = simplify_and_decide_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &solver,
        )
        .unwrap();
        if decided == Predicate::True {
            valid.push(predicate);
        }
    }
    assert!(valid.is_empty(), "decided valid: {valid:?}");
}

/// Every application is strict, so a known predicate that states a term defined (a Boolean term
/// read as `true = P`, an equality with a defined side, a `\ceil`) states every subterm of it
/// defined, under partial symbols too, and a `\ceil` conjunct over one holds. A negated known
/// predicate states nothing defined (`\not(t = 0)` holds where `t` is undefined), and a sibling
/// conjunct is not known.
#[test]
fn a_ceil_conjunct_is_discharged_by_a_known_predicate_that_states_its_term_defined() {
    let definition = definition(
        r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
           symbol p{}(SortInt{}) : SortInt{} [function{}()]
           symbol le{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}()]"#,
    );
    const APPLIED: &str = "p{}(X:SortInt{})";
    const NESTED: &str = "p{}(p{}(X:SortInt{}))";
    let applied = term(&definition, APPLIED);
    let nested = term(&definition, NESTED);
    let zero = term(&definition, r#"\dv{SortInt{}}("0")"#);
    let truth = term(&definition, r#"\dv{SortBool{}}("true")"#);
    let bounded = |subject: &str| {
        term(
            &definition,
            &format!(r#"le{{}}({subject}, \dv{{SortInt{{}}}}("0"))"#),
        )
    };
    let defined = Predicate::Ceil(applied.clone());
    let simplified = |predicates: &[Predicate], known: &[Predicate]| {
        simplify_predicates_with_solver(
            &definition,
            predicates,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };

    for known in [
        Predicate::Equals(bounded(APPLIED), truth.clone()),
        Predicate::Equals(truth.clone(), bounded(NESTED)),
        Predicate::Term(bounded(NESTED)),
        Predicate::Ceil(nested.clone()),
        Predicate::And(
            vec![
                Predicate::Term(bounded(APPLIED)),
                Predicate::Not(Arc::new(Predicate::Equals(zero.clone(), applied.clone()))),
            ]
            .into(),
        ),
    ] {
        assert!(
            simplified(std::slice::from_ref(&defined), std::slice::from_ref(&known)).is_empty(),
            "{known:?}"
        );
    }
    for known in [
        Predicate::Not(Arc::new(Predicate::Equals(applied.clone(), zero.clone()))),
        Predicate::Or(
            vec![
                Predicate::Term(bounded(APPLIED)),
                Predicate::Equals(zero.clone(), term(&definition, "X:SortInt{}")),
            ]
            .into(),
        ),
    ] {
        assert_eq!(
            simplified(std::slice::from_ref(&defined), std::slice::from_ref(&known)),
            vec![defined.clone()],
            "{known:?}"
        );
    }
    let siblings = simplified(
        &[
            defined.clone(),
            Predicate::Equals(bounded(APPLIED), truth.clone()),
        ],
        &[],
    );
    assert!(siblings.contains(&defined), "{siblings:?}");
}

/// Each conjunct may be simplified under the others, but not under conjuncts that were
/// themselves simplified under it: the result must stay equivalent to the conjunction. Two
/// conjuncts that restate one another (`X = v` and `v = X`, `X = Y` and `Y = X`) leave one of
/// them, and two equalities on one variable (`X = f(Y)` and `X = v`) leave the variable
/// constrained, beside the equality between its two values.
#[test]
fn conjuncts_that_restate_one_another_keep_the_conjunction_equivalent() {
    let definition = definition("");
    let x = term(&definition, "X:SortS{}");
    let y = term(&definition, "Y:SortS{}");
    let value = term(&definition, r#"\dv{SortS{}}("v")"#);
    let applied = term(&definition, "f{}(Y:SortS{})");
    let equates = |predicate: &Predicate, left: &Term, right: &Term| {
        matches!(predicate, Predicate::Equals(first, second)
            if (first == left && second == right) || (first == right && second == left))
    };
    let simplified = |predicates: Vec<Predicate>| {
        simplify_predicates_with_solver(
            &definition,
            &predicates,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };

    for (left, right) in [(&x, &value), (&x, &y)] {
        let result = simplified(vec![
            Predicate::Equals(left.clone(), right.clone()),
            Predicate::Equals(right.clone(), left.clone()),
        ]);
        assert!(
            matches!(result.as_slice(), [only] if equates(only, left, right)),
            "{result:?}"
        );
    }

    let result = simplified(vec![
        Predicate::Equals(x.clone(), applied.clone()),
        Predicate::Equals(x.clone(), value.clone()),
    ]);
    assert_eq!(result.len(), 2, "{result:?}");
    assert!(
        result
            .iter()
            .any(|predicate| equates(predicate, &x, &value) || equates(predicate, &x, &applied)),
        "X stays constrained: {result:?}"
    );
    assert!(
        result
            .iter()
            .any(|predicate| equates(predicate, &applied, &value)),
        "{result:?}"
    );
}

#[test]
fn applies_simplification_rules_to_ml_predicates() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add")]
                axiom{R, Q} \implies{R}(
                    \not{R}(\equals{SortInt{}, R}(J:SortInt{}, K:SortInt{})),
                    \equals{Q, R}(
                        \equals{SortInt{}, Q}(
                            add{}(I:SortInt{}, J:SortInt{}),
                            add{}(I:SortInt{}, K:SortInt{})
                        ),
                        \and{Q}(\bottom{Q}(), \top{Q}())
                    )
                ) [label{}("different-offsets"), simplification{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let predicate = Predicate::Equals(
        term(&definition, r#"add{}(X:SortInt{}, \dv{SortInt{}}("5"))"#),
        term(&definition, r#"add{}(X:SortInt{}, \dv{SortInt{}}("7"))"#),
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, Predicate::False);
    assert_eq!(definition.predicate_simplification_theory().len(), 1);
}

/// A conditional ceil axiom applies where the known predicates state its condition. (An axiom: a
/// `simplification` ceil claim at the unhooked `fun` is withheld, kk:t217-simp-ens.)
#[test]
fn applies_conditional_ceil_equations_under_known_predicates() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol isFun{}(SortInt{}) : SortBool{} [function{}(), total{}()]
                symbol fun{}(SortInt{}) : SortInt{} [function{}()]
                axiom{R, Q} \implies{R}(
                    \equals{SortBool{}, R}(
                        isFun{}(X:SortInt{}),
                        \dv{SortBool{}}("true")
                    ),
                    \equals{Q, R}(
                        \ceil{SortInt{}, Q}(fun{}(X:SortInt{})),
                        \and{Q}(\top{Q}(), \top{Q}())
                    )
                ) [label{}("ceil-fun")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let is_fun = term(&definition, "isFun{}(X:SortInt{})");
    let truth = term(&definition, r#"\dv{SortBool{}}("true")"#);
    let predicate = Predicate::Ceil(term(&definition, "fun{}(X:SortInt{})"));
    let known = [Predicate::Equals(is_fun, truth)];

    assert_eq!(
        simplify_predicate_with_solver(
            &definition,
            &predicate,
            &known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap(),
        Predicate::True,
    );
    assert_eq!(
        simplify_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap(),
        predicate,
    );
    let ceil_rule = definition
        .ceil_theory()
        .values()
        .flat_map(|groups| groups.values())
        .flatten()
        .next()
        .expect("ceil equation should be indexed");
    assert_eq!(ceil_rule.requires.len(), 1);
}

#[test]
fn constructor_ceil_distinguishes_element_and_set_variables() {
    let definition = definition("");
    let fresh_constructor = Term::application(
        definition.symbols()["wrap"].clone(),
        Vec::new(),
        vec![Term::variable(Variable::new("Ex#X", Sort::simple("SortS")))],
    );
    let ordinary_constructor = term(&definition, "wrap{}(X:SortS{})");
    let set_variable = Term::variable(Variable::set("X", Sort::simple("SortS")));
    let set_constructor = Term::application(
        definition.symbols()["wrap"].clone(),
        Vec::new(),
        vec![set_variable.clone()],
    );

    assert_eq!(
        simplify_predicate_with_solver(
            &definition,
            &Predicate::Ceil(fresh_constructor),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap(),
        Predicate::True,
    );
    assert_eq!(
        simplify_predicate_with_solver(
            &definition,
            &Predicate::Ceil(ordinary_constructor),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap(),
        Predicate::True,
    );
    assert_eq!(
        simplify_predicate_with_solver(
            &definition,
            &Predicate::Ceil(set_constructor),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap(),
        Predicate::Ceil(set_variable),
    );
}

#[test]
fn keeps_unknown_ensures_as_result_constraints() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(budgetPair{}(X:SortS{}, Y:SortS{})),
                    \and{SortS{}}(
                        X:SortS{},
                        \equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{})
                    )
                )
            ) [label{}("constrained"), simplification{}()]
            "#,
    );
    let input = term(
        &definition,
        r#"f{}(budgetPair{}(\dv{SortS{}}("value"), RequestY:SortS{}))"#,
    );

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert_eq!(result.constraints().len(), 1);
    assert!(matches!(result.constraints()[0], Predicate::Equals(..)));
}

#[test]
fn refuted_ensures_make_the_equation_result_bottom() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(
                        X:SortS{},
                        \equals{SortBool{}, SortS{}}(
                            \dv{SortBool{}}("true"),
                            \dv{SortBool{}}("false")
                        )
                    )
                )
            ) [label{}("contradictory-result"), simplification{}()]
            "#,
    );
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let input = term(&definition, r#"f{}(\dv{SortS{}}("value"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, value);
    assert_eq!(result.constraints(), [Predicate::False]);
    assert_eq!(result.applied_rules, ["contradictory-result"]);
}

#[test]
fn ensures_verdicts_of_the_solver_are_mapped_per_site() {
    // The `ensures` of an equation is a conjunct of its result by definition: a valid one is
    // dropped, a refuted one makes the result `\bottom`, and every verdict the solver does not
    // reach, an inconsistent path condition included, carries it without a diagnostic.
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(budgetPair{}(X:SortS{}, Y:SortS{})),
                    \and{SortS{}}(
                        X:SortS{},
                        \equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{})
                    )
                )
            ) [label{}("constrained"), simplification{}()]
            "#,
    );
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let input = term(
        &definition,
        r#"f{}(budgetPair{}(\dv{SortS{}}("value"), RequestY:SortS{}))"#,
    );
    let simplify_with = |solver: &dyn SmtSolver| {
        diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                solver,
            )
            .expect("a decided ensures is never a simplification error")
        })
    };

    let (valid, diagnostics) = simplify_with(&FixedValiditySolver(Validity::Valid));
    assert_eq!(valid.term, value);
    assert!(valid.constraints().is_empty());
    assert_eq!(valid.applied_rules, ["constrained"]);
    assert!(diagnostics.is_empty());

    let (invalid, diagnostics) = simplify_with(&FixedValiditySolver(Validity::Refuted));
    assert_eq!(invalid.term, value);
    assert_eq!(invalid.constraints(), [Predicate::False]);
    assert_eq!(invalid.applied_rules, ["constrained"]);
    assert!(diagnostics.is_empty());

    let carried: [&dyn SmtSolver; 5] = [
        &FixedValiditySolver(Validity::Contingent),
        &FixedValiditySolver(Validity::InconsistentGroundTruth),
        &FixedValiditySolver(Validity::Unknown("timeout".into())),
        &UntranslatableSolver::non_boolean_and(&definition),
        &NoSolver,
    ];
    for solver in carried {
        let (open, diagnostics) = simplify_with(solver);
        assert_eq!(open.term, value);
        assert_eq!(open.constraints().len(), 1, "{:?}", open.constraints());
        assert!(
            matches!(&open.constraints()[0], Predicate::Equals(left, _) if *left == value),
            "{:?}",
            open.constraints()
        );
        assert_eq!(open.applied_rules, ["constrained"]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
}

#[test]
fn predicate_term_simplification_preserves_result_constraints() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(budgetPair{}(X:SortS{}, Y:SortS{})),
                    \and{SortS{}}(
                        X:SortS{},
                        \equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{})
                    )
                )
            ) [label{}("constrained"), simplification{}()]
            "#,
    );
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let input = term(
        &definition,
        r#"f{}(budgetPair{}(\dv{SortS{}}("value"), RequestY:SortS{}))"#,
    );
    let term_result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    let predicate_result = simplify_predicate_with_solver(
        &definition,
        &Predicate::Equals(input, value),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(term_result.constraints().len(), 1);
    assert_eq!(predicate_result, term_result.constraints()[0]);
}

#[test]
fn equality_and_floor_use_a_constrained_rewrite_only_where_the_other_side_is_defined() {
    // `f(X) = "done"` carries `\ceil(t)` when `X` is bound to a partial application `t`, so
    // `f(t) = \ceil(t) /\ "done"`. `\equals(\ceil(t) /\ "done", r)` is `\ceil(t) /\
    // \equals("done", r)` only when `r` is not empty: `\equals(\bottom, \bottom)` is `\top`.
    // `\floor(\ceil(t) /\ "done")` is `\not \ceil(t) \/ \floor("done")`, never a conjunction.
    let definition = definition(
        r#"
            symbol g{}(SortS{}) : SortS{} [function{}()]
            symbol partial{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                f{}(X:SortS{}), \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
            )) [label{}("discard-f"), simplification{}()]
            "#,
    );
    let f_partial = term(&definition, r#"f{}(partial{}(\dv{SortS{}}("v")))"#);
    let g_partial = term(&definition, r#"g{}(partial{}(\dv{SortS{}}("w")))"#);
    let obligation = Predicate::Ceil(term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#));
    let done = term(&definition, r#"\dv{SortS{}}("done")"#);
    let z = term(&definition, "Z:SortS{}");
    let simplify_under = |predicate: &Predicate, known: &[Predicate]| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the predicate should simplify")
    };

    // The element variable `Z` is defined, so the left side is rewritten and its obligation
    // conjoined.
    assert_eq!(
        simplify_under(&Predicate::Equals(f_partial.clone(), z.clone()), &[]),
        Predicate::And(
            vec![
                obligation.clone(),
                Predicate::Equals(done.clone(), z.clone())
            ]
            .into()
        )
    );
    // `g(partial("w"))` may be empty, so `\equals(f(t), g(partial("w")))` stays as it is.
    let both_partial = Predicate::Equals(f_partial.clone(), g_partial.clone());
    assert_eq!(simplify_under(&both_partial, &[]), both_partial);
    // A path condition that defines the right side enables the rewrite of the left.
    let g_defined = [
        Predicate::Ceil(g_partial.clone()),
        Predicate::Ceil(term(&definition, r#"partial{}(\dv{SortS{}}("w"))"#)),
    ];
    assert_eq!(
        simplify_under(&both_partial, &g_defined),
        Predicate::And(
            vec![
                obligation.clone(),
                Predicate::Equals(done.clone(), g_partial.clone())
            ]
            .into()
        )
    );
    // A term-level `\and` has no definedness witness (`Y /\ Z` is empty unless `Y = Z`), so
    // `\equals(f(t), Y /\ Z)` stays as it is too.
    let against_conjunction = Predicate::Equals(
        f_partial.clone(),
        term(&definition, r"\and{SortS{}}(Y:SortS{}, Z:SortS{})"),
    );
    assert_eq!(
        simplify_under(&against_conjunction, &[]),
        against_conjunction
    );
    // `\floor` never conjoins; a rewrite without constraints is still used.
    let floor = Predicate::Floor(f_partial.clone());
    assert_eq!(simplify_under(&floor, &[]), floor);
    assert_eq!(
        simplify_under(
            &Predicate::Floor(term(&definition, r#"f{}(\dv{SortS{}}("x"))"#)),
            &[]
        ),
        Predicate::Floor(done.clone())
    );
    // The path condition that carries the obligation makes the rewrite unconditional.
    assert_eq!(
        simplify_under(&both_partial, std::slice::from_ref(&obligation)),
        Predicate::Equals(done.clone(), g_partial.clone())
    );
    assert_eq!(
        simplify_under(&floor, std::slice::from_ref(&obligation)),
        Predicate::Floor(done)
    );

    // The same holds for a constraint that is an open `ensures` rather than an obligation.
    let ensures = self::definition(
        r#"
            symbol g{}(SortS{}) : SortS{} [function{}()]
            symbol partial{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(budgetPair{}(X:SortS{}, Y:SortS{})),
                    \and{SortS{}}(
                        X:SortS{},
                        \equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{})
                    )
                )
            ) [label{}("constrained"), simplification{}()]
            "#,
    );
    let f_value = term(
        &ensures,
        r#"f{}(budgetPair{}(\dv{SortS{}}("value"), RequestY:SortS{}))"#,
    );
    let value = term(&ensures, r#"\dv{SortS{}}("value")"#);
    let g_partial = term(&ensures, r#"g{}(partial{}(\dv{SortS{}}("w")))"#);
    let against_partial = Predicate::Equals(f_value.clone(), g_partial);
    assert_eq!(
        simplify_predicate_with_solver(
            &ensures,
            &against_partial,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the predicate should simplify"),
        against_partial
    );
    let against_value = simplify_predicate_with_solver(
        &ensures,
        &Predicate::Equals(f_value, value.clone()),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the predicate should simplify");
    assert!(
        matches!(&against_value, Predicate::Equals(left, right)
            if *left == value && matches!(right.kind(), TermKind::Variable(_))),
        "{against_value:?}"
    );
}

#[test]
fn evaluates_hooked_functions_bottom_up() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let input = term(
        &definition,
        r#"add{}(add{}(\dv{SortInt{}}("20"), \dv{SortInt{}}("21")), \dv{SortInt{}}("1"))"#,
    );
    let expected = term(&definition, r#"\dv{SortInt{}}("42")"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, expected);
    assert_eq!(
        result.applied_rules,
        vec!["builtin:INT.add", "builtin:INT.add"]
    );
}

#[test]
fn evaluates_function_equations_with_symbolic_map_selection() {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortKey{} [hasDomainValues{}()]
                sort SortValue{} [hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol nonEmpty{}(SortMap{}) : SortBool{} [function{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortBool{}, R}(
                        nonEmpty{}(
                            mapConcat{}(
                                mapItem{}(KEY:SortKey{}, VALUE:SortValue{}),
                                REST:SortMap{}
                            )
                        ),
                        \and{SortBool{}}(
                            \dv{SortBool{}}("true"),
                            \top{SortBool{}}()
                        )
                    )
                ) [label{}("non-empty-map"), simplification{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let input = term(
        &definition,
        r#"nonEmpty{}(
                mapConcat{}(
                    mapItem{}(\dv{SortKey{}}("a"), \dv{SortValue{}}("1")),
                    mapItem{}(\dv{SortKey{}}("b"), \dv{SortValue{}}("2"))
                )
            )"#,
    );

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, term(&definition, r#"\dv{SortBool{}}("true")"#));
    assert_eq!(result.applied_rules, ["non-empty-map"]);
}

/// A map that binds a key twice, with the same value or not, is `\bottom` where it is built:
/// the simplifier reports it as it reports a builtin's undefined result, whether the map is a
/// literal or the result of a `total` function's equation, and whether the repeated key is
/// ground or a variable. Two keys that are not syntactically equal stay a map whose definedness
/// is their disequality.
#[test]
fn a_map_binding_a_key_twice_simplifies_to_bottom_where_it_is_built() {
    // The key and value sorts carry a hook the backend does not know: a literal is one value.
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortKey{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortValue{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol dup{}(SortKey{}, SortKey{}) : SortMap{} [function{}(), total{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortKey{}, R}(X0:SortKey{}, K:SortKey{}),
                            \and{R}(\in{SortKey{}, R}(X1:SortKey{}, L:SortKey{}), \top{R}())
                        )
                    ),
                    \equals{SortMap{}, R}(
                        dup{}(X0:SortKey{}, X1:SortKey{}),
                        \and{SortMap{}}(
                            mapConcat{}(
                                mapItem{}(K:SortKey{}, \dv{SortValue{}}("1")),
                                mapItem{}(L:SortKey{}, \dv{SortValue{}}("1"))
                            ),
                            \top{SortMap{}}()
                        )
                    )
                ) [label{}("dup")]
            endmodule []"#,
        )
        .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    // `dup` is declared `total`, so a bottom that its equation's result reaches contradicts the
    // attribute on that application, and the simplification names the application and the
    // equation (`ContradictedTotal`); a literal repeat involves no equation and names none.
    let bottom = |source: &str, contradicted: Option<&str>| {
        let input = term(&definition, source);
        let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
        assert!(
            result.constraints().contains(&Predicate::False) && result.undefined_term.is_some(),
            "{source}: {result:#?}"
        );
        assert_eq!(
            result.contradicted_total.as_ref().map(|contradicted| (
                contradicted.label.as_deref(),
                contradicted.application.clone()
            )),
            contradicted.map(|application| (Some("dup"), term(&definition, application))),
            "{source}: {result:#?}"
        );
        if let Some(contradicted) = &result.contradicted_total {
            assert_eq!(contradicted.symbol(), "dup");
            assert_eq!(
                Some(&contradicted.undefined_term),
                result.undefined_term.as_ref()
            );
        }
    };
    bottom(
        r#"mapConcat{}(
                mapItem{}(\dv{SortKey{}}("a"), \dv{SortValue{}}("1")),
                mapItem{}(\dv{SortKey{}}("a"), \dv{SortValue{}}("1"))
            )"#,
        None,
    );
    bottom(
        r#"mapConcat{}(
                mapItem{}(\dv{SortKey{}}("a"), \dv{SortValue{}}("1")),
                mapItem{}(\dv{SortKey{}}("a"), \dv{SortValue{}}("2"))
            )"#,
        None,
    );
    let ground = r#"dup{}(\dv{SortKey{}}("a"), \dv{SortKey{}}("a"))"#;
    bottom(ground, Some(ground));
    bottom(
        r#"dup{}(X:SortKey{}, X:SortKey{})"#,
        Some(r#"dup{}(X:SortKey{}, X:SortKey{})"#),
    );

    let input = term(&definition, r#"dup{}(X:SortKey{}, Y:SortKey{})"#);
    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert!(
        result.constraints().is_empty() && result.undefined_term.is_none(),
        "{result:#?}"
    );
    assert!(matches!(result.term.kind(), TermKind::Map { entries, .. } if entries.len() == 2));
}

/// `select((ENTRY |-> VALUE) MAP, REQUESTED)` against two lemmas whose map patterns may match
/// the explicit entry or an entry of the frame `MAP`, which evaluation does not narrow. The
/// matchings into the frame are undecided, so the term stays open while no decided matching
/// applies: `exact` matches the explicit entry only where `REQUESTED` is `ENTRY`, and
/// `different`'s `requires` is undecided with nothing known. Under `ENTRY =/= REQUESTED`,
/// `different`'s matching of the explicit entry (`REST` bound to `MAP`) is an instance of the
/// lemma whose `requires` holds, so the lemma applies, whatever the frame holds.
#[test]
fn an_open_map_lemma_applies_only_through_a_matching_it_decides() {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortKey{} []
                sort SortValue{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                sort SortResult{} []
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol select{}(SortMap{}, SortKey{}) : SortResult{} [function{}()]
                symbol exact{}() : SortResult{} [constructor{}()]
                symbol different{}() : SortResult{} [constructor{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortResult{}, R}(
                        select{}(
                            mapConcat{}(
                                mapItem{}(KEY:SortKey{}, VALUE:SortValue{}),
                                REST:SortMap{}
                            ),
                            KEY:SortKey{}
                        ),
                        \and{SortResult{}}(exact{}(), \top{SortResult{}}())
                    )
                ) [label{}("exact"), simplification{}()]
                axiom{R} \implies{R}(
                    \not{R}(\equals{SortKey{}, R}(ENTRY:SortKey{}, REQUESTED:SortKey{})),
                    \equals{SortResult{}, R}(
                        select{}(
                            mapConcat{}(
                                mapItem{}(ENTRY:SortKey{}, VALUE:SortValue{}),
                                REST:SortMap{}
                            ),
                            REQUESTED:SortKey{}
                        ),
                        \and{SortResult{}}(different{}(), \top{SortResult{}}())
                    )
                ) [label{}("different"), simplification{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let entry = term(&definition, "ENTRY:SortKey{}");
    let requested = term(&definition, "REQUESTED:SortKey{}");
    let known = Predicate::Not(Arc::new(Predicate::Equals(entry, requested)));
    let input = term(
        &definition,
        "select{}(mapConcat{}(mapItem{}(ENTRY:SortKey{}, VALUE:SortValue{}), MAP:SortMap{}), REQUESTED:SortKey{})",
    );

    let result = simplify_with_solver(
        &definition,
        &input,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());

    let result = simplify_with_solver(
        &definition,
        &input,
        std::slice::from_ref(&known),
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(result.term, term(&definition, "different{}()"));
    assert_eq!(result.applied_rules.to_vec(), ["different"]);
}

#[test]
fn simplification_equations_continue_past_indeterminate_higher_priority_matches() {
    let definition = definition(
        r#"
            symbol a{}() : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(a{}()),
                    \and{SortS{}}(\dv{SortS{}}("specific"), \top{SortS{}}())
                )
            ) [label{}("specific"), simplification{}("10")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("fallback"), \top{SortS{}}())
                )
            ) [label{}("fallback"), simplification{}("50")]
            "#,
    );
    let input = term(&definition, "f{}(Y:SortS{})");

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortS{}}("fallback")"#)
    );
    assert_eq!(result.applied_rules, ["fallback"]);
}

#[test]
fn skips_equations_with_violated_concreteness_constraints() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("concrete"), \top{SortS{}}())
                )
            ) [label{}("concrete-only"), concrete{}(X:SortS{}), simplification{}("10")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("fallback"), \top{SortS{}}())
                )
            ) [label{}("fallback"), simplification{}("50")]
            "#,
    );
    let input = term(&definition, "f{}(Y:SortS{})");

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortS{}}("fallback")"#)
    );
    assert_eq!(result.applied_rules, ["fallback"]);
}

#[test]
fn concreteness_constraints_distinguish_parametric_sort_instances() {
    // `SortS` carries a hook the backend does not know: the equations write its literals as values.
    let source = r#"[]
        module MAIN
            hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
            sort SortA{} []
            sort SortB{} []
            sort SortM{W} []
            symbol c{}() : SortM{SortA{}} [constructor{}(), functional{}(), injective{}()]
            symbol f{}(SortM{SortA{}}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortM{SortA{}}),
                    \and{SortS{}}(\dv{SortS{}}("concrete"), \top{SortS{}}())
                )
            ) [label{}("concrete-only"), concrete{}(X:SortM{SortA{}}), simplification{}("10")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortM{SortA{}}),
                    \and{SortS{}}(\dv{SortS{}}("fallback"), \top{SortS{}}())
                )
            ) [label{}("fallback"), simplification{}("50")]
        endmodule []"#;
    let syntax = parse_definition(source).expect("definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("a closed parametric concreteness constraint should internalize");

    for (input, expected, applied) in [
        ("f{}(Y:SortM{SortA{}})", "fallback", "fallback"),
        ("f{}(c{}())", "concrete", "concrete-only"),
    ] {
        let result = simplify(
            &definition,
            &term(&definition, input),
            SimplificationOptions::default(),
        )
        .unwrap();
        assert_eq!(
            result.term,
            term(&definition, &format!(r#"\dv{{SortS{{}}}}("{expected}")"#))
        );
        assert_eq!(result.applied_rules, [applied]);
    }

    let source = source.replace(
        "concrete{}(X:SortM{SortA{}})",
        "concrete{}(X:SortM{SortB{}})",
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("a constraint naming no equation variable should internalize");
    let result = simplify(
        &definition,
        &term(&definition, "f{}(Y:SortM{SortA{}})"),
        SimplificationOptions::default(),
    )
    .unwrap();
    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortS{}}("concrete")"#)
    );
    assert_eq!(result.applied_rules, ["concrete-only"]);
}

#[test]
fn applies_concrete_symbolic_canonicalization_equations() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), functional{}(), hook{}("INT.add")]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortInt{}, R}(
                        add{}(I:SortInt{}, B:SortInt{}),
                        \and{SortInt{}}(add{}(B:SortInt{}, I:SortInt{}), \top{SortInt{}}())
                    )
                ) [
                    label{}("concrete-left"),
                    concrete{}(I:SortInt{}),
                    symbolic{}(B:SortInt{}),
                    simplification{}("51")
                ]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let input = term(&definition, r#"add{}(\dv{SortInt{}}("1"), X:SortInt{})"#);
    let expected = term(&definition, r#"add{}(X:SortInt{}, \dv{SortInt{}}("1"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, expected);
    assert_eq!(result.applied_rules, ["concrete-left"]);
}

#[test]
fn applies_a_same_priority_result_despite_indeterminate_sibling_heads() {
    let definition = definition(
        r#"
            symbol g{}(SortS{}) : SortS{} [function{}()]
            symbol h{}(SortS{}) : SortS{} [function{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(g{}(X:SortS{})),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("through-g"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(h{}(X:SortS{})),
                    \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}())
                )
            ) [label{}("through-h"), simplification{}()]
            "#,
    );
    let input = term(&definition, "f{}(g{}(Y:SortS{}))");

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, term(&definition, "Y:SortS{}"));
    assert_eq!(result.applied_rules, ["through-g"]);
}

fn same_priority_term_equations(attribute: &str) -> BackendDefinition {
    definition(&format!(
        r#"
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{SortS{{}}, R}}(
                    f{{}}(X:SortS{{}}),
                    \and{{SortS{{}}}}(\dv{{SortS{{}}}}("first"), \top{{SortS{{}}}}())
                )
            ) [label{{}}("z-first"){attribute}]
            axiom{{R}} \implies{{R}}(
                \top{{R}}(),
                \equals{{SortS{{}}, R}}(
                    f{{}}(X:SortS{{}}),
                    \and{{SortS{{}}}}(\dv{{SortS{{}}}}("second"), \top{{SortS{{}}}}())
                )
            ) [label{{}}("a-second"){attribute}]
            "#
    ))
}

#[test]
fn applies_the_first_declared_same_priority_simplification_equation() {
    let definition = same_priority_term_equations(", simplification{}()");
    let input = term(&definition, r#"f{}(\dv{SortS{}}("value"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the first applicable simplification equation should win");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("first")"#));
    assert_eq!(result.applied_rules, ["z-first"]);
}

#[test]
fn applies_the_first_declared_same_priority_function_equation() {
    // `SortS` carries a hook the backend does not know: the equations write its literals as values.
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                symbol f{}() : SortS{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \top{R}()),
                    \equals{SortS{}, R}(
                        f{}(),
                        \and{SortS{}}(\dv{SortS{}}("first"), \top{SortS{}}())
                    )
                ) [label{}("function-first")]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \top{R}()),
                    \equals{SortS{}, R}(
                        f{}(),
                        \and{SortS{}}(\dv{SortS{}}("second"), \top{SortS{}}())
                    )
                ) [label{}("function-second")]
            endmodule []"#,
    )
    .expect("function definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("function definition should internalize");
    let input = term(&definition, "f{}()");

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the first applicable function equation should win");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("first")"#));
    assert_eq!(result.applied_rules, ["function-first"]);
}

#[test]
fn applies_the_canonically_first_same_priority_predicate_equation() {
    // `SortS` carries a hook the backend does not know: the equations write its literals as values.
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                symbol f{}(SortS{}) : SortS{} [function{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \equals{SortS{}, Q}(f{}(X:SortS{}), X:SortS{}),
                        \and{Q}(\top{Q}(), \top{Q}())
                    )
                ) [label{}("predicate-first"), simplification{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \equals{SortS{}, Q}(f{}(X:SortS{}), X:SortS{}),
                        \and{Q}(\bottom{Q}(), \top{Q}())
                    )
                ) [label{}("predicate-second"), simplification{}()]
            endmodule []"#,
    )
    .expect("predicate definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("predicate definition should internalize");
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let predicate = Predicate::Equals(term(&definition, r#"f{}(\dv{SortS{}}("value"))"#), value);

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the first applicable predicate equation should win");

    // The first equation applies. Its pattern consumes the operand `f("value")` of the partial
    // `f`, and a lemma says nothing where an operand it consumes is undefined, so the result is
    // `\top` under that operand's definedness (the subject `\equals(\bottom, "value")` is
    // `\bottom` there too); the second equation would give `\bottom` outright.
    assert_eq!(
        result,
        Predicate::Ceil(term(&definition, r#"f{}(\dv{SortS{}}("value"))"#))
    );
}

/// `partial` is a partial function, and `sf` and `sg` are functions with the attributes
/// `operands` (`total{}()` or none). `\equals(sf(X), "c")` rewrites to `\top` (strict in `X`),
/// `\equals(sf(X), sg(X))` and `\not(\equals(sg(X), "c"))` rewrite to `\top` (not strict), and
/// `\equals(sf(X), "d")` rewrites to `\top` when `X = "expected"`; `sh` is a partial function
/// and `\equals(sf(X), sh(Y))` rewrites to `\top`.
fn predicate_strictness_definition(operands: &str) -> BackendDefinition {
    definition(&format!(
        r#"
            symbol sf{{}}(SortS{{}}) : SortS{{}} [function{{}}(){operands}]
            symbol sg{{}}(SortS{{}}) : SortS{{}} [function{{}}(){operands}]
            symbol partial{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
            axiom{{R, Q}} \implies{{R}}(\top{{R}}(), \equals{{Q, R}}(
                \equals{{SortS{{}}, Q}}(sf{{}}(X:SortS{{}}), \dv{{SortS{{}}}}("c")),
                \and{{Q}}(\top{{Q}}(), \top{{Q}}())
            )) [label{{}}("strict-equals"), simplification{{}}()]
            axiom{{R, Q}} \implies{{R}}(\top{{R}}(), \equals{{Q, R}}(
                \equals{{SortS{{}}, Q}}(sf{{}}(X:SortS{{}}), sg{{}}(X:SortS{{}})),
                \and{{Q}}(\top{{Q}}(), \top{{Q}}())
            )) [label{{}}("both-sides"), simplification{{}}()]
            axiom{{R, Q}} \implies{{R}}(\top{{R}}(), \equals{{Q, R}}(
                \not{{Q}}(\equals{{SortS{{}}, Q}}(sg{{}}(X:SortS{{}}), \dv{{SortS{{}}}}("c"))),
                \and{{Q}}(\top{{Q}}(), \top{{Q}}())
            )) [label{{}}("negated"), simplification{{}}()]
            axiom{{R, Q}} \implies{{R}}(
                \and{{R}}(
                    \equals{{SortS{{}}, R}}(X:SortS{{}}, \dv{{SortS{{}}}}("expected")),
                    \top{{R}}()
                ),
                \equals{{Q, R}}(
                    \equals{{SortS{{}}, Q}}(sf{{}}(X:SortS{{}}), \dv{{SortS{{}}}}("d")),
                    \and{{Q}}(\top{{Q}}(), \top{{Q}}())
                )
            ) [label{{}}("guarded-equals"), simplification{{}}()]
            symbol sh{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
            axiom{{R, Q}} \implies{{R}}(\top{{R}}(), \equals{{Q, R}}(
                \equals{{SortS{{}}, Q}}(sf{{}}(X:SortS{{}}), sh{{}}(Y:SortS{{}})),
                \and{{Q}}(\top{{Q}}(), \top{{Q}}())
            )) [label{{}}("two-arguments"), simplification{{}}()]
            "#,
    ))
}

/// The open obligation here is the bound variable's alone: `sf` and `sg` are total, so the
/// operands `sf(t)` and `sg(t)` the lemmas consume are defined wherever `t` is.
#[test]
fn predicate_equations_use_an_open_obligation_only_where_the_subject_is_strict() {
    let definition = predicate_strictness_definition(", total{}()");
    let argument = term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#);
    let obligation = Predicate::Ceil(argument.clone());
    let f_partial = term(&definition, r#"sf{}(partial{}(\dv{SortS{}}("v")))"#);
    let g_partial = term(&definition, r#"sg{}(partial{}(\dv{SortS{}}("v")))"#);
    let c = term(&definition, r#"\dv{SortS{}}("c")"#);
    let strict = Predicate::Equals(f_partial.clone(), c.clone());
    let both_sides = Predicate::Equals(f_partial.clone(), g_partial.clone());
    let negated = Predicate::Not(Arc::new(Predicate::Equals(g_partial, c)));
    let simplify_with = |predicate: &Predicate, solver: &dyn SmtSolver| {
        diagnostic::collect(|| {
            simplify_predicate_with_solver(
                &definition,
                predicate,
                &[],
                SimplificationOptions::default(),
                solver,
            )
            .expect("the predicate should simplify")
        })
    };

    // `\equals(sf(t), "c")` is strict in `t`: `\equals(\bottom, "c")` is `\bottom`, so the
    // equation applies and the open obligation is conjoined.
    let (result, diagnostics) = simplify_with(&strict, &NoSolver);
    assert_eq!(result, obligation);
    assert!(diagnostics.is_empty());
    // With `t` empty, `\equals(sf(t), sg(t))` and `\not(\equals(sg(t), "c"))` are `\top`, where
    // the conjoined form would be `\bottom`: the attempts stay indeterminate.
    assert_eq!(simplify_with(&both_sides, &NoSolver).0, both_sides);
    assert_eq!(simplify_with(&negated, &NoSolver).0, negated);

    // A refuted obligation makes the strict subject `\bottom` and leaves the others alone.
    assert_eq!(
        simplify_with(&strict, &FixedValiditySolver(Validity::Refuted)).0,
        Predicate::False
    );
    assert_eq!(
        simplify_with(&both_sides, &FixedValiditySolver(Validity::Refuted)).0,
        both_sides
    );
    assert_eq!(
        simplify_with(&negated, &FixedValiditySolver(Validity::Refuted)).0,
        negated
    );

    // A path condition that carries the obligation discharges it on every shape.
    let known = [obligation];
    let discharged = |predicate: &Predicate| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            &known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the predicate should simplify")
    };
    assert_eq!(discharged(&strict), Predicate::True);
    assert_eq!(discharged(&both_sides), Predicate::True);
    assert_eq!(discharged(&negated), Predicate::True);

    // Negative control: an undecided `requires` still refuses on the strict shape.
    let guarded = Predicate::Equals(f_partial, term(&definition, r#"\dv{SortS{}}("d")"#));
    assert_eq!(simplify_with(&guarded, &NoSolver).0, guarded);
}

/// A predicate lemma consumes the term operands its pattern does not bind to a variable, and
/// says nothing where one of them is undefined (`sf` and `sg` are partial here). On the strict
/// `\equals(sf(t), "c")` the result is `\top` under the definedness of `sf(t)` as well as of
/// `t`; on the shapes that are not strict in `sf(t)` or `sg(t)` an open obligation of either
/// leaves the attempt indeterminate even where `t` is known defined, and the lemma applies once
/// the path condition states the operands' definedness.
#[test]
fn a_predicate_lemma_carries_the_definedness_of_the_operands_it_consumes() {
    let definition = predicate_strictness_definition("");
    let argument = term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#);
    let f_partial = term(&definition, r#"sf{}(partial{}(\dv{SortS{}}("v")))"#);
    let g_partial = term(&definition, r#"sg{}(partial{}(\dv{SortS{}}("v")))"#);
    let c = term(&definition, r#"\dv{SortS{}}("c")"#);
    let strict = Predicate::Equals(f_partial.clone(), c.clone());
    let both_sides = Predicate::Equals(f_partial.clone(), g_partial.clone());
    let negated = Predicate::Not(Arc::new(Predicate::Equals(g_partial.clone(), c)));
    let simplify_under = |predicate: &Predicate, known: &[Predicate], solver: &dyn SmtSolver| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            known,
            SimplificationOptions::default(),
            solver,
        )
        .expect("the predicate should simplify")
    };

    let argument_defined = Predicate::Ceil(argument);
    let f_defined = Predicate::Ceil(f_partial);
    let g_defined = Predicate::Ceil(g_partial);
    let result = simplify_under(&strict, &[], &NoSolver);
    assert!(
        matches!(&result, Predicate::And(conjuncts)
            if conjuncts.len() == 2
                && conjuncts.contains(&argument_defined)
                && conjuncts.contains(&f_defined)),
        "{result:?}"
    );
    assert_eq!(
        simplify_under(&strict, &[], &FixedValiditySolver(Validity::Refuted)),
        Predicate::False
    );

    let known = [argument_defined.clone()];
    assert_eq!(simplify_under(&both_sides, &known, &NoSolver), both_sides);
    assert_eq!(simplify_under(&negated, &known, &NoSolver), negated);
    assert_eq!(
        simplify_under(&both_sides, &known, &FixedValiditySolver(Validity::Refuted)),
        both_sides
    );

    let known = [argument_defined, f_defined, g_defined];
    assert_eq!(simplify_under(&strict, &known, &NoSolver), Predicate::True);
    assert_eq!(
        simplify_under(&both_sides, &known, &NoSolver),
        Predicate::True
    );
    assert_eq!(simplify_under(&negated, &known, &NoSolver), Predicate::True);
}

/// `\equals(sf(t), sh(w))` with `sh(w)` known defined is strict in `t`, while it is not strict
/// in its operand `sh(w)`, since `sf(t)` may be undefined. The path states that operand's
/// obligation, so it holds wherever the instance is used and does not keep the open obligation
/// of `t`'s binding from applying the lemma under it.
#[test]
fn a_predicate_lemma_needs_no_strictness_in_an_operand_the_path_states_defined() {
    let definition = predicate_strictness_definition("");
    let argument_defined = Predicate::Ceil(term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#));
    let h_defined = Predicate::Ceil(term(&definition, r#"sh{}(\dv{SortS{}}("w"))"#));
    let subject = Predicate::Equals(
        term(&definition, r#"sf{}(partial{}(\dv{SortS{}}("v")))"#),
        term(&definition, r#"sh{}(\dv{SortS{}}("w"))"#),
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &subject,
        std::slice::from_ref(&h_defined),
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the predicate should simplify");

    assert_ne!(result, subject);
    let conjuncts = match &result {
        Predicate::And(conjuncts) => conjuncts.to_vec(),
        other => vec![other.clone()],
    };
    assert!(conjuncts.contains(&argument_defined), "{result:?}");
    assert!(!conjuncts.contains(&h_defined), "{result:?}");
}

/// `sf` is partial. `\or(\equals(sf(X), "c"), \equals(sf(X), "d"))` rewrites to
/// `\equals(X, "c")`, and `\not(\and(\ceil(@W), \equals(@Z, "c")))` rewrites to `\top`: a
/// left-hand side that only the hoisted form of an atom has, binding `@W` and `@Z` to the same
/// operand. Its own atom does not imply its `\ceil`, so its written form is itself; the set
/// variables bind operands with no obligation.
fn written_predicate_definition() -> BackendDefinition {
    definition(
        r#"
            symbol sf{}(SortS{}) : SortS{} [function{}()]
            axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
                \or{Q}(
                    \equals{SortS{}, Q}(sf{}(X:SortS{}), \dv{SortS{}}("c")),
                    \equals{SortS{}, Q}(sf{}(X:SortS{}), \dv{SortS{}}("d"))
                ),
                \and{Q}(\equals{SortS{}, Q}(X:SortS{}, \dv{SortS{}}("c")), \top{Q}())
            )) [label{}("or-lhs"), simplification{}()]
            axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
                \not{Q}(\and{Q}(
                    \ceil{SortS{}, Q}(@W:SortS{}),
                    \equals{SortS{}, Q}(@Z:SortS{}, \dv{SortS{}}("c"))
                )),
                \and{Q}(\top{Q}(), \top{Q}())
            )) [label{}("hoisted-only"), simplification{}()]
            "#,
    )
}

/// A predicate lemma `P = Q` states that `P` and `Q` are equal predicates, and is matched
/// against the predicate as written. A condition's hoisted definedness conjoins
/// `\ceil(sf(Y))` to each atom over `sf(Y)`, which equals the atom, so it is set aside: here it is
/// in both disjuncts, hence a conjunct of the whole subject, which states the definedness of the
/// operands the lemma consumes and is conjoined to the result. The written disjunction alone is
/// not strict in `sf(Y)`, whose definedness is open, so the lemma is not used on it.
///
/// The result's `\ceil` is `\ceil(sf(c))`: it is simplified beside the result's binding
/// `Y = c`, and `Y` is an element variable, so under `Y = c` the `\ceil` of `sf(Y)` is that of
/// `sf(c)`, an equivalence.
#[test]
fn a_predicate_lemma_matches_a_disjunction_with_its_hoisted_definedness_set_aside() {
    let definition = written_predicate_definition();
    let sf_y = term(&definition, r#"sf{}(Y:SortS{})"#);
    let y = term(&definition, r#"Y:SortS{}"#);
    let c = term(&definition, r#"\dv{SortS{}}("c")"#);
    let d = term(&definition, r#"\dv{SortS{}}("d")"#);
    let defined = Predicate::Ceil(sf_y.clone());
    let is_c = Predicate::Equals(sf_y.clone(), c.clone());
    let is_d = Predicate::Equals(sf_y, d);
    let hoisted = Predicate::Or(
        vec![
            Predicate::And(vec![defined.clone(), is_c.clone()].into()),
            Predicate::And(vec![defined.clone(), is_d.clone()].into()),
        ]
        .into(),
    );
    let simplify = |predicate: &Predicate| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the predicate should simplify")
    };

    let result = simplify(&hoisted);
    let conjuncts = match &result {
        Predicate::And(conjuncts) => conjuncts.to_vec(),
        other => vec![other.clone()],
    };
    assert_eq!(conjuncts.len(), 2, "{result:?}");
    assert!(
        conjuncts.contains(&Predicate::Ceil(term(
            &definition,
            r#"sf{}(\dv{SortS{}}("c"))"#
        ))),
        "{result:?}"
    );
    assert!(
        conjuncts.contains(&Predicate::Equals(y.clone(), c.clone()))
            || conjuncts.contains(&Predicate::Equals(c, y)),
        "{result:?}"
    );

    let written = Predicate::Or(vec![is_c, is_d].into());
    assert_eq!(simplify(&written), written);
}

/// Negative control: a lemma whose left-hand side matches only the hoisted form of an atom
/// (`\not(\and(\ceil(@W), \equals(@Z, "c")))`) does not apply to the hoisted form of
/// `\not(\equals(sf(Y), "c"))`, whose written atom it does not match.
#[test]
fn a_predicate_lemma_that_matches_only_the_hoisted_form_of_an_atom_is_not_applied() {
    let definition = written_predicate_definition();
    let sf_y = term(&definition, r#"sf{}(Y:SortS{})"#);
    let c = term(&definition, r#"\dv{SortS{}}("c")"#);
    let hoisted = Predicate::Not(Arc::new(Predicate::And(
        vec![Predicate::Ceil(sf_y.clone()), Predicate::Equals(sf_y, c)].into(),
    )));
    let result = simplify_predicate_with_solver(
        &definition,
        &hoisted,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the predicate should simplify");
    assert_eq!(result, hoisted);
}

/// The conjuncts of `predicate`: itself when it is not a conjunction.
fn conjuncts_of(predicate: &Predicate) -> Vec<Predicate> {
    match predicate {
        Predicate::And(conjuncts) => conjuncts.to_vec(),
        other => vec![other.clone()],
    }
}

/// `pf` and `pg` are partial. `\not(\equals(@T, pg(Y)))`, as written, rewrites to
/// `\equals(Y, "d")`; `\not(\and(\ceil(@W), \equals(@T, pg(Y))))`, a left-hand side that only the
/// hoisted form has where `pg(Y)` is known defined, rewrites to `\top`. The set variables bind
/// `pf(A)` with no obligation, so only `pg(B)`, known defined, is a consumed operand.
fn known_defined_side_definition() -> BackendDefinition {
    definition(
        r#"
            symbol pf{}(SortS{}) : SortS{} [function{}()]
            symbol pg{}(SortS{}) : SortS{} [function{}()]
            axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
                \not{Q}(\equals{SortS{}, Q}(@T:SortS{}, pg{}(Y:SortS{}))),
                \and{Q}(\equals{SortS{}, Q}(Y:SortS{}, \dv{SortS{}}("d")), \top{Q}())
            )) [label{}("as-written"), simplification{}()]
            axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
                \not{Q}(\and{Q}(
                    \ceil{SortS{}, Q}(@W:SortS{}),
                    \equals{SortS{}, Q}(@T:SortS{}, pg{}(Y:SortS{}))
                )),
                \and{Q}(\top{Q}(), \top{Q}())
            )) [label{}("hoisted-only"), simplification{}()]
            "#,
    )
}

/// Where `\ceil(pg(B))` is known, hoisting reads `\equals(pf(A), pg(B))` as an atom over
/// `pf(A)` and states `\ceil(pf(A))` beside it. The set-aside step decides the atom under the
/// same known predicates, so the lemma written as `\not(\equals(@T, pg(Y)))` applies, and the
/// lemma that matches only the hoisted form does not.
#[test]
fn a_predicate_lemma_matches_an_atom_whose_defined_side_is_known_defined() {
    let definition = known_defined_side_definition();
    let pf_a = term(&definition, r#"pf{}(A:SortS{})"#);
    let pg_b = term(&definition, r#"pg{}(B:SortS{})"#);
    let b = term(&definition, r#"B:SortS{}"#);
    let d = term(&definition, r#"\dv{SortS{}}("d")"#);
    let known = [Predicate::Ceil(pg_b.clone())];
    let hoisted = Predicate::Not(Arc::new(Predicate::And(
        vec![Predicate::Ceil(pf_a.clone()), Predicate::Equals(pf_a, pg_b)].into(),
    )));
    let result = simplify_predicate_with_solver(
        &definition,
        &hoisted,
        &known,
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the predicate should simplify");
    assert_ne!(
        result,
        Predicate::True,
        "the hoisted-only lemma applied: {result:?}"
    );
    let conjuncts = conjuncts_of(&result);
    assert!(
        conjuncts.contains(&Predicate::Equals(b.clone(), d.clone()))
            || conjuncts.contains(&Predicate::Equals(d, b)),
        "the as-written lemma did not apply: {result:?}"
    );
}

/// `sf` is partial. A lemma whose left-hand side states `\ceil(@T)` beside the atom
/// `\equals(@T, "c")`, which implies it, is the lemma without that conjunct.
fn written_ceil_lemma_definition() -> BackendDefinition {
    definition(
        r#"
            symbol sf{}(SortS{}) : SortS{} [function{}()]
            axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
                \not{Q}(\and{Q}(
                    \ceil{SortS{}, Q}(@T:SortS{}),
                    \equals{SortS{}, Q}(@T:SortS{}, \dv{SortS{}}("c"))
                )),
                \and{Q}(\top{Q}(), \top{Q}())
            )) [label{}("written-ceil"), simplification{}()]
            "#,
    )
}

/// `\ceil(t) /\ a` is `a` when `a` implies `\ceil(t)`, so a lemma whose left-hand side has an
/// author-written `\ceil` beside an implying atom is matched in the same written form as its
/// subjects, and applies to a condition written identically.
#[test]
fn a_predicate_lemma_with_a_written_ceil_beside_an_implying_atom_applies() {
    let definition = written_ceil_lemma_definition();
    let sf_y = term(&definition, r#"sf{}(Y:SortS{})"#);
    let c = term(&definition, r#"\dv{SortS{}}("c")"#);
    let written = Predicate::Not(Arc::new(Predicate::And(
        vec![Predicate::Ceil(sf_y.clone()), Predicate::Equals(sf_y, c)].into(),
    )));
    let result = simplify_predicate_with_solver(
        &definition,
        &written,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("the predicate should simplify");
    assert_eq!(result, Predicate::True, "the lemma did not apply");
}

#[test]
fn function_group_with_an_indeterminate_sibling_still_blocks_owise() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol f{}() : SortS{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")),
                        \top{R}()
                    ),
                    \equals{SortS{}, R}(
                        f{}(),
                        \and{SortS{}}(\dv{SortS{}}("conditional"), \top{SortS{}}())
                    )
                ) [label{}("conditional")]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \top{R}()),
                    \equals{SortS{}, R}(
                        f{}(),
                        \and{SortS{}}(\dv{SortS{}}("owise"), \top{SortS{}}())
                    )
                ) [label{}("owise"), priority{}("200")]
            endmodule []"#,
    )
    .expect("function definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("function definition should internalize");
    let input = term(&definition, "f{}()");

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn sort_membership_stays_symbolic_for_sorts_with_common_values() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortValue{} []
                sort SortExpression{} []
                sort SortResult{} []
                sort SortOther{} []
                sort SortKItem{} []
                sort SortK{} []
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{}
                    [constructor{}(), injective{}()]
                symbol isResult{}(SortK{}) : SortBool{} [function{}(), total{}()]
                axiom{R} \exists{R}(
                    Value:SortExpression{},
                    \equals{SortExpression{}, R}(
                        Value:SortExpression{},
                        inj{SortValue{}, SortExpression{}}(From:SortValue{})
                    )
                ) [subsort{SortValue{}, SortExpression{}}()]
                axiom{R} \exists{R}(
                    Value:SortResult{},
                    \equals{SortResult{}, R}(
                        Value:SortResult{},
                        inj{SortValue{}, SortResult{}}(From:SortValue{})
                    )
                ) [subsort{SortValue{}, SortResult{}}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortExpression{}, SortKItem{}}(From:SortExpression{})
                    )
                ) [subsort{SortExpression{}, SortKItem{}}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortResult{}, SortKItem{}}(From:SortResult{})
                    )
                ) [subsort{SortResult{}, SortKItem{}}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortOther{}, SortKItem{}}(From:SortOther{})
                    )
                ) [subsort{SortOther{}, SortKItem{}}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortK{}, R}(
                                X:SortK{},
                                kseq{}(
                                    inj{SortResult{}, SortKItem{}}(RESULT:SortResult{}),
                                    dotk{}()
                                )
                            ),
                            \top{R}()
                        )
                    ),
                    \equals{SortBool{}, R}(
                        isResult{}(X:SortK{}),
                        \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}())
                    )
                ) [label{}("result")]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortK{}, R}(X:SortK{}, ANY:SortK{}), \top{R}())
                    ),
                    \equals{SortBool{}, R}(
                        isResult{}(X:SortK{}),
                        \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}())
                    )
                ) [label{}("owise"), priority{}("200")]
            endmodule []"#,
    )
    .expect("sort-membership definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("sort-membership definition should internalize");
    let true_term = term(&definition, r#"\dv{SortBool{}}("true")"#);
    let false_term = term(&definition, r#"\dv{SortBool{}}("false")"#);
    let cases = [
        ("SortExpression", None),
        ("SortValue", Some(&true_term)),
        ("SortResult", Some(&true_term)),
        ("SortOther", Some(&false_term)),
    ];

    for (source, expected) in cases {
        let input = term(
            &definition,
            &format!(
                "isResult{{}}(kseq{{}}(inj{{{source}{{}}, SortKItem{{}}}}(INPUT:{source}{{}}), dotk{{}}()))"
            ),
        );
        let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
        assert_eq!(result.term, expected.unwrap_or(&input).clone(), "{source}");
    }
}

#[test]
fn normalizes_boolean_k_disequality_conditions_to_native_predicates() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortElement{} []
                sort SortKItem{} []
                sort SortK{} []
                symbol dotk{}() : SortK{} [constructor{}()]
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{}
                    [constructor{}(), injective{}()]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and")]
                hooked-symbol notEqual{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.ne")]
                symbol g{}(SortElement{}) : SortElement{} [function{}(), total{}()]
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortElement{}, SortKItem{}}(From:SortElement{})
                    )
                ) [subsort{SortElement{}, SortKItem{}}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let x = term(&definition, "X:SortElement{}");
    let y = term(&definition, "Y:SortElement{}");
    let gx = term(&definition, "g{}(X:SortElement{})");
    let gy = term(&definition, "g{}(Y:SortElement{})");
    let condition = term(
        &definition,
        r#"andBool{}(
                notEqual{}(
                    kseq{}(inj{SortElement{}, SortKItem{}}(X:SortElement{}), dotk{}()),
                    kseq{}(inj{SortElement{}, SortKItem{}}(Y:SortElement{}), dotk{}())
                ),
                notEqual{}(
                    kseq{}(inj{SortElement{}, SortKItem{}}(g{}(X:SortElement{})), dotk{}()),
                    kseq{}(inj{SortElement{}, SortKItem{}}(g{}(Y:SortElement{})), dotk{}())
                )
            )"#,
    );
    let predicate = Predicate::Equals(
        condition,
        Term::raw_domain_value(Sort::simple("SortBool"), "true"),
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(
        result,
        Predicate::And(
            vec![
                Predicate::Not(Arc::new(Predicate::Equals(x.clone(), y.clone()))),
                Predicate::Not(Arc::new(Predicate::Equals(gx, gy))),
            ]
            .into()
        )
    );
}

#[test]
fn aligns_singleton_k_equality_operands_at_their_declared_supersort() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortSubElement{} []
                sort SortElement{} []
                sort SortKItem{} []
                sort SortK{} []
                symbol sub{}() : SortSubElement{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{}
                    [constructor{}(), injective{}()]
                hooked-symbol notEqual{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.ne")]
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(
                    Value:SortElement{},
                    \equals{SortElement{}, R}(
                        Value:SortElement{},
                        inj{SortSubElement{}, SortElement{}}(From:SortSubElement{})
                    )
                ) [subsort{SortSubElement{}, SortElement{}}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortElement{}, SortKItem{}}(From:SortElement{})
                    )
                ) [subsort{SortElement{}, SortKItem{}}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let element = term(&definition, "X:SortElement{}");
    let sub_element = term(&definition, "sub{}()");
    let condition = term(
        &definition,
        r#"notEqual{}(
                kseq{}(inj{SortElement{}, SortKItem{}}(X:SortElement{}), dotk{}()),
                kseq{}(inj{SortSubElement{}, SortKItem{}}(sub{}()), dotk{}())
            )"#,
    );

    let stated = Predicate::Equals(
        condition,
        Term::raw_domain_value(Sort::simple("SortBool"), "true"),
    );
    let simplified = || {
        simplify_predicate_with_solver(
            &definition,
            &stated,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };

    // `=/=K` is pointwise (kk:t32-keq-ite), so `=/=K` stated `true` is the disequation of its
    // operands only where both denote one element; `sub{}()` does so only under
    // kk:t400-ctor-functional's `one-value` (a8 2026-12-02 KEQUAL). Outside a scope nothing is
    // read and the comparison stays as written.
    assert_eq!(simplified(), stated, "outside a scope");
    // A default scope takes the reading, records it, and the operands align at `SortElement`.
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    assert_eq!(
        simplified(),
        Predicate::Not(Arc::new(Predicate::Equals(
            element,
            Term::injection(
                Sort::simple("SortSubElement"),
                Sort::simple("SortElement"),
                sub_element,
            ),
        )))
    );
    assert_eq!(scope.readings(), [crate::support::ONE_VALUE]);
}

/// The comparisons of [`a_bool_fact_of_a_value_comparison_states_the_equality_it_decides`]:
/// `==Int`, `==Bool`, `==String`, `==K` and their negations, `>=Int`, `notBool`, and `==Float`,
/// with `Element` items of `K`.
fn bool_fact_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
                sort SortElement{} []
                sort SortKItem{} []
                sort SortK{} []
                symbol dotk{}() : SortK{} [constructor{}()]
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), injective{}()]
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortElement{}, SortKItem{}}(From:SortElement{})
                    )
                ) [subsort{SortElement{}, SortKItem{}}()]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq")]
                hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne")]
                hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge")]
                hooked-symbol eqBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.eq")]
                hooked-symbol neBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.ne")]
                hooked-symbol eqString{}(SortString{}, SortString{}) : SortBool{}
                    [function{}(), total{}(), hook{}("STRING.eq")]
                hooked-symbol neString{}(SortString{}, SortString{}) : SortBool{}
                    [function{}(), total{}(), hook{}("STRING.ne")]
                hooked-symbol eqK{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.eq")]
                hooked-symbol neK{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.ne")]
                hooked-symbol eqFloat{}(SortFloat{}, SortFloat{}) : SortBool{}
                    [function{}(), hook{}("FLOAT.eq")]
            endmodule []"#,
    )
    .expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// `subject` simplified without a solver, knowing `known`.
fn simplified_knowing(
    definition: &BackendDefinition,
    subject: &Predicate,
    known: &[Predicate],
) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        subject,
        known,
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap_or_else(|error| panic!("{subject:?} knowing {known:?}: {error:?}"))
}

fn not(predicate: Predicate) -> Predicate {
    Predicate::Not(Arc::new(predicate))
}

/// A known Boolean fact of a comparison whose hook is total and whose value is its operands'
/// value equality (`==Int`, `==Bool`, `==String`, `==K` of one-item sequences) or disequality
/// (their negations) states that (dis)equality, and the predicate simplifier reads it without a
/// solver: `a =/= b`, `(a == b) = false` (the literal on either side) and `notBool(a == b)` each
/// make `\not(a = b)` `\top`, and `a == b` and `(a =/= b) = false` make `a = b` `\top`, each
/// with its operands written in either order, as `\equals` is symmetric. With no fact, both
/// stay as they are.
#[test]
fn a_bool_fact_of_a_value_comparison_states_the_equality_it_decides() {
    let definition = bool_fact_definition();
    // The comparisons and the operands they compare; `==K` compares one-item sequences.
    let cases = [
        ("eqInt", "neInt", "X:SortInt{}", "Y:SortInt{}", false),
        ("eqBool", "neBool", "B:SortBool{}", "C:SortBool{}", false),
        (
            "eqString",
            "neString",
            "S:SortString{}",
            "T:SortString{}",
            false,
        ),
        ("eqK", "neK", "X:SortElement{}", "Y:SortElement{}", true),
    ];
    let falsity = Term::bool(false);
    for (equal, unequal, left, right, in_sequences) in cases {
        let operand = |value: &str| {
            if in_sequences {
                format!("kseq{{}}(inj{{SortElement{{}}, SortKItem{{}}}}({value}), dotk{{}}())")
            } else {
                value.to_owned()
            }
        };
        let fact = |source: &str| term(&definition, source);
        let equality = Predicate::Equals(term(&definition, left), term(&definition, right));
        assert_eq!(
            simplified_knowing(&definition, &equality, &[]),
            equality,
            "{equal}"
        );
        assert_eq!(
            simplified_knowing(&definition, &not(equality.clone()), &[]),
            not(equality.clone()),
            "{equal}"
        );
        // The fact's operands in the order of the subject's, then in the converse order.
        for (first, second) in [(left, right), (right, left)] {
            let comparison =
                |hook: &str| format!("{hook}{{}}({}, {})", operand(first), operand(second));
            for known in [
                Predicate::Term(fact(&comparison(unequal))),
                Predicate::Equals(fact(&comparison(equal)), falsity.clone()),
                Predicate::Equals(falsity.clone(), fact(&comparison(equal))),
                Predicate::Term(fact(&format!("notBool{{}}({})", comparison(equal)))),
            ] {
                assert_eq!(
                    simplified_knowing(
                        &definition,
                        &not(equality.clone()),
                        std::slice::from_ref(&known)
                    ),
                    Predicate::True,
                    "{equal}: knowing {known:?}"
                );
            }
            for known in [
                Predicate::Term(fact(&comparison(equal))),
                Predicate::Equals(fact(&comparison(unequal)), falsity.clone()),
            ] {
                assert_eq!(
                    simplified_knowing(&definition, &equality, std::slice::from_ref(&known)),
                    Predicate::True,
                    "{equal}: knowing {known:?}"
                );
            }
        }
    }
    // An equality a fact states of a Boolean comparison and a literal is a fact in turn:
    // `(X ==Int Y) ==Bool false` states `(X ==Int Y) = false`, which states `\not(X = Y)`. A
    // known conjunction states what its conjuncts do.
    let distinct = not(Predicate::Equals(
        term(&definition, "X:SortInt{}"),
        term(&definition, "Y:SortInt{}"),
    ));
    for known in [
        Predicate::Term(term(
            &definition,
            r#"eqBool{}(eqInt{}(X:SortInt{}, Y:SortInt{}), \dv{SortBool{}}("false"))"#,
        )),
        Predicate::And(
            vec![
                Predicate::Term(term(
                    &definition,
                    r#"geInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#,
                )),
                Predicate::Term(term(&definition, "neInt{}(X:SortInt{}, Y:SortInt{})")),
            ]
            .into(),
        ),
    ] {
        assert_eq!(
            simplified_knowing(&definition, &distinct, std::slice::from_ref(&known)),
            Predicate::True,
            "knowing {known:?}"
        );
    }
}

/// The facts a known Boolean comparison states are read at each of the simplifier's entries,
/// not only by a single predicate's simplification: a conjunction holding `\not(X = Y)` loses
/// it knowing `X =/=Int Y`, and the term `X` simplifies to `3` knowing `X ==Int 3`, which states
/// `X = 3`.
#[test]
fn a_bool_fact_of_a_value_comparison_is_read_by_every_simplifier_entry() {
    let definition = bool_fact_definition();
    let x = term(&definition, "X:SortInt{}");
    let distinct = not(Predicate::Equals(
        x.clone(),
        term(&definition, "Y:SortInt{}"),
    ));
    let positive = Predicate::Term(term(
        &definition,
        r#"geInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#,
    ));
    let conjunction = [distinct, positive.clone()];
    let simplified = |known: &[Predicate]| {
        simplify_predicates_with_solver(
            &definition,
            &conjunction,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    let fact = Predicate::Term(term(&definition, "neInt{}(X:SortInt{}, Y:SortInt{})"));
    assert_eq!(simplified(&[]), conjunction);
    assert_eq!(simplified(&[fact]), [positive]);

    let term_knowing = |known: &[Predicate]| {
        simplify_with_solver(
            &definition,
            &x,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
        .term
    };
    let fact = Predicate::Term(term(
        &definition,
        r#"eqInt{}(X:SortInt{}, \dv{SortInt{}}("3"))"#,
    ));
    assert_eq!(term_knowing(&[]), x);
    assert_eq!(
        term_knowing(&[fact]),
        term(&definition, r#"\dv{SortInt{}}("3")"#)
    );
}

/// The goal side reads a `==K` comparison only of two one-item sequences whose items are
/// injections, as the injected terms: `(X:Element ~> .K ==K Y:Element ~> .K) = true` becomes
/// `X = Y`, and a known `X:Element ~> .K =/=K Z:Element ~> .K` makes `\not(X = Z)` `\top`.
///
/// The controls, each beside its rewritten counterpart above as the cause: a comparison whose
/// item is of sort `KItem` itself, `(X:KItem ~> .K ==K Y:Element ~> .K) = true`, and one of two
/// operands of `K` that are no one-item sequences, `(A:K ==K B:K) = true`, stay exactly as they
/// are, and a known `X:KItem ~> .K =/=K Z:KItem ~> .K` leaves `\not(X = Z)` as it is. Each of
/// these comparisons states its operands' (dis)equality too, and substitution extraction reads
/// them (`crate::substitution`); the goal side does not, so that the predicates it hands the
/// solver change only where they did.
#[test]
fn a_k_comparison_is_read_on_the_goal_side_only_of_injected_one_item_sequences() {
    let definition = bool_fact_definition();
    let item = |name: &str, sort: &str| {
        if sort == "SortKItem" {
            format!("kseq{{}}({name}:SortKItem{{}}, dotk{{}}())")
        } else {
            format!("kseq{{}}(inj{{{sort}{{}}, SortKItem{{}}}}({name}:{sort}{{}}), dotk{{}}())")
        }
    };
    let comparison = |hook: &str, left: &str, right: &str| {
        term(&definition, &format!("{hook}{{}}({left}, {right})"))
    };
    let variable = |name: &str, sort: &str| term(&definition, &format!("{name}:{sort}{{}}"));

    let injected = Predicate::Equals(
        comparison("eqK", &item("X", "SortElement"), &item("Y", "SortElement")),
        Term::bool(true),
    );
    assert_eq!(
        simplified_knowing(&definition, &injected, &[]),
        Predicate::Equals(variable("X", "SortElement"), variable("Y", "SortElement"))
    );
    let bare = Predicate::Equals(
        comparison("eqK", &item("X", "SortKItem"), &item("Y", "SortElement")),
        Term::bool(true),
    );
    assert_eq!(simplified_knowing(&definition, &bare, &[]), bare);
    let whole = Predicate::Equals(
        comparison("eqK", "A:SortK{}", "B:SortK{}"),
        Term::bool(true),
    );
    assert_eq!(simplified_knowing(&definition, &whole, &[]), whole);

    for (sort, discharged) in [("SortElement", true), ("SortKItem", false)] {
        let fact = Predicate::Term(comparison("neK", &item("X", sort), &item("Z", sort)));
        let subject = not(Predicate::Equals(variable("X", sort), variable("Z", sort)));
        let expected = if discharged {
            Predicate::True
        } else {
            subject.clone()
        };
        assert_eq!(
            simplified_knowing(&definition, &subject, std::slice::from_ref(&fact)),
            expected,
            "{subject:?} knowing {fact:?}"
        );
    }
}

/// A Boolean fact of a comparison whose values are no (dis)equality of its operands states none.
///
/// `==Float` is the IEEE 754 comparison, and partial: `-0.0 ==Float 0.0` is `true` though the
/// two are different `Float` elements (`\equals` of them is `\bottom` under float-zero-literal-sign's
/// `written-sign`, and undecided where no reading is taken), so `(F ==Float G) = true`
/// does not state `F = G`, and `NaN ==Float NaN` is `false` though `\equals(NaN, NaN)` holds, so
/// `(F ==Float G) = false` does not state `\not(F = G)`: knowing either, `F = G` and
/// `\not(F = G)` stay exactly as they are with no fact. `X >=Int Y` is no equality comparison:
/// knowing it, `\not(X = Y)` stays as it is.
#[test]
fn a_bool_fact_of_a_comparison_that_is_not_value_equality_states_nothing() {
    let definition = bool_fact_definition();
    let minus_zero = r#"\dv{SortFloat{}}("-0.0")"#;
    let zero = r#"\dv{SortFloat{}}("0.0")"#;
    let compared = simplify_with_solver(
        &definition,
        &term(&definition, &format!("eqFloat{{}}({minus_zero}, {zero})")),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(compared.term, Term::bool(true), "-0.0 ==Float 0.0");
    // Which zero each token names is the open point float-zero-literal-sign: the two tokens are
    // different elements under its decided reading `written-sign`, which a default-mode scope, as
    // a run's, takes and records; work outside every scope holds in every reading, takes none,
    // and leaves the equation undecided.
    let zeros = Predicate::Equals(term(&definition, minus_zero), term(&definition, zero));
    assert_eq!(
        simplified_knowing(&definition, &zeros, &[]),
        zeros,
        "-0.0 = 0.0 outside a run"
    );
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    assert_eq!(
        simplified_knowing(&definition, &zeros, &[]),
        Predicate::False,
        "-0.0 and 0.0 are different Float elements under written-sign"
    );
    assert_eq!(
        scope.readings(),
        [k_rust_backend::open_point::ParameterReading {
            parameter: "float-zero-literal-sign",
            reading: "written-sign",
        }]
    );
    drop(scope);

    let equality = Predicate::Equals(
        term(&definition, "F:SortFloat{}"),
        term(&definition, "G:SortFloat{}"),
    );
    let comparison = term(&definition, "eqFloat{}(F:SortFloat{}, G:SortFloat{})");
    for fact in [
        Predicate::Term(comparison.clone()),
        Predicate::Equals(comparison, Term::bool(false)),
    ] {
        for subject in [equality.clone(), not(equality.clone())] {
            assert_eq!(
                simplified_knowing(&definition, &subject, std::slice::from_ref(&fact)),
                subject,
                "{subject:?} knowing {fact:?}"
            );
        }
    }

    let distinct = not(Predicate::Equals(
        term(&definition, "X:SortInt{}"),
        term(&definition, "Y:SortInt{}"),
    ));
    let unrelated = Predicate::Term(term(&definition, "geInt{}(X:SortInt{}, Y:SortInt{})"));
    assert_eq!(
        simplified_knowing(&definition, &distinct, &[unrelated]),
        distinct
    );
}

#[test]
fn normalizes_nested_boolean_term_negation_to_an_equality() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not")]
                hooked-symbol equalsInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let variable = term(&definition, "X:SortInt{}");
    let zero = term(&definition, r#"\dv{SortInt{}}("0")"#);
    let condition = term(
        &definition,
        r#"notBool{}(notBool{}(equalsInt{}(X:SortInt{}, \dv{SortInt{}}("0"))))"#,
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &Predicate::Term(condition),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, Predicate::Equals(variable, zero));
}

#[test]
fn boolean_equalities_with_literals_normalize_to_term_predicates() {
    let definition = definition("");
    let condition = term(&definition, "B:SortBool{}");
    let true_value = Term::raw_domain_value(Sort::simple("SortBool"), "true");
    let false_value = Term::raw_domain_value(Sort::simple("SortBool"), "false");

    for (predicate, expected) in [
        (
            Predicate::Equals(condition.clone(), false_value.clone()),
            Predicate::Not(Arc::new(Predicate::Term(condition.clone()))),
        ),
        (
            Predicate::Equals(false_value, condition.clone()),
            Predicate::Not(Arc::new(Predicate::Term(condition.clone()))),
        ),
        (
            Predicate::Equals(condition.clone(), true_value.clone()),
            Predicate::Term(condition.clone()),
        ),
        (
            Predicate::Equals(true_value, condition.clone()),
            Predicate::Term(condition.clone()),
        ),
    ] {
        let result = simplify_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("Boolean literal equality should simplify");

        assert_eq!(result, expected, "input: {predicate:#?}");
    }
}

/// A definition with two partial Boolean functions `p` and `q` (no equation, so neither is
/// shown defined anywhere) and the hooked connectives over them.
fn partial_boolean_definition() -> BackendDefinition {
    definition(
        r#"
            hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.or")]
            hooked-symbol notBool{}(SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.not")]
            symbol p{}(SortS{}) : SortBool{} [function{}()]
            symbol q{}(SortS{}) : SortBool{} [function{}()]
        "#,
    )
}

/// The members of `predicate` read as a conjunction.
fn conjuncts(predicate: &Predicate) -> Vec<Predicate> {
    match predicate {
        Predicate::And(members) => members.iter().cloned().collect(),
        other => vec![other.clone()],
    }
}

fn simplified_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known: &[Predicate],
) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        predicate,
        known,
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("predicate should simplify")
}

/// `t = false` holds only where `t` is defined: the application of a symbol to an undefined
/// argument is undefined, and `\equals(\bottom, false)` is false. `\not(t)` alone also holds
/// where `t` is undefined, so the normal form states `\ceil(t)` beside it, for either side of
/// the equation and for `notBool t = true`. With `\ceil(t)` known the result is exactly
/// `\not(t)`, and simplifying the normal form again changes nothing.
#[test]
fn a_false_equation_of_a_partial_boolean_keeps_its_definedness() {
    let definition = partial_boolean_definition();
    let p = term(&definition, r#"p{}(X:SortS{})"#);
    let false_value = Term::raw_domain_value(Sort::simple("SortBool"), "false");
    let true_value = Term::raw_domain_value(Sort::simple("SortBool"), "true");
    let negation = Predicate::Not(Arc::new(Predicate::Term(p.clone())));
    let ceil = Predicate::Ceil(p.clone());
    let negated_application = term(&definition, r#"notBool{}(p{}(X:SortS{}))"#);

    for predicate in [
        Predicate::Equals(p.clone(), false_value.clone()),
        Predicate::Equals(false_value.clone(), p.clone()),
        Predicate::Equals(negated_application.clone(), true_value),
        Predicate::Term(negated_application),
    ] {
        let result = simplified_predicate(&definition, &predicate, &[]);
        let members = conjuncts(&result);
        assert!(
            members.len() == 2 && members.contains(&ceil) && members.contains(&negation),
            "{predicate:?} simplified to {result:?}"
        );
        assert_eq!(
            simplified_predicate(&definition, &result, &[]),
            result,
            "the normal form of {predicate:?} is a fixed point"
        );
        assert_eq!(
            simplified_predicate(&definition, &predicate, std::slice::from_ref(&ceil)),
            negation,
            "{predicate:?} under its known definedness"
        );
    }
}

/// `(a andBool b) = false` and `(a orBool b) = true` are decided by one operand, but the
/// connective is strict, so both hold only where both operands are defined: the disjunction of
/// the operands' equations alone also holds at `a = false` with `b` undefined. The normal form
/// conjoins both operands' `\ceil` to that disjunction; with both known, only the disjunction is
/// left. The connectives decided by both operands (`andBool = true`, `orBool = false`) need no
/// obligation beside the operands' own equations, which state it.
#[test]
fn a_connective_decided_by_one_partial_operand_keeps_both_operands_definedness() {
    let definition = partial_boolean_definition();
    let p = term(&definition, r#"p{}(X:SortS{})"#);
    let q = term(&definition, r#"q{}(X:SortS{})"#);
    let ceils = [Predicate::Ceil(p.clone()), Predicate::Ceil(q.clone())];
    let value = |value: &str| Term::raw_domain_value(Sort::simple("SortBool"), value);
    let atom = |term: &Term| Predicate::Term(term.clone());
    let not_atom = |term: &Term| Predicate::Not(Arc::new(Predicate::Term(term.clone())));

    for (connective, decided, disjuncts) in [
        ("andBool", "false", vec![not_atom(&p), not_atom(&q)]),
        ("orBool", "true", vec![atom(&p), atom(&q)]),
    ] {
        let application = term(
            &definition,
            &format!("{connective}{{}}(p{{}}(X:SortS{{}}), q{{}}(X:SortS{{}}))"),
        );
        let predicate = Predicate::Equals(application, value(decided));
        let result = simplified_predicate(&definition, &predicate, &[]);
        let members = conjuncts(&result);
        assert!(
            ceils.iter().all(|ceil| members.contains(ceil))
                && members
                    .iter()
                    .any(|member| matches!(member, Predicate::Or(_))),
            "{predicate:?} simplified to {result:?}"
        );
        assert_eq!(
            simplified_predicate(&definition, &result, &[]),
            result,
            "the normal form of {predicate:?} is a fixed point"
        );
        assert_eq!(
            simplified_predicate(&definition, &predicate, &ceils),
            Predicate::Or(disjuncts.into()),
            "{predicate:?} under both operands' known definedness"
        );
    }

    for (connective, decided, expected) in [
        ("andBool", "true", vec![atom(&p), atom(&q)]),
        (
            "orBool",
            "false",
            vec![
                ceils[0].clone(),
                not_atom(&p),
                ceils[1].clone(),
                not_atom(&q),
            ],
        ),
    ] {
        let application = term(
            &definition,
            &format!("{connective}{{}}(p{{}}(X:SortS{{}}), q{{}}(X:SortS{{}}))"),
        );
        let predicate = Predicate::Equals(application, value(decided));
        let result = simplified_predicate(&definition, &predicate, &[]);
        let members = conjuncts(&result);
        assert!(
            members.len() == expected.len()
                && expected.iter().all(|member| members.contains(member)),
            "{predicate:?} simplified to {result:?}"
        );
    }
}

#[test]
fn normalizes_symbolic_integer_equality_and_keeps_operand_definedness() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol eq{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq")]
                hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.pow")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let variable = term(&definition, "X:SortInt{}");
    let power = term(&definition, r#"pow{}(X:SortInt{}, \dv{SortInt{}}("256"))"#);
    let predicate = Predicate::Equals(
        Term::raw_domain_value(Sort::simple("SortBool"), "true"),
        term(
            &definition,
            r#"eq{}(X:SortInt{}, pow{}(X:SortInt{}, \dv{SortInt{}}("256")))"#,
        ),
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(
        result,
        Predicate::And(
            vec![
                Predicate::Ceil(power.clone()),
                Predicate::Equals(variable, power),
            ]
            .into()
        )
    );
}

#[test]
fn preserves_symbolic_equalities_between_matching_injective_symbols() {
    let definition = definition(
        r#"
            symbol pair{}(SortS{}, SortS{}) : SortS{}
                [function{}(), total{}(), injective{}(), no-evaluators{}()]
            "#,
    );
    let one = term(&definition, r#"\dv{SortS{}}("1")"#);
    let left = term(&definition, r#"pair{}(X:SortS{}, \dv{SortS{}}("1"))"#);
    let right = term(&definition, r#"pair{}(Y:SortS{}, \dv{SortS{}}("1"))"#);
    let predicate = Predicate::Equals(left, right);

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, predicate);
    assert_eq!(
        simplify_predicate_with_solver(
            &definition,
            &Predicate::Equals(one.clone(), one),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap(),
        Predicate::True,
    );
}

fn injection_equality_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortExp{} []
                sort SortKItem{} []
                sort SortA{} []
                sort SortB{} []
                sort SortC{} []
                sort SortD{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(E:SortExp{}, \equals{SortExp{}, R}(
                    E:SortExp{}, inj{SortInt{}, SortExp{}}(I:SortInt{})
                )) [subsort{SortInt{}, SortExp{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortExp{}, SortKItem{}}(E:SortExp{})
                )) [subsort{SortExp{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortBool{}, SortKItem{}}(B:SortBool{})
                )) [subsort{SortBool{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortA{}, SortKItem{}}(A:SortA{})
                )) [subsort{SortA{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortB{}, SortKItem{}}(B:SortB{})
                )) [subsort{SortB{}, SortKItem{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortC{}, SortKItem{}}(C:SortC{})
                )) [subsort{SortC{}, SortKItem{}}()]
                axiom{R} \exists{R}(A:SortA{}, \equals{SortA{}, R}(
                    A:SortA{}, inj{SortD{}, SortA{}}(D:SortD{})
                )) [subsort{SortD{}, SortA{}}()]
                axiom{R} \exists{R}(C:SortC{}, \equals{SortC{}, R}(
                    C:SortC{}, inj{SortD{}, SortC{}}(D:SortD{})
                )) [subsort{SortD{}, SortC{}}()]
            endmodule []"#,
    )
    .expect("injection equality definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("injection equality definition should internalize")
}

fn simplify_injection_equality(
    definition: &BackendDefinition,
    left: &str,
    right: &str,
) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        &Predicate::Equals(term(definition, left), term(definition, right)),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("injection equality should simplify")
}

#[test]
fn injection_equality_with_equal_sorts_reduces_to_the_children() {
    let definition = injection_equality_definition();

    assert_eq!(
        simplify_injection_equality(
            &definition,
            "inj{SortInt{}, SortKItem{}}(I:SortInt{})",
            r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("5"))"#,
        ),
        Predicate::Equals(
            term(&definition, "I:SortInt{}"),
            term(&definition, r#"\dv{SortInt{}}("5")"#),
        )
    );
}

#[test]
fn injection_equality_with_a_subsort_relation_reinjects_the_smaller_side() {
    let definition = injection_equality_definition();

    assert_eq!(
        simplify_injection_equality(
            &definition,
            "inj{SortInt{}, SortKItem{}}(I:SortInt{})",
            "inj{SortExp{}, SortKItem{}}(E:SortExp{})",
        ),
        Predicate::Equals(
            term(&definition, "inj{SortInt{}, SortExp{}}(I:SortInt{})"),
            term(&definition, "E:SortExp{}"),
        )
    );
}

#[test]
fn externalized_injection_equalities_verify_after_sort_narrowing() {
    let definition = injection_equality_definition();
    for (left, right) in [
        (
            "inj{SortInt{}, SortKItem{}}(I:SortInt{})",
            "inj{SortExp{}, SortKItem{}}(E:SortExp{})",
        ),
        (
            "inj{SortA{}, SortKItem{}}(A:SortA{})",
            "inj{SortC{}, SortKItem{}}(C:SortC{})",
        ),
    ] {
        for (left, right) in [(left, right), (right, left)] {
            let result = simplify_injection_equality(&definition, left, right);
            let Predicate::Equals(lhs, rhs) = &result else {
                panic!("symbolic equality must remain a constraint: {result:?}");
            };
            assert_eq!(lhs.sort(), rhs.sort());
            let external =
                k_rust_backend::externalize::predicate_pattern(&result, &Sort::simple("SortKItem"));
            let (roundtrip, _) = definition
                .verify_standalone_pattern(&external, &[])
                .unwrap()
                .internalize_predicate()
                .unwrap();
            assert_eq!(roundtrip, result);
        }
    }

    // The verifier must reject a missing injection, so this audit cannot silently
    // accept a producer that chooses the left operand's sort for unequal operands.
    let malformed = Predicate::Equals(
        term(&definition, "I:SortInt{}"),
        term(&definition, "E:SortExp{}"),
    );
    let external =
        k_rust_backend::externalize::predicate_pattern(&malformed, &Sort::simple("SortKItem"));
    assert!(
        definition
            .verify_standalone_pattern(&external, &[])
            .is_err()
    );
}

#[test]
fn injection_equality_with_a_constructor_head_is_bottom() {
    let definition = injection_equality_definition();

    assert_eq!(
        simplify_injection_equality(
            &definition,
            "inj{SortInt{}, SortKItem{}}(I:SortInt{})",
            r#"inj{SortBool{}, SortKItem{}}(\dv{SortBool{}}("true"))"#,
        ),
        Predicate::False,
    );
}

#[test]
fn injection_equality_uses_common_subsorts_to_distinguish_unknown_from_disjoint() {
    let definition = injection_equality_definition();
    let disjoint = simplify_injection_equality(
        &definition,
        "inj{SortA{}, SortKItem{}}(A:SortA{})",
        "inj{SortB{}, SortKItem{}}(B:SortB{})",
    );
    let common = simplify_injection_equality(
        &definition,
        "inj{SortA{}, SortKItem{}}(A:SortA{})",
        "inj{SortC{}, SortKItem{}}(C:SortC{})",
    );

    assert_eq!(disjoint, Predicate::False);
    assert_eq!(
        common,
        Predicate::Equals(
            term(&definition, "inj{SortA{}, SortKItem{}}(A:SortA{})"),
            term(&definition, "inj{SortC{}, SortKItem{}}(C:SortC{})"),
        )
    );
}

#[test]
fn decomposes_a_symbolic_equality_between_singleton_k_sequences() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortState{} []
                sort SortKItem{} []
                sort SortK{} []
                symbol peng{}() : SortState{} [constructor{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{}
                    [constructor{}(), injective{}()]
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortState{}, SortKItem{}}(From:SortState{})
                    )
                ) [subsort{SortState{}, SortKItem{}}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let syntax = parse_pattern(
        r#"\not{SortK{}}(
                \equals{SortK{}, SortK{}}(
                    kseq{}(inj{SortState{}, SortKItem{}}(STATE:SortState{}), dotk{}()),
                    kseq{}(inj{SortState{}, SortKItem{}}(peng{}()), dotk{}())
                )
            )"#,
    )
    .expect("predicate should parse");
    let (predicate, _) = definition
        .admit_unverified(&syntax, &[])
        .internalize_predicate()
        .expect("predicate should internalize");

    let result = simplify_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(
        result,
        Predicate::Not(Arc::new(Predicate::Equals(
            term(&definition, "STATE:SortState{}"),
            term(&definition, "peng{}()"),
        ))),
    );
}

#[test]
fn returns_user_logs_as_effects_and_dotk_at_the_unit_sort() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortK{} []
                sort SortUnit{} []
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortUnit{}
                    [function{}(), total{}(), hook{}("IO.logString")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let input = term(&definition, r#"log{}(\dv{SortString{}}("hello from K"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert!(matches!(
        result.term.kind(),
        TermKind::Application { symbol, arguments, .. }
            if symbol.name.as_ref() == "dotk"
                && symbol.result_sort == Sort::simple("SortUnit")
                && arguments.is_empty()
    ));
    assert_eq!(
        result.effects,
        [BuiltinEffect::UserLog("hello from K".into())]
    );
    assert_eq!(result.applied_rules, ["builtin:IO.logString"]);
}

#[test]
fn represents_undefined_partial_builtins_as_bottom_constraints() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-symbol tdiv{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv")]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let input = term(
        &definition,
        r#"tdiv{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("0"))"#,
    );

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, input);
    assert_eq!(result.constraints(), [Predicate::False]);
    assert_eq!(result.applied_rules, ["builtin:INT.tdiv"]);
}

#[cfg(feature = "z3")]
#[test]
fn z3_disambiguates_symbolic_equation_requires() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), smt-hook{}("<")]
                symbol f{}(SortInt{}) : SortInt{} [function{}()]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(
                        lt{}(X:SortInt{}, \dv{SortInt{}}("10")),
                        \dv{SortBool{}}("true")
                    ),
                    \equals{SortInt{}, R}(
                        f{}(X:SortInt{}),
                        \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}())
                    )
                ) [label{}("conditional-f"), simplification{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
    let input = term(&definition, "f{}(Y:SortInt{})");
    let variable = Term::variable(k_rust_backend::term::Variable::new(
        "Y",
        k_rust_backend::term::Sort::simple("SortInt"),
    ));
    let run = |value: &str| {
        simplify_with_solver(
            &definition,
            &input,
            &[Predicate::Equals(
                variable.clone(),
                Term::raw_domain_value(k_rust_backend::term::Sort::simple("SortInt"), value),
            )],
            SimplificationOptions::default(),
            &solver,
        )
        .unwrap()
    };

    assert_eq!(
        run("5").term,
        Term::raw_domain_value(k_rust_backend::term::Sort::simple("SortInt"), "5")
    );
    assert_eq!(
        run("15").term,
        term(&definition, r#"f{}(\dv{SortInt{}}("15"))"#)
    );
}

#[test]
fn simplification_equations_continue_past_unknown_conditions() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("conditional"), \top{SortS{}}())
                )
            ) [label{}("conditional"), simplification{}("10")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("fallback"), \top{SortS{}}())
                )
            ) [label{}("fallback"), simplification{}("50")]
            "#,
    );
    let input = term(&definition, "f{}(Y:SortS{})");

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortS{}}("fallback")"#)
    );
    assert_eq!(result.applied_rules, ["fallback"]);
}

#[test]
fn preserves_functions_with_complementary_unknown_equation_conditions() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("yes"), \top{SortS{}}())
                )
            ) [label{}("yes"), simplification{}()]
            axiom{R} \implies{R}(
                \not{R}(\equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero"))),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("no"), \top{SortS{}}())
                )
            ) [label{}("no"), simplification{}()]
            "#,
    );
    let input = term(&definition, "f{}(Y:SortS{})");

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn recursive_side_condition_simplification_preserves_the_application() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol loop{}(SortBool{}) : SortBool{} [function{}()]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(
                        loop{}(X:SortBool{}),
                        \dv{SortBool{}}("true")
                    ),
                    \equals{SortBool{}, R}(
                        loop{}(X:SortBool{}),
                        \and{SortBool{}}(
                            \dv{SortBool{}}("true"),
                            \top{SortBool{}}()
                        )
                    )
                ) [label{}("recursive-condition"), simplification{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let input = term(&definition, r#"loop{}(\dv{SortBool{}}("true"))"#);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
}

#[test]
fn detects_non_terminating_equation_sets_at_the_bound() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(f{}(f{}(X:SortS{})), \top{SortS{}}())
                )
            ) [label{}("expand"), simplification{}()]
            "#,
    );
    let input = term(&definition, r#"f{}(\dv{SortS{}}("value"))"#);

    assert!(matches!(
        simplify(
            &definition,
            &input,
            SimplificationOptions {
                max_iterations: 3,
                ..SimplificationOptions::default()
            },
        ),
        Err(SimplificationError::IterationLimit { limit: 3, .. })
    ));
}

fn long_fixed_point_chain() -> (BackendDefinition, Term, Term) {
    let mut theory = String::new();
    for index in 0..=128 {
        theory.push_str(&format!(
            "symbol chain{index}{{}}() : SortS{{}} [function{{}}()]\n"
        ));
    }
    for index in 0..128 {
        let next = index + 1;
        theory.push_str(&format!(
            r#"
                axiom{{R}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortS{{}}, R}}(
                        chain{index}{{}}(),
                        \and{{SortS{{}}}}(chain{next}{{}}(), \top{{SortS{{}}}}())
                    )
                ) [label{{}}("chain-{index}"), simplification{{}}()]
                "#
        ));
    }
    theory.push_str(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    chain128{}(),
                    \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
                )
            ) [label{}("chain-done"), simplification{}()]
            "#,
    );
    let definition = definition(&theory);
    let input = term(&definition, "chain0{}()");
    let expected = term(&definition, r#"\dv{SortS{}}("done")"#);

    (definition, input, expected)
}

#[test]
fn keep_partial_returns_the_reached_term_with_the_exhaustion_flag() {
    let (definition, input, _) = long_fixed_point_chain();
    let partial = match simplify(
        &definition,
        &input,
        SimplificationOptions {
            max_iterations: 3,
            budget: BudgetPolicy::Fail,
        },
    ) {
        Err(SimplificationError::IterationLimit { term, .. }) => term,
        result => {
            panic!("expected the fail policy to expose its partial term, found {result:?}")
        }
    };

    let result = simplify(
        &definition,
        &input,
        SimplificationOptions {
            max_iterations: 3,
            budget: BudgetPolicy::KeepPartial,
        },
    )
    .expect("the keep-partial policy should preserve the reached term");

    assert_eq!(result.term, partial);
    assert_eq!(
        result.exhausted,
        Some(BudgetExhaustion {
            limit: 3,
            subject: BudgetSubject::Term,
        })
    );
}

#[test]
fn keep_partial_keeps_unsimplified_constraints_at_the_predicate_bound() {
    // `SortS` carries a hook the backend does not know: the equations write its literals as values.
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                symbol p0{}(SortS{}) : SortS{} [function{}()]
                symbol p1{}(SortS{}) : SortS{} [function{}()]
                symbol p2{}(SortS{}) : SortS{} [function{}()]
                symbol p3{}(SortS{}) : SortS{} [function{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \equals{SortS{}, Q}(p0{}(X:SortS{}), X:SortS{}),
                        \and{Q}(\equals{SortS{}, Q}(p1{}(X:SortS{}), X:SortS{}), \top{Q}())
                    )
                ) [label{}("predicate-0"), simplification{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \equals{SortS{}, Q}(p1{}(X:SortS{}), X:SortS{}),
                        \and{Q}(\equals{SortS{}, Q}(p2{}(X:SortS{}), X:SortS{}), \top{Q}())
                    )
                ) [label{}("predicate-1"), simplification{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \equals{SortS{}, Q}(p2{}(X:SortS{}), X:SortS{}),
                        \and{Q}(\equals{SortS{}, Q}(p3{}(X:SortS{}), X:SortS{}), \top{Q}())
                    )
                ) [label{}("predicate-2"), simplification{}()]
            endmodule []"#,
    )
    .expect("predicate-chain definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("predicate-chain definition should internalize");
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let input = vec![Predicate::Equals(
        term(&definition, r#"p0{}(\dv{SortS{}}("value"))"#),
        value,
    )];

    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_predicates_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions {
                max_iterations: 1,
                budget: BudgetPolicy::KeepPartial,
            },
            &NoSolver,
        )
    });

    assert_eq!(result.unwrap(), input);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::SimplificationBudgetExhausted {
            limit: 1,
            subject: BudgetSubject::Predicates,
        }]
    );
}

#[test]
fn default_budget_halts_a_long_chain_with_a_typed_error() {
    let (definition, input, _) = long_fixed_point_chain();

    assert!(matches!(
        simplify(&definition, &input, SimplificationOptions::default()),
        Err(SimplificationError::IterationLimit {
            limit: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            ..
        })
    ));
}

#[test]
fn unbounded_simplification_completes_a_long_fixed_point_chain() {
    let (definition, input, expected) = long_fixed_point_chain();

    let result = simplify(&definition, &input, SimplificationOptions::unbounded())
        .expect("the unbounded pass should finish finite computations");

    assert_eq!(result.term, expected);
    assert_eq!(result.applied_rules.len(), 129);
}

#[test]
fn iteration_limit_is_local_to_each_fixed_point_chain() {
    // Distilled from the pinned backend's function-evaluation-demo/NatList.demo: that finite
    // computation performs well over 100 reductions across independent constructor branches.
    let definition = definition(IDENTITY);
    let mut inputs = vec![r#"f{}(\dv{SortS{}}("value"))"#.to_owned(); 128];
    let mut expected = vec![r#"\dv{SortS{}}("value")"#.to_owned(); 128];
    while inputs.len() > 1 {
        inputs = inputs
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| format!("budgetPair{{}}({}, {})", pair[0], pair[1]))
            .collect();
        expected = expected
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| format!("budgetPair{{}}({}, {})", pair[0], pair[1]))
            .collect();
    }
    let input = term(&definition, &inputs[0]);
    let expected = term(&definition, &expected[0]);

    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();

    assert_eq!(result.term, expected);
    assert_eq!(result.applied_rules.len(), 128);
}

#[test]
fn predicate_iteration_limit_is_local_to_each_branch() {
    let definition = definition(IDENTITY);
    let value = term(&definition, r#"\dv{SortS{}}("value")"#);
    let predicates = (0..128)
        .map(|_| {
            Predicate::Equals(
                term(&definition, r#"f{}(\dv{SortS{}}("value"))"#),
                value.clone(),
            )
        })
        .collect();

    let result = simplify_predicate_with_solver(
        &definition,
        &Predicate::Or(predicates),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    assert_eq!(result, Predicate::True);
}

#[cfg(feature = "z3")]
#[test]
fn standalone_predicate_simplification_uses_smt_for_the_residual() {
    use k_rust_backend::smt::Z3Solver;

    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortKItem{} []
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()),
                     concat{}(Lbl'Unds'List'Unds'{}())]
                hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
                hooked-symbol size{}(SortList{}) : SortInt{}
                    [function{}(), total{}(), hook{}("LIST.size")]
                hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                hooked-symbol gt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let predicate = Predicate::Term(term(
        &definition,
        r#"gt{}(add{}(size{}(L:SortList{}), \dv{SortInt{}}("2")), \dv{SortInt{}}("0"))"#,
    ));

    let result = simplify_and_decide_predicate_with_solver(
        &definition,
        &predicate,
        &[],
        SimplificationOptions::default(),
        &Z3Solver::new(&definition).unwrap(),
    )
    .unwrap();

    assert_eq!(result, Predicate::True);
}

/// `holder` is a constructor over lists, `size` is the list size hook, `gte` and `lt` are the
/// integer comparisons, and the definition carries the `smt-lemma` `size(L) >=Int 0`.
#[cfg(feature = "z3")]
fn list_size_lemma_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortKItem{} []
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()),
                     concat{}(Lbl'Unds'List'Unds'{}())]
                hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
                sort SortCell{} []
                symbol holder{}(SortList{}) : SortCell{}
                    [constructor{}(), functional{}(), injective{}()]
                hooked-symbol size{}(SortList{}) : SortInt{}
                    [function{}(), total{}(), hook{}("LIST.size"), smtlib{}("smt_seq_len")]
                hooked-symbol gte{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
                hooked-symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortBool{}, R}(
                        gte{}(size{}(L:SortList{}), \dv{SortInt{}}("0")),
                        \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}())
                    )
                ) [label{}("size-non-negative"), simplification{}(), smt-lemma{}()]
            endmodule []"#,
    )
    .unwrap();
    BackendDefinition::internalize(&syntax, "MAIN").unwrap()
}

#[cfg(feature = "z3")]
#[test]
fn pattern_simplification_discharges_constraints_valid_under_smt_lemmas() {
    use k_rust_backend::smt::Z3Solver;

    let definition = list_size_lemma_definition();
    let solver = Z3Solver::new(&definition).unwrap();
    let holder = term(&definition, "holder{}(L:SortList{})");
    let simplify_constraint = |source: &str| {
        simplify_pattern_with_solver(
            &definition,
            &Pattern {
                term: holder.clone(),
                constraints: vec![Predicate::Term(term(&definition, source))],
            },
            SimplificationOptions::default(),
            &solver,
        )
        .expect("the pattern should simplify")
    };

    // `size(L) >=Int -1` is not an instance of the lemma equation, but the lemma axiom makes it
    // valid, so the conjunct is `\top` and the pattern is the bare term.
    let discharged = simplify_constraint(r#"gte{}(size{}(L:SortList{}), \dv{SortInt{}}("-1"))"#);
    assert_eq!(discharged.term, holder);
    assert!(discharged.constraints.is_empty());

    // Negative control: the lemma says nothing about `size(L) >=Int 1`, which is open.
    let open = r#"gte{}(size{}(L:SortList{}), \dv{SortInt{}}("1"))"#;
    let kept = simplify_constraint(open);
    assert_eq!(kept.term, holder);
    assert_eq!(
        kept.constraints,
        vec![Predicate::Term(term(&definition, open))]
    );

    // A conjunct the lemma refutes makes the pattern empty.
    let refuted = simplify_constraint(r#"lt{}(size{}(L:SortList{}), \dv{SortInt{}}("0"))"#);
    assert_eq!(refuted.constraints, vec![Predicate::False]);
}

/// `holds` is a Boolean function without equations, so `holds(X)` is a residual constraint that
/// only a solver can decide.
fn residual_constraint_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                sort SortC{} []
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol wrap{}(SortS{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
                symbol holds{}(SortS{}) : SortBool{} [function{}(), total{}()]
            endmodule []"#,
    )
    .unwrap();
    BackendDefinition::internalize(&syntax, "MAIN").unwrap()
}

#[test]
fn pattern_simplification_drops_only_the_residual_constraints_the_solver_validates() {
    let definition = residual_constraint_definition();
    let pattern = Pattern {
        term: term(&definition, "wrap{}(X:SortS{})"),
        constraints: vec![Predicate::Term(term(&definition, "holds{}(X:SortS{})"))],
    };
    let simplify_with = |solver: &dyn SmtSolver| {
        diagnostic::collect(|| {
            simplify_pattern_with_solver(
                &definition,
                &pattern,
                SimplificationOptions::default(),
                solver,
            )
            .expect("the pattern should simplify")
        })
    };

    let (valid, diagnostics) = simplify_with(&FixedValiditySolver(Validity::Valid));
    assert_eq!(valid.term, pattern.term);
    assert!(valid.constraints.is_empty());
    assert!(diagnostics.is_empty());

    let (refuted, _) = simplify_with(&FixedValiditySolver(Validity::Refuted));
    assert_eq!(refuted.constraints, vec![Predicate::False]);

    // Negative controls: an open implication, an unavailable solver, and a solver that gave up
    // all keep the constraint; only the last one is reported.
    let (open, diagnostics) = simplify_with(&FixedValiditySolver(Validity::Contingent));
    assert_eq!(open, pattern);
    assert!(diagnostics.is_empty());

    let (unavailable, diagnostics) = simplify_with(&NoSolver);
    assert_eq!(unavailable, pattern);
    assert!(diagnostics.is_empty());

    let (unknown, diagnostics) =
        simplify_with(&FixedValiditySolver(Validity::Unknown("timeout".into())));
    assert_eq!(unknown, pattern);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedPredicate {
            predicate: pattern.constraints[0].clone(),
            reason: ConditionIndeterminacy::SmtUnknown("timeout".into()),
        }]
    );
}

#[test]
fn standalone_predicate_simplification_keeps_the_residual_on_smt_unknown() {
    let definition = definition("");
    let predicate = Predicate::Term(term(&definition, "X:SortS{}"));
    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_and_decide_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &FixedValiditySolver(Validity::Unknown("incomplete arithmetic".into())),
        )
    });
    let result = result.expect("SMT unknown should preserve the residual predicate");

    assert_eq!(result, predicate);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedPredicate {
            predicate,
            reason: ConditionIndeterminacy::SmtUnknown("incomplete arithmetic".into()),
        }]
    );
}

#[test]
fn standalone_predicate_simplification_keeps_the_residual_when_untranslatable() {
    let definition = definition("");
    let predicate = Predicate::Term(term(&definition, "X:SortS{}"));
    let solver = UntranslatableSolver::non_boolean_and(&definition);
    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_and_decide_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &solver,
        )
    });
    let result = result.expect("an untranslatable residual predicate is kept, not an error");

    assert_eq!(result, predicate);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedPredicate {
            predicate,
            reason: ConditionIndeterminacy::Untranslatable(solver.0.clone()),
        }]
    );
}

#[test]
fn pattern_simplification_keeps_an_untranslatable_constraint() {
    let definition = residual_constraint_definition();
    let pattern = Pattern {
        term: term(&definition, "wrap{}(X:SortS{})"),
        constraints: vec![Predicate::Term(term(&definition, "holds{}(X:SortS{})"))],
    };
    let solver = UntranslatableSolver::non_boolean_and(&definition);
    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_pattern_with_solver(
            &definition,
            &pattern,
            SimplificationOptions::default(),
            &solver,
        )
        .expect("an untranslatable residual constraint is kept, not an error")
    });

    assert_eq!(result, pattern);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedPredicate {
            predicate: pattern.constraints[0].clone(),
            reason: ConditionIndeterminacy::Untranslatable(solver.0.clone()),
        }]
    );
}

#[cfg(feature = "z3")]
#[test]
fn z3_keeps_a_predicate_its_encoding_cannot_pose() {
    use k_rust_backend::smt::Z3Solver;

    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol second{}(SortInt{}) : SortInt{} [function{}(), total{}(), smt-hook{}("(+ #1 #2)")]
            endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    // An `smt-hook` that names an argument its symbol does not have has no SMT encoding; the
    // predicate is still a constraint and comes back unchanged. (A term-level `\and` of two
    // integers served here before GAP K36, which reads it by its domain plan.)
    let predicate = Predicate::Equals(
        term(&definition, "X:SortInt{}"),
        term(&definition, "second{}(Y:SortInt{})"),
    );

    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_and_decide_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &Z3Solver::new(&definition).unwrap(),
        )
    });
    let result = result.expect("an untranslatable predicate is kept, not an error");

    assert_eq!(result, predicate);
    assert!(matches!(
        diagnostics.as_slice(),
        [BackendDiagnostic::UndecidedPredicate {
            reason: ConditionIndeterminacy::Untranslatable(
                TranslationError::PlaceholderOutOfBounds {
                    placeholder: 2,
                    arguments: 1
                }
            ),
            ..
        }]
    ));
}

/// For each `UndecidedCondition` of `diagnostics`, the definition's names of the equation
/// variables it reports among its predicates.
fn equation_variable_names(diagnostics: &[BackendDiagnostic]) -> Vec<Vec<String>> {
    diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            BackendDiagnostic::UndecidedCondition {
                predicates,
                rule_variables,
                ..
            } => Some(
                diagnostic::printable_condition(predicates, rule_variables)
                    .1
                    .into_iter()
                    .map(|rule_variable| rule_variable.definition_name)
                    .collect(),
            ),
            _ => None,
        })
        .collect()
}

#[test]
fn unknown_function_condition_leaves_the_application_unevaluated() {
    let definition = conditional_nullary_function();
    let input = term(&definition, "f{}()");

    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions::default(),
            &FixedValiditySolver(Validity::Unknown("timeout".into())),
        )
    });
    let result = result.expect("SMT unknown should not be a simplification error");

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
    assert!(matches!(
        diagnostics.as_slice(),
        [BackendDiagnostic::UndecidedCondition {
            rule_id,
            reason: ConditionIndeterminacy::SmtUnknown(reason),
            predicates,
            ..
        }] if rule_id == "conditional" && reason == "timeout" && predicates.len() == 1
    ));
    // The requires-only `X` stays the equation's variable, and the report says so.
    assert_eq!(equation_variable_names(&diagnostics), [["X"]]);
}

#[test]
fn untranslatable_condition_is_indeterminate_not_an_error() {
    // A `requires` the SMT encoding cannot pose is still a constraint of the equation; the
    // verdict is open, the application is retained, and the limit is reported.
    let definition = conditional_nullary_function();
    let input = term(&definition, "f{}()");
    let solver = UntranslatableSolver::non_boolean_and(&definition);

    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions::default(),
            &solver,
        )
    });
    let result = result.expect("an untranslatable condition should not be an error");

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
    assert!(matches!(
        diagnostics.as_slice(),
        [BackendDiagnostic::UndecidedCondition {
            rule_id,
            reason: ConditionIndeterminacy::Untranslatable(error),
            predicates,
            ..
        }] if rule_id == "conditional" && error == &solver.0 && predicates.len() == 1
    ));
    // The requires-only `X` stays the equation's variable, and the report says so.
    assert_eq!(equation_variable_names(&diagnostics), [["X"]]);
}

#[test]
fn untranslatable_definedness_obligation_is_carried() {
    // The obligation `\ceil(f(X))` of the element binding stays open when the encoding cannot
    // pose it: the equation applies and the obligation is a constraint of the result.
    let definition = discard_definition();
    let input = term(&definition, "discard{}(f{}(X:SortS{}))");
    let obligation = Predicate::Ceil(term(&definition, "f{}(X:SortS{})"));
    let solver = UntranslatableSolver::non_boolean_and(&definition);

    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions::default(),
            &solver,
        )
    });
    let result = result.expect("an untranslatable obligation should not be an error");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("done")"#));
    assert_eq!(result.constraints(), vec![obligation.clone()]);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedCondition {
            rule_id: "discard".into(),
            origin: first_origin(&definition, "discard"),
            reason: ConditionIndeterminacy::Untranslatable(solver.0.clone()),
            predicates: vec![obligation],
            rule_variables: Vec::new(),
        }]
    );
}

#[test]
fn unknown_simplification_condition_tries_the_next_equation() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("conditional"), \top{SortS{}}())
                )
            ) [label{}("conditional"), simplification{}()]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("fallback"), \top{SortS{}}())
                )
            ) [label{}("fallback"), simplification{}()]
            "#,
    );
    let input = term(&definition, "f{}(Y:SortS{})");

    let result = simplify_with_solver(
        &definition,
        &input,
        &[],
        SimplificationOptions::default(),
        &FixedValiditySolver(Validity::Unknown("timeout".into())),
    )
    .expect("an unknown simplification condition should be skipped");

    assert_eq!(
        result.term,
        term(&definition, r#"\dv{SortS{}}("fallback")"#)
    );
    assert_eq!(result.applied_rules, ["fallback"]);
}

#[test]
fn inconsistent_path_condition_is_indeterminate_not_an_error() {
    let definition = conditional_nullary_function();
    let input = term(&definition, "f{}()");

    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions::default(),
            &FixedValiditySolver(Validity::InconsistentGroundTruth),
        )
    });
    let result = result.expect("an inconsistent path condition should not be an error");

    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());
    assert!(matches!(
        diagnostics.as_slice(),
        [BackendDiagnostic::UndecidedCondition {
            rule_id,
            reason: ConditionIndeterminacy::InconsistentPathCondition,
            predicates,
            ..
        }] if rule_id == "conditional" && predicates.len() == 1
    ));
    // The requires-only `X` stays the equation's variable, and the report says so.
    assert_eq!(equation_variable_names(&diagnostics), [["X"]]);
}

/// `f{}(wrap{}(V))`, where `V` is the variable that the only `f` equation binds, so the subject
/// mentions a variable of the same name and sort as the rule.
fn subject_sharing_the_equation_variable(definition: &BackendDefinition) -> Term {
    let rules = definition
        .function_theory()
        .values()
        .chain(definition.simplification_theory().values())
        .flat_map(|priorities| priorities.values())
        .flatten()
        .collect::<Vec<_>>();
    let [rule] = rules.as_slice() else {
        panic!("expected one equation: {rules:?}");
    };
    let variables = rule.lhs.attributes().variables.iter().collect::<Vec<_>>();
    let [variable] = variables.as_slice() else {
        panic!("expected one equation variable: {variables:?}");
    };
    let variable = (*variable).clone();
    let placeholder = Variable::new("Y", Sort::simple("SortS"));
    k_rust_backend::substitution::substitute(
        &term(definition, "f{}(wrap{}(Y:SortS{}))"),
        &Substitution::from([(placeholder, Term::variable(variable))]),
    )
}

#[test]
fn function_equation_applies_to_a_subject_that_mentions_its_variable_names() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(\in{SortS{}, R}(X0:SortS{}, X:SortS{}), \top{R}())
                ),
                \equals{SortS{}, R}(
                    f{}(X0:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("c"), \top{SortS{}}())
                )
            ) [UNIQUE'Unds'ID{}("f-c")]
            "#,
    );
    let input = subject_sharing_the_equation_variable(&definition);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the equation applies");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("c")"#));
}

#[test]
fn simplification_rule_applies_to_a_subject_that_mentions_its_variable_names() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}())
                )
            ) [UNIQUE'Unds'ID{}("f-wrap"), simplification{}()]
            "#,
    );
    let input = subject_sharing_the_equation_variable(&definition);
    let TermKind::Application { arguments, .. } = input.kind() else {
        panic!("the subject is an application");
    };
    let argument = arguments[0].clone();

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the simplification applies");

    // The rule's `X` is bound to the subject's `wrap(V)`; the subject's `V` is not captured.
    assert_eq!(
        result.term,
        k_rust_backend::substitution::substitute(
            &term(&definition, "wrap{}(Y:SortS{})"),
            &Substitution::from([(Variable::new("Y", Sort::simple("SortS")), argument)]),
        )
    );
}

#[test]
fn concreteness_constraint_survives_renaming_the_equation_apart() {
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("c"), \top{SortS{}}())
                )
            ) [UNIQUE'Unds'ID{}("f-c"), simplification{}(), concrete{}(X:SortS{})]
            "#,
    );
    let input = subject_sharing_the_equation_variable(&definition);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("a symbolic argument leaves the concrete equation unapplied");

    assert_eq!(result.term, input);
}

#[test]
fn an_equation_requirement_on_a_variable_the_match_leaves_unbound_is_not_captured_by_the_path() {
    // `f(X) = d requires Y = c`: `Y` is the rule's own variable. The subject mentions variables
    // spelled like the rule's, and the path condition constrains variables spelled like the
    // rule's `Y` and like names a renaming could pick; none of them is the rule's `Y`.
    let definition = definition(
        r#"
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortS{}, R}(Y:SortS{}, \dv{SortS{}}("c")),
                    \and{R}(\in{SortS{}, R}(X0:SortS{}, X:SortS{}), \top{R}())
                ),
                \equals{SortS{}, R}(
                    f{}(X0:SortS{}),
                    \and{SortS{}}(\dv{SortS{}}("d"), \top{SortS{}}())
                )
            ) [UNIQUE'Unds'ID{}("f-d")]
            "#,
    );
    let rules = definition
        .function_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .collect::<Vec<_>>();
    let [rule] = rules.as_slice() else {
        panic!("expected one equation");
    };
    let lhs_variables = rule.lhs.attributes().variables.iter().collect::<Vec<_>>();
    let [lhs_variable] = lhs_variables.as_slice() else {
        panic!("expected one lhs variable");
    };
    let sort = Sort::simple("SortS");
    let variable = |name: &str| Term::variable(Variable::new(name, sort));
    let rule_y = "Eq#Y";
    let input = k_rust_backend::substitution::substitute(
        &term(&definition, "f{}(budgetPair{}(A:SortS{}, B:SortS{}))"),
        &Substitution::from([
            (
                Variable::new("A", sort),
                Term::variable((*lhs_variable).clone()),
            ),
            (Variable::new("B", sort), variable(rule_y)),
        ]),
    );
    let c = term(&definition, r#"\dv{SortS{}}("c")"#);
    let path = [
        rule_y,
        "Eq#Y!0",
        "Eq#Y!1",
        "Eq#X!0",
        "Eq#Y!apart0",
        "Eq#Y!apart1",
    ]
    .map(|name| Predicate::Equals(variable(name), c.clone()));

    let result = simplify_with_solver(
        &definition,
        &input,
        &path,
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("an undecided requirement leaves the term");

    // The path condition may rewrite the subject's own `Eq#Y` to `c`, but `f` is not evaluated.
    assert!(
        matches!(result.term.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "f"),
        "{:?}",
        result.term
    );
}

/// `∃Y. add(X, Y) = 3` simplifies to `\top`.
fn quantified_predicate_equation() -> (BackendDefinition, Variable) {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol add{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \exists{Q}(Y:SortInt{},
                            \equals{SortInt{}, Q}(add{}(X:SortInt{}, Y:SortInt{}), \dv{SortInt{}}("3"))
                        ),
                        \and{Q}(\top{Q}(), \top{Q}())
                    )
                ) [label{}("solvable"), simplification{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let rules = definition
        .predicate_simplification_theory()
        .values()
        .flatten()
        .collect::<Vec<_>>();
    let [rule] = rules.as_slice() else {
        panic!("expected one predicate equation: {rules:?}");
    };
    let Predicate::Exists(bound, _) = &rule.lhs else {
        panic!("expected a quantified left-hand side: {:?}", rule.lhs);
    };
    let bound = bound.clone();
    (definition, bound)
}

#[test]
fn predicate_equation_matches_a_quantifier_that_binds_a_variable_of_the_same_name() {
    let (definition, bound) = quantified_predicate_equation();
    let body = |first: Term| {
        Predicate::Equals(
            k_rust_backend::substitution::substitute(
                &term(&definition, "add{}(P:SortInt{}, Q:SortInt{})"),
                &Substitution::from([
                    (Variable::new("P", Sort::simple("SortInt")), first),
                    (
                        Variable::new("Q", Sort::simple("SortInt")),
                        Term::variable(bound.clone()),
                    ),
                ]),
            ),
            term(&definition, r#"\dv{SortInt{}}("3")"#),
        )
    };
    let simplify = |predicate: &Predicate| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };

    // `∃Y. add(Z, Y) = 3` with the rule's own spelling of `Y`.
    let matching = Predicate::Exists(
        bound.clone(),
        Arc::new(body(term(&definition, "Z:SortInt{}"))),
    );
    assert_eq!(simplify(&matching), Predicate::True);

    // `∃Y. add(Y, Y) = 3`: binding `X` to the bound `Y` would move it out of its quantifier.
    let escaping = Predicate::Exists(bound.clone(), Arc::new(body(Term::variable(bound.clone()))));
    assert_ne!(simplify(&escaping), Predicate::True);
}

/// A definition with the one predicate equation `lhs => rhs` over the uninterpreted `g`, `h`.
fn predicate_equation(lhs: &str, rhs: &str) -> BackendDefinition {
    let syntax = parse_definition(&format!(
        r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                symbol g{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                symbol h{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                axiom{{R, Q}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{Q, R}}({lhs}, \and{{Q}}({rhs}, \top{{Q}}()))
                ) [label{{}}("predicate-equation"), simplification{{}}()]
            endmodule []"#
    ))
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    assert_eq!(
        definition
            .predicate_simplification_theory()
            .values()
            .flatten()
            .count(),
        1
    );
    definition
}

fn int_equals(
    definition: &BackendDefinition,
    function: &str,
    variable: &Variable,
    value: u8,
) -> Predicate {
    Predicate::Equals(
        k_rust_backend::substitution::substitute(
            &term(definition, &format!("{function}{{}}(V:SortInt{{}})")),
            &Substitution::from([(
                Variable::new("V", Sort::simple("SortInt")),
                Term::variable(variable.clone()),
            )]),
        ),
        term(definition, &format!(r#"\dv{{SortInt{{}}}}("{value}")"#)),
    )
}

fn simplify_predicate(definition: &BackendDefinition, predicate: &Predicate) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        predicate,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap()
}

#[test]
fn predicate_equation_keeps_a_free_variable_named_like_one_of_its_quantifiers() {
    // `(∃X. g(X) = 1) ∧ h(X) = 2 => h(X) = 3`: the free `X` is not the quantifier's.
    let definition = predicate_equation(
        r#"\and{Q}(
            \exists{Q}(X:SortInt{}, \equals{SortInt{}, Q}(g{}(X:SortInt{}), \dv{SortInt{}}("1"))),
            \equals{SortInt{}, Q}(h{}(X:SortInt{}), \dv{SortInt{}}("2"))
        )"#,
        r#"\equals{SortInt{}, Q}(h{}(X:SortInt{}), \dv{SortInt{}}("3"))"#,
    );
    let y = Variable::new("Y", Sort::simple("SortInt"));
    let subject = Predicate::And(
        vec![
            Predicate::Exists(y.clone(), Arc::new(int_equals(&definition, "g", &y, 1))),
            int_equals(&definition, "h", &y, 2),
        ]
        .into(),
    );

    assert_eq!(
        simplify_predicate(&definition, &subject),
        int_equals(&definition, "h", &y, 3)
    );
}

#[test]
fn predicate_equation_matches_separate_quantifiers_that_reuse_one_name() {
    // `(∃A. g(A) = 1) ∧ (∃B. h(B) = 2) => \top` against `(∃Y. g(Y) = 1) ∧ (∃Y. h(Y) = 2)`.
    let definition = predicate_equation(
        r#"\and{Q}(
            \exists{Q}(A:SortInt{}, \equals{SortInt{}, Q}(g{}(A:SortInt{}), \dv{SortInt{}}("1"))),
            \exists{Q}(B:SortInt{}, \equals{SortInt{}, Q}(h{}(B:SortInt{}), \dv{SortInt{}}("2")))
        )"#,
        r#"\top{Q}()"#,
    );
    let y = Variable::new("Y", Sort::simple("SortInt"));
    let subject = Predicate::And(
        vec![
            Predicate::Exists(y.clone(), Arc::new(int_equals(&definition, "g", &y, 1))),
            Predicate::Exists(y.clone(), Arc::new(int_equals(&definition, "h", &y, 2))),
        ]
        .into(),
    );

    assert_eq!(simplify_predicate(&definition, &subject), Predicate::True);
}

#[test]
fn predicate_equation_does_not_bind_a_free_variable_to_a_quantified_one() {
    // `∃A. (g(A) = 1 ∧ h(X) = 2) => \top`.
    let definition = predicate_equation(
        r#"\exists{Q}(A:SortInt{}, \and{Q}(
            \equals{SortInt{}, Q}(g{}(A:SortInt{}), \dv{SortInt{}}("1")),
            \equals{SortInt{}, Q}(h{}(X:SortInt{}), \dv{SortInt{}}("2"))
        ))"#,
        r#"\top{Q}()"#,
    );
    let y = Variable::new("Y", Sort::simple("SortInt"));
    let z = Variable::new("Z", Sort::simple("SortInt"));
    let under = |second: &Variable| {
        Predicate::Exists(
            y.clone(),
            Arc::new(Predicate::And(
                vec![
                    int_equals(&definition, "g", &y, 1),
                    int_equals(&definition, "h", second, 2),
                ]
                .into(),
            )),
        )
    };

    // `∃Y. (g(Y) = 1 ∧ h(Z) = 2)`: `X` binds the free `Z`.
    assert_eq!(simplify_predicate(&definition, &under(&z)), Predicate::True);
    // `∃Y. (g(Y) = 1 ∧ h(Y) = 2)`: `X` would bind the quantified `Y` outside its scope.
    assert_ne!(simplify_predicate(&definition, &under(&y)), Predicate::True);
}

#[test]
fn alpha_equal_equations_collapse_and_still_evaluate_a_subject_sharing_their_variable_names() {
    // `f(X) = c` and `f(Y) = c` with one identity are one rule; the subject mentions the
    // kept copy's variable, which rule application renames apart before matching.
    let equation = |variable: &str, line: usize| {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    \top{{R}}(),
                    \and{{R}}(\in{{SortS{{}}, R}}({variable}0:SortS{{}}, {variable}:SortS{{}}), \top{{R}}())
                ),
                \equals{{SortS{{}}, R}}(
                    f{{}}({variable}0:SortS{{}}),
                    \and{{SortS{{}}}}(\dv{{SortS{{}}}}("c"), \top{{SortS{{}}}}())
                )
            ) [UNIQUE'Unds'ID{{}}("f-c"),
               org'Stop'kframework'Stop'attributes'Stop'Location{{}}("Location({line},3,{line},20)")]"#
        )
    };
    let definition = definition(&format!("{}\n{}", equation("X", 1), equation("Y", 2)));
    let origins = definition
        .function_theory()
        .values()
        .flat_map(|priorities| priorities.values())
        .flatten()
        .map(|rule| rule.attributes.origins.len())
        .collect::<Vec<_>>();
    assert_eq!(origins, [2]);
    let input = subject_sharing_the_equation_variable(&definition);

    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("the collapsed equation applies");

    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("c")"#));
}

/// Hooks from every family that can return a value without inspecting a symbolic argument,
/// and `tdiv`, a partial hook whose symbolic application `tdiv(10, X)` carries the obligation
/// `X =/=Int 0` (the definition has no ceil equation for it; its row in the host hook-domain
/// table states it, kk:t31-int-division).
fn hook_definedness_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortKey{} [hasDomainValues{}()]
                sort SortKItem{} []
                sort SortK{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), total{}()]
                symbol dotk{}() : SortK{} [constructor{}(), total{}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortInt{}, SortKItem{}}(From:SortInt{})
                    )
                ) [subsort{SortInt{}, SortKItem{}}()]
                axiom{R} \exists{R}(
                    Value:SortKItem{},
                    \equals{SortKItem{}, R}(
                        Value:SortKItem{},
                        inj{SortKey{}, SortKItem{}}(From:SortKey{})
                    )
                ) [subsort{SortKey{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol inclusion{}(SortMap{}, SortMap{}) : SortBool{}
                    [function{}(), total{}(), hook{}("MAP.inclusion")]
                hooked-symbol tdiv{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq")]
                hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne")]
                hooked-symbol eqK{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.eq")]
                hooked-symbol neK{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.ne")]
                hooked-symbol or{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.or")]
                hooked-symbol orElse{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.orElse")]
                hooked-symbol and{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and")]
                hooked-symbol andThen{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.andThen")]
                hooked-symbol ite{}(SortBool{}, SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("KEQUAL.ite")]
            endmodule []"#,
    )
    .expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

const TEN_BY_X: &str = r#"tdiv{}(\dv{SortInt{}}("10"), X:SortInt{})"#;

/// The definedness of `tdiv(10, X)` as its row states it: `X =/=Int 0`
/// (kk:t31-int-division), the arguments `10` and `X` being defined.
fn ten_by_x_is_defined(definition: &BackendDefinition) -> Predicate {
    Predicate::Not(Arc::new(Predicate::Equals(
        term(definition, "X:SortInt{}"),
        term(definition, r#"\dv{SortInt{}}("0")"#),
    )))
}

/// Simplify `source`, in which `$D` stands for `tdiv(10, X)`, and check that it evaluates to
/// `expected` under exactly the obligation that `tdiv(10, X)` is defined, `X =/=Int 0`. (Moved by
/// HOOKDOMAIN from the opaque `\ceil(tdiv(10, X))`: the same fact, written exactly by the row.)
fn assert_hook_keeps_argument_definedness(source: &str, expected: &str) {
    assert_hook_keeps_obligation(source, expected, ten_by_x_is_defined);
}

/// As [`assert_hook_keeps_argument_definedness`], for an operand that `#if`, `andThenBool` or
/// `orElseBool` discards: the obligation is the deferred atom of `tdiv(10, X)`, which prints as
/// its `\ceil` and is never decided by evaluating the operand.
fn assert_hook_defers_discarded_operand_definedness(source: &str, expected: &str) {
    assert_hook_keeps_obligation(source, expected, |definition| {
        Predicate::Defined(term(definition, TEN_BY_X))
    });
}

fn assert_hook_keeps_obligation(
    source: &str,
    expected: &str,
    obligation: fn(&BackendDefinition) -> Predicate,
) {
    let definition = hook_definedness_definition();
    let input = term(&definition, &source.replace("$D", TEN_BY_X));
    let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
    assert_eq!(
        result.term,
        term(&definition, expected),
        "input: {source}, rules: {:?}",
        result.applied_rules
    );
    assert_eq!(
        result.constraints(),
        [obligation(&definition)],
        "input: {source}"
    );
    assert_eq!(result.undefined_term, None, "input: {source}");
}

const TRUE: &str = r#"\dv{SortBool{}}("true")"#;
const FALSE: &str = r#"\dv{SortBool{}}("false")"#;

#[test]
fn reflexive_integer_comparison_keeps_the_operand_definedness() {
    assert_hook_keeps_argument_definedness("eqInt{}($D, $D)", TRUE);
    assert_hook_keeps_argument_definedness("neInt{}($D, $D)", FALSE);
}

#[test]
fn reflexive_k_equality_keeps_the_operand_definedness() {
    let item = "kseq{}(inj{SortInt{}, SortKItem{}}($D), dotk{}())";
    assert_hook_keeps_argument_definedness(&format!("eqK{{}}({item}, {item})"), TRUE);
    assert_hook_keeps_argument_definedness(&format!("neK{{}}({item}, {item})"), FALSE);
}

#[test]
fn k_equality_of_whole_sequences_keeps_the_operand_definedness() {
    let item = "inj{SortInt{}, SortKItem{}}($D)";
    let pair = format!("kseq{{}}({item}, kseq{{}}({item}, dotk{{}}()))");
    let counted = |scope: &k_rust_backend::open_point::ReadingScope| {
        scope
            .readings()
            .iter()
            .any(|reading| reading.parameter == "constructor-term-value-count")
    };
    // `eqK`'s `true` and `neK`'s `false` on an operand compared with itself identify the element
    // each side denotes with the other's. The fixture's `kseq` and `dotk` have no one-value
    // sentence and no `functional{}()`, so their terms denote one element only under
    // kk:t400-ctor-functional's `one-value`; under `at-least-one` the application also compares
    // two different elements of the operand. So the answer rests on the count even against
    // itself (ruling a8, which sites ask t400 (3')), and a default run records `one-value`.
    {
        let scope = crate::support::default_run();
        assert_hook_keeps_argument_definedness(&format!("eqK{{}}({pair}, {pair})"), TRUE);
        assert_hook_keeps_argument_definedness(&format!("neK{{}}({pair}, {pair})"), FALSE);
        assert!(counted(&scope), "{:?}", scope.readings());
    }
    // The contrast: `false` between operands apart by no-confusion holds of every element pair
    // whatever the count, and asks nothing.
    {
        let scope = crate::support::default_run();
        assert_hook_keeps_argument_definedness(
            &format!("eqK{{}}(kseq{{}}({item}, dotk{{}}()), dotk{{}}())"),
            FALSE,
        );
        assert!(!counted(&scope), "{:?}", scope.readings());
    }
}

#[test]
fn absorbing_boolean_operators_keep_the_absorbed_operand_definedness() {
    let operand = r#"eqInt{}($D, Y:SortInt{})"#;
    for (hook, absorbing) in [
        ("or", TRUE),
        ("orElse", TRUE),
        ("and", FALSE),
        ("andThen", FALSE),
    ] {
        // The short-circuit hooks never evaluate the operand a literal first operand discards.
        if hook.ends_with("Else") || hook.ends_with("Then") {
            assert_hook_defers_discarded_operand_definedness(
                &format!("{hook}{{}}({absorbing}, {operand})"),
                absorbing,
            );
        } else {
            assert_hook_keeps_argument_definedness(
                &format!("{hook}{{}}({absorbing}, {operand})"),
                absorbing,
            );
        }
        assert_hook_keeps_argument_definedness(
            &format!("{hook}{{}}({operand}, {absorbing})"),
            absorbing,
        );
    }
}

#[test]
fn if_then_else_keeps_the_definedness_of_the_branch_it_discards() {
    let one = r#"\dv{SortInt{}}("1")"#;
    assert_hook_defers_discarded_operand_definedness(&format!("ite{{}}({TRUE}, {one}, $D)"), one);
    assert_hook_defers_discarded_operand_definedness(&format!("ite{{}}({FALSE}, $D, {one})"), one);
}

#[test]
fn reflexive_map_inclusion_keeps_the_map_definedness() {
    // The library Map (its key and value declared at `KItem`): at a Map sort of the text's own
    // the item's value would rest on the reading `hook-carries` of hook-at-declared-sort
    // (kk:t207-hook-result-sort (7)), which this test is not about.
    let map = r#"mapItem{}(inj{SortKey{}, SortKItem{}}(\dv{SortKey{}}("a")), inj{SortInt{}, SortKItem{}}($D))"#;
    // The empty map is included in every map, whatever its keys denote: no reading.
    assert_hook_keeps_argument_definedness(&format!("inclusion{{}}(mapUnit{{}}(), {map})"), TRUE);
    // `M` in `M` rests on the key `"a"`, a hookless literal, being at most one element
    // (`hookless-token-literal`'s sentence (b)): were it two, the two occurrences could denote
    // different keys. A default-mode run takes that reading and records it; the obligation on the
    // value's definedness is kept either way, which is what this test is for.
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Default,
    );
    assert_hook_keeps_argument_definedness(&format!("inclusion{{}}({map}, {map})"), TRUE);
    assert!(
        scope
            .readings()
            .iter()
            .any(|reading| reading.parameter == "hookless-token-literal"),
        "{:?}",
        scope.readings()
    );
}

#[test]
fn hook_argument_definedness_is_not_repeated_when_known_or_ground() {
    let definition = hook_definedness_definition();
    let input = term(&definition, &"eqInt{}($D, $D)".replace("$D", TEN_BY_X));
    // The obligation as the row states it (moved by HOOKDOMAIN from `\ceil(tdiv(10, X))`).
    let obligation = ten_by_x_is_defined(&definition);

    let known = simplify_with_solver(
        &definition,
        &input,
        std::slice::from_ref(&obligation),
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(known.term, term(&definition, TRUE));
    assert!(known.constraints().is_empty(), "{:?}", known.constraints());

    // The same fact known as `\ceil(tdiv(10, X))`: the row states the whole domain, so the known
    // `\ceil` states its condition `X =/=Int 0` (kk:t31-int-division), and the obligation the
    // walk states of `tdiv(10, X)` is known.
    let known_ceil = Predicate::Ceil(term(&definition, TEN_BY_X));
    let known = simplify_with_solver(
        &definition,
        &input,
        std::slice::from_ref(&known_ceil),
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();
    assert_eq!(known.term, term(&definition, TRUE));
    assert!(known.constraints().is_empty(), "{:?}", known.constraints());

    let ground = term(
        &definition,
        r#"or{}(\dv{SortBool{}}("true"), eqInt{}(tdiv{}(\dv{SortInt{}}("10"), \dv{SortInt{}}("2")), Y:SortInt{}))"#,
    );
    let ground = simplify(&definition, &ground, SimplificationOptions::default()).unwrap();
    assert_eq!(ground.term, term(&definition, TRUE));
    assert!(
        ground.constraints().is_empty(),
        "{:?}",
        ground.constraints()
    );

    let undefined = term(
        &definition,
        r#"ite{}(\dv{SortBool{}}("true"), \dv{SortInt{}}("1"), tdiv{}(\dv{SortInt{}}("10"), \dv{SortInt{}}("0")))"#,
    );
    let undefined = simplify(&definition, &undefined, SimplificationOptions::default()).unwrap();
    assert!(
        undefined.constraints().contains(&Predicate::False),
        "a ground undefined branch makes the conditional bottom: {undefined:?}"
    );
}

#[test]
fn a_condition_over_a_hook_shortcut_becomes_its_definedness_obligation() {
    let definition = hook_definedness_definition();
    let condition = Predicate::Equals(
        term(&definition, &"eqInt{}($D, $D)".replace("$D", TEN_BY_X)),
        term(&definition, TRUE),
    );

    let result = simplify_predicate_with_solver(
        &definition,
        &condition,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap();

    // `X =/=Int 0`, the row's statement of `\ceil(tdiv(10, X))` (moved by HOOKDOMAIN).
    assert_eq!(result, ten_by_x_is_defined(&definition));
}

/// A row of the host hook-domain table that states the whole domain is read as an equivalence:
/// `\ceil(tdiv(10, X))` is `X =/=Int 0`, and its negation is the negation of that condition, the
/// division having no value exactly at the zero divisor (kk:t31-int-division).
#[test]
fn an_exact_hook_domain_row_is_read_as_an_equivalence() {
    let definition = hook_definedness_definition();
    let ceil = Predicate::Ceil(term(&definition, TEN_BY_X));
    let simplify = |predicate: &Predicate| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    assert_eq!(simplify(&ceil), ten_by_x_is_defined(&definition));
    let Predicate::Not(defined) = ten_by_x_is_defined(&definition) else {
        unreachable!("the condition is a disequality")
    };
    assert_eq!(
        simplify(&Predicate::Not(Arc::new(ceil))),
        Arc::unwrap_or_clone(defined)
    );
}

/// A row that states only part of the domain is read one way: `\ceil(X /sMInt Y)` holds where
/// the known facts give `Y =/=MInt 0p8` (kk:t828-mint-signed-division-negative: a value at every
/// divisor whose signed reading is not 0), and with no such fact it stays the opaque `\ceil`, not
/// that condition, since at the zero divisor the definedness is kk:t441-mint-division-by-zero's
/// open point. The contrast differs only in the known fact.
#[test]
fn a_partial_hook_domain_row_discharges_a_ceil_one_way() {
    let definition = definition(
        r#"
            sort Sort8{} []
            hooked-sort SortMInt{S} [hasDomainValues{}(), hook{}("MINT.MInt")]
            hooked-symbol sdivMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortMInt{Sort8{}}
                [function{}(), hook{}("MINT.sdiv")]
        "#,
    );
    let ceil = Predicate::Ceil(term(
        &definition,
        "sdivMInt{}(X:SortMInt{Sort8{}}, Y:SortMInt{Sort8{}})",
    ));
    let nonzero = Predicate::Not(Arc::new(Predicate::Equals(
        term(&definition, "Y:SortMInt{Sort8{}}"),
        term(&definition, r#"\dv{SortMInt{Sort8{}}}("0p8")"#),
    )));
    let simplify = |known: &[Predicate]| {
        simplify_predicate_with_solver(
            &definition,
            &ceil,
            known,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    assert_eq!(simplify(std::slice::from_ref(&nonzero)), Predicate::True);
    assert_eq!(simplify(&[]), ceil);
}

/// `(a andThenBool b) = true` holds exactly where `a = true` and `b = true` do, and
/// `(a orElseBool b) = false` exactly where `a = false` and `b = false` do, whatever the
/// definedness of `b` where `a` decides the connective: asserted, each reads as the conjunction
/// of its operands' equations in their order, as its strict counterpart does. Split, a guard's
/// second operand meets the other facts, so two guards that fix one term to different values
/// contradict each other without a solver, where the connective as one atom would not.
#[test]
fn an_asserted_short_circuit_connective_reads_as_its_operands_equations() {
    let definition = definition(
        r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.eq")]
            hooked-symbol and{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.and")]
            hooked-symbol andThen{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.andThen")]
            hooked-symbol or{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.or")]
            hooked-symbol orElse{}(SortBool{}, SortBool{}) : SortBool{}
                [function{}(), total{}(), hook{}("BOOL.orElse")]
            symbol inRange{}(SortInt{}) : SortBool{} [function{}(), total{}(), no-evaluators{}()]
            symbol field{}(SortInt{}) : SortInt{} [function{}(), total{}(), no-evaluators{}()]
        "#,
    );
    let range = "inRange{}(X:SortInt{})";
    let field_is = |value: &str| {
        format!(r#"eqInt{{}}(field{{}}(X:SortInt{{}}), \dv{{SortInt{{}}}}("{value}"))"#)
    };
    let asserted = |connective: &str, value: &str, second: &str| {
        Predicate::Equals(
            term(&definition, &format!("{connective}{{}}({range}, {second})")),
            term(&definition, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#)),
        )
    };
    for (short_circuit, strict, value) in [("andThen", "and", "true"), ("orElse", "or", "false")] {
        let second = field_is("4");
        let operands = Predicate::And(
            [range, second.as_str()]
                .map(|operand| {
                    Predicate::Equals(
                        term(&definition, operand),
                        term(&definition, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#)),
                    )
                })
                .to_vec()
                .into(),
        );
        let split = simplify_predicate(&definition, &asserted(short_circuit, value, &second));
        assert!(
            matches!(&split, Predicate::And(conjuncts) if conjuncts.len() == 2),
            "{split:?}"
        );
        assert_eq!(
            split,
            simplify_predicate(&definition, &operands),
            "{short_circuit}"
        );
        assert_eq!(
            split,
            simplify_predicate(&definition, &asserted(strict, value, &second)),
            "{short_circuit}"
        );
    }
    let guards = Predicate::And(
        ["0", "2"]
            .map(|value| asserted("andThen", "true", &field_is(value)))
            .to_vec()
            .into(),
    );
    assert_eq!(simplify_predicate(&definition, &guards), Predicate::False);
}

/// The declaration the unbound-result-variable tests add: a second partial function `p`, besides
/// the fixture's `f` and its total injective `wrap`.
const UNBOUND_RESULT_SYMBOLS: &str = r#"
    symbol p{}(SortS{}) : SortS{} [function{}()]
"#;

/// A function equation `f(X) = r requires R` whose `r` has a variable `Y` that `f(X)` does not
/// bind states `f(X) = r` for every `Y` satisfying `R`; with `R` determining `Y` (here
/// `Y = wrap(X)`) it is the consistent `f(X) = wrap(X)`. Matching fixes no `Y`, so the instance is
/// not used. Where `R` is not refuted, the attempt is indeterminate as an open `requires` is:
/// the application is kept, and the `owise` equation, which would equate `f(X)` with a value
/// the equation contradicts, is not used. Where `R` is refuted, the equation says nothing and
/// the `owise` equation applies.
#[test]
fn a_function_equation_with_an_unbound_result_variable_keeps_the_application() {
    for (label, requires, result) in [
        (
            "determined",
            r#"\equals{SortS{}, R}(Y:SortS{}, wrap{}(X:SortS{}))"#,
            "Y:SortS{}",
        ),
        (
            "guarded",
            r#"\equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero"))"#,
            "wrap{}(Y:SortS{})",
        ),
    ] {
        let definition = definition(&format!(
            r#"{UNBOUND_RESULT_SYMBOLS}
            axiom{{R}} \implies{{R}}(
                \and{{R}}({requires},
                    \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
                \equals{{SortS{{}}, R}}(
                    f{{}}(K0:SortS{{}}), \and{{SortS{{}}}}({result}, \top{{SortS{{}}}}())))
                [label{{}}("{label}")]
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\top{{R}}(),
                    \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
                \equals{{SortS{{}}, R}}(
                    f{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("owise"), \top{{SortS{{}}}}())))
                [label{{}}("owise"), priority{{}}("200")]"#
        ));
        let kept = term(&definition, r#"f{}(\dv{SortS{}}("zero"))"#);
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &kept, SimplificationOptions::default()));
        let result = result.unwrap();
        assert_eq!(result.term, kept, "{label}");
        assert!(result.applied_rules.is_empty(), "{label}");
        assert!(result.term.attributes().variables.is_empty(), "{label}");
        assert!(result.constraints().is_empty(), "{label}");
        // The kept application is explained: the equation's `Y` is unbound. Its requires is
        // reported as decided, the equation's own `Y` named as the definition writes it.
        let unbound = unbound_reports(&diagnostics);
        assert!(!unbound.is_empty(), "{label}: {diagnostics:?}");
        for (rule_id, variables, predicates, rule_variables) in unbound {
            assert_eq!(rule_id, label);
            assert_eq!(variables, &["Y"], "{label}");
            let (_, explained) = diagnostic::printable_condition(predicates, rule_variables);
            let names = explained
                .iter()
                .map(|rule_variable| rule_variable.definition_name.as_str())
                .collect::<Vec<_>>();
            // `Y = wrap(zero)` names the equation's `Y`; the guard `zero = zero` holds and
            // names nothing.
            let expected: &[&str] = if label == "determined" { &["Y"] } else { &[] };
            assert_eq!(names, expected, "{label}: {predicates:?}");
        }
    }

    let definition = definition(&format!(
        r#"{UNBOUND_RESULT_SYMBOLS}
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\equals{{SortS{{}}, R}}(X:SortS{{}}, \dv{{SortS{{}}}}("zero")),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                f{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(Y:SortS{{}}), \top{{SortS{{}}}}())))
            [label{{}}("guarded")]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\top{{R}}(),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                f{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("owise"), \top{{SortS{{}}}}())))
            [label{{}}("owise"), priority{{}}("200")]"#
    ));
    let refuted = term(&definition, r#"f{}(\dv{SortS{}}("one"))"#);
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &refuted, SimplificationOptions::default()));
    let result = result.unwrap();
    assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("owise")"#));
    assert_eq!(result.applied_rules, ["owise"]);
    // A refuted requires says nothing about the subject, so there is nothing to explain.
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

/// An equation passed over for its unbound result variables, as reported: the equation, the
/// variables, the predicates, and the equation's own variables among them.
type UnboundReport<'a> = (&'a str, &'a [String], &'a [Predicate], &'a [Variable]);

/// The `UndecidedCondition` diagnostics of `diagnostics` that report an equation passed over for
/// its unbound result variables: the equation, the variables, the predicates, and the
/// equation's own variables among them.
fn unbound_reports(diagnostics: &[BackendDiagnostic]) -> Vec<UnboundReport<'_>> {
    diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            BackendDiagnostic::UndecidedCondition {
                rule_id,
                origin: _,
                reason: ConditionIndeterminacy::UnboundResultVariables(variables),
                predicates,
                rule_variables,
            } => Some((
                rule_id.as_str(),
                variables.as_slice(),
                predicates.as_slice(),
                rule_variables.as_slice(),
            )),
            _ => None,
        })
        .collect()
}

/// A function equation with an unbound result variable and a sibling of the same priority that
/// applies: the application is evaluated by the sibling, so there is no kept term to explain and
/// the passed-over equation is not reported.
#[test]
fn a_function_equation_passed_over_beside_one_that_applies_is_not_reported() {
    let definition = definition(&format!(
        r#"{UNBOUND_RESULT_SYMBOLS}
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\equals{{SortS{{}}, R}}(Y:SortS{{}}, wrap{{}}(X:SortS{{}})),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                f{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(Y:SortS{{}}, \top{{SortS{{}}}}())))
            [label{{}}("unbound")]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\top{{R}}(),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                f{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(X:SortS{{}}), \top{{SortS{{}}}}())))
            [label{{}}("bound")]"#
    ));
    let input = term(&definition, r#"f{}(\dv{SortS{}}("a"))"#);
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
    let result = result.unwrap();
    assert_eq!(
        result.term,
        term(&definition, r#"wrap{}(\dv{SortS{}}("a"))"#)
    );
    assert_eq!(result.applied_rules, ["bound"]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

/// The equation variables a passed-over equation's report names are its own, never a variable
/// of its subject: the requires-only `Z` of `pz` reaches the subject `q(Z)` of `qu` while the
/// requires of `pz` is simplified, and `qu`'s report lists only its own `B`, whether `qu`
/// names its bound variable `A` or, like `pz`, `Z` (then renamed apart from the subject).
#[test]
fn a_passed_over_equation_names_only_its_own_variables() {
    for bound in ["A", "Z"] {
        let definition = definition(&format!(
            r#"{UNBOUND_RESULT_SYMBOLS}
            symbol q{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\equals{{SortS{{}}, R}}(B:SortS{{}}, wrap{{}}({bound}:SortS{{}})),
                    \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, {bound}:SortS{{}}), \top{{R}}())),
                \equals{{SortS{{}}, R}}(
                    q{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(B:SortS{{}}, \top{{SortS{{}}}}())))
                [label{{}}("qu")]
            axiom{{R}} \implies{{R}}(
                \and{{R}}(\equals{{SortS{{}}, R}}(q{{}}(Z:SortS{{}}), X:SortS{{}}),
                    \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
                \equals{{SortS{{}}, R}}(
                    p{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("yes"), \top{{SortS{{}}}}())))
                [label{{}}("pz")]"#
        ));
        let input = term(&definition, r#"p{}(\dv{SortS{}}("five"))"#);
        let (result, diagnostics) =
            diagnostic::collect(|| simplify(&definition, &input, SimplificationOptions::default()));
        assert_eq!(result.unwrap().term, input, "{bound}");
        let reports = unbound_reports(&diagnostics);
        assert!(!reports.is_empty(), "{bound}: {diagnostics:?}");
        for (rule_id, variables, predicates, rule_variables) in reports {
            assert_eq!(rule_id, "qu", "{bound}");
            assert_eq!(variables, &["B"], "{bound}");
            // The predicates name `pz`'s `Z` as well as `qu`'s `B`.
            let free = predicates
                .iter()
                .flat_map(Predicate::free_variables)
                .collect::<std::collections::BTreeSet<_>>();
            assert_eq!(free.len(), 2, "{bound}: {predicates:?}");
            let (_, explained) = diagnostic::printable_condition(predicates, rule_variables);
            let names = explained
                .iter()
                .map(|rule_variable| rule_variable.definition_name.as_str())
                .collect::<Vec<_>>();
            assert_eq!(names, ["B"], "{bound}: {predicates:?}");
        }
    }
}

/// The `f` equations of [`a_call_kept_only_inside_a_refuted_requires_is_not_reported`], each of
/// which leaves `f(pos)` unevaluated with a diagnostic: `fu`, whose result `Y` its left-hand side
/// does not bind, and `fc`, whose requires-only `Z` the solver leaves undecided.
const KEPT_CALL_EQUATIONS: [(&str, &str); 2] = [
    (
        "fu",
        r#"axiom{R} \implies{R}(
            \and{R}(\equals{SortS{}, R}(Y:SortS{}, wrap{}(X:SortS{})),
                \and{R}(\in{SortS{}, R}(K0:SortS{}, X:SortS{}), \top{R}())),
            \equals{SortS{}, R}(f{}(K0:SortS{}), \and{SortS{}}(Y:SortS{}, \top{SortS{}}())))
            [label{}("fu")]"#,
    ),
    (
        "fc",
        r#"axiom{R} \implies{R}(
            \and{R}(\equals{SortS{}, R}(Z:SortS{}, \dv{SortS{}}("zero")),
                \and{R}(\in{SortS{}, R}(K0:SortS{}, X:SortS{}), \top{R}())),
            \equals{SortS{}, R}(f{}(K0:SortS{}), \and{SortS{}}(X:SortS{}, \top{SortS{}}())))
            [label{}("fc")]"#,
    ),
];

/// `k(X) = one requires R` (`k1`) and `k(X) = two` at a lower priority (`k2`), after `f_equation`.
fn kept_call_definition(f_equation: &str, k1_requires: &str) -> BackendDefinition {
    definition(&format!(
        r#"symbol k{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
        {f_equation}
        axiom{{R}} \implies{{R}}(
            \and{{R}}({k1_requires},
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                k{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("one"), \top{{SortS{{}}}}())))
            [label{{}}("k1")]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\top{{R}}(),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                k{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("two"), \top{{SortS{{}}}}())))
            [label{{}}("k2"), priority{{}}("200")]"#
    ))
}

/// The rule ids of the `UndecidedCondition` diagnostics of `diagnostics`, in order.
fn undecided_rule_ids(diagnostics: &[BackendDiagnostic]) -> Vec<&str> {
    diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            BackendDiagnostic::UndecidedCondition { rule_id, .. } => Some(rule_id.as_str()),
            _ => None,
        })
        .collect()
}

/// A diagnostic raised while an equation's `requires` is simplified belongs to that attempt.
/// `f(pos)` is left unevaluated, with a diagnostic, while the requires of `k1` on `k(pos)` is
/// simplified. When another conjunct refutes that requires, `k2` evaluates `k(pos)`, no `f`
/// occurs in the result, and nothing is reported, whether `f`'s diagnostic is an equation passed
/// over for its unbound result variable or a condition the solver could not decide. When the
/// requires stays open, `k(pos)` is kept and both `f`'s and `k1`'s diagnostics are reported.
#[test]
fn a_call_kept_only_inside_a_refuted_requires_is_not_reported() {
    let f_call = r#"\equals{SortS{}, R}(f{}(X:SortS{}), \dv{SortS{}}("four"))"#;
    let refuted = format!(
        r#"\and{{R}}({f_call}, \equals{{SortS{{}}, R}}(X:SortS{{}}, \dv{{SortS{{}}}}("neg")))"#
    );
    let solver = FixedValiditySolver(Validity::Unknown("timeout".into()));
    for (label, f_equation) in KEPT_CALL_EQUATIONS {
        let definition = kept_call_definition(f_equation, &refuted);
        let input = term(&definition, r#"k{}(\dv{SortS{}}("pos"))"#);
        let (result, diagnostics) = diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                &solver,
            )
        });
        let result = result.unwrap();
        assert_eq!(
            result.term,
            term(&definition, r#"\dv{SortS{}}("two")"#),
            "{label}"
        );
        assert_eq!(result.applied_rules, ["k2"], "{label}");
        assert!(diagnostics.is_empty(), "{label}: {diagnostics:?}");

        let definition = kept_call_definition(f_equation, f_call);
        let input = term(&definition, r#"k{}(\dv{SortS{}}("pos"))"#);
        let (result, diagnostics) = diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                &solver,
            )
        });
        assert_eq!(result.unwrap().term, input, "{label}");
        let reported = undecided_rule_ids(&diagnostics);
        assert!(reported.contains(&label), "{label}: {diagnostics:?}");
        assert!(reported.contains(&"k1"), "{label}: {diagnostics:?}");
    }
}

/// An undecided attempt is superseded when another equation rewrites its subject: by a function
/// equation of the same priority, or by a simplification after the function equations were
/// blocked. Its solver-unknown diagnostic is then not reported, as the result does not keep the
/// subject; with neither, the subject is kept and the diagnostic is reported.
#[test]
fn an_undecided_attempt_superseded_by_another_equation_is_not_reported() {
    let (_, fc) = KEPT_CALL_EQUATIONS[1];
    let sibling = r#"axiom{R} \implies{R}(
        \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(K0:SortS{}, X:SortS{}), \top{R}())),
        \equals{SortS{}, R}(f{}(K0:SortS{}), \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}())))
        [label{}("sibling")]"#;
    let simplification = r#"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
        f{}(X:SortS{}), \and{SortS{}}(wrap{}(X:SortS{}), \top{SortS{}}())))
        [label{}("simplification"), simplification{}()]"#;
    let solver = FixedValiditySolver(Validity::Unknown("timeout".into()));
    for (other, applied) in [
        (sibling, Some("sibling")),
        (simplification, Some("simplification")),
        ("", None),
    ] {
        let definition = definition(&format!("{fc}\n{other}"));
        let input = term(&definition, r#"f{}(\dv{SortS{}}("pos"))"#);
        let (result, diagnostics) = diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                &solver,
            )
        });
        let result = result.unwrap();
        if let Some(applied) = applied {
            assert_eq!(
                result.term,
                term(&definition, r#"wrap{}(\dv{SortS{}}("pos"))"#),
                "{applied}"
            );
            assert_eq!(result.applied_rules, [applied]);
            assert!(diagnostics.is_empty(), "{applied}: {diagnostics:?}");
        } else {
            assert_eq!(result.term, input);
            assert_eq!(undecided_rule_ids(&diagnostics), ["fc"], "{diagnostics:?}");
        }
    }
}

/// `t`, a total function whose equation leaves `t(pos)` unevaluated with a diagnostic (`tu`, an
/// unbound result variable, or `tc`, a requires-only variable the solver leaves undecided, as
/// [`KEPT_CALL_EQUATIONS`] does for `f`), `drop(X) = zero`, and `k(X) = one requires
/// \or(X = pos, t(X) = four)` (`k1`) with `k(X) = two` at a lower priority (`k2`).
fn dropped_call_definition(t_equation: &str) -> BackendDefinition {
    definition(&format!(
        r#"symbol t{{}}(SortS{{}}) : SortS{{}} [function{{}}(), total{{}}()]
        symbol drop{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
        symbol k{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
        {t_equation}
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\top{{R}}(),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                drop{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("zero"), \top{{SortS{{}}}}())))
            [label{{}}("drop")]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \or{{R}}(
                    \equals{{SortS{{}}, R}}(X:SortS{{}}, \dv{{SortS{{}}}}("pos")),
                    \equals{{SortS{{}}, R}}(t{{}}(X:SortS{{}}), \dv{{SortS{{}}}}("four"))),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                k{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("one"), \top{{SortS{{}}}}())))
            [label{{}}("k1")]
        axiom{{R}} \implies{{R}}(
            \and{{R}}(\top{{R}}(),
                \and{{R}}(\in{{SortS{{}}, R}}(K0:SortS{{}}, X:SortS{{}}), \top{{R}}())),
            \equals{{SortS{{}}, R}}(
                k{{}}(K0:SortS{{}}), \and{{SortS{{}}}}(\dv{{SortS{{}}}}("two"), \top{{SortS{{}}}}())))
            [label{{}}("k2"), priority{{}}("200")]"#
    ))
}

/// A report of a passed-over equation explains why its subject is kept unevaluated, so it is
/// reported only when the result keeps that subject. `t(pos)` is kept where it is attempted, and
/// then dropped by the same simplification: by `drop`, whose equation holds for every value of
/// its argument (and `t` is total, so no definedness of `t(pos)` stays), and by the requires of
/// `k1`, whose first disjunct holds whatever `t(pos)` is. The result is what it would be had the
/// equation applied, so nothing is reported. Where the result keeps `t(pos)`, the report stays.
#[test]
fn a_call_dropped_later_in_the_same_simplification_is_not_reported() {
    let solver = FixedValiditySolver(Validity::Unknown("timeout".into()));
    for (label, f_equation) in KEPT_CALL_EQUATIONS {
        let t_equation = f_equation.replace("f{}(", "t{}(").replace(
            &format!(r#"label{{}}("{label}")"#),
            &format!(r#"label{{}}("t{}")"#, &label[1..]),
        );
        let t_label = format!("t{}", &label[1..]);
        let definition = dropped_call_definition(&t_equation);
        let simplified = |input: &str| {
            let input = term(&definition, input);
            let (result, diagnostics) = diagnostic::collect(|| {
                simplify_with_solver(
                    &definition,
                    &input,
                    &[],
                    SimplificationOptions::default(),
                    &solver,
                )
            });
            (result.unwrap(), diagnostics)
        };
        for (input, value, applied) in [
            (r#"drop{}(t{}(\dv{SortS{}}("pos")))"#, "zero", "drop"),
            (r#"k{}(\dv{SortS{}}("pos"))"#, "one", "k1"),
        ] {
            let (result, diagnostics) = simplified(input);
            assert_eq!(
                result.term,
                term(&definition, &format!(r#"\dv{{SortS{{}}}}("{value}")"#)),
                "{t_label} {input}"
            );
            assert_eq!(result.applied_rules, [applied], "{t_label} {input}");
            assert!(diagnostics.is_empty(), "{t_label} {input}: {diagnostics:?}");
        }
        let kept = r#"wrap{}(t{}(\dv{SortS{}}("pos")))"#;
        let (result, diagnostics) = simplified(kept);
        assert_eq!(result.term, term(&definition, kept), "{t_label}");
        let reported = undecided_rule_ids(&diagnostics);
        assert!(
            !reported.is_empty() && reported.iter().all(|rule_id| *rule_id == t_label),
            "{t_label}: {diagnostics:?}"
        );
    }
}

/// An assumption lookup reads only the top two levels of the sub-predicate it looks up (its key)
/// and compares it only with the assumed conjuncts of that key, so a lookup does not hash or copy
/// the rest of a deep sub-predicate. A `\not` chain over `\ceil(f(X))` beside the known
/// `\floor(f(X))` is the conjunct being simplified, and its lookups then walk a bounded number of
/// nodes per level: four times the depth, about four times the nodes, where hashing and copying
/// the rest of the chain at every level took sixteen times.
#[test]
fn assumption_lookups_in_a_connective_chain_read_a_bounded_key_per_level() {
    let definition = definition("");
    let applied = term(&definition, "f{}(X:SortS{})");
    let known = [Predicate::Floor(applied.clone())];
    let walked = |depth: usize| {
        k_rust_backend::nesting::with_stack(depth + 64, || {
            let mut chain = Predicate::Ceil(applied.clone());
            for _ in 0..depth {
                chain = Predicate::Not(Arc::new(chain));
            }
            let before = snapshot();
            let result = simplify_predicates_with_solver(
                &definition,
                std::slice::from_ref(&chain),
                &known,
                SimplificationOptions::default(),
                &NoSolver,
            )
            .unwrap();
            let delta = snapshot().delta(&before);
            // An even number of negations cancels.
            assert_eq!(result, [Predicate::Ceil(applied.clone())], "{depth}");
            delta.get(Counter::SimplifyAssumptionNodes)
        })
        .unwrap()
    };
    let (short, long) = (walked(100), walked(400));
    assert!(short > 0, "the lookups are counted");
    assert!(
        long < 5 * short,
        "{short} nodes for 100 levels, {long} for 400"
    );
}

/// Retraction searches a result only for the subjects of its reports, and only where a subject
/// can occur: a subject is a term the simplifier attempted an equation at, so it lacks the
/// `evaluated` attribute, as does every term equal to it, and an evaluated subtree, whose
/// subterms are all evaluated, cannot hold it. `c(t(pos), chain)` keeps `t(pos)` with its report
/// beside an evaluated chain of constructors and values (`c(1, c(2, ... nil))`); the search visits the same few nodes
/// whatever the chain's length, so a reported call riding in a large state costs nothing per
/// node of the state.
#[test]
fn retraction_does_not_walk_the_evaluated_part_of_the_result() {
    let solver = FixedValiditySolver(Validity::Unknown("timeout".into()));
    let (label, f_equation) = KEPT_CALL_EQUATIONS[0];
    let t_equation = f_equation
        .replace("f{}(", "t{}(")
        .replace(&format!(r#"label{{}}("{label}")"#), r#"label{}("tu")"#);
    let definition = dropped_call_definition(&format!(
        "{t_equation}
        sort SortC{{}} []
        symbol nil{{}}() : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
        symbol c{{}}(SortS{{}}, SortC{{}}) : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]"
    ));
    let visited = |length: usize| {
        let chain = (1..=length)
            .rev()
            .fold("nil{}()".to_owned(), |rest, value| {
                format!(r#"c{{}}(\dv{{SortS{{}}}}("{value}"), {rest})"#)
            });
        let input = term(
            &definition,
            &format!(r#"c{{}}(t{{}}(\dv{{SortS{{}}}}("pos")), {chain})"#),
        );
        let before = snapshot();
        let (result, diagnostics) = diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                &solver,
            )
        });
        let delta = snapshot().delta(&before);
        assert_eq!(result.unwrap().term, input, "{length}");
        let reported = undecided_rule_ids(&diagnostics);
        assert!(
            !reported.is_empty() && reported.iter().all(|rule_id| *rule_id == "tu"),
            "{length}: {diagnostics:?}"
        );
        delta.get(Counter::SimplifyRetractionNodes)
    };
    let (short, long) = (visited(4), visited(256));
    assert!(short > 0, "the kept report is searched for");
    assert_eq!(short, long, "{short} nodes for 4 values, {long} for 256");
}

/// A term an equation drops is still in the result when its definedness is: `drop(f(pos))`, with
/// `f` not total, is `zero` only where `f(pos)` is defined, so the result carries `⌈f(pos)⌉` and
/// the report of the equation that left `f(pos)` unevaluated stays.
#[test]
fn a_dropped_call_whose_definedness_the_result_carries_is_reported() {
    let solver = FixedValiditySolver(Validity::Unknown("timeout".into()));
    for (label, f_equation) in KEPT_CALL_EQUATIONS {
        let definition = dropped_call_definition(f_equation);
        let input = term(&definition, r#"drop{}(f{}(\dv{SortS{}}("pos")))"#);
        let (result, diagnostics) = diagnostic::collect(|| {
            simplify_with_solver(
                &definition,
                &input,
                &[],
                SimplificationOptions::default(),
                &solver,
            )
        });
        let result = result.unwrap();
        assert_eq!(
            result.term,
            term(&definition, r#"\dv{SortS{}}("zero")"#),
            "{label}"
        );
        assert!(
            result
                .conditions()
                .as_slice()
                .contains(&Predicate::Ceil(term(
                    &definition,
                    r#"f{}(\dv{SortS{}}("pos"))"#
                ))),
            "{label}: {:?}",
            result.conditions()
        );
        assert!(
            undecided_rule_ids(&diagnostics).contains(&label),
            "{label}: {diagnostics:?}"
        );
    }
}

/// Axioms that carry neither a label nor a `UNIQUE_ID` share the id `UNKNOWN`; a condition left
/// undecided in one of them is reported with that axiom's own first sentence, so two such
/// equations passed over on one term give two reports, each naming its own axiom.
#[test]
fn an_undecided_condition_carries_the_first_sentence_of_its_own_axiom() {
    let unnamed = definition(&format!(
        r#"{UNBOUND_RESULT_SYMBOLS}
        axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(
            f{{}}(X:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(Y:SortS{{}}), \top{{SortS{{}}}}())))
            [simplification{{}}()]
        axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(
            p{{}}(X:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(Y:SortS{{}}), \top{{SortS{{}}}}())))
            [simplification{{}}()]"#
    ));
    let origins = unnamed
        .classified_axioms()
        .iter()
        .filter(|axiom| axiom.attributes().unique_id == "UNKNOWN")
        .map(|axiom| axiom.attributes().origins.first().cloned())
        .collect::<Vec<_>>();
    assert_eq!(origins.len(), 2, "{origins:?}");
    assert_ne!(origins[0], origins[1]);
    let input = term(
        &unnamed,
        r#"budgetPair{}(f{}(\dv{SortS{}}("a")), p{}(\dv{SortS{}}("a")))"#,
    );
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&unnamed, &input, SimplificationOptions::default()));
    assert_eq!(result.unwrap().term, input);
    let mut reported = diagnostics
        .iter()
        .map(|diagnostic| match diagnostic {
            BackendDiagnostic::UndecidedCondition {
                rule_id, origin, ..
            } => {
                assert_eq!(rule_id, "UNKNOWN");
                origin.clone()
            }
            other => panic!("expected only undecided conditions: {other:?}"),
        })
        .collect::<Vec<_>>();
    reported.sort();
    let mut expected = origins;
    expected.sort();
    assert_eq!(reported, expected);
}

/// A simplification equation whose result has a variable its left-hand side does not bind is
/// passed over; a lower-priority simplification still applies, as after an open `requires`.
/// The term is evaluated, so the passed-over equation is not reported; without the other
/// equation the term is kept, and the report says why.
#[test]
fn a_simplification_with_an_unbound_result_variable_is_passed_over() {
    let both = definition(&format!(
        r#"{UNBOUND_RESULT_SYMBOLS}
        axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(
            f{{}}(X:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(Y:SortS{{}}), \top{{SortS{{}}}}())))
            [label{{}}("unbound"), simplification{{}}()]
        axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(
            f{{}}(X:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(X:SortS{{}}), \top{{SortS{{}}}}())))
            [label{{}}("bound"), simplification{{}}("60")]"#
    ));
    let input = term(&both, r#"f{}(\dv{SortS{}}("a"))"#);
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&both, &input, SimplificationOptions::default()));
    let result = result.unwrap();
    assert_eq!(result.term, term(&both, r#"wrap{}(\dv{SortS{}}("a"))"#));
    assert_eq!(result.applied_rules, ["bound"]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let alone = definition(&format!(
        r#"{UNBOUND_RESULT_SYMBOLS}
        axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortS{{}}, R}}(
            f{{}}(X:SortS{{}}), \and{{SortS{{}}}}(wrap{{}}(Y:SortS{{}}), \top{{SortS{{}}}}())))
            [label{{}}("unbound"), simplification{{}}()]"#
    ));
    let input = term(&alone, r#"f{}(\dv{SortS{}}("a"))"#);
    let (result, diagnostics) =
        diagnostic::collect(|| simplify(&alone, &input, SimplificationOptions::default()));
    assert_eq!(result.unwrap().term, input);
    assert_eq!(
        diagnostics,
        [BackendDiagnostic::UndecidedCondition {
            rule_id: "unbound".into(),
            origin: first_origin(&alone, "unbound"),
            reason: ConditionIndeterminacy::UnboundResultVariables(vec!["Y".into()]),
            predicates: Vec::new(),
            rule_variables: Vec::new(),
        }],
    );
}

/// A ceil or predicate equation whose result has a variable its left-hand side does not bind
/// is not used: the subject simplifies as it does without the equation, and no equation
/// variable reaches the result. The ceil equation is an axiom, so the claim gate (which withholds
/// a `simplification` ceil claim at the unhooked `p`) is not what keeps it out.
#[test]
fn ceil_and_predicate_equations_with_an_unbound_result_variable_are_not_used() {
    let ceil_equation = r#"
        axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
            \ceil{SortS{}, Q}(p{}(X:SortS{})),
            \and{Q}(\equals{SortS{}, Q}(X:SortS{}, Y:SortS{}), \top{Q}())))
            [label{}("unbound-ceil")]"#;
    let predicate_equation = r#"
        axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
            \equals{SortS{}, Q}(p{}(X:SortS{}), \dv{SortS{}}("v")),
            \and{Q}(\equals{SortS{}, Q}(X:SortS{}, Y:SortS{}), \top{Q}())))
            [label{}("unbound-predicate"), simplification{}()]"#;
    let baseline = definition(UNBOUND_RESULT_SYMBOLS);
    let simplified = |definition: &BackendDefinition, subject: &Predicate| {
        simplify_predicate_with_solver(
            definition,
            subject,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
    };
    let ceil_subject = |definition: &BackendDefinition| {
        Predicate::Ceil(term(definition, r#"p{}(\dv{SortS{}}("a"))"#))
    };
    let equals_subject = |definition: &BackendDefinition| {
        Predicate::Equals(
            term(definition, r#"p{}(\dv{SortS{}}("a"))"#),
            term(definition, r#"\dv{SortS{}}("v")"#),
        )
    };
    for (label, equation) in [
        ("unbound-ceil", ceil_equation),
        ("unbound-predicate", predicate_equation),
    ] {
        let definition = definition(&format!("{UNBOUND_RESULT_SYMBOLS}{equation}"));
        for (matched, subject, expected) in [
            (
                "unbound-ceil",
                ceil_subject(&definition),
                ceil_subject(&baseline),
            ),
            (
                "unbound-predicate",
                equals_subject(&definition),
                equals_subject(&baseline),
            ),
        ] {
            let (result, diagnostics) = diagnostic::collect(|| simplified(&definition, &subject));
            assert_eq!(result, simplified(&baseline, &expected), "{equation}");
            assert!(result.free_variables().is_empty(), "{result:?}");
            // The subject the equation matches is kept, and the report says why; the other
            // subject has nothing to explain.
            let reported = unbound_reports(&diagnostics)
                .into_iter()
                .map(|(rule_id, ..)| rule_id)
                .collect::<Vec<_>>();
            let expected: &[&str] = if label == matched { &[label] } else { &[] };
            assert_eq!(result, subject, "{label}");
            assert_eq!(reported, expected, "{label}: {diagnostics:?}");
        }
    }
}

/// Axioms that carry neither a label nor a `UNIQUE_ID` share the id `UNKNOWN`; a condition the
/// solver leaves undecided in one of them is reported with that axiom's own first sentence, so
/// the two equations below, both left undecided on one term, give two reports, each naming its
/// own axiom.
#[test]
fn a_condition_the_solver_leaves_undecided_carries_the_first_sentence_of_its_own_axiom() {
    // `SortS` carries a hook the backend does not know: its literals are values, opaque
    // constants to the solver.
    let syntax = parse_definition(
        r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortP{} []
                symbol pair{}(SortS{}, SortS{}) : SortP{}
                    [constructor{}(), functional{}(), injective{}()]
                symbol f{}() : SortS{} [function{}()]
                symbol g{}() : SortS{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(\equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")), \top{R}()),
                    \equals{SortS{}, R}(f{}(), \and{SortS{}}(\dv{SortS{}}("one"), \top{SortS{}}()))
                ) []
                axiom{R} \implies{R}(
                    \and{R}(\equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("zero")), \top{R}()),
                    \equals{SortS{}, R}(g{}(), \and{SortS{}}(\dv{SortS{}}("two"), \top{SortS{}}()))
                ) []
            endmodule []"#,
    )
    .expect("the definition parses");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes");
    let origins = definition
        .classified_axioms()
        .iter()
        .filter(|axiom| axiom.attributes().unique_id == "UNKNOWN")
        .map(|axiom| axiom.attributes().origins.first().cloned())
        .collect::<Vec<_>>();
    assert_eq!(origins.len(), 2, "{origins:?}");
    assert_ne!(origins[0], origins[1]);
    let input = term(&definition, "pair{}(f{}(), g{}())");
    let (result, diagnostics) = diagnostic::collect(|| {
        simplify_with_solver(
            &definition,
            &input,
            &[],
            SimplificationOptions::default(),
            &FixedValiditySolver(Validity::Unknown("timeout".into())),
        )
    });
    assert_eq!(
        result.expect("an unknown verdict is not an error").term,
        input
    );
    let mut reported = diagnostics
        .iter()
        .map(|diagnostic| match diagnostic {
            BackendDiagnostic::UndecidedCondition {
                rule_id,
                origin,
                reason: ConditionIndeterminacy::SmtUnknown(_),
                ..
            } => {
                assert_eq!(rule_id, "UNKNOWN");
                origin.clone()
            }
            other => panic!("expected only solver-undecided conditions: {other:?}"),
        })
        .collect::<Vec<_>>();
    reported.sort();
    let mut expected = origins;
    expected.sort();
    assert_eq!(reported, expected);
}

/// `t1 /\ t2` of two terms, each denoting at most one value, is that value where they are equal
/// and nothing otherwise, so its definedness is `⌈t1⌉ /\ t1 = t2`, at the root and below a strict
/// application alike; the definedness of the operands alone is not enough. A set variable may
/// denote several values, so a conjunction with one keeps its `\ceil` as it is.
#[test]
fn the_definedness_of_a_term_conjunction_states_the_equality_of_its_operands() {
    let definition = definition("");
    let ceil = |source: &str| Predicate::Ceil(term(&definition, source));
    let simplified = |predicate: &Predicate| {
        simplify_predicate_with_solver(
            &definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the predicate should simplify")
    };
    const A: &str = r#"\dv{SortS{}}("a")"#;
    const B: &str = r#"\dv{SortS{}}("b")"#;
    let and = |left: &str, right: &str| format!(r#"\and{{SortS{{}}}}({left}, {right})"#);
    let wrap = |argument: &str| format!("wrap{{}}({argument})");

    assert_eq!(simplified(&ceil(&and(A, B))), Predicate::False);
    assert_eq!(simplified(&ceil(&and(A, A))), Predicate::True);
    assert_eq!(simplified(&ceil(&wrap(&and(A, B)))), Predicate::False);
    let equal = simplified(&Predicate::Equals(
        term(&definition, "X:SortS{}"),
        term(&definition, A),
    ));
    assert_ne!(equal, Predicate::True);
    assert_eq!(simplified(&ceil(&and("X:SortS{}", A))), equal);
    assert_eq!(simplified(&ceil(&wrap(&and("X:SortS{}", A)))), equal);

    let opaque = Predicate::Ceil(with_set_variables(
        &definition,
        &and("S:SortS{}", A),
        &[("S", "SortS")],
    ));
    assert_eq!(simplified(&opaque), opaque);
}

/// The empty conjunction is `\top`: it simplifies to itself under any known facts and any
/// budget, a zero one included, reports nothing, and counts as one simplifier entry.
#[test]
fn the_empty_conjunction_simplifies_to_itself_under_any_facts_and_budget() {
    let definition = definition("");
    let known = [
        Predicate::Ceil(term(&definition, "f{}(X:SortS{})")),
        Predicate::Equals(
            term(&definition, "X:SortS{}"),
            term(&definition, r#"\dv{SortS{}}("value")"#),
        ),
    ];
    for options in [
        SimplificationOptions::default(),
        SimplificationOptions {
            max_iterations: 0,
            budget: BudgetPolicy::Fail,
        },
        SimplificationOptions {
            max_iterations: 0,
            budget: BudgetPolicy::KeepPartial,
        },
    ] {
        for facts in [&known[..], &[]] {
            let before = snapshot();
            let (result, diagnostics) = diagnostic::collect(|| {
                simplify_predicates_with_solver(&definition, &[], facts, options, &NoSolver)
            });
            assert_eq!(result, Ok(Vec::new()));
            assert_eq!(diagnostics, []);
            assert_eq!(
                snapshot().delta(&before).get(Counter::SimplifyInvocations),
                1
            );
        }
    }
}

/// A definition whose `SortInt` and `SortBool` carry the hooks `INT.Int` and `BOOL.Bool` exactly
/// when `hooked`, with hooked operations over them; the two texts differ only in those hooks.
fn builtin_named_sorts_definition(hooked: bool) -> BackendDefinition {
    let (int, bool) = if hooked {
        (
            r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]"#,
            r#"hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]"#,
        )
    } else {
        (
            "sort SortInt{} [hasDomainValues{}()]",
            "sort SortBool{} [hasDomainValues{}()]",
        )
    };
    let source = format!(
        r#"[]
            module MAIN
                {int}
                {bool}
                sort SortKItem{{}} []
                sort SortK{{}} []
                symbol dotk{{}}() : SortK{{}} [constructor{{}}()]
                symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}}
                    [constructor{{}}(), injective{{}}()]
                symbol c{{}}(SortInt{{}}) : SortK{{}} [constructor{{}}()]
                hooked-symbol addInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.add")]
                hooked-symbol notBool{{}}(SortBool{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BOOL.not")]
                hooked-symbol eqK{{}}(SortK{{}}, SortK{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.eq")]
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// A sort named `SortInt` or `SortBool` is the integers or the Booleans by its hook only
/// (kk:t405-hook-attribute D, [ruling.kore] (1)), never by its name. Declared without the hook it
/// is a sort with domain values and no hook: its literal `07` is its own text, not `7`, and no
/// INT or BOOL hook reads `7` or `true` of it. The contrast is the same text with the hooks
/// added, where `07` is `7` and the hooks compute.
#[test]
fn a_builtin_named_sort_is_its_builtin_by_its_hook_only() {
    use k_rust_backend::term::DomainKind;
    for hooked in [false, true] {
        let definition = builtin_named_sorts_definition(hooked);
        let (int, bool) = (Sort::simple("SortInt"), Sort::simple("SortBool"));
        assert_eq!(
            definition.domain_kind(&int),
            Some(if hooked {
                DomainKind::Int
            } else {
                DomainKind::Token
            }),
            "hooked: {hooked}"
        );
        assert_eq!(
            definition.domain_kind(&bool),
            Some(if hooked {
                DomainKind::Bool
            } else {
                DomainKind::Token
            }),
            "hooked: {hooked}"
        );
        // The literal `07`: one integer with `7` by the hook, a text of its own without it.
        assert_eq!(
            term(&definition, r#"\dv{SortInt{}}("07")"#)
                == term(&definition, r#"\dv{SortInt{}}("7")"#),
            hooked,
            "hooked: {hooked}"
        );
        // INT.add reads `7` as an integer only at a sort hooked `INT.Int`.
        let sum = term(
            &definition,
            r#"addInt{}(\dv{SortInt{}}("7"), \dv{SortInt{}}("7"))"#,
        );
        let result = simplify(&definition, &sum, SimplificationOptions::default()).unwrap();
        if hooked {
            assert_eq!(result.term, term(&definition, r#"\dv{SortInt{}}("14")"#));
        } else {
            assert_eq!(
                result.term, sum,
                "an unhooked SortInt's 7 is read by no INT hook"
            );
        }
        // BOOL.not reads `true` as a Boolean only at a sort hooked `BOOL.Bool`.
        let negation = term(&definition, r#"notBool{}(\dv{SortBool{}}("true"))"#);
        let result = simplify(&definition, &negation, SimplificationOptions::default()).unwrap();
        if hooked {
            assert_eq!(
                result.term,
                term(&definition, r#"\dv{SortBool{}}("false")"#)
            );
        } else {
            assert_eq!(
                result.term, negation,
                "an unhooked SortBool's true is read by no BOOL hook"
            );
        }
        // KEQUAL.eq gives a Boolean, which is a value of its declared result sort only where
        // that sort is hooked `BOOL.Bool`. Its `true` on `dotk`, which no sentence gives one
        // value, reads kk:t400-ctor-functional's `one-value`, which a default run takes.
        let equality = term(&definition, r#"eqK{}(dotk{}(), dotk{}())"#);
        let run = crate::support::default_run();
        let result = simplify(&definition, &equality, SimplificationOptions::default()).unwrap();
        drop(run);
        if hooked {
            assert_eq!(result.term, term(&definition, r#"\dv{SortBool{}}("true")"#));
        } else {
            assert_eq!(
                result.term, equality,
                "no Boolean is a value of an unhooked SortBool"
            );
        }
    }
}

/// A definition with the sort `sort` declared with the hook `hook`, and `operation` of hook
/// `operation_hook` from two values of it to one.
fn one_hooked_sort_definition(sort: &str, hook: &str, operation_hook: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                hooked-sort {sort}{{}} [hook{{}}("{hook}"), hasDomainValues{{}}()]
                hooked-symbol operation{{}}({sort}{{}}, {sort}{{}}) : {sort}{{}}
                    [function{{}}(), total{{}}(), hook{{}}("{operation_hook}")]
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// A sort hooked `INT.Int` under another name than `SortInt` is the integers by its hook: its
/// literal `07` is `7`, and `INT.add` over it reads the integers its arguments denote and writes
/// their sum at its declared result sort, so `7 + 7` at `SortNumber` is `\dv{SortNumber{}}("14")`
/// as it is `\dv{SortInt{}}("14")` at `SortInt` (kk:t405-hook-attribute D). The definition gives
/// both sorts the integers (`BackendDefinition::has_domain`); only `SortInt` is the integers
/// under the builtin's own name (`BackendDefinition::reads_as`), the test of the readers that
/// build or encode values by that name, such as the SMT translation.
#[test]
fn a_sort_hooked_int_under_another_name_is_the_integers_and_its_hooks_compute_there() {
    use k_rust_backend::term::DomainKind;
    for name in ["SortInt", "SortNumber"] {
        let at_builtin_name = name == "SortInt";
        let definition = one_hooked_sort_definition(name, "INT.Int", "INT.add");
        let sort = Sort::simple(name);
        assert_eq!(
            definition.domain_kind(&sort),
            Some(DomainKind::Int),
            "{name}"
        );
        assert!(definition.has_domain(&sort, DomainKind::Int), "{name}");
        assert_eq!(
            definition.reads_as(&sort, DomainKind::Int),
            at_builtin_name,
            "{name}"
        );
        assert_eq!(
            term(&definition, &format!(r#"\dv{{{name}{{}}}}("07")"#)),
            term(&definition, &format!(r#"\dv{{{name}{{}}}}("7")"#)),
            "{name}: one integer"
        );
        let sum = term(
            &definition,
            &format!(r#"operation{{}}(\dv{{{name}{{}}}}("7"), \dv{{{name}{{}}}}("7"))"#),
        );
        let result = simplify(&definition, &sum, SimplificationOptions::default()).unwrap();
        assert_eq!(
            result.term,
            term(&definition, &format!(r#"\dv{{{name}{{}}}}("14")"#)),
            "{name}"
        );
    }
}

/// A KORE domain value's payload is stored in the encoding of its sort's name
/// (`LiteralEncoding::of_domain_value`), chosen by the parser, which holds no definition: at a
/// sort named `SortBytes` one byte per code point, hooked `BYTES.Bytes` or not. At an unhooked
/// `SortBytes` that is storage only: it is injective on code points up to U+00FF and decoded the
/// same way, so `é` and `e` are two hookless literals there, as two texts of any hookless sort
/// are, and `é` is the one byte `0xE9`, as at the hooked sort. `\dv{SortBytes{}}("ā")` is
/// well-formed KORE, so it parses whatever the hook; a code point above U+00FF names no byte, so
/// the payload is stored wide. At the unhooked sort it is a token, a hookless literal as the
/// same text is at a hookless sort of another name; at the sort hooked `BYTES.Bytes` no byte
/// array is spelled so (kk:t405-hook-attribute (12)), and the load refuses it as an invalid
/// domain value (the contrast: the cause is the hook).
#[test]
fn an_unhooked_sort_bytes_stores_its_texts_one_byte_per_code_point_and_larger_ones_wide() {
    for hooked in [true, false] {
        let declaration = if hooked {
            r#"hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]"#
        } else {
            "sort SortBytes{} [hasDomainValues{}()]"
        };
        let source = format!(
            "[]\nmodule MAIN\n    {declaration}\n    sort SortText{{}} [hasDomainValues{{}}()]\nendmodule []\n"
        );
        let definition = BackendDefinition::internalize(
            &parse_definition(&source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize");
        let accented = term(&definition, r#"\dv{SortBytes{}}("é")"#);
        let plain = term(&definition, r#"\dv{SortBytes{}}("e")"#);
        assert_ne!(accented, plain, "hooked: {hooked}");
        assert_eq!(accented.holds_hookless_literal(), !hooked);
        let TermKind::DomainValue { value, .. } = accented.kind() else {
            panic!("a domain value: {accented:?}")
        };
        assert_eq!(value.as_bytes(), [0xe9], "hooked: {hooked}");
        let wide = parse_pattern(r#"\dv{SortBytes{}}("ā")"#).expect("a \\dv of any string parses");
        let loaded = definition.admit_unverified(&wide, &[]).internalize_term();
        if hooked {
            let error = loaded.expect_err("no byte array is spelled so").to_string();
            assert!(error.starts_with("Invalid domain value"), "{error}");
        } else {
            let token = loaded.expect("a token of the unhooked sort");
            assert!(token.holds_hookless_literal());
            let TermKind::DomainValue { value, .. } = token.kind() else {
                panic!("a domain value: {token:?}")
            };
            assert!(value.is_wide());
        }
        let text = term(&definition, r#"\dv{SortText{}}("ā")"#);
        assert!(text.holds_hookless_literal());
    }
}

/// The definition of the one sort declaration `declaration`, or the load's refusal of it.
fn load_sort_declaration(declaration: &str) -> Result<BackendDefinition, DefinitionError> {
    let source = format!("[] module MAIN {declaration} endmodule []");
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
}

/// A sort declared under a builtin's KORE name with a hook other than that builtin's (another
/// builtin's, or one the backend does not know) is refused at load, naming the sort and its
/// hook: the hook states the sort's domain, while the readers that work without the definition
/// (the truth of a Boolean term, the integer, string and byte readers, the SMT translation, the
/// literal storage) take a value of a sort of that name for the builtin, and nothing on the
/// value says otherwise; `\dv{SortBool{}}("false")` of a `SortBool` hooked `STRING.String` would
/// be the Boolean `false`. The contrasts load: the same name with its builtin's hook, the same
/// name with no hook (a sort with no hook, whose values are marked), and the same hook under
/// another name (read by no reader by name).
#[test]
fn a_builtin_named_sort_with_another_hook_is_refused_at_load() {
    for (name, parameters, hook, own_hook) in [
        ("SortBool", "", "STRING.String", "BOOL.Bool"),
        ("SortBool", "", "UNKNOWN.Bool", "BOOL.Bool"),
        ("SortInt", "", "STRING.String", "INT.Int"),
        ("SortInt", "", "UNKNOWN.Int", "INT.Int"),
        ("SortString", "", "INT.Int", "STRING.String"),
        ("SortBytes", "", "STRING.String", "BYTES.Bytes"),
        ("SortFloat", "", "INT.Int", "FLOAT.Float"),
        ("SortMInt", "S", "INT.Int", "MINT.MInt"),
    ] {
        let declare = |sort: &str, hook: Option<&str>| match hook {
            Some(hook) => format!(
                r#"hooked-sort {sort}{{{parameters}}} [hook{{}}("{hook}"), hasDomainValues{{}}()]"#
            ),
            None => format!("sort {sort}{{{parameters}}} [hasDomainValues{{}}()]"),
        };
        let refused = load_sort_declaration(&declare(name, Some(hook)))
            .expect_err("a builtin's name with another hook is refused");
        assert_eq!(
            refused,
            DefinitionError::BuiltinNameWithOtherHook {
                sort: name.to_owned(),
                hook: hook.to_owned(),
            },
            "{name} {hook}"
        );
        let message = refused.to_string();
        assert!(message.starts_with("unsupported: "), "{message}");
        assert!(
            message.contains("krust-foreign-hook-bool-by-name"),
            "{message}"
        );
        for (sort, hook) in [
            (name, Some(own_hook)),
            (name, None),
            ("SortOther", Some(hook)),
        ] {
            let declaration = declare(sort, hook);
            if let Err(error) = load_sort_declaration(&declaration) {
                panic!("{declaration} should load: {error}");
            }
        }
    }
}

/// A condition `\equals(t, true)` is decided as a Boolean only where `SortBool` is hooked
/// `BOOL.Bool`. `true` against itself is one term and holds by identity whatever the hook. A
/// condition the BOOL hooks would decide (`notBool(false) = true`) holds with the hook and stays
/// undecided without it, since no BOOL hook reads an unhooked `SortBool`'s `false`. (Whether an
/// unhooked `false` and `true` are apart is kk:t440-hookless-token-dv's point, not pinned here.)
#[test]
fn a_condition_over_an_unhooked_sort_bool_is_no_boolean_condition() {
    for hooked in [false, true] {
        let definition = builtin_named_sorts_definition(hooked);
        let truth = term(&definition, r#"\dv{SortBool{}}("true")"#);
        let decide = |predicate: &Predicate| {
            simplify_predicate_with_solver(
                &definition,
                predicate,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .unwrap()
        };
        assert_eq!(
            decide(&Predicate::Equals(truth.clone(), truth.clone())),
            Predicate::True,
            "hooked: {hooked}"
        );
        let negation = term(&definition, r#"notBool{}(\dv{SortBool{}}("false"))"#);
        let condition = Predicate::Equals(negation, truth.clone());
        let decided = decide(&condition);
        if hooked {
            assert_eq!(decided, Predicate::True);
        } else {
            assert_ne!(decided, Predicate::True, "{decided:?}");
            assert_ne!(decided, Predicate::False, "{decided:?}");
        }
    }
}
